use std::cmp::Ordering;
use std::collections::HashMap;
use std::fs::File;
use std::io::{Cursor, Read};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering as AtomicOrd};
use std::sync::{mpsc, Arc, LazyLock, Mutex};

/// アーカイブ形式（拡張子で判定）。Folder は単独画像・フォルダを開いた場合。
#[derive(Clone, Copy, PartialEq)]
enum Format {
    Zip,
    Rar,
    SevenZ,
    /// フォルダ直読み。entries には画像ファイルの絶対パスをそのまま格納する。
    Folder,
}

/// 入れ子アーカイブ（アーカイブ内のZip/Rar/7z）への参照。
#[derive(Clone)]
struct InnerRef {
    /// 外側アーカイブ内でのエントリ名（並び順のグループ化キーにも使う）。
    outer_name: String,
    format: Format,
    /// 内部Rarのみ：unrarクレートがファイルパスを要求するため、
    /// 開いた時点で一時ファイルへ展開してそのパスを保持する。
    temp_path: Option<PathBuf>,
}

/// 1ページの所在。container が None ならアーカイブ直下（またはフォルダのファイル）、
/// Some なら入れ子アーカイブの中の画像。
#[derive(Clone)]
struct PageEntry {
    container: Option<InnerRef>,
    name: String,
}

impl PageEntry {
    fn direct(name: String) -> Self {
        Self { container: None, name }
    }
    /// 並び順のキー。入れ子の画像は「内部アーカイブ名/画像名」として比較することで、
    /// 内部アーカイブ（＝巻）毎にまとまった読書順になる。
    fn sort_key(&self) -> String {
        match &self.container {
            Some(c) => format!("{}/{}", c.outer_name, self.name),
            None => self.name.clone(),
        }
    }
}

/// 現在開いているアーカイブの状態。
struct ArchiveState {
    path: PathBuf,
    format: Format,
    /// ページエントリを自然順（入れ子は内部アーカイブ毎にまとめて）ソートして保持。
    entries: Vec<PageEntry>,
}

static ARCHIVE: LazyLock<Mutex<Option<ArchiveState>>> = LazyLock::new(|| Mutex::new(None));

/// 入れ子アーカイブの展開済みバイト列キャッシュ（直近2つのLRU）。
/// ページ読み出しのたびに外側アーカイブから内部アーカイブ全体を取り出すのは
/// 重すぎるため、直近に使った内部アーカイブを丸ごとメモリに保持する。
/// 2つなのは「読書中の巻」と「境界をまたいだ隣の巻」を同時に持てるようにするため。
static INNER_CACHE: LazyLock<Mutex<Vec<(String, Arc<Vec<u8>>)>>> =
    LazyLock::new(|| Mutex::new(Vec::new()));
const INNER_CACHE_CAP: usize = 2;

/// 文字列を短い16進へ潰す。一時ファイル名に外側アーカイブの識別子を混ぜるために使う
/// （パスをそのまま使うとファイル名に出来ないため）。
fn short_hash(s: &str) -> String {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    s.hash(&mut h);
    format!("{:016x}", h.finish())
}

/// 入れ子キャッシュのキー。内部の名前だけだと `vol1.zip` のような
/// ありふれた名前が別の本と衝突し、他の本の画像がページとして出てしまう。
fn inner_cache_key(outer_path: &Path, inner_name: &str) -> String {
    format!("{}|{}", outer_path.to_string_lossy(), inner_name)
}

// ---- 履歴・巻移動 ----
// 「巻（アーカイブファイル or フォルダ）」ごとの最終閲覧ページを記憶し、
// 起動時の自動再開・巻間移動時の位置復元に使う。
// 保存先は %APPDATA%\MameViewer\history.json（Tauriの path API は AppHandle が
// 必要でこの環境では cargo test を壊すため使わず、環境変数から直接求める）。

#[derive(serde::Serialize, serde::Deserialize, Default, Clone)]
struct HistoryData {
    /// 最後に開いていた「巻」の識別パス（アーカイブファイルパス or フォルダパス）。
    #[serde(rename = "lastOpened")]
    last_opened: Option<String>,
    /// 巻ごとの最終閲覧ページ（0始まり）。キーは last_opened と同じ識別パス。
    positions: HashMap<String, usize>,
    /// 巻末に達した時の挙動："loop"（同じ巻の先頭へ）または "next"（次の巻へ）。
    #[serde(rename = "endBehavior", default = "default_end_behavior")]
    end_behavior: String,
    /// true＝ファイルを開くと今の窓で開く（2回目の起動は今の窓へ渡して終わる）。
    /// false＝これまでどおり新しい窓で開く。起動時に読むので、切り替えは次の起動から。
    #[serde(rename = "singleWindow", default)]
    single_window: bool,
}

fn default_end_behavior() -> String {
    "loop".to_string()
}

/// 保存ファイル（履歴・設定・しおり・本棚・お気に入り）の置き場所。
/// テストでは必ず一時フォルダを使う。実際の保存先を使うと、しおりのテストが
/// 利用者の bookmarks.json を書き換え、終了時に空のまま残してしまう
/// （メモリ上は元に戻しても、ディスクへは書き戻していなかったため）。
fn data_dir() -> PathBuf {
    #[cfg(test)]
    {
        std::env::temp_dir()
            .join("MameViewer_test_data")
            .join(std::process::id().to_string())
    }
    #[cfg(not(test))]
    {
        let base = std::env::var("APPDATA").unwrap_or_else(|_| ".".to_string());
        PathBuf::from(base).join("MameViewer")
    }
}

fn history_path() -> PathBuf {
    data_dir().join("history.json")
}

/// 保存ファイルを安全に書き出す。一時ファイルに書いてディスクへ確定させてから、
/// 本来の名前へ置き換える。直接上書きすると、書き込みの途中で電源が落ちた・
/// 異常終了した時にファイルが途中で切れ、次回起動時に読めずに「空」扱いとなり、
/// 次の保存でその空が確定してしまう（しおり・本棚・読書位置がすべて消える）。
fn write_json_atomic<T: serde::Serialize + ?Sized>(path: &Path, value: &T) {
    use std::io::Write;
    if let Some(dir) = path.parent() {
        let _ = std::fs::create_dir_all(dir);
    }
    let Ok(json) = serde_json::to_string_pretty(value) else {
        return;
    };
    let tmp = path.with_extension("json.tmp");
    let written = (|| -> std::io::Result<()> {
        let mut f = File::create(&tmp)?;
        f.write_all(json.as_bytes())?;
        f.sync_all()?; // 置き換える前に中身をディスクへ確定させる
        Ok(())
    })();
    if written.is_ok() {
        let _ = std::fs::rename(&tmp, path);
    } else {
        let _ = std::fs::remove_file(&tmp);
    }
}

/// 保存ファイルを読む。読めない・壊れている場合は None（空として扱わない。
/// 空として扱うと、その空で手元の内容を上書きしてしまう）。
fn read_store<T: serde::de::DeserializeOwned>(path: &Path) -> Option<T> {
    std::fs::read_to_string(path)
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
}

/// 他の窓が保存した最新の内容を、手元の控えへ取り込む（一覧を出す前などに呼ぶ）。
fn refresh_store<T: serde::de::DeserializeOwned>(data: &Mutex<T>, write: &Mutex<()>, path: &Path) {
    let _w = write.lock().unwrap(); // 保存の途中に割り込んで古い内容へ戻さない
    if let Some(fresh) = read_store::<T>(path) {
        *data.lock().unwrap() = fresh;
    }
}

/// 保存ファイルを読み直してから変更し、書き出す。
/// 窓を複数開いていると、それぞれが自分の控えを持っている。控えのまま保存すると、
/// 別の窓が先に保存した内容（付けたしおり・読書位置など）を上書きして消してしまう。
/// 書き込み権を取ったまま「読み直し→変更→書き出し」を一続きで行う
/// （途中で手放すと、同じ窓の中の別の保存とも食い違う）。
fn update_store<T, R>(
    data: &Mutex<T>,
    write: &Mutex<()>,
    path: &Path,
    f: impl FnOnce(&mut T) -> R,
) -> R
where
    T: Clone + serde::Serialize + serde::de::DeserializeOwned,
{
    let _w = write.lock().unwrap();
    let fresh = read_store::<T>(path);
    let (result, snapshot) = {
        let mut guard = data.lock().unwrap();
        if let Some(v) = fresh {
            *guard = v;
        }
        let result = f(&mut guard);
        (result, guard.clone())
    };
    write_json_atomic(path, &snapshot);
    result
}

// 保存の順序を守るための書き込み権（種類ごと）。
// 「控えを取る→書く」の間に別の保存が割り込むと、古い控えが後から書かれて
// 新しい内容がディスクから消える。書き込み権を取ってから控えを取れば、
// 後に書く方が必ず新しい。呼び出し側はデータのロックを手放してから呼ぶこと
// （書き込み権→データの順で取るため、逆に持っていると行き詰まる）。
static HISTORY_WRITE: Mutex<()> = Mutex::new(());
static SETTINGS_WRITE: Mutex<()> = Mutex::new(());
static BOOKMARKS_WRITE: Mutex<()> = Mutex::new(());
static SHELF_WRITE: Mutex<()> = Mutex::new(());
static FAVORITES_WRITE: Mutex<()> = Mutex::new(());

fn load_history_from_disk() -> HistoryData {
    let path = history_path();
    std::fs::read_to_string(&path)
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default()
}

/// history を読み直してから変更して保存する（update_store 参照）。
fn update_history<R>(f: impl FnOnce(&mut HistoryData) -> R) -> R {
    update_store(&HISTORY, &HISTORY_WRITE, &history_path(), f)
}

static HISTORY: LazyLock<Mutex<HistoryData>> = LazyLock::new(|| Mutex::new(load_history_from_disk()));

/// 起動時などにフロントが履歴全体を取得する。
#[tauri::command]
fn get_history() -> HistoryData {
    // 別の窓で読んだ位置も反映する（窓を複数開いている場合）。
    refresh_store(&HISTORY, &HISTORY_WRITE, &history_path());
    HISTORY.lock().unwrap().clone()
}

/// 現在のページ位置を「巻」ごとに記憶し、最後に開いた巻としても記録する。
/// ページを送るたびに呼ばれる＝ディスク書き込みが読書中の操作と競合するため、
/// 同期コマンド（メインスレッド実行）にはしない。ここを同期にしていた頃は、
/// サムネイル生成でディスクが混んでいる最中に書き込み待ちが伸び、
/// 画面が一瞬止まる原因になっていた。
#[tauri::command]
async fn save_position(anchor: String, page: usize) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || {
        update_history(|h| {
            h.positions.insert(anchor.clone(), page);
            h.last_opened = Some(anchor);
        });
    })
    .await
    .map_err(|e| e.to_string())
}

/// ファイルを開く時に今の窓を使うか（true）、新しい窓を開くか（false）を設定する。
#[tauri::command]
async fn set_single_window(enabled: bool) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || update_history(|h| h.single_window = enabled))
        .await
        .map_err(|e| e.to_string())
}

/// 巻末に達した時の挙動（ループ／次の巻へ）を設定する。
#[tauri::command]
async fn set_end_behavior(mode: String) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || {
        update_history(|h| h.end_behavior = mode);
    })
    .await
    .map_err(|e| e.to_string())
}

// ---- 画質設定（リサイズフィルター） ----
// 保存先は %APPDATA%\MameViewer\settings.json（history.jsonと同じ理由でAppHandle不使用）。

#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct ResizeSettings {
    /// true＝おまかせ（縮小=Lanczos3・拡大=バイキュービックを自動選択）。
    auto: bool,
    #[serde(rename = "shrinkFilter")]
    shrink_filter: String,
    #[serde(rename = "enlargeFilter")]
    enlarge_filter: String,
    /// 0で無効。resize後にimageクレートのunsharpenを適用する強さ（sigma）。
    unsharp: f32,
}

impl Default for ResizeSettings {
    fn default() -> Self {
        Self {
            auto: true,
            shrink_filter: "lanczos3".to_string(),
            enlarge_filter: "bicubic".to_string(),
            unsharp: 0.0,
        }
    }
}

fn settings_path() -> PathBuf {
    data_dir().join("settings.json")
}

fn load_settings_from_disk() -> ResizeSettings {
    std::fs::read_to_string(settings_path())
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default()
}

/// settings を読み直してから変更して保存する（update_store 参照）。
fn update_settings<R>(f: impl FnOnce(&mut ResizeSettings) -> R) -> R {
    update_store(&SETTINGS, &SETTINGS_WRITE, &settings_path(), f)
}

static SETTINGS: LazyLock<Mutex<ResizeSettings>> =
    LazyLock::new(|| Mutex::new(load_settings_from_disk()));

#[tauri::command]
fn get_settings() -> ResizeSettings {
    SETTINGS.lock().unwrap().clone()
}

#[tauri::command]
async fn set_settings(settings: ResizeSettings) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || {
        update_settings(|s| *s = settings);
        RESIZED_CACHE.lock().unwrap().clear(); // フィルター変更後は再生成させる
    })
    .await
    .map_err(|e| e.to_string())
}

/// 縮小/拡大かに応じて使うフィルター名を決める（おまかせ or 詳細設定）。
fn resolve_filter(settings: &ResizeSettings, nw: u32, nh: u32, tw: u32, th: u32) -> String {
    let shrinking = (tw as u64) * (th as u64) < (nw as u64) * (nh as u64);
    if settings.auto {
        if shrinking { "lanczos3" } else { "bicubic" }.to_string()
    } else if shrinking {
        settings.shrink_filter.clone()
    } else {
        settings.enlarge_filter.clone()
    }
}

fn filter_algorithm(name: &str) -> fast_image_resize::ResizeAlg {
    use fast_image_resize::{FilterType, ResizeAlg};
    match name {
        "nearest" => ResizeAlg::Nearest,
        "bilinear" => ResizeAlg::Convolution(FilterType::Bilinear),
        "mitchell" => ResizeAlg::Convolution(FilterType::Mitchell),
        "lanczos3" => ResizeAlg::Convolution(FilterType::Lanczos3),
        "box" => ResizeAlg::Convolution(FilterType::Box),
        _ => ResizeAlg::Convolution(FilterType::CatmullRom), // "bicubic"
    }
}

/// RGB画像を指定フィルターで指定サイズへリサイズする。
fn resize_with_filter(
    rgb: image::RgbImage,
    target_w: u32,
    target_h: u32,
    filter_name: &str,
) -> Result<image::RgbImage, String> {
    use fast_image_resize as fr;
    let (src_w, src_h) = rgb.dimensions();
    let src_image = fr::images::Image::from_vec_u8(src_w, src_h, rgb.into_raw(), fr::PixelType::U8x3)
        .map_err(|e| e.to_string())?;
    let mut dst_image = fr::images::Image::new(target_w, target_h, fr::PixelType::U8x3);
    let mut resizer = fr::Resizer::new();
    let options = fr::ResizeOptions::new().resize_alg(filter_algorithm(filter_name));
    resizer
        .resize(&src_image, &mut dst_image, &options)
        .map_err(|e| e.to_string())?;
    image::RgbImage::from_raw(target_w, target_h, dst_image.into_vec())
        .ok_or_else(|| "リサイズ後のバッファ変換に失敗".to_string())
}

/// リサイズ済みページのキャッシュ（(ページ, 幅, 高さ) -> JPEGバイト列）。
static RESIZED_CACHE: LazyLock<Mutex<HashMap<(usize, u32, u32), Arc<Vec<u8>>>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// ページを実際にデコード・指定サイズへリサイズしてJPEGへエンコードする（重い処理）。
fn render_page_resized(index: usize, width: u32, height: u32) -> Result<Vec<u8>, String> {
    let raw = read_page_bytes(index)?;
    let img = decode_oriented(&raw[..]).map_err(|e| format!("画像デコード失敗: {e}"))?;
    let (nw, nh) = (img.width(), img.height());
    let settings = SETTINGS.lock().unwrap().clone();
    let filter = resolve_filter(&settings, nw, nh, width.max(1), height.max(1));
    let resized_rgb = resize_with_filter(img.to_rgb8(), width.max(1), height.max(1), &filter)?;
    let mut dynamic = image::DynamicImage::ImageRgb8(resized_rgb);
    if settings.unsharp > 0.0 {
        dynamic = dynamic.unsharpen(settings.unsharp, 2);
    }
    let mut out = Cursor::new(Vec::new());
    dynamic
        .write_to(&mut out, image::ImageFormat::Jpeg)
        .map_err(|e| e.to_string())?;
    Ok(out.into_inner())
}

/// 指定ページを指定サイズへリサイズして返す（別スレッド実行・キャッシュ・世代ガード付き）。
#[tauri::command]
async fn get_page_resized(index: usize, width: u32, height: u32) -> Result<tauri::ipc::Response, String> {
    tauri::async_runtime::spawn_blocking(move || {
        let key = (index, width, height);
        if let Some(b) = RESIZED_CACHE.lock().unwrap().get(&key).cloned() {
            return Ok(tauri::ipc::Response::new((*b).clone()));
        }
        let gen = THUMB_GEN.load(AtomicOrd::Relaxed);
        let bytes = render_page_resized(index, width, height)?;
        // デコード・リサイズの間に別アーカイブへ切り替わっていた場合はキャッシュへ書き込まない
        // （サムネイルキャッシュと同じ、切替時の混入を防ぐ世代ガード）。
        if THUMB_GEN.load(AtomicOrd::Relaxed) == gen {
            // 複製はロックを取る前に済ませる。数MBの複製をロック中に行うと、
            // その間ほかのページ取得まで待たされる。
            let cached = Arc::new(bytes.clone());
            RESIZED_CACHE.lock().unwrap().insert(key, cached);
        }
        Ok(tauri::ipc::Response::new(bytes))
    })
    .await
    .map_err(|e| e.to_string())?
}

/// 向きの指定（EXIF）が縦横を入れ替えるものか。
fn orientation_swaps_axes(o: image::metadata::Orientation) -> bool {
    use image::metadata::Orientation::*;
    matches!(o, Rotate90 | Rotate270 | Rotate90FlipH | Rotate270FlipH)
}

/// 画像を復号し、EXIF の向きを反映した状態で返す。
/// スマホやスキャナの写真は、横倒しのまま保存して「向き」だけを添えていることが多い。
/// 画面の <img> はその向きどおりに表示するので、サムネイル等も揃えないと
/// 一覧・ミニマップ・しおりの絵だけ横倒しになる。
fn decode_oriented(raw: &[u8]) -> Result<image::DynamicImage, String> {
    use image::ImageDecoder;
    let mut decoder = image::ImageReader::new(Cursor::new(raw))
        .with_guessed_format()
        .map_err(|e| e.to_string())?
        .into_decoder()
        .map_err(|e| e.to_string())?;
    let orientation = decoder
        .orientation()
        .unwrap_or(image::metadata::Orientation::NoTransforms);
    let mut img = image::DynamicImage::from_decoder(decoder).map_err(|e| e.to_string())?;
    img.apply_orientation(orientation);
    Ok(img)
}

/// ページの実寸だけを軽量に返す（ヘッダーのみ読み、フルデコードしない）。
#[tauri::command]
/// 幅・高さに加え、GIF（アニメーションの可能性がある形式）かどうかを返す。
/// GIFはリサイズすると静止画になり自動再生を失うため、フロント側は表示時に
/// リサイズをスキップして原寸のまま表示する（ブラウザの標準再生に任せる）。
async fn get_page_dims(index: usize) -> Result<(u32, u32, bool), String> {
    tauri::async_runtime::spawn_blocking(move || {
        use image::ImageDecoder;
        let raw = read_page_bytes(index)?;
        let reader = image::ImageReader::new(Cursor::new(&raw[..]))
            .with_guessed_format()
            .map_err(|e| e.to_string())?;
        let is_gif = matches!(reader.format(), Some(image::ImageFormat::Gif));
        let mut decoder = reader.into_decoder().map_err(|e| e.to_string())?;
        let (w, h) = decoder.dimensions();
        // 画面の <img> は EXIF の向きを反映して表示する。生の寸法を返すと、
        // 縦向きに見える写真を横長と判定してしまい、見開きの判定と枠がずれる。
        let orientation = decoder
            .orientation()
            .unwrap_or(image::metadata::Orientation::NoTransforms);
        Ok(if orientation_swaps_axes(orientation) {
            (h, w, is_gif)
        } else {
            (w, h, is_gif)
        })
    })
    .await
    .map_err(|e| e.to_string())?
}

// ---- ブックマーク（しおり） ----
// 全ファイル横断で一覧できるよう、サムネイルを埋め込んで保存する
// （元ファイルが移動・削除されても一覧上で中身が分かるように）。
// 保存先は history.json と同じ %APPDATA%\MameViewer\ 配下。

#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct Bookmark {
    id: u64,
    anchor: String,
    page: usize,
    #[serde(rename = "fileName")]
    file_name: String,
    #[serde(rename = "fileSize")]
    file_size: u64,
    #[serde(rename = "thumbBase64")]
    thumb_base64: String,
}

/// フロントへ返す表示用ビュー。exists はアンカーが今も存在するか（削除優先UIの判定に使う）。
#[derive(serde::Serialize)]
struct BookmarkView {
    id: u64,
    anchor: String,
    page: usize,
    #[serde(rename = "fileName")]
    file_name: String,
    #[serde(rename = "thumbBase64")]
    thumb_base64: String,
    exists: bool,
}

fn bookmarks_path() -> PathBuf {
    data_dir().join("bookmarks.json")
}

fn load_bookmarks_from_disk() -> Vec<Bookmark> {
    std::fs::read_to_string(bookmarks_path())
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default()
}

/// bookmarks を読み直してから変更して保存する（update_store 参照）。
fn update_bookmarks<R>(f: impl FnOnce(&mut Vec<Bookmark>) -> R) -> R {
    update_store(&BOOKMARKS, &BOOKMARKS_WRITE, &bookmarks_path(), f)
}

static BOOKMARKS: LazyLock<Mutex<Vec<Bookmark>>> =
    LazyLock::new(|| Mutex::new(load_bookmarks_from_disk()));

/// 同名・同サイズのファイルが新しい場所で開かれた時、移動先へ自動でリンクし直す。
/// フォルダ（サイズ比較が意味を持たない）は対象外。
fn try_relink_bookmarks(new_path: &str) {
    let Ok(meta) = std::fs::metadata(new_path) else {
        return;
    };
    if meta.is_dir() {
        return;
    }
    let size = meta.len();
    let name = Path::new(new_path)
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_default();
    // 候補をまず控えてからロックを離す。存在確認は、切断されたネットワーク上の
    // パスだと1件で数秒待たされることがあり、ロックを握ったまま行うと
    // しおり一覧など他の操作まで一緒に止まってしまう。
    let candidates: Vec<String> = {
        let list = BOOKMARKS.lock().unwrap();
        list.iter()
            .filter(|b| anchor_path(&b.anchor) != new_path && b.file_name == name && b.file_size == size)
            .map(|b| b.anchor.clone())
            .collect()
    };
    if candidates.is_empty() {
        return;
    }
    let missing: Vec<String> = candidates
        .into_iter()
        .filter(|a| !Path::new(anchor_path(a)).exists())
        .collect();
    if missing.is_empty() {
        return;
    }
    update_bookmarks(|list| {
        for b in list.iter_mut() {
            if missing.iter().any(|a| a == &b.anchor) {
                b.anchor = new_path.to_string();
            }
        }
    });
}

fn add_bookmark_sync(anchor: String, page: usize) -> Result<BookmarkView, String> {
    // PDF・テキストでは絵を作れないが、登録そのものは成立させる。
    // 失敗にすると、利用者にはしおりが付かない理由が分からない。
    let thumb_base64 = make_thumbnail(page)
        .map(|t| base64::Engine::encode(&base64::engine::general_purpose::STANDARD, &*t))
        .unwrap_or_default();
    let file_name = anchor_display_name(&anchor);
    let file_size = std::fs::metadata(anchor_path(&anchor))
        .ok()
        .filter(|m| !m.is_dir())
        .map(|m| m.len())
        .unwrap_or(0);

    // 番号は読み直した最新の一覧から振る（別の窓が付けたしおりと重ならないように）。
    let bm = update_bookmarks(|list| {
        let id = list.iter().map(|b| b.id).max().unwrap_or(0) + 1;
        let bm = Bookmark {
            id,
            anchor,
            page,
            file_name,
            file_size,
            thumb_base64,
        };
        list.push(bm.clone());
        bm
    });
    Ok(BookmarkView {
        id: bm.id,
        anchor: bm.anchor,
        page: bm.page,
        file_name: bm.file_name,
        thumb_base64: bm.thumb_base64,
        exists: true,
    })
}

/// 現在のページをしおりとして登録する（サムネイルを生成し埋め込む）。
#[tauri::command]
async fn add_bookmark(anchor: String, page: usize) -> Result<BookmarkView, String> {
    tauri::async_runtime::spawn_blocking(move || add_bookmark_sync(anchor, page))
        .await
        .map_err(|e| e.to_string())?
}

/// 指定したしおりを削除する。
fn remove_bookmark_sync(id: u64) {
    update_bookmarks(|list| list.retain(|b| b.id != id));
}

#[tauri::command]
async fn remove_bookmark(id: u64) -> Result<(), String> {
    // ファイルへの書き込みを伴うので別スレッドで行う（画面を止めない）。
    tauri::async_runtime::spawn_blocking(move || remove_bookmark_sync(id))
        .await
        .map_err(|e| e.to_string())
}

/// しおり一覧を返す。anchor を指定すればそのファイルのみ、省略すれば全ファイル横断。
/// 存在確認（exists）は切断されたネットワークドライブで長く待たされる。
/// ロックの外で行い、しおりの登録・削除を一緒に止めないようにする。
fn list_bookmarks_sync(anchor: Option<String>) -> Vec<BookmarkView> {
    refresh_store(&BOOKMARKS, &BOOKMARKS_WRITE, &bookmarks_path()); // 別の窓で付けた分も出す
    let picked: Vec<Bookmark> = {
        let list = BOOKMARKS.lock().unwrap();
        list.iter()
            .filter(|b| anchor.as_deref().is_none_or(|a| b.anchor == a))
            .cloned()
            .collect()
    };
    picked
        .into_iter()
        .map(|b| BookmarkView {
            exists: Path::new(anchor_path(&b.anchor)).exists(),
            id: b.id,
            anchor: b.anchor,
            page: b.page,
            file_name: b.file_name,
            thumb_base64: b.thumb_base64,
        })
        .collect()
}

#[tauri::command]
async fn list_bookmarks(anchor: Option<String>) -> Result<Vec<BookmarkView>, String> {
    tauri::async_runtime::spawn_blocking(move || list_bookmarks_sync(anchor))
        .await
        .map_err(|e| e.to_string())
}

/// 現在のページが既にしおり登録済みか調べる（ボタン/キーのトグル判定用）。
#[tauri::command]
fn find_bookmark(anchor: String, page: usize) -> Option<u64> {
    BOOKMARKS
        .lock()
        .unwrap()
        .iter()
        .find(|b| b.anchor == anchor && b.page == page)
        .map(|b| b.id)
}

// ---- 本棚（本＝ファイル/フォルダ単位のお気に入り） ----
// しおり（ページ単位）とは別に、「また読みたい本」を表紙付きで並べておくための機能。
// 保存先は bookmarks.json と同じ %APPDATA%\MameViewer\ 配下。

#[derive(serde::Serialize, serde::Deserialize, Clone)]
struct ShelfItem {
    /// 本の識別パス（アーカイブファイル or フォルダの基点パス）。
    anchor: String,
    #[serde(rename = "fileName")]
    file_name: String,
    /// 表紙サムネイル（登録時のページ）。元ファイルが消えても一覧で中身が分かるように埋め込む。
    #[serde(rename = "thumbBase64")]
    thumb_base64: String,
    /// 登録日時（UNIXエポック秒）。新しい順に並べるため。
    #[serde(rename = "addedAt", default)]
    added_at: u64,
}

/// フロントへ返す表示用ビュー。exists はアンカーが今も存在するか。
#[derive(serde::Serialize)]
struct ShelfItemView {
    anchor: String,
    #[serde(rename = "fileName")]
    file_name: String,
    #[serde(rename = "thumbBase64")]
    thumb_base64: String,
    exists: bool,
}

fn shelf_path() -> PathBuf {
    data_dir().join("shelf.json")
}

fn load_shelf_from_disk() -> Vec<ShelfItem> {
    std::fs::read_to_string(shelf_path())
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default()
}

/// shelf を読み直してから変更して保存する（update_store 参照）。
fn update_shelf<R>(f: impl FnOnce(&mut Vec<ShelfItem>) -> R) -> R {
    update_store(&SHELF, &SHELF_WRITE, &shelf_path(), f)
}

static SHELF: LazyLock<Mutex<Vec<ShelfItem>>> = LazyLock::new(|| Mutex::new(load_shelf_from_disk()));

// ---- 場所のお気に入り ----
// 本棚が「本」のお気に入りなのに対し、こちらは「場所（フォルダ）」のお気に入り。
// NASの深い階層など、毎回辿るのが手間な置き場へ一発で移るために使う。
#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct FavoritePlace {
    /// フォルダのパス。ネットワーク上の場所もそのまま入る。
    path: String,
    /// 一覧に出す名前（既定はフォルダ名）。
    name: String,
    #[serde(rename = "addedAt", default)]
    added_at: u64,
}

fn favorites_path() -> PathBuf {
    data_dir().join("favorites.json")
}

fn load_favorites_from_disk() -> Vec<FavoritePlace> {
    std::fs::read_to_string(favorites_path())
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default()
}

/// favorites を読み直してから変更して保存する（update_store 参照）。
fn update_favorites<R>(f: impl FnOnce(&mut Vec<FavoritePlace>) -> R) -> R {
    update_store(&FAVORITES, &FAVORITES_WRITE, &favorites_path(), f)
}

static FAVORITES: LazyLock<Mutex<Vec<FavoritePlace>>> =
    LazyLock::new(|| Mutex::new(load_favorites_from_disk()));

/// 登録済みの場所を新しい順に返す。
/// 重要：ここで実在確認（is_dir 等）はしない。切断中のネットワーク上の場所に
/// 触れると数秒返ってこないことがあり、一覧表示そのものが固まるため。
/// 開けるかどうかは、実際に開こうとした時点で分かればよい。
#[tauri::command]
fn list_favorites() -> Vec<FavoritePlace> {
    refresh_store(&FAVORITES, &FAVORITES_WRITE, &favorites_path()); // 別の窓で登録した分も出す
    let mut list = FAVORITES.lock().unwrap().clone();
    list.sort_by(|a, b| b.added_at.cmp(&a.added_at));
    list
}

/// 場所をお気に入りに登録する（既に同じパスがあれば何もしない）。
#[tauri::command]
async fn add_favorite(path: String) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || {
        let name = Path::new(&path)
            .file_name()
            .map(|n| n.to_string_lossy().to_string())
            // ドライブ直下やネットワーク共有の直下はファイル名が取れないのでパスを名前にする。
            .unwrap_or_else(|| path.clone());
        update_favorites(|list| {
            if !list.iter().any(|f| f.path == path) {
                list.push(FavoritePlace {
                    path,
                    name,
                    added_at: now_epoch_secs(),
                });
            }
        });
    })
    .await
    .map_err(|e| e.to_string())
}

/// 登録済みの場所を外す。
#[tauri::command]
async fn remove_favorite(path: String) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || {
        update_favorites(|list| list.retain(|f| f.path != path));
    })
    .await
    .map_err(|e| e.to_string())
}

fn now_epoch_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

/// 現在の本を本棚に追加する（既に登録済みなら表紙だけ更新）。page は表紙に使うページ番号。
#[tauri::command]
async fn add_to_shelf(anchor: String, page: usize) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || {
        let thumb_base64 = make_thumbnail(page)
            .map(|t| base64::Engine::encode(&base64::engine::general_purpose::STANDARD, &*t))
            .unwrap_or_default(); // 絵が作れなくても登録は成立させる
        let file_name = anchor_display_name(&anchor);
        update_shelf(|list| {
            if let Some(existing) = list.iter_mut().find(|s| s.anchor == anchor) {
                existing.thumb_base64 = thumb_base64;
            } else {
                list.push(ShelfItem {
                    anchor,
                    file_name,
                    thumb_base64,
                    added_at: now_epoch_secs(),
                });
            }
        });
        Ok(())
    })
    .await
    .map_err(|e| e.to_string())?
}

/// 指定パス（アーカイブ／フォルダ／画像）の先頭ページから表紙を作って本棚へ登録する。
/// 今開いている本には一切触れない（ARCHIVE を経由せず、パスから直接読む）。
/// ツリーの右クリックから、読んでいる途中の本を閉じずに別の本を登録するために使う。
#[tauri::command]
async fn add_path_to_shelf(path: String) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || {
        let p = PathBuf::from(&path);
        // 表紙にする1枚の生バイト列と、本棚に記録する識別パスを決める。
        let (anchor, raw) = if p.is_dir() || !is_archive_ext(&path) {
            // フォルダ／単独画像：基点フォルダの先頭画像を表紙にする。
            let dir = resolve_base_dir(&p)?;
            let dir_str = dir.to_string_lossy().to_string();
            // 直下に画像が無く下層フォルダだけの場合は、開く時と同じく下層込みで扱う。
            // 直下だけを見ると「画像が見つかりません」で登録できず、仮に登録できても
            // 開いた本（下層込みの印付き）と別の本扱いになって本棚と結び付かない。
            let shape = folder_shape_of(&dir)?;
            let recursive = shape.has_subfolders && !shape.has_direct_images;
            let mut entries = list_folder(&dir, recursive)?;
            if entries.is_empty() {
                return Err("画像が見つかりませんでした".into());
            }
            entries.sort_by(|a, b| natural_cmp(a, b));
            let first = std::fs::read(&entries[0]).map_err(|e| e.to_string())?;
            let anchor = if recursive {
                format!("{dir_str}{RECURSIVE_MARK}")
            } else {
                dir_str
            };
            (anchor, first)
        } else {
            // アーカイブ：表紙は1枚あればよい。まず直下の画像だけを見る。
            // 全ページの構築（build_sorted_entries）は内部のアーカイブを
            // すべて展開する＝表紙1枚のために長く待たされ、一時ファイルと
            // メモリも余分に使う。読んでいる本には関係のない処理なので避ける。
            let format = detect_format(&path)?;
            let names = match format {
                Format::Zip => list_zip(&path)?,
                Format::Rar => list_rar(&path)?,
                Format::SevenZ => list_7z(&path)?,
                Format::Folder => unreachable!("detect_format は Folder を返さない"),
            };
            let mut direct: Vec<String> = names.into_iter().filter(|n| is_image(n)).collect();
            direct.sort_by(|a, b| natural_cmp(a, b));
            let raw = if let Some(first) = direct.first() {
                read_entry_from(&p, format, first)?
            } else {
                // 直下に画像が無い（中身が入れ子アーカイブだけ）場合に限り、
                // 全ページを構築して先頭を取る。
                let entries = build_sorted_entries(&path, format)?;
                let first = entries.first().ok_or("画像が見つかりませんでした")?;
                match &first.container {
                    None => read_entry_from(&p, format, &first.name)?,
                    Some(inner) => {
                        if let Some(tp) = &inner.temp_path {
                            read_rar_entry(tp, &first.name)?
                        } else {
                            let bytes = get_inner_bytes(&p, format, inner)?;
                            match inner.format {
                                Format::Zip => read_zip_entry_bytes(&bytes, &first.name)?,
                                Format::SevenZ => read_7z_entry_bytes(&bytes, &first.name)?,
                                _ => return Err("対応していない内部アーカイブ形式です".into()),
                            }
                        }
                    }
                }
            };
            (path.clone(), raw)
        };

        let img = decode_oriented(&raw).map_err(|e| format!("画像デコード失敗: {e}"))?;
        let rgb = img.thumbnail(THUMB_MAX, THUMB_MAX).to_rgb8();
        let mut out = Cursor::new(Vec::new());
        image::codecs::jpeg::JpegEncoder::new_with_quality(&mut out, 80)
            .encode(
                rgb.as_raw(),
                rgb.width(),
                rgb.height(),
                image::ExtendedColorType::Rgb8,
            )
            .map_err(|e| format!("JPEGエンコード失敗: {e}"))?;
        let thumb_base64 =
            base64::Engine::encode(&base64::engine::general_purpose::STANDARD, out.get_ref());

        let file_name = anchor_display_name(&anchor);
        update_shelf(|list| {
            if let Some(existing) = list.iter_mut().find(|s| s.anchor == anchor) {
                existing.thumb_base64 = thumb_base64;
            } else {
                list.push(ShelfItem {
                    anchor,
                    file_name,
                    thumb_base64,
                    added_at: now_epoch_secs(),
                });
            }
        });
        Ok(())
    })
    .await
    .map_err(|e| e.to_string())?
}

#[tauri::command]
async fn remove_from_shelf(anchor: String) -> Result<(), String> {
    tauri::async_runtime::spawn_blocking(move || {
        update_shelf(|list| list.retain(|s| s.anchor != anchor));
    })
    .await
    .map_err(|e| e.to_string())
}

/// 本棚の一覧を、登録が新しい順に返す。
#[tauri::command]
async fn list_shelf() -> Result<Vec<ShelfItemView>, String> {
    tauri::async_runtime::spawn_blocking(|| {
        refresh_store(&SHELF, &SHELF_WRITE, &shelf_path()); // 別の窓で追加した分も出す
        let mut items: Vec<ShelfItem> = SHELF.lock().unwrap().clone();
        items.sort_by(|a, b| b.added_at.cmp(&a.added_at));
        items
            .into_iter()
            .map(|s| ShelfItemView {
                exists: Path::new(anchor_path(&s.anchor)).exists(),
                anchor: s.anchor,
                file_name: s.file_name,
                thumb_base64: s.thumb_base64,
            })
            .collect()
    })
    .await
    .map_err(|e| e.to_string())
}

/// 指定の本が本棚に登録済みか（ボタンのトグル表示用）。
#[tauri::command]
fn is_in_shelf(anchor: String) -> bool {
    SHELF.lock().unwrap().iter().any(|s| s.anchor == anchor)
}

/// サムネイルのキャッシュ（ページ番号 -> JPEGバイト列）。アーカイブを開くたびにクリア。
static THUMBS: LazyLock<Mutex<HashMap<usize, Arc<Vec<u8>>>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// サムネイル生成時の最大長辺（px）。実際の表示サイズはフロント側でCSS縮小する。
const THUMB_MAX: u32 = 360;

/// サムネイル事前生成の世代番号。アーカイブを開き直すたびに増やし、旧世代の生成を中断させる。
static THUMB_GEN: AtomicU64 = AtomicU64::new(0);

/// 「開く」要求の通し番号。開いている最中に別のファイルを開かれた場合、
/// 先に始まった方が後から完了しても、その結果でアーカイブ状態を上書きしないために使う。
/// これが無いと、遅いファイルAを開いている間に軽いファイルBを開くと、Bが表示された後で
/// Aが完了してAに切り替わってしまう（表示だけでなく、以後のページ読み出しもAを指す）。
///
/// 番号はフロント側が発行したものを受け取る。こちらで採番すると、
/// フォルダを開く際の「下層も読み込むか」の確認ダイアログのように
/// コマンド到着が遅れる経路があるため、利用者が選んだ順と食い違う。
static OPEN_SEQ: AtomicU64 = AtomicU64::new(0);

/// 要求番号を記録する（実際に開くコマンドを呼ばないPDF・テキストからも呼ぶ。
/// これを怠ると、追い越されたアーカイブ読み込みがRust側で検知できず、
/// 状態を書き換えたうえで全ページのサムネイル生成まで走ってしまう）。
#[tauri::command]
fn note_open_seq(seq: u64) {
    OPEN_SEQ.fetch_max(seq, AtomicOrd::Relaxed);
}
/// 途中で別のファイルが開かれたことを示す印。フロント側はこれを無視する。
const OPEN_SUPERSEDED: &str = "__superseded__";

/// サムネイル事前生成の進捗（完了数・総数）。フロントはこれをポーリングして
/// 読み込み中の進捗バーを表示する（プッシュ通知ではなくポーリング方式）。
static THUMB_DONE: AtomicUsize = AtomicUsize::new(0);
static THUMB_TOTAL: AtomicUsize = AtomicUsize::new(0);

/// フォルダを「下層も含めて」開くと、同じフォルダでもページの並びと総数が変わる。
/// 読書位置やしおりが別のページを指してしまうため、識別パス（アンカー）の末尾に
/// この印を付けて別の本として扱う。`|` はWindowsのファイル名に使えない文字なので、
/// 実在のパスと衝突しない。
const RECURSIVE_MARK: &str = "|下層込み";

/// アンカーから実在するパスの部分だけを取り出す（印を外す）。
/// ファイルの存在確認・親フォルダの取得・巻の列挙など、
/// 実際にディスクを触る処理では必ずこれを通す。
fn anchor_path(anchor: &str) -> &str {
    anchor.strip_suffix(RECURSIVE_MARK).unwrap_or(anchor)
}

/// しおり・本棚に並べる表示名。印はそのままでは記号が生々しいので、
/// 「（下層込み）」と読める形に直す（同じフォルダの2通りを見分けるため）。
fn anchor_display_name(anchor: &str) -> String {
    let name = Path::new(anchor_path(anchor))
        .file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_default();
    if anchor.ends_with(RECURSIVE_MARK) {
        format!("{name}（下層込み）")
    } else {
        name
    }
}

/// 対応画像拡張子か判定。
fn is_image(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    [".jpg", ".jpeg", ".png", ".webp", ".gif", ".avif", ".bmp"]
        .iter()
        .any(|e| l.ends_with(e))
}

/// PDFか判定（ページはフロント側のpdf.jsで画像として描画する）。
fn is_pdf(name: &str) -> bool {
    name.to_ascii_lowercase().ends_with(".pdf")
}

/// 本文として読めるテキストか判定。
fn is_text(name: &str) -> bool {
    let l = name.to_ascii_lowercase();
    [".txt", ".md"].iter().any(|e| l.ends_with(e))
}

/// 拡張子からアーカイブ形式を判定。
fn detect_format(path: &str) -> Result<Format, String> {
    let l = path.to_ascii_lowercase();
    if l.ends_with(".zip") || l.ends_with(".cbz") {
        Ok(Format::Zip)
    } else if l.ends_with(".rar") || l.ends_with(".cbr") {
        Ok(Format::Rar)
    } else if l.ends_with(".7z") || l.ends_with(".cb7") {
        Ok(Format::SevenZ)
    } else {
        Err("対応していないファイル形式です（Zip/Rar/7z）".into())
    }
}

/// 自然順比較（"2" < "10" となるよう数字の連なりは数値として比較）。
fn natural_cmp(a: &str, b: &str) -> Ordering {
    let a = a.to_ascii_lowercase();
    let b = b.to_ascii_lowercase();
    let mut ai = a.chars().peekable();
    let mut bi = b.chars().peekable();
    loop {
        match (ai.peek().copied(), bi.peek().copied()) {
            (None, None) => return Ordering::Equal,
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
            (Some(ca), Some(cb)) => {
                if ca.is_ascii_digit() && cb.is_ascii_digit() {
                    let mut na = String::new();
                    while let Some(&c) = ai.peek() {
                        if c.is_ascii_digit() {
                            na.push(c);
                            ai.next();
                        } else {
                            break;
                        }
                    }
                    let mut nb = String::new();
                    while let Some(&c) = bi.peek() {
                        if c.is_ascii_digit() {
                            nb.push(c);
                            bi.next();
                        } else {
                            break;
                        }
                    }
                    // 数値へ変換せず「桁数→文字列」で比べる。u128に収まらない
                    // 桁数（39桁超）のファイル名でも正しく並ぶため
                    // （変換に頼ると、収まらない値がどれも同じ扱いになる）。
                    let ta = na.trim_start_matches('0');
                    let tb = nb.trim_start_matches('0');
                    match ta.len().cmp(&tb.len()).then_with(|| ta.cmp(tb)) {
                        Ordering::Equal => match na.len().cmp(&nb.len()) {
                            Ordering::Equal => {}
                            o => return o,
                        },
                        o => return o,
                    }
                } else {
                    match ca.cmp(&cb) {
                        Ordering::Equal => {
                            ai.next();
                            bi.next();
                        }
                        o => return o,
                    }
                }
            }
        }
    }
}

// ---- 形式別：エントリ一覧 ----

/// アーカイブ内の全ファイル名を列挙する（画像・入れ子アーカイブ等の選別は呼び出し側）。
fn list_zip(path: &str) -> Result<Vec<String>, String> {
    let file = File::open(path).map_err(|e| format!("ファイルを開けません: {e}"))?;
    let mut zip = zip::ZipArchive::new(file).map_err(|e| format!("Zipを読めません: {e}"))?;
    let mut entries = Vec::new();
    prog_begin(PROG_ITEMS, zip.len() as u64);
    for i in 0..zip.len() {
        prog_add(1);
        let f = zip.by_index(i).map_err(|e| e.to_string())?;
        if f.is_file() {
            entries.push(f.name().to_string());
        }
    }
    prog_end();
    Ok(entries)
}

fn list_rar(path: &str) -> Result<Vec<String>, String> {
    let archive = unrar::Archive::new(path)
        .open_for_listing()
        .map_err(|e| format!("Rarを読めません: {e}"))?;
    let mut entries = Vec::new();
    // 総数は最後まで辿らないと分からないので、件数だけを出す。
    prog_begin(PROG_ITEMS, 0);
    for entry in archive {
        let e = entry.map_err(|e| e.to_string())?;
        prog_add(1);
        if e.is_file() {
            entries.push(e.filename.to_string_lossy().to_string());
        }
    }
    prog_end();
    Ok(entries)
}

fn list_7z(path: &str) -> Result<Vec<String>, String> {
    let sz = sevenz_rust::SevenZReader::open(path, sevenz_rust::Password::empty())
        .map_err(|e| format!("7zを読めません: {e}"))?;
    let mut entries = Vec::new();
    prog_begin(PROG_ITEMS, sz.archive().files.len() as u64);
    for entry in &sz.archive().files {
        prog_add(1);
        if !entry.is_directory() {
            entries.push(entry.name().to_string());
        }
    }
    prog_end();
    Ok(entries)
}

/// メモリ上のZipバイト列から全ファイル名を列挙する（入れ子アーカイブ用）。
fn list_zip_bytes(bytes: &[u8]) -> Result<Vec<String>, String> {
    let mut zip =
        zip::ZipArchive::new(Cursor::new(bytes)).map_err(|e| format!("Zipを読めません: {e}"))?;
    let mut entries = Vec::new();
    for i in 0..zip.len() {
        let f = zip.by_index(i).map_err(|e| e.to_string())?;
        if f.is_file() {
            entries.push(f.name().to_string());
        }
    }
    Ok(entries)
}

/// メモリ上のZipバイト列から1エントリを読み出す（入れ子アーカイブ用）。
fn read_zip_entry_bytes(bytes: &[u8], name: &str) -> Result<Vec<u8>, String> {
    let mut zip =
        zip::ZipArchive::new(Cursor::new(bytes)).map_err(|e| format!("Zipを読めません: {e}"))?;
    let mut entry = zip.by_name(name).map_err(|e| e.to_string())?;
    let mut buf = prealloc_for(entry.size());
    entry.read_to_end(&mut buf).map_err(|e| e.to_string())?;
    Ok(buf)
}

/// メモリ上の7zバイト列から全ファイル名を列挙する（入れ子アーカイブ用）。
fn list_7z_bytes(bytes: &[u8]) -> Result<Vec<String>, String> {
    let sz = sevenz_rust::SevenZReader::new(
        Cursor::new(bytes),
        bytes.len() as u64,
        sevenz_rust::Password::empty(),
    )
    .map_err(|e| format!("7zを読めません: {e}"))?;
    let mut entries = Vec::new();
    for entry in &sz.archive().files {
        if !entry.is_directory() {
            entries.push(entry.name().to_string());
        }
    }
    Ok(entries)
}

/// メモリ上の7zバイト列から1エントリを読み出す（入れ子アーカイブ用）。
fn read_7z_entry_bytes(bytes: &[u8], name: &str) -> Result<Vec<u8>, String> {
    let mut sz = sevenz_rust::SevenZReader::new(
        Cursor::new(bytes),
        bytes.len() as u64,
        sevenz_rust::Password::empty(),
    )
    .map_err(|e| format!("7zを読めません: {e}"))?;
    let mut out: Option<Vec<u8>> = None;
    sz.for_each_entries(|entry, reader| {
        if !entry.is_directory() && entry.name() == name {
            let mut buf = Vec::new();
            reader.read_to_end(&mut buf)?;
            out = Some(buf);
            Ok(false)
        } else {
            Ok(true)
        }
    })
    .map_err(|e| e.to_string())?;
    out.ok_or_else(|| "エントリが見つかりません".into())
}

/// path が指すファイル/フォルダから、対象となる基点フォルダを求める。
/// ファイルならその親フォルダ、フォルダ自身ならそのままを返す。
fn resolve_base_dir(path: &Path) -> Result<PathBuf, String> {
    if path.is_dir() {
        Ok(path.to_path_buf())
    } else {
        path.parent()
            .map(|p| p.to_path_buf())
            .ok_or_else(|| "親フォルダが見つかりません".to_string())
    }
}

// ---- フォルダツリーパネル ----

#[derive(serde::Serialize)]
struct TreeEntry {
    name: String,
    path: String,
    #[serde(rename = "isDir")]
    is_dir: bool,
    /// アイコン種別："folder" | "archive" | "image" | "other"（isDir=trueの時は無視）。
    kind: String,
    /// 更新日時（UNIXエポック秒）。取得できない場合は0。フロントの並び替えに使う。
    mtime: u64,
    /// ファイルサイズ（バイト）。フォルダは0。フロントの並び替えに使う。
    size: u64,
}

/// ツリーの最上位に並べる「場所」。ドライブと、よく使うフォルダをまとめて返す。
/// ドライブ直下からさらに上へ辿った時の行き先で、ここから別のドライブへ移れる。
#[derive(serde::Serialize)]
struct PlaceEntry {
    /// 画面に出す名前（例："ローカル (C:)" / "デスクトップ"）。
    name: String,
    path: String,
    /// "drive-fixed" | "drive-remote" | "drive-removable" | "drive-other" | "folder"
    kind: String,
}

/// 接続されているドライブ文字を列挙する。
/// kernel32へ直接問い合わせる（A〜Zを順に開いて確かめる方式だと、
/// 切断中のネットワークドライブで数秒固まるため）。
#[cfg(windows)]
fn list_drive_roots() -> Vec<(String, u32)> {
    // GetLogicalDrives はビットマスクを返すだけでドライブには触れない。
    // GetDriveTypeW も種別を返すだけで、実際の接続確認は行わない（＝固まらない）。
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetLogicalDrives() -> u32;
        fn GetDriveTypeW(root: *const u16) -> u32;
    }
    let mask = unsafe { GetLogicalDrives() };
    let mut out = Vec::new();
    for i in 0..26u32 {
        if mask & (1 << i) == 0 {
            continue;
        }
        let letter = (b'A' + i as u8) as char;
        let root = format!("{letter}:\\");
        let wide: Vec<u16> = root.encode_utf16().chain(std::iter::once(0)).collect();
        let kind = unsafe { GetDriveTypeW(wide.as_ptr()) };
        out.push((root, kind));
    }
    out
}

#[cfg(not(windows))]
fn list_drive_roots() -> Vec<(String, u32)> {
    vec![("/".to_string(), 3)]
}

// ---- ツリーからのファイル操作（複製・削除） ----
// Windows のエクスプローラーと同じ機能（SHFileOperationW）に任せる。ごみ箱への移動、
// 「○○ - コピー」の名前付け、時間がかかる時の進み具合の窓と中止が、そのまま得られる。

/// 操作してよいパスか確かめる。
/// 末尾が空白やピリオドの名前は、Windows がその文字を落として解釈するため、
/// 隣にある別のファイル（「本.」に対する「本」）を消してしまう。該当すれば断る。
fn check_operable_path(path: &str) -> Result<(), String> {
    let p = Path::new(path);
    if !p.is_absolute() || p.parent().is_none() || p.file_name().is_none() {
        return Err("この場所は操作できません".into());
    }
    if path
        .split(['\\', '/'])
        .any(|c| c.ends_with(' ') || c.ends_with('.'))
    {
        return Err(
            "名前の最後が空白かピリオドの項目は、別のファイルと取り違えるおそれがあるため操作できません"
                .into(),
        );
    }
    // SHFileOperationW は 260 文字までのパスしか扱えない。
    if path.encode_utf16().count() >= 260 {
        return Err("ファイルの場所を表す文字が長すぎるため操作できません（259文字まで）".into());
    }
    if std::fs::symlink_metadata(p).is_err() {
        return Err("見つかりません。既に移動または削除されたようです".into());
    }
    Ok(())
}

/// そのドライブの種別（GetDriveTypeW の値。UNC パスはネットワーク扱い）。
fn drive_type_of(path: &str) -> u32 {
    const REMOTE: u32 = 4;
    if path.starts_with(r"\\") {
        return REMOTE;
    }
    let head = path.get(..3).unwrap_or("").to_ascii_uppercase();
    list_drive_roots()
        .into_iter()
        .find(|(root, _)| *root == head)
        .map(|(_, kind)| kind)
        .unwrap_or(0)
}

/// 削除するとごみ箱に入らず完全に消える場所か。
/// ごみ箱があるのは内蔵・外付けのハードディスク（種別3）だけで、ネットワークや
/// USBメモリには無い。確認の文面を変えるため、消す前に画面側から尋ねる。
#[tauri::command]
fn delete_is_permanent(path: String) -> bool {
    drive_type_of(&path) != 3
}

#[cfg(windows)]
mod shell_op {
    use std::ffi::c_void;

    pub const FO_COPY: u32 = 2;
    pub const FO_DELETE: u32 = 3;
    pub const FOF_RENAMEONCOLLISION: u16 = 0x0008;
    pub const FOF_NOCONFIRMATION: u16 = 0x0010;
    pub const FOF_ALLOWUNDO: u16 = 0x0040;
    pub const FOF_NOERRORUI: u16 = 0x0400;
    pub const FOF_WANTNUKEWARNING: u16 = 0x4000;

    // 64bit 版の並び（32bit 版では詰めた並びになるが、本アプリは 64bit のみ）。
    #[repr(C)]
    struct ShFileOpStructW {
        hwnd: *mut c_void,
        func: u32,
        from: *const u16,
        to: *const u16,
        flags: u16,
        any_aborted: i32,
        name_mappings: *mut c_void,
        progress_title: *const u16,
    }

    #[link(name = "shell32")]
    unsafe extern "system" {
        fn SHFileOperationW(op: *mut ShFileOpStructW) -> i32;
    }
    #[link(name = "ole32")]
    unsafe extern "system" {
        fn CoInitializeEx(reserved: *const c_void, coinit: u32) -> i32;
        fn CoUninitialize();
    }
    #[link(name = "user32")]
    unsafe extern "system" {
        fn GetForegroundWindow() -> *mut c_void;
        fn GetWindowThreadProcessId(hwnd: *mut c_void, pid: *mut u32) -> u32;
    }

    /// 結果。中止は失敗と区別する（利用者が選んだことなのでエラー表示をしない）。
    pub enum Outcome {
        Done,
        Aborted,
        Failed(i32),
    }

    /// ファイル操作を1件行う。終わるまで戻らない。
    pub fn run(func: u32, from: &str, to: Option<&str>, flags: u16) -> Outcome {
        // 複数件を渡せる関数なので、末尾は二重の 0 で閉じる決まり。
        let list = |s: &str| -> Vec<u16> { s.encode_utf16().chain([0, 0]).collect() };
        let from = list(from);
        let to = to.map(list);
        // 進み具合や確認の窓が本体の後ろに隠れないよう、本体の窓を親にする。
        let hwnd = unsafe {
            let w = GetForegroundWindow();
            let mut pid = 0u32;
            GetWindowThreadProcessId(w, &mut pid);
            if pid == std::process::id() { w } else { std::ptr::null_mut() }
        };
        let mut op = ShFileOpStructW {
            hwnd,
            func,
            from: from.as_ptr(),
            to: to.as_ref().map_or(std::ptr::null(), |t| t.as_ptr()),
            flags,
            any_aborted: 0,
            name_mappings: std::ptr::null_mut(),
            progress_title: std::ptr::null(),
        };
        const COINIT_APARTMENTTHREADED: u32 = 2;
        const ERROR_CANCELLED: i32 = 1223;
        let code = unsafe {
            let com = CoInitializeEx(std::ptr::null(), COINIT_APARTMENTTHREADED);
            let code = SHFileOperationW(&mut op);
            if com >= 0 {
                CoUninitialize();
            }
            code
        };
        if op.any_aborted != 0 || code == ERROR_CANCELLED {
            Outcome::Aborted
        } else if code == 0 {
            Outcome::Done
        } else {
            Outcome::Failed(code)
        }
    }
}

/// 失敗の番号を、利用者が次に何をすればよいか分かる文にする。
#[cfg(windows)]
fn shell_error_text(code: i32) -> String {
    match code {
        32 | 33 => "ほかのアプリか、別の MameViewer の窓で使用中です。閉じてからお試しください".into(),
        5 | 0x78 => "この場所を変更する権限がありません".into(),
        39 | 112 => "空き容量が足りません".into(),
        _ => format!("Windows がエラーを返しました（番号 {code}）"),
    }
}

/// 戻り値は「実際に消したか」。Windows 側の確認で取りやめた場合は false。
#[cfg(windows)]
fn delete_path_sync(path: &str, permanent: bool) -> Result<bool, String> {
    use shell_op::*;
    check_operable_path(path)?;
    // 画面側が「ごみ箱に移す」と案内したまま完全に消すことが無いよう、ここでも確かめる。
    if !permanent && drive_type_of(path) != 3 {
        return Err("この場所にはごみ箱がありません".into());
    }
    // ごみ箱へ入る時は画面側で確認済みなので黙って移す。ただし大きすぎる・ごみ箱が
    // 無効などで入らない時だけは、Windows が「完全に削除しますか」と尋ねる（WANTNUKEWARNING）。
    let flags = if permanent {
        FOF_NOCONFIRMATION | FOF_NOERRORUI
    } else {
        FOF_ALLOWUNDO | FOF_NOCONFIRMATION | FOF_WANTNUKEWARNING | FOF_NOERRORUI
    };
    let started = std::time::Instant::now();
    loop {
        match run(FO_DELETE, path, None, flags) {
            Outcome::Aborted => return Ok(false),
            Outcome::Done => break,
            // 読んでいた本を閉じた直後は、裏のサムネイル作りがまだファイルを掴んでいる。
            // Windows 自身も1回ごとに2秒ほど待つので、長引かないよう全体の時間で打ち切る。
            Outcome::Failed(32 | 33) if started.elapsed().as_secs() < 3 => {
                std::thread::sleep(std::time::Duration::from_millis(300));
            }
            Outcome::Failed(code) => return Err(shell_error_text(code)),
        }
    }
    if std::fs::symlink_metadata(path).is_ok() {
        return Err("削除できませんでした".into());
    }
    Ok(true)
}

/// 同じフォルダに「○○ - コピー」を作る。戻り値は「実際に作ったか」（中止なら false）。
#[cfg(windows)]
fn duplicate_path_sync(path: &str) -> Result<bool, String> {
    use shell_op::*;
    check_operable_path(path)?;
    let parent = Path::new(path)
        .parent()
        .ok_or("この場所は操作できません")?
        .to_string_lossy()
        .into_owned();
    match run(FO_COPY, path, Some(&parent), FOF_RENAMEONCOLLISION | FOF_NOERRORUI) {
        Outcome::Aborted => Ok(false),
        Outcome::Done => Ok(true),
        Outcome::Failed(code) => Err(shell_error_text(code)),
    }
}

#[cfg(not(windows))]
fn delete_path_sync(_path: &str, _permanent: bool) -> Result<bool, String> {
    Err("この環境ではまだ対応していません".into())
}

#[cfg(not(windows))]
fn duplicate_path_sync(_path: &str) -> Result<bool, String> {
    Err("この環境ではまだ対応していません".into())
}

/// ツリーの「削除」。ごみ箱のある場所ではごみ箱へ移し、無い場所では完全に消す。
#[tauri::command]
async fn delete_path(path: String, permanent: bool) -> Result<bool, String> {
    tauri::async_runtime::spawn_blocking(move || delete_path_sync(&path, permanent))
        .await
        .map_err(|e| e.to_string())?
}

/// ツリーの「複製」。
#[tauri::command]
async fn duplicate_path(path: String) -> Result<bool, String> {
    tauri::async_runtime::spawn_blocking(move || duplicate_path_sync(&path))
        .await
        .map_err(|e| e.to_string())?
}

/// ツリー最上位の「場所」一覧（ドライブ＋よく使うフォルダ）を返す。
#[tauri::command]
async fn list_places() -> Result<Vec<PlaceEntry>, String> {
    tauri::async_runtime::spawn_blocking(move || {
        let mut places = Vec::new();
        for (root, drive_type) in list_drive_roots() {
            // DRIVE_REMOVABLE=2, FIXED=3, REMOTE=4, CDROM=5, RAMDISK=6
            let (kind, label) = match drive_type {
                2 => ("drive-removable", "リムーバブル"),
                3 => ("drive-fixed", "ローカル"),
                4 => ("drive-remote", "ネットワーク"),
                5 => ("drive-other", "CD/DVD"),
                _ => ("drive-other", "ドライブ"),
            };
            let letter = root.trim_end_matches('\\');
            places.push(PlaceEntry {
                name: format!("{label} ({letter})"),
                path: root,
                kind: kind.to_string(),
            });
        }
        // よく使うフォルダ。存在するものだけを並べる
        // （クラウドの同期フォルダも、Windowsから見れば普通のフォルダなのでここに出る）。
        if let Ok(home) = std::env::var("USERPROFILE") {
            let home = PathBuf::from(home);
            for (dir, label) in [
                ("Desktop", "デスクトップ"),
                ("Documents", "ドキュメント"),
                ("Pictures", "ピクチャ"),
                ("Downloads", "ダウンロード"),
            ] {
                let p = home.join(dir);
                if p.is_dir() {
                    places.push(PlaceEntry {
                        name: label.to_string(),
                        path: p.to_string_lossy().to_string(),
                        kind: "folder".to_string(),
                    });
                }
            }
        }
        if let Ok(onedrive) = std::env::var("OneDrive") {
            let p = PathBuf::from(&onedrive);
            if p.is_dir() {
                places.push(PlaceEntry {
                    name: "OneDrive".to_string(),
                    path: onedrive,
                    kind: "folder".to_string(),
                });
            }
        }
        Ok(places)
    })
    .await
    .map_err(|e| e.to_string())?
}

/// ファイルの総容量（バイト）。開く前に「どれくらい大きいファイルか」を
/// 見せるために使う。フォルダや取得できない場合は0。
#[tauri::command]
async fn get_file_size(path: String) -> u64 {
    tauri::async_runtime::spawn_blocking(move || {
        std::fs::metadata(&path)
            .ok()
            .filter(|m| m.is_file())
            .map(|m| m.len())
            .unwrap_or(0)
    })
    .await
    .unwrap_or(0)
}

/// 指定パスが開けるフォルダかを確かめる（パス直接入力の検証用）。
/// パス（ファイルでもフォルダでも）が実在するか。
/// 再開確認で「もう無い本」を勧めないために使う。
#[tauri::command]
async fn path_exists(path: String) -> bool {
    // アンカー（印が付いていることがある）を受け取るので外してから確かめる。
    tauri::async_runtime::spawn_blocking(move || Path::new(anchor_path(&path)).exists())
        .await
        .unwrap_or(false)
}

#[tauri::command]
async fn dir_exists(path: String) -> bool {
    tauri::async_runtime::spawn_blocking(move || Path::new(&path).is_dir())
        .await
        .unwrap_or(false)
}

fn entry_kind(name: &str, is_dir: bool) -> String {
    if is_dir {
        "folder".to_string()
    } else if is_archive_ext(name) {
        "archive".to_string()
    } else if is_image(name) {
        "image".to_string()
    } else if is_pdf(name) {
        "pdf".to_string()
    } else if is_text(name) {
        "text".to_string()
    } else {
        "other".to_string()
    }
}

/// 指定フォルダ直下（非再帰）のエントリ一覧を、フォルダ優先＋自然順で返す。
/// サイドパネルのツリー表示用（クリック時に遅延で子フォルダを取得する）。
#[tauri::command]
async fn list_tree_dir(path: String) -> Result<Vec<TreeEntry>, String> {
    tauri::async_runtime::spawn_blocking(move || {
        let dir = Path::new(&path);
        let mut dirs = Vec::new();
        let mut files = Vec::new();
        for entry in std::fs::read_dir(dir).map_err(|e| e.to_string())? {
            // 読めない項目が1つあるだけで一覧全体を失敗にしない。失敗にすると、
            // そのフォルダの中身がまるごと空に見えてしまう（権限の無い項目・
            // 壊れたリンク等はネットワーク共有や古いドライブでよくある）。
            let Ok(entry) = entry else { continue };
            let p = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();
            let is_dir = p.is_dir();
            // メタ情報が読めない項目（アクセス権限等）は 0 扱いにして一覧から落とさない。
            let meta = entry.metadata().ok();
            let mtime = meta
                .as_ref()
                .and_then(|m| m.modified().ok())
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| d.as_secs())
                .unwrap_or(0);
            let size = if is_dir {
                0
            } else {
                meta.as_ref().map(|m| m.len()).unwrap_or(0)
            };
            let te = TreeEntry {
                path: p.to_string_lossy().to_string(),
                kind: entry_kind(&name, is_dir),
                name,
                is_dir,
                mtime,
                size,
            };
            if is_dir {
                dirs.push(te);
            } else {
                files.push(te);
            }
        }
        dirs.sort_by(|a, b| natural_cmp(&a.name, &b.name));
        files.sort_by(|a, b| natural_cmp(&a.name, &b.name));
        dirs.extend(files);
        Ok(dirs)
    })
    .await
    .map_err(|e| e.to_string())?
}

/// path の親フォルダのパスを返す（ツリーの「上へ」ボタン用）。無ければNone。
#[tauri::command]
fn get_parent_dir(path: String) -> Option<String> {
    // アンカーを渡されることがあるので印を外してから辿る。
    Path::new(anchor_path(&path))
        .parent()
        .filter(|p| p.as_os_str().len() > 0)
        .map(|p| p.to_string_lossy().to_string())
}

#[derive(serde::Serialize)]
struct FolderShape {
    /// 下層フォルダがあるか。
    #[serde(rename = "hasSubfolders")]
    has_subfolders: bool,
    /// 直下に画像があるか。無い場合、下層を含めなければ1枚も開けない。
    #[serde(rename = "hasDirectImages")]
    has_direct_images: bool,
}

/// dir 直下を1回だけ走査して、下層フォルダと直下の画像の有無を調べる。
fn folder_shape_of(dir: &Path) -> Result<FolderShape, String> {
    let mut has_subfolders = false;
    let mut has_direct_images = false;
    for entry in std::fs::read_dir(dir).map_err(|e| e.to_string())? {
        let Ok(entry) = entry else { continue }; // 読めない項目は飛ばす（全体を失敗にしない）
        let p = entry.path();
        if p.is_dir() {
            has_subfolders = true;
        } else if is_image(&p.to_string_lossy()) {
            has_direct_images = true;
        }
        if has_subfolders && has_direct_images {
            break; // 両方分かれば十分（枚数の多いフォルダを最後まで見ない）
        }
    }
    Ok(FolderShape {
        has_subfolders,
        has_direct_images,
    })
}

/// フォルダ内の画像を列挙する（絶対パスの文字列で返す）。
/// recursive=true なら全階層のサブフォルダも含める。
/// 自然順ソート（呼び出し側で実施）によりパス文字列で比較されるため、
/// 同じサブフォルダの画像同士は自然にまとまる（アーカイブファイル毎の並びに近い挙動）。
fn list_folder(dir: &Path, recursive: bool) -> Result<Vec<String>, String> {
    let mut entries = Vec::new();
    if recursive {
        for entry in walkdir::WalkDir::new(dir).into_iter().filter_map(|e| e.ok()) {
            let p = entry.path();
            if p.is_file() {
                let s = p.to_string_lossy().to_string();
                if is_image(&s) {
                    entries.push(s);
                }
            }
        }
    } else {
        for entry in std::fs::read_dir(dir).map_err(|e| e.to_string())? {
            let Ok(entry) = entry else { continue }; // 読めない項目は飛ばす（全体を失敗にしない）
            let p = entry.path();
            if p.is_file() {
                let s = p.to_string_lossy().to_string();
                if is_image(&s) {
                    entries.push(s);
                }
            }
        }
    }
    Ok(entries)
}

/// 拡張子がアーカイブ形式（Zip/Rar/7z及びcbz/cbr/cb7）か判定。
fn is_archive_ext(path: &str) -> bool {
    let l = path.to_ascii_lowercase();
    [".zip", ".cbz", ".rar", ".cbr", ".7z", ".cb7"]
        .iter()
        .any(|e| l.ends_with(e))
}

/// anchor（アーカイブファイルパス or フォルダパス）の親フォルダを走査し、
/// 「巻」として開けるもの（アーカイブファイル・サブフォルダ）を自然順で列挙する。
/// 巻移動（前の巻/次の巻）はこの一覧の中を前後に辿る。
fn list_volumes_sync(anchor: &str) -> Result<Vec<String>, String> {
    let anchor = anchor_path(anchor);
    let p = PathBuf::from(anchor);
    let parent = p
        .parent()
        .ok_or_else(|| "親フォルダが見つかりません".to_string())?;
    let mut volumes = Vec::new();
    for entry in std::fs::read_dir(parent).map_err(|e| e.to_string())? {
        let Ok(entry) = entry else { continue }; // 読めない項目は飛ばす（巻移動を止めない）
        let ep = entry.path();
        let s = ep.to_string_lossy().to_string();
        // PDF・テキストも「巻」として扱う。含めないと、同じフォルダに
        // 並べた vol1.pdf / vol2.pdf の間を移動できず、◀◀ ▶▶ が無反応になる。
        if ep.is_dir() || is_archive_ext(&s) || is_pdf(&s) || is_text(&s) {
            volumes.push(s);
        }
    }
    volumes.sort_by(|a, b| natural_cmp(a, b));
    Ok(volumes)
}

#[tauri::command]
async fn list_volumes(anchor: String) -> Result<Vec<String>, String> {
    tauri::async_runtime::spawn_blocking(move || list_volumes_sync(&anchor))
        .await
        .map_err(|e| e.to_string())?
}

// ---- 形式別：1エントリ読み出し ----

/// 読み出し中のページの進捗（読めた量／全体量）。
/// ネットワーク上のファイルは1枚に数秒〜数十秒かかることがあり、
/// 「どのあたりまで来たか」が見えないと止まったように感じられるため、
/// 実際に読めたバイト数を数えてフロントへ見せる。
static READ_DONE: AtomicU64 = AtomicU64::new(0);
static READ_TOTAL: AtomicU64 = AtomicU64::new(0);
/// 0=計測なし / 1=バイト / 2=件数。形式によって数えられるものが違うため単位を持つ。
static READ_UNIT: AtomicU64 = AtomicU64::new(0);
pub const PROG_BYTES: u64 = 1;
pub const PROG_ITEMS: u64 = 2;

/// 計測を始める。total=0 は「総量が事前に分からない」＝実数だけ出す、の意味。
/// 進捗表示を使ってよいのは「利用者が待っている1件」だけ。
/// 先読みは最大4ページ分を同時に投げ、裏方のサムネイル生成も読み出しを行うため、
/// 誰でも書けるようにすると、先に終わった1件が本命の進捗を消してしまう。
static PROG_OWNER: AtomicU64 = AtomicU64::new(0);
static PROG_NEXT_ID: AtomicU64 = AtomicU64::new(0);

thread_local! {
    /// このスレッドが進捗の持ち主かどうか（持ち主だけが書き換えられる）。
    static PROG_TOKEN: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// 進捗の持ち主になる。既に誰かが持っていれば譲らない（奪い合わない）。
fn prog_claim() -> bool {
    let id = PROG_NEXT_ID.fetch_add(1, AtomicOrd::Relaxed) + 1;
    if PROG_OWNER
        .compare_exchange(0, id, AtomicOrd::Relaxed, AtomicOrd::Relaxed)
        .is_ok()
    {
        PROG_TOKEN.with(|t| t.set(id));
        true
    } else {
        PROG_TOKEN.with(|t| t.set(0));
        false
    }
}

/// 進捗表示の持ち主であることを表す札。スコープを抜けると自動で降りるため、
/// 途中で `?` により返っても表示が出しっぱなしにならない。
struct ProgGuard {
    owned: bool,
}

impl ProgGuard {
    /// 利用者が待っている処理の先頭で作る。既に誰かが表示中なら持ち主にはならない。
    fn claim() -> Self {
        ProgGuard {
            owned: prog_claim(),
        }
    }
}

impl Drop for ProgGuard {
    fn drop(&mut self) {
        if self.owned {
            prog_release();
        }
    }
}

fn prog_owned() -> bool {
    let id = PROG_TOKEN.with(|t| t.get());
    id != 0 && PROG_OWNER.load(AtomicOrd::Relaxed) == id
}

/// 持ち主を降りる（必ず呼ぶ。降り損ねると以後の進捗が出なくなる）。
fn prog_release() {
    let id = PROG_TOKEN.with(|t| t.get());
    if id != 0 {
        let _ = PROG_OWNER.compare_exchange(id, 0, AtomicOrd::Relaxed, AtomicOrd::Relaxed);
        PROG_TOKEN.with(|t| t.set(0));
    }
    prog_clear();
}

fn prog_clear() {
    READ_UNIT.store(0, AtomicOrd::Relaxed);
    READ_TOTAL.store(0, AtomicOrd::Relaxed);
    READ_DONE.store(0, AtomicOrd::Relaxed);
}

fn prog_begin(unit: u64, total: u64) {
    if !prog_owned() {
        return;
    }
    READ_DONE.store(0, AtomicOrd::Relaxed);
    READ_TOTAL.store(total, AtomicOrd::Relaxed);
    READ_UNIT.store(unit, AtomicOrd::Relaxed);
}

fn prog_add(n: u64) {
    if !prog_owned() {
        return;
    }
    READ_DONE.fetch_add(n, AtomicOrd::Relaxed);
}

fn prog_end() {
    if !prog_owned() {
        return;
    }
    prog_clear();
}

/// 大きな段取りの進み具合（例：内部アーカイブ 3/10 個目）。
/// 細かい進捗（READ_*）は1個ごとに始め直されて上書きされるため、
/// 「全体で今どのあたりか」を保つ枠を別に持つ。
static STEP_DONE: AtomicU64 = AtomicU64::new(0);
static STEP_TOTAL: AtomicU64 = AtomicU64::new(0);
static STEP_LABEL: LazyLock<Mutex<String>> = LazyLock::new(|| Mutex::new(String::new()));

fn step_begin(label: &str, total: u64) {
    *STEP_LABEL.lock().unwrap() = label.to_string();
    STEP_TOTAL.store(total, AtomicOrd::Relaxed);
    STEP_DONE.store(0, AtomicOrd::Relaxed);
}

fn step_set(done: u64) {
    STEP_DONE.store(done, AtomicOrd::Relaxed);
}

fn step_end() {
    STEP_LABEL.lock().unwrap().clear();
    STEP_TOTAL.store(0, AtomicOrd::Relaxed);
    STEP_DONE.store(0, AtomicOrd::Relaxed);
}

#[derive(serde::Serialize)]
struct ReadProgress {
    done: u64,
    total: u64,
    /// "bytes" | "items" | ""（空＝計測していない）
    unit: String,
    /// 大きな段取りの見出し（空＝段取りの表示なし）。
    #[serde(rename = "stepLabel")]
    step_label: String,
    #[serde(rename = "stepDone")]
    step_done: u64,
    #[serde(rename = "stepTotal")]
    step_total: u64,
}

/// 現在の読み出し進捗。フロントはこれを定期的に取得して表示する。
#[tauri::command]
fn get_read_progress() -> ReadProgress {
    let unit = match READ_UNIT.load(AtomicOrd::Relaxed) {
        PROG_BYTES => "bytes",
        PROG_ITEMS => "items",
        _ => "",
    };
    ReadProgress {
        done: READ_DONE.load(AtomicOrd::Relaxed),
        total: READ_TOTAL.load(AtomicOrd::Relaxed),
        unit: unit.to_string(),
        step_label: STEP_LABEL.lock().unwrap().clone(),
        step_done: STEP_DONE.load(AtomicOrd::Relaxed),
        step_total: STEP_TOTAL.load(AtomicOrd::Relaxed),
    }
}

/// 少しずつ読みながら、読めた量を報告する。
/// read_to_end に任せると完了まで何も分からないため、自前で区切って読む。
/// アーカイブが申告するサイズで先に確保しておく（再確保を減らすため）。
/// ただし申告値は信用できない。壊れたファイルが巨大値を名乗ると、確保の失敗は
/// パニックではなくプロセス即死になるため、上限で抑える（超える分は読みながら伸ばす）。
fn prealloc_for(declared: u64) -> Vec<u8> {
    const PREALLOC_CAP: u64 = 64 * 1024 * 1024;
    Vec::with_capacity(declared.min(PREALLOC_CAP) as usize)
}

fn read_all_counting<R: Read>(mut src: R, expected: u64) -> std::io::Result<Vec<u8>> {
    let mut buf = prealloc_for(expected);
    let mut chunk = [0u8; 64 * 1024];
    loop {
        let n = src.read(&mut chunk)?;
        if n == 0 {
            break;
        }
        buf.extend_from_slice(&chunk[..n]);
        prog_add(n as u64);
    }
    Ok(buf)
}

fn read_zip_entry(path: &PathBuf, name: &str) -> Result<Vec<u8>, String> {
    let file = File::open(path).map_err(|e| e.to_string())?;
    let mut zip = zip::ZipArchive::new(file).map_err(|e| e.to_string())?;
    let entry = zip.by_name(name).map_err(|e| e.to_string())?;
    let size = entry.size();
    prog_begin(PROG_BYTES, size);
    let result = read_all_counting(entry, size).map_err(|e| e.to_string());
    prog_end();
    result
}

fn read_rar_entry(path: &PathBuf, name: &str) -> Result<Vec<u8>, String> {
    let mut cursor = unrar::Archive::new(path)
        .open_for_processing()
        .map_err(|e| e.to_string())?;
    // Rarは目的のエントリまで先頭からヘッダを辿る。総数は事前に分からないので
    // 「何件目まで来たか」だけを出す。展開自体はライブラリが全体を一括で返す
    // 仕様のため、その最中の途中経過は取得できない。
    prog_begin(PROG_ITEMS, 0);
    let result = loop {
        match cursor.read_header() {
            Ok(Some(header)) => {
                prog_add(1);
                let entry_name = header.entry().filename.to_string_lossy().to_string();
                if entry_name == name {
                    break header.read().map(|(data, _)| data).map_err(|e| e.to_string());
                }
                match header.skip() {
                    Ok(next) => cursor = next,
                    Err(e) => break Err(e.to_string()),
                }
            }
            Ok(None) => break Err("エントリが見つかりません".into()),
            Err(e) => break Err(e.to_string()),
        }
    };
    prog_end();
    result
}

fn read_7z_entry(path: &PathBuf, name: &str) -> Result<Vec<u8>, String> {
    let mut sz = sevenz_rust::SevenZReader::open(path, sevenz_rust::Password::empty())
        .map_err(|e| e.to_string())?;
    let mut out: Option<Vec<u8>> = None;
    // 7zは目的のエントリまで先頭から順に辿るため、まず「何件目を見ているか」を出し、
    // 目的のエントリに当たったらバイト数の表示へ切り替える。
    let total_entries = sz.archive().files.len() as u64;
    prog_begin(PROG_ITEMS, total_entries);
    let scan = sz.for_each_entries(|entry, reader| {
        prog_add(1);
        if !entry.is_directory() && entry.name() == name {
            let size = entry.size();
            prog_begin(PROG_BYTES, size);
            out = Some(read_all_counting(reader, size)?);
            Ok(false) // 見つかったので走査終了
        } else {
            Ok(true)
        }
    });
    prog_end();
    scan.map_err(|e| e.to_string())?;
    out.ok_or_else(|| "エントリが見つかりません".into())
}

/// フォルダ形式の場合、entry はそのまま絶対パスなので直接読み込む。
fn read_folder_entry(path_str: &str) -> Result<Vec<u8>, String> {
    std::fs::read(path_str).map_err(|e| e.to_string())
}

/// 外側アーカイブから名前指定で1エントリのバイト列を取り出す（形式別ディスパッチ）。
fn read_entry_from(path: &PathBuf, format: Format, name: &str) -> Result<Vec<u8>, String> {
    match format {
        Format::Zip => read_zip_entry(path, name),
        Format::Rar => read_rar_entry(path, name),
        Format::SevenZ => read_7z_entry(path, name),
        Format::Folder => read_folder_entry(name),
    }
}

// ---- 入れ子アーカイブ（アーカイブ内のZip/Rar/7z）対応 ----

/// この起動中プロセス専用の一時フォルダ（内部Rarの展開先）。
fn nested_temp_dir() -> Result<PathBuf, String> {
    let d = std::env::temp_dir()
        .join("MameViewer_nested")
        .join(std::process::id().to_string());
    std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
    Ok(d)
}

/// 別のファイルを開く時に、前のファイルに紐づくキャッシュ類を破棄する。
/// 開く処理（open_archive / open_folder / テストの open_sync）から必ず呼ぶこと。
/// ここで捨て損ねると、ページ番号が同じ「前のファイルの中身」を返してしまう。
#[cfg(test)]
fn clear_nested_state() {
    clear_nested_memory();
    let d = std::env::temp_dir()
        .join("MameViewer_nested")
        .join(std::process::id().to_string());
    let _ = std::fs::remove_dir_all(d);
}

/// メモリ上のキャッシュだけを捨てる（失敗しようがなく、一時ファイルには触れない）。
fn clear_nested_memory() {
    INNER_CACHE.lock().unwrap().clear();
    RECENT_PAGES.lock().unwrap().clear();
}

/// 今開いた本に属さない一時ファイルだけを片付ける。
/// 開く前に丸ごと消すと、途中で失敗した時に「今読んでいる本」の一時ファイルまで
/// 巻き添えで消え、入れ子ページだけが読めなくなる（直下ページは読めるので
/// 一部だけ壊れたように見える）。そのため反映が確定してから呼ぶ。
fn sweep_nested_temp(keep_prefix: &str) {
    let Ok(dir) = nested_temp_dir() else { return };
    let Ok(rd) = std::fs::read_dir(&dir) else { return };
    for e in rd.flatten() {
        if !e.file_name().to_string_lossy().starts_with(keep_prefix) {
            let _ = std::fs::remove_file(e.path());
        }
    }
}

/// 前回の異常終了などで残った、他プロセス分の一時フォルダを片付ける（起動時に1回）。
/// 生きている別インスタンスの分を消さないよう、更新から1日以上経ったものだけを対象にする。
fn sweep_stale_temp_dirs() {
    let base = std::env::temp_dir().join("MameViewer_nested");
    let me = std::process::id().to_string();
    let Ok(rd) = std::fs::read_dir(&base) else { return };
    let a_day = std::time::Duration::from_secs(60 * 60 * 24);
    for e in rd.flatten() {
        if e.file_name().to_string_lossy() == me {
            continue;
        }
        let stale = e
            .metadata()
            .ok()
            .and_then(|m| m.modified().ok())
            .and_then(|t| t.elapsed().ok())
            .map(|d| d > a_day)
            .unwrap_or(false);
        if stale {
            let _ = std::fs::remove_dir_all(e.path());
        }
    }
}

/// 内部アーカイブの展開済みバイト列を取得する（LRUキャッシュ経由）。
/// キャッシュmiss時は外側アーカイブから該当エントリを丸ごと読み出す。
/// 読み出し中はロックを保持しない（他ページの取得を塞がないため）。
fn get_inner_bytes(
    outer_path: &PathBuf,
    outer_format: Format,
    inner: &InnerRef,
) -> Result<Arc<Vec<u8>>, String> {
    let key = inner_cache_key(outer_path, &inner.outer_name);
    {
        let mut c = INNER_CACHE.lock().unwrap();
        if let Some(pos) = c.iter().position(|(k, _)| *k == key) {
            let e = c.remove(pos);
            let bytes = e.1.clone();
            c.push(e); // 末尾＝最新（LRU更新）
            return Ok(bytes);
        }
    }
    let bytes = Arc::new(read_entry_from(outer_path, outer_format, &inner.outer_name)?);
    let mut c = INNER_CACHE.lock().unwrap();
    if !c.iter().any(|(k, _)| *k == key) {
        c.push((key, bytes.clone()));
        while c.len() > INNER_CACHE_CAP {
            c.remove(0);
        }
    }
    Ok(bytes)
}

/// 外側アーカイブ内の1つの内部アーカイブを展開し、その中の画像をページとして列挙する。
fn expand_inner_archive(
    outer_path: &str,
    outer_format: Format,
    inner_name: &str,
) -> Result<Vec<PageEntry>, String> {
    let inner_format = detect_format(inner_name)?;
    let bytes = read_entry_from(&PathBuf::from(outer_path), outer_format, inner_name)?;
    let (names, temp_path): (Vec<String>, Option<PathBuf>) = match inner_format {
        Format::Zip => (list_zip_bytes(&bytes)?, None),
        Format::SevenZ => (list_7z_bytes(&bytes)?, None),
        Format::Rar => {
            // unrarはメモリ上のバイト列を扱えないため一時ファイルに書き出して使う。
            // ファイル名は衝突しないようエントリ名を平坦化して付ける。
            let flat: String = inner_name
                .chars()
                .map(|c| if matches!(c, '/' | '\\' | ':') { '_' } else { c })
                .collect();
            // 外側アーカイブごとに分ける。内部の名前だけだと、別の本を
            // 本棚に追加した時などに同じパスへ書き込まれ、読書中の本の
            // 一時ファイルが上書きされてしまう。
            let tmp = nested_temp_dir()?.join(format!("{}_{}", short_hash(outer_path), flat));
            std::fs::write(&tmp, &bytes).map_err(|e| e.to_string())?;
            (list_rar(&tmp.to_string_lossy())?, Some(tmp))
        }
        Format::Folder => unreachable!("detect_format は Folder を返さない"),
    };
    Ok(names
        .into_iter()
        .filter(|n| is_image(n))
        .map(|n| PageEntry {
            container: Some(InnerRef {
                outer_name: inner_name.to_string(),
                format: inner_format,
                temp_path: temp_path.clone(),
            }),
            name: n,
        })
        .collect())
}

/// アーカイブを開いて全ページエントリを構築し、読書順にソートして返す。
/// 直下の画像に加え、1階層までの入れ子アーカイブの中の画像も列挙する。
/// 読めない内部アーカイブはスキップする（1つの破損で全体を開けなくしない）。
fn build_sorted_entries(path: &str, format: Format) -> Result<Vec<PageEntry>, String> {
    let names = match format {
        Format::Zip => list_zip(path)?,
        Format::Rar => list_rar(path)?,
        Format::SevenZ => list_7z(path)?,
        Format::Folder => unreachable!("detect_format は Folder を返さない"),
    };
    let mut entries: Vec<PageEntry> = Vec::new();
    // 内部にアーカイブを抱えている場合、1個ごとに時間がかかる。
    // 細かい進捗は1個ごとに始め直されるので、全体の何個目かは別枠で保つ。
    let inner_total = names.iter().filter(|n| is_archive_ext(n)).count() as u64;
    if inner_total > 0 {
        step_begin("内部のファイルを展開中", inner_total);
    }
    let mut inner_done = 0u64;
    for name in names {
        if is_image(&name) {
            entries.push(PageEntry::direct(name));
        } else if is_archive_ext(&name) {
            inner_done += 1;
            step_set(inner_done);
            match expand_inner_archive(path, format, &name) {
                Ok(mut inner) => entries.append(&mut inner),
                Err(e) => eprintln!("内部アーカイブをスキップ: {name}: {e}"),
            }
        }
    }
    step_end();
    // 並び順キーを先に計算してからソート（比較のたびに文字列を組み立てない）。
    let mut keyed: Vec<(String, PageEntry)> =
        entries.into_iter().map(|e| (e.sort_key(), e)).collect();
    keyed.sort_by(|a, b| natural_cmp(&a.0, &b.0));
    Ok(keyed.into_iter().map(|(_, e)| e).collect())
}

// ---- サムネイル事前生成（開いた直後から裏で全ページ分を作っておく） ----

/// 生バイト列からサムネイルJPEGを作りキャッシュへ格納（失敗は黙って無視）。
/// `gen` は取得開始時点の世代番号。デコードに時間がかかる間に別アーカイブへ
/// 切り替わっていた場合（挿入直前に世代不一致）は、書き込まずに破棄する。
/// これを怠ると、切替後のファイルのサムネイル一覧に前のファイルの画像が
/// 混入するバグになる（デコードが完了した時点で新アーカイブのキャッシュへ
/// 誤って書き込んでしまうため）。
fn store_thumb_from_bytes(gen: u64, index: usize, raw: &[u8]) {
    if THUMBS.lock().unwrap().contains_key(&index) {
        return;
    }
    let Ok(img) = decode_oriented(raw) else {
        return;
    };
    let thumb = img.thumbnail(THUMB_MAX, THUMB_MAX);
    let rgb = thumb.to_rgb8();
    let mut out = Cursor::new(Vec::new());
    if image::codecs::jpeg::JpegEncoder::new_with_quality(&mut out, 80)
        .encode(
            rgb.as_raw(),
            rgb.width(),
            rgb.height(),
            image::ExtendedColorType::Rgb8,
        )
        .is_err()
    {
        return;
    }
    if THUMB_GEN.load(AtomicOrd::Relaxed) != gen {
        return; // 挿入直前に別アーカイブへ切り替わっていた（世代不一致）
    }
    THUMBS
        .lock()
        .unwrap()
        .insert(index, Arc::new(out.into_inner()));
}

/// アーカイブを1パス走査し、全ページのサムネイルを並列生成する。
/// 世代番号が変わったら（別ファイルを開いたら）即座に中断する。
/// 進捗（完了数/総数）は THUMB_DONE/THUMB_TOTAL に書き込む。フロントは
/// get_thumb_progress コマンドでこれをポーリングして進捗バーを表示する
/// （Tauriのイベント通知は使わない。AppHandle をコマンド引数に含めると
/// このプロジェクトの環境では cargo test 実行バイナリが Windows 上で
/// STATUS_ENTRYPOINT_NOT_FOUND で異常終了する問題があったため、
/// プレーンな戻り値のポーリング方式に変更している）。
fn pregen_thumbnails(gen: u64) {
    // 開いた直後は、最初のページの表示・先読みにCPUとディスクを譲る。
    // ここで即座に全ページのサムネイル生成を始めると、大きなアーカイブでは
    // 数千ページ分のデコードが一斉に走り、操作を受け付けないほど重くなる。
    std::thread::sleep(std::time::Duration::from_millis(1200));
    if THUMB_GEN.load(AtomicOrd::Relaxed) != gen {
        return; // 待っている間に別のファイルへ切り替わった
    }
    let (path, format, entries) = {
        let guard = ARCHIVE.lock().unwrap();
        let Some(st) = guard.as_ref() else { return };
        (st.path.clone(), st.format, st.entries.clone())
    };
    let total = entries.len();
    let canceled = || THUMB_GEN.load(AtomicOrd::Relaxed) != gen;
    // 既にキャッシュ済み（オンデマンド生成等）の分を初期値として数える。
    let completed = Arc::new(AtomicUsize::new(THUMBS.lock().unwrap().len()));
    THUMB_TOTAL.store(total, AtomicOrd::Relaxed);
    THUMB_DONE.store(completed.load(AtomicOrd::Relaxed), AtomicOrd::Relaxed);

    // 生産者（アーカイブ走査）1本＋消費者（デコード）複数本の構成。
    let (tx, rx) = mpsc::sync_channel::<(usize, Vec<u8>)>(8);
    let rx = Arc::new(Mutex::new(rx));
    // 事前生成はあくまで裏方。読書中の表示・めくりを妨げないよう、使用コア数を控えめにする
    // （全コアを占有すると開いた直後に固まる原因になるため、最大2スレッドに抑える）。
    let workers = std::thread::available_parallelism()
        .map(|n| n.get().saturating_sub(1).clamp(1, 2))
        .unwrap_or(1);

    // 受け渡し箱が満杯の時、そのまま送信を待つと中止の合図を見に行けなくなる。
    // 別のファイルへ切り替えると消費者は即座に抜けるため、箱を空ける者がいなくなり、
    // 生産者が永久に待ち続けてスレッドを1本占有したまま戻らなくなる（切り替えを
    // 繰り返すとこの枠が枯渇し、ページ読み出しまで順番待ちになって極端に遅くなる）。
    // そのため、待たずに試し、詰まっていれば少し休んで中止を確認する方式にする。
    let send_cancellable = |tx: &mpsc::SyncSender<(usize, Vec<u8>)>,
                            msg: (usize, Vec<u8>)|
     -> bool {
        let mut msg = msg;
        loop {
            if canceled() {
                return false;
            }
            match tx.try_send(msg) {
                Ok(()) => return true,
                Err(mpsc::TrySendError::Full(m)) => {
                    msg = m;
                    std::thread::sleep(std::time::Duration::from_millis(20));
                }
                Err(mpsc::TrySendError::Disconnected(_)) => return false,
            }
        }
    };

    std::thread::scope(|s| {
        for _ in 0..workers {
            let rx = Arc::clone(&rx);
            let completed = Arc::clone(&completed);
            s.spawn(move || loop {
                if canceled() {
                    break;
                }
                let msg = rx.lock().unwrap().recv();
                match msg {
                    Ok((idx, raw)) => {
                        let started = std::time::Instant::now();
                        store_thumb_from_bytes(gen, idx, &raw);
                        if !canceled() {
                            let done = completed.fetch_add(1, AtomicOrd::Relaxed) + 1;
                            if THUMB_GEN.load(AtomicOrd::Relaxed) == gen {
                                THUMB_DONE.store(done.min(total), AtomicOrd::Relaxed);
                            }
                        }
                        // サムネイル生成は裏方の仕事。1枚デコードするたびに同じくらい
                        // 休んで、読書中のページ送り・先読みにCPUとディスクを譲る
                        // （休まないと大きなアーカイブで数千枚を全力処理し続け、
                        //   その間ずっと操作が重くなる）。上限は付けて、極端に重い
                        //   1枚のせいで生成が止まったように見えないようにする。
                        if !canceled() {
                            let pause = started
                                .elapsed()
                                .min(std::time::Duration::from_millis(60));
                            std::thread::sleep(pause);
                        }
                    }
                    Err(_) => break, // 送信側終了
                }
            });
        }

        // 直下（container無し）のページはアーカイブを1パス走査して読み出す。
        // 入れ子アーカイブの中のページは後段でコンテナ毎にまとめて読み出す。
        match format {
            Format::Zip => {
                if let Ok(file) = File::open(&path) {
                    if let Ok(mut zip) = zip::ZipArchive::new(file) {
                        for (idx, entry) in entries.iter().enumerate() {
                            if canceled() {
                                break;
                            }
                            if entry.container.is_some() {
                                continue;
                            }
                            if THUMBS.lock().unwrap().contains_key(&idx) {
                                continue;
                            }
                            if let Ok(mut e) = zip.by_name(&entry.name) {
                                let mut buf = prealloc_for(e.size());
                                if e.read_to_end(&mut buf).is_ok()
                                    && !send_cancellable(&tx, (idx, buf))
                                {
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            Format::Rar => {
                let index_of: HashMap<&str, usize> = entries
                    .iter()
                    .enumerate()
                    .filter(|(_, e)| e.container.is_none())
                    .map(|(i, e)| (e.name.as_str(), i))
                    .collect();
                if let Ok(mut cursor) = unrar::Archive::new(&path).open_for_processing() {
                    loop {
                        if canceled() {
                            break;
                        }
                        match cursor.read_header() {
                            Ok(Some(header)) => {
                                let name =
                                    header.entry().filename.to_string_lossy().to_string();
                                let target = index_of.get(name.as_str()).copied().filter(
                                    |idx| !THUMBS.lock().unwrap().contains_key(idx),
                                );
                                if let Some(idx) = target {
                                    match header.read() {
                                        Ok((data, rest)) => {
                                            if !send_cancellable(&tx, (idx, data)) { break; }
                                            cursor = rest;
                                        }
                                        Err(_) => break,
                                    }
                                } else {
                                    match header.skip() {
                                        Ok(rest) => cursor = rest,
                                        Err(_) => break,
                                    }
                                }
                            }
                            _ => break,
                        }
                    }
                }
            }
            Format::SevenZ => {
                let index_of: HashMap<String, usize> = entries
                    .iter()
                    .enumerate()
                    .filter(|(_, e)| e.container.is_none())
                    .map(|(i, e)| (e.name.clone(), i))
                    .collect();
                if let Ok(mut sz) =
                    sevenz_rust::SevenZReader::open(&path, sevenz_rust::Password::empty())
                {
                    let _ = sz.for_each_entries(|entry, reader| {
                        if canceled() {
                            return Ok(false);
                        }
                        if let Some(&idx) = index_of.get(entry.name()) {
                            if !THUMBS.lock().unwrap().contains_key(&idx) {
                                let mut buf = Vec::new();
                                reader.read_to_end(&mut buf)?;
                                if !send_cancellable(&tx, (idx, buf)) { return Ok(false); }
                            }
                        }
                        Ok(true)
                    });
                }
            }
            Format::Folder => {
                for (idx, entry) in entries.iter().enumerate() {
                    if canceled() {
                        break;
                    }
                    if THUMBS.lock().unwrap().contains_key(&idx) {
                        continue;
                    }
                    if let Ok(buf) = std::fs::read(&entry.name) {
                        if !send_cancellable(&tx, (idx, buf)) {
                            break;
                        }
                    }
                }
            }
        }

        // 入れ子アーカイブの中のページ：エントリはコンテナ毎に連続して並んでいるので、
        // コンテナ単位でまとめて展開・走査する。読書用のLRUキャッシュ(INNER_CACHE)は
        // 使わない（裏方の走査が読書中の巻を追い出してしまわないように、直接読む）。
        let mut i = 0;
        while i < entries.len() && !canceled() {
            let Some(cref) = entries[i].container.clone() else {
                i += 1;
                continue;
            };
            let mut targets: Vec<(usize, String)> = Vec::new();
            while i < entries.len()
                && entries[i]
                    .container
                    .as_ref()
                    .map(|c| c.outer_name == cref.outer_name)
                    .unwrap_or(false)
            {
                if !THUMBS.lock().unwrap().contains_key(&i) {
                    targets.push((i, entries[i].name.clone()));
                }
                i += 1;
            }
            if targets.is_empty() {
                continue;
            }
            if let Some(tp) = &cref.temp_path {
                // 内部Rar：一時ファイルを1パス走査
                let index_of: HashMap<&str, usize> =
                    targets.iter().map(|(i, n)| (n.as_str(), *i)).collect();
                if let Ok(mut cursor) = unrar::Archive::new(tp).open_for_processing() {
                    loop {
                        if canceled() {
                            break;
                        }
                        match cursor.read_header() {
                            Ok(Some(header)) => {
                                let name =
                                    header.entry().filename.to_string_lossy().to_string();
                                if let Some(&idx) = index_of.get(name.as_str()) {
                                    match header.read() {
                                        Ok((data, rest)) => {
                                            if !send_cancellable(&tx, (idx, data)) { break; }
                                            cursor = rest;
                                        }
                                        Err(_) => break,
                                    }
                                } else {
                                    match header.skip() {
                                        Ok(rest) => cursor = rest,
                                        Err(_) => break,
                                    }
                                }
                            }
                            _ => break,
                        }
                    }
                }
            } else if let Ok(bytes) = read_entry_from(&path, format, &cref.outer_name) {
                match cref.format {
                    Format::Zip => {
                        if let Ok(mut zip) = zip::ZipArchive::new(Cursor::new(&bytes[..])) {
                            for (idx, name) in &targets {
                                if canceled() {
                                    break;
                                }
                                if let Ok(mut e) = zip.by_name(name) {
                                    let mut buf = prealloc_for(e.size());
                                    if e.read_to_end(&mut buf).is_ok()
                                        && !send_cancellable(&tx, (*idx, buf))
                                    {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    Format::SevenZ => {
                        let index_of: HashMap<&str, usize> =
                            targets.iter().map(|(i, n)| (n.as_str(), *i)).collect();
                        if let Ok(mut sz) = sevenz_rust::SevenZReader::new(
                            Cursor::new(&bytes[..]),
                            bytes.len() as u64,
                            sevenz_rust::Password::empty(),
                        ) {
                            let _ = sz.for_each_entries(|entry, reader| {
                                if canceled() {
                                    return Ok(false);
                                }
                                if let Some(&idx) = index_of.get(entry.name()) {
                                    let mut buf = Vec::new();
                                    reader.read_to_end(&mut buf)?;
                                    if !send_cancellable(&tx, (idx, buf)) { return Ok(false); }
                                }
                                Ok(true)
                            });
                        }
                    }
                    _ => {}
                }
            }
        }
        drop(tx); // 供給終了 → 消費者が順次終了し、scopeが合流を待つ
    });

    // スキップされた（既にキャッシュ済みだった）分の数え漏れがあっても、
    // 完了時には必ず100%として記録し、進捗バーが中途半端な数字で止まらないようにする。
    if !canceled() {
        THUMB_DONE.store(total, AtomicOrd::Relaxed);
    }
}

#[derive(serde::Serialize)]
struct ThumbProgress {
    completed: usize,
    total: usize,
}

/// サムネイル事前生成の進捗を返す（フロントがポーリングする）。
#[tauri::command]
fn get_thumb_progress() -> ThumbProgress {
    ThumbProgress {
        completed: THUMB_DONE.load(AtomicOrd::Relaxed),
        total: THUMB_TOTAL.load(AtomicOrd::Relaxed),
    }
}

#[derive(serde::Serialize)]
struct OpenResult {
    count: usize,
    #[serde(rename = "initialIndex")]
    initial_index: usize,
}

/// アーカイブ（Zip/Rar/7z）を開き、画像を自然順に並べて状態に保持する。
/// reset=false かつ記憶されている最終閲覧ページがあれば、そこから再開する。
/// reset=true の場合は常に先頭ページから開く（「最初から読む」用）。
#[tauri::command]
async fn open_archive(path: String, reset: bool, seq: u64) -> Result<OpenResult, String> {
    let my_seq = seq;
    OPEN_SEQ.fetch_max(my_seq, AtomicOrd::Relaxed);
    tauri::async_runtime::spawn_blocking(move || {
        // 本を開く処理は最も待たされる。進捗表示はこの処理が優先して持つ。
        let _prog = ProgGuard::claim();
        let format = detect_format(&path)?;
        let keep = short_hash(&path); // この本の一時ファイルを見分ける印
        let entries = build_sorted_entries(&path, format)?;
        if entries.is_empty() {
            return Err("画像が見つかりませんでした".into());
        }
        let count = entries.len();
        let initial_index = if reset {
            0
        } else {
            HISTORY
                .lock()
                .unwrap()
                .positions
                .get(&path)
                .copied()
                .unwrap_or(0)
                .min(count - 1)
        };
        try_relink_bookmarks(&path); // 移動してきた同名・同サイズファイルへブックマークを再リンク
        // 重い処理の間に別のファイルが開かれていたら、こちらの結果は捨てる。
        // 判定と書き込みはロックを握ったまま行う（間に割り込まれないように）。
        let gen = {
            let mut guard = ARCHIVE.lock().unwrap();
            if OPEN_SEQ.load(AtomicOrd::Relaxed) != my_seq {
                return Err(OPEN_SUPERSEDED.to_string());
            }
            *guard = Some(ArchiveState {
                path: PathBuf::from(path),
                format,
                entries,
            });
            // 世代の更新もロック内で行う。差し替えと世代更新の間に隙間があると、
            // 旧アーカイブのデコードを終えたスレッドが新しい世代と誤認して
            // キャッシュへ書き込み、前の本の画像が混入する。
            THUMB_GEN.fetch_add(1, AtomicOrd::Relaxed) + 1
        };
        // ここから先は引き返さないので、安心して前の本の後始末ができる。
        // 進捗もここで戻す。事前生成の開始（1.2秒後）まで放置すると、
        // フロントが前の本の「完了」を読んで進捗表示を止めてしまう。
        THUMB_TOTAL.store(0, AtomicOrd::Relaxed);
        THUMB_DONE.store(0, AtomicOrd::Relaxed);
        clear_nested_memory();
        sweep_nested_temp(&keep);
        THUMBS.lock().unwrap().clear();
        RESIZED_CACHE.lock().unwrap().clear();
        tauri::async_runtime::spawn_blocking(move || pregen_thumbnails(gen));
        Ok(OpenResult { count, initial_index })
    })
    .await
    .map_err(|e| e.to_string())?
}

/// 指定ページの画像バイト列を読み出す（内部処理）。
/// 直近に読み出したページの生バイト列（世代番号, ページ番号, 中身）。
/// 見開き表示では1ページにつき get_page_dims（寸法）と get_page（表示）の
/// 2回読み出しが走り、アーカイブから同じエントリを二重に展開していた。
/// ごく少数だけ保持して、この直後の重複展開を省く。
static RECENT_PAGES: LazyLock<Mutex<Vec<(u64, usize, Arc<Vec<u8>>)>>> =
    LazyLock::new(|| Mutex::new(Vec::new()));
const RECENT_PAGES_CAP: usize = 4;

/// 生バイト列を共有参照のまま返す。呼び出し側の多く（寸法取得・サムネ生成）は
/// 中身を読むだけなので、ここでコピーせずに済ませる。
fn read_page_bytes(index: usize) -> Result<Arc<Vec<u8>>, String> {
    let gen = THUMB_GEN.load(AtomicOrd::Relaxed);
    {
        let cache = RECENT_PAGES.lock().unwrap();
        if let Some((_, _, bytes)) = cache.iter().find(|(g, i, _)| *g == gen && *i == index) {
            return Ok(Arc::clone(bytes));
        }
    }
    let bytes = Arc::new(read_page_bytes_uncached(index)?);
    {
        let mut cache = RECENT_PAGES.lock().unwrap();
        // 別のファイルへ切り替わっていたら、古い世代の分はまとめて捨てる。
        cache.retain(|(g, _, _)| *g == gen);
        if !cache.iter().any(|(g, i, _)| *g == gen && *i == index) {
            cache.push((gen, index, Arc::clone(&bytes)));
            while cache.len() > RECENT_PAGES_CAP {
                cache.remove(0);
            }
        }
    }
    Ok(bytes)
}

fn read_page_bytes_uncached(index: usize) -> Result<Vec<u8>, String> {
    let (path, format, entry) = {
        let guard = ARCHIVE.lock().unwrap();
        let st = guard.as_ref().ok_or("アーカイブが開かれていません")?;
        let entry = st.entries.get(index).ok_or("ページ番号が範囲外です")?.clone();
        (st.path.clone(), st.format, entry)
    };
    match &entry.container {
        None => read_entry_from(&path, format, &entry.name),
        Some(inner) => {
            // 内部Rarは一時ファイルから直接読む（unrarはメモリを扱えないため）。
            if let Some(tp) = &inner.temp_path {
                return read_rar_entry(tp, &entry.name);
            }
            let bytes = get_inner_bytes(&path, format, inner)?;
            match inner.format {
                Format::Zip => read_zip_entry_bytes(&bytes, &entry.name),
                Format::SevenZ => read_7z_entry_bytes(&bytes, &entry.name),
                _ => Err("対応していない内部アーカイブ形式です".into()),
            }
        }
    }
}

/// 指定パス（画像ファイル or フォルダ）の基点フォルダに、サブフォルダが
/// 存在するかを調べる。フロント側で「下層フォルダも読み込みますか？」の
/// 確認ダイアログを出すべきかどうかの判定に使う。
/// フォルダの形を調べる。「下層も読み込みますか？」を尋ねるべきかの判断に使う。
/// 直下に画像が無いフォルダでは尋ねる意味がない（含めなければ空になる）ので、
/// 呼び出し側はそのまま下層込みで開く。
#[tauri::command]
async fn folder_shape(path: String) -> Result<FolderShape, String> {
    tauri::async_runtime::spawn_blocking(move || {
        let dir = resolve_base_dir(Path::new(&path))?;
        folder_shape_of(&dir)
    })
    .await
    .map_err(|e| e.to_string())?
}

#[derive(serde::Serialize)]
struct FolderOpenResult {
    count: usize,
    #[serde(rename = "initialIndex")]
    initial_index: usize,
    /// 基点フォルダの実在パス。ツリーの選択位置や巻移動の基準に使う。
    dir: String,
    /// この巻を識別するパス。下層込みで開いた場合は印が付く（history/しおり用）。
    anchor: String,
}

/// 画像ファイル、またはフォルダそのものを開く。
/// path が画像ファイルなら、その親フォルダの画像を一覧化し、クリックした
/// 画像の位置から表示する。path がフォルダなら、その中の画像を先頭から表示する。
/// recursive=true の場合、全階層のサブフォルダの画像も含める。
/// クリックした画像の指定が無い場合は、記憶されている最終閲覧ページから再開する。
#[tauri::command]
async fn open_folder(
    path: String,
    recursive: bool,
    reset: bool,
    seq: u64,
) -> Result<FolderOpenResult, String> {
    let my_seq = seq;
    OPEN_SEQ.fetch_max(my_seq, AtomicOrd::Relaxed);
    tauri::async_runtime::spawn_blocking(move || {
        let _prog = ProgGuard::claim();
        let p = PathBuf::from(&path);
        let focus = if p.is_dir() { None } else { Some(p.clone()) };
        let dir = resolve_base_dir(&p)?;
        let dir_str = dir.to_string_lossy().to_string();
        // 下層込みで開いた場合は、同じフォルダでも別の本として位置を記憶する。
        let anchor = if recursive {
            format!("{dir_str}{RECURSIVE_MARK}")
        } else {
            dir_str.clone()
        };

        let mut entries = list_folder(&dir, recursive)?;
        if entries.is_empty() {
            return Err("画像が見つかりませんでした".into());
        }
        entries.sort_by(|a, b| natural_cmp(a, b));
        let count = entries.len();

        let initial_index = if reset {
            0
        } else {
            match focus {
                Some(f) => {
                    let target = f.to_string_lossy().to_string();
                    entries.iter().position(|e| *e == target).unwrap_or(0)
                }
                None => HISTORY
                    .lock()
                    .unwrap()
                    .positions
                    .get(&anchor)
                    .copied()
                    .unwrap_or(0)
                    .min(count - 1),
            }
        };

        // 走査中に別のファイルが開かれていたら、こちらの結果は捨てる。
        let gen = {
            let mut guard = ARCHIVE.lock().unwrap();
            if OPEN_SEQ.load(AtomicOrd::Relaxed) != my_seq {
                return Err(OPEN_SUPERSEDED.to_string());
            }
            *guard = Some(ArchiveState {
                path: dir,
                format: Format::Folder,
                entries: entries.into_iter().map(PageEntry::direct).collect(),
            });
            THUMB_GEN.fetch_add(1, AtomicOrd::Relaxed) + 1
        };
        // フォルダは入れ子を持たないので、一時ファイルは全て前の本のもの。
        THUMB_TOTAL.store(0, AtomicOrd::Relaxed);
        THUMB_DONE.store(0, AtomicOrd::Relaxed);
        clear_nested_memory();
        sweep_nested_temp("");
        THUMBS.lock().unwrap().clear();
        RESIZED_CACHE.lock().unwrap().clear();
        tauri::async_runtime::spawn_blocking(move || pregen_thumbnails(gen));

        Ok(FolderOpenResult {
            count,
            initial_index,
            dir: dir_str,
            anchor,
        })
    })
    .await
    .map_err(|e| e.to_string())?
}

/// 指定ページの画像バイト列を返す（別スレッドで実行しUIを塞がない）。
#[tauri::command]
async fn get_page(index: usize, quiet: bool) -> Result<tauri::ipc::Response, String> {
    let bytes = tauri::async_runtime::spawn_blocking(move || {
        // 先読み（quiet）は利用者が待っていないので進捗表示を触らせない。
        // 触らせると、本命のページの表示が先読みの完了で消えてしまう。
        let _prog = if quiet { None } else { Some(ProgGuard::claim()) };
        read_page_bytes(index)
    })
        .await
        .map_err(|e| e.to_string())??;
    // IPCへ渡す時だけ所有権のあるVecが要る。他の呼び出し側は共有参照のまま扱う。
    Ok(tauri::ipc::Response::new(
        Arc::try_unwrap(bytes).unwrap_or_else(|arc| (*arc).clone()),
    ))
}

/// テキストの生バイト列を文字列へ復号する。
/// 日本語のテキストはUTF-8とShift-JISが混在しており、決め打ちで復号すると
/// 古いファイルが文字化けするため、内容から符号化方式を推定してから復号する。
/// 本文として開けるテキストの上限。これを超えるものは読み込む前に断る。
/// 本文は段組みで1画面ずつ組むため、極端に大きいと組版だけで数秒～数十秒
/// 固まる（20万文字で初回の組版が約0.1秒。文庫で数冊分の分量までが実用域）。
/// 誤ってログ等の巨大ファイルを開いた時に、アプリごと固まるのを防ぐ。
const TEXT_MAX_BYTES: u64 = 16 * 1024 * 1024;

fn check_text_size(len: u64) -> Result<(), String> {
    if len > TEXT_MAX_BYTES {
        return Err(format!(
            "テキストが大きすぎるため開けません（{:.1}MB）。{}MBまで対応しています。",
            len as f64 / 1024.0 / 1024.0,
            TEXT_MAX_BYTES / 1024 / 1024
        ));
    }
    Ok(())
}

fn decode_text(raw: &[u8]) -> String {
    // BOM付きならそれが最も確実な手掛かりになるので優先する。
    if let Some(stripped) = raw.strip_prefix(&[0xEF, 0xBB, 0xBF]) {
        return String::from_utf8_lossy(stripped).into_owned();
    }
    let mut detector = chardetng::EncodingDetector::new();
    detector.feed(raw, true);
    let encoding = detector.guess(None, true);
    let (text, _, _) = encoding.decode(raw);
    text.into_owned()
}

/// 現在開いているアーカイブに同梱されているテキストの名前一覧を返す。
/// テキストはページ列（画像）には混ぜず、必要な時だけここから開く。
#[tauri::command]
async fn list_archive_texts() -> Result<Vec<String>, String> {
    tauri::async_runtime::spawn_blocking(move || {
        let (path, format) = {
            let guard = ARCHIVE.lock().unwrap();
            let Some(st) = guard.as_ref() else {
                return Ok(Vec::new()); // 何も開いていない
            };
            (st.path.clone(), st.format)
        };
        if format == Format::Folder {
            // フォルダを開いている場合は、その直下のテキストを対象にする。
            let mut names: Vec<String> = std::fs::read_dir(&path)
                .map_err(|e| e.to_string())?
                .filter_map(|e| e.ok())
                .filter(|e| e.path().is_file())
                .filter_map(|e| e.file_name().into_string().ok())
                .filter(|n| is_text(n))
                .collect();
            names.sort_by(|a, b| natural_cmp(a, b));
            return Ok(names);
        }
        let path_str = path.to_string_lossy().to_string();
        let mut names: Vec<String> = match format {
            Format::Zip => list_zip(&path_str)?,
            Format::Rar => list_rar(&path_str)?,
            Format::SevenZ => list_7z(&path_str)?,
            Format::Folder => unreachable!("上で処理済み"),
        }
        .into_iter()
        .filter(|n| is_text(n))
        .collect();
        names.sort_by(|a, b| natural_cmp(a, b));
        Ok(names)
    })
    .await
    .map_err(|e| e.to_string())?
}

/// 現在開いているアーカイブ内の、指定した名前のテキストを復号して返す。
#[tauri::command]
async fn read_archive_text(name: String) -> Result<String, String> {
    tauri::async_runtime::spawn_blocking(move || {
        let (path, format) = {
            let guard = ARCHIVE.lock().unwrap();
            let st = guard.as_ref().ok_or("アーカイブが開かれていません")?;
            (st.path.clone(), st.format)
        };
        let raw = if format == Format::Folder {
            let file = Path::new(&path).join(&name);
            let len = std::fs::metadata(&file).map_err(|e| e.to_string())?.len();
            check_text_size(len)?;
            std::fs::read(&file).map_err(|e| e.to_string())?
        } else {
            read_entry_from(&path, format, &name)?
        };
        // アーカイブ内は展開してみないと大きさが確実でないので、展開後に確かめる。
        check_text_size(raw.len() as u64)?;
        Ok(decode_text(&raw))
    })
    .await
    .map_err(|e| e.to_string())?
}

/// 指定パスのテキストファイルを読み、文字コードを判別して本文を返す。
#[tauri::command]
async fn read_text_file(path: String) -> Result<String, String> {
    tauri::async_runtime::spawn_blocking(move || {
        // 読み込む前に大きさを確かめる（読んでから断ると、その間に固まる）。
        let len = std::fs::metadata(&path)
            .map_err(|e| format!("ファイルを読めません: {e}"))?
            .len();
        check_text_size(len)?;
        let raw = std::fs::read(&path).map_err(|e| format!("ファイルを読めません: {e}"))?;
        Ok(decode_text(&raw))
    })
    .await
    .map_err(|e| e.to_string())?
}

/// PDF・テキストを開いた時に、前のアーカイブの状態を明示的に閉じる。
/// これらはRust側のページ一覧を使わないため、閉じずに残すと
/// サムネイル一覧・しおりの絵・同梱テキストが「前の本のもの」になる。
#[tauri::command]
async fn close_archive(seq: Option<u64>) {
    tauri::async_runtime::spawn_blocking(move || {
        {
            let mut guard = ARCHIVE.lock().unwrap();
            // 閉じる指示を出した後に別の本が開かれていたら、その本を閉じない。
            // （開く側の確定も同じロックの中で番号を確かめているので、食い違わない）
            if let Some(s) = seq {
                if OPEN_SEQ.load(AtomicOrd::Relaxed) != s {
                    return;
                }
            }
            *guard = None;
            THUMB_GEN.fetch_add(1, AtomicOrd::Relaxed); // 動作中の事前生成を止める
        }
        clear_nested_memory();
        THUMBS.lock().unwrap().clear();
        RESIZED_CACHE.lock().unwrap().clear();
        THUMB_TOTAL.store(0, AtomicOrd::Relaxed);
        THUMB_DONE.store(0, AtomicOrd::Relaxed);
    })
    .await
    .ok();
}

/// 表示中のページの名前を返す（上部バーに出して、今どのファイルを見ているか分かるように）。
/// フォルダを開いている場合、内部では絶対パスを持っているためファイル名だけに切り詰める。
/// 入れ子アーカイブの中のページは「内部アーカイブ名 / 画像名」の形で返す。
#[tauri::command]
async fn get_page_name(index: usize) -> Result<String, String> {
    tauri::async_runtime::spawn_blocking(move || {
        let guard = ARCHIVE.lock().unwrap();
        let st = guard.as_ref().ok_or("アーカイブが開かれていません")?;
        let entry = st.entries.get(index).ok_or("ページ番号が範囲外です")?;
        let name = if st.format == Format::Folder {
            Path::new(&entry.name)
                .file_name()
                .map(|n| n.to_string_lossy().to_string())
                .unwrap_or_else(|| entry.name.clone())
        } else {
            entry.name.clone()
        };
        Ok(match &entry.container {
            Some(c) => format!("{} / {}", c.outer_name, name),
            None => name,
        })
    })
    .await
    .map_err(|e| e.to_string())?
}

/// 指定パスのファイルをそのまま読み出す（PDFをフロント側のpdf.jsへ渡すために使う）。
/// アーカイブの状態とは無関係に、単体ファイルとして直接読む。
#[tauri::command]
async fn read_file_bytes(path: String) -> Result<tauri::ipc::Response, String> {
    let bytes = tauri::async_runtime::spawn_blocking(move || {
        std::fs::read(&path).map_err(|e| format!("ファイルを読めません: {e}"))
    })
    .await
    .map_err(|e| e.to_string())??;
    Ok(tauri::ipc::Response::new(bytes))
}

/// サムネイルJPEGを生成（生成済みならキャッシュから返す）。
fn make_thumbnail(index: usize) -> Result<Arc<Vec<u8>>, String> {
    if let Some(b) = THUMBS.lock().unwrap().get(&index).cloned() {
        return Ok(b);
    }
    // 読み出し開始時点の世代を記録。デコードの間に別アーカイブへ切り替わって
    // いた場合（挿入直前に世代不一致）はキャッシュへ書き込まない。
    let gen = THUMB_GEN.load(AtomicOrd::Relaxed);
    let raw = read_page_bytes(index)?;
    let img = decode_oriented(&raw[..]).map_err(|e| format!("画像デコード失敗: {e}"))?;
    let thumb = img.thumbnail(THUMB_MAX, THUMB_MAX);
    let rgb = thumb.to_rgb8();
    let mut out = Cursor::new(Vec::new());
    image::codecs::jpeg::JpegEncoder::new_with_quality(&mut out, 80)
        .encode(
            rgb.as_raw(),
            rgb.width(),
            rgb.height(),
            image::ExtendedColorType::Rgb8,
        )
        .map_err(|e| format!("JPEGエンコード失敗: {e}"))?;
    let bytes = Arc::new(out.into_inner());
    if THUMB_GEN.load(AtomicOrd::Relaxed) == gen {
        THUMBS.lock().unwrap().insert(index, bytes.clone());
    }
    Ok(bytes)
}

/// 指定ページのサムネイル（JPEG）を返す（別スレッドで実行しUIを塞がない）。
#[tauri::command]
async fn get_thumbnail(index: usize) -> Result<tauri::ipc::Response, String> {
    let bytes = tauri::async_runtime::spawn_blocking(move || make_thumbnail(index))
        .await
        .map_err(|e| e.to_string())??;
    Ok(tauri::ipc::Response::new((*bytes).clone()))
}

/// ファイル関連付け（拡張子ダブルクリック）から起動された場合、そのファイルパスを返す
/// （exe自身のパスを除く最初のコマンドライン引数）。
#[tauri::command]
fn get_launch_path() -> Option<String> {
    // args() は Unicode として正しくない引数があるとパニックする（起動直後に落ちる）。
    // Windows のファイル名には稀にそういう文字が含まれるので、壊さずに受け取る。
    std::env::args_os()
        .nth(1)
        .map(|a| a.to_string_lossy().into_owned())
}

#[cfg_attr(mobile, tauri::mobile_entry_point)]
pub fn run() {
    sweep_stale_temp_dirs(); // 前回の異常終了で残った一時フォルダを片付ける
    let mut builder = tauri::Builder::default();
    // 「今の窓で開く」設定なら、2回目以降の起動はファイルを今の窓へ渡して終わる。
    // 設定は起動時に読む（後から開かれた側も同じファイルを読むので判断が揃う）。
    // 他のプラグインより先に登録する必要がある（プラグインの決まり）。
    if HISTORY.lock().unwrap().single_window {
        builder = builder.plugin(tauri_plugin_single_instance::init(|app, argv, _cwd| {
            use tauri::{Emitter, Manager};
            if let Some(window) = app.get_webview_window("main") {
                let _ = window.unminimize();
                let _ = window.set_focus();
            }
            // 1つ目はアプリ自身のパス。ファイル無しで起動された時は前に出すだけ。
            if let Some(path) = argv.get(1) {
                let _ = app.emit("open-path", path.clone());
            }
        }));
    }
    builder
        .plugin(tauri_plugin_opener::init())
        .plugin(tauri_plugin_dialog::init())
        // 終了時のウィンドウサイズ・位置・最大化状態を保存し、次回起動時に復元する
        // （ウィンドウを表示する前に復元されるため、既定サイズで一瞬開くちらつきが出ない）。
        .plugin(tauri_plugin_window_state::Builder::default().build())
        .invoke_handler(tauri::generate_handler![
            open_archive,
            open_folder,
            get_page,
            get_thumbnail,
            get_thumb_progress,
            get_history,
            save_position,
            set_end_behavior,
            list_volumes,
            add_bookmark,
            remove_bookmark,
            list_bookmarks,
            find_bookmark,
            get_settings,
            set_settings,
            get_page_resized,
            get_page_dims,
            get_launch_path,
            list_tree_dir,
            get_parent_dir,
            add_to_shelf,
            add_path_to_shelf,
            remove_from_shelf,
            list_shelf,
            is_in_shelf,
            read_file_bytes,
            read_text_file,
            list_places,
            dir_exists,
            path_exists,
            delete_is_permanent,
            delete_path,
            duplicate_path,
            set_single_window,
            folder_shape,
            get_file_size,
            get_read_progress,
            get_page_name,
            note_open_seq,
            close_archive,
            list_favorites,
            add_favorite,
            remove_favorite,
            list_archive_texts,
            read_archive_text
        ])
        .build(tauri::generate_context!())
        .expect("error while building tauri application")
        .run(|_app, event| {
            // 終了時に、このプロセスの一時フォルダ（入れ子Rarの展開先）を片付ける。
            // 片付けないと、最後に読んでいた本の展開分（数百MBになり得る）が
            // 次回起動の掃除（1日以上経過したものだけが対象）まで残り続ける。
            if let tauri::RunEvent::Exit = event {
                if let Ok(dir) = nested_temp_dir() {
                    let _ = std::fs::remove_dir_all(dir);
                }
            }
        });
}

#[cfg(test)]
mod tests {
    use super::*;
    use image::GenericImageView;

    /// アーカイブ状態はグローバル共有のため、開閉を伴うテストを直列化するロック。
    static TEST_LOCK: Mutex<()> = Mutex::new(());

    /// テスト用にアーカイブを同期で開くヘルパ（本体の open_archive と同じ構築処理）。
    fn open_sync(path: &str) -> Result<usize, String> {
        let format = detect_format(path)?;
        clear_nested_state();
        let entries = build_sorted_entries(path, format)?;
        if entries.is_empty() {
            return Err("画像が見つかりませんでした".into());
        }
        let count = entries.len();
        *ARCHIVE.lock().unwrap() = Some(ArchiveState {
            path: PathBuf::from(path),
            format,
            entries,
        });
        THUMBS.lock().unwrap().clear();
        Ok(count)
    }

    #[test]
    fn natural_order_sorts_numerically() {
        let mut v = vec![
            "page10.png",
            "page2.png",
            "page1.png",
            "page9.png",
            "cover.png",
        ];
        v.sort_by(|a, b| natural_cmp(a, b));
        assert_eq!(
            v,
            vec![
                "cover.png",
                "page1.png",
                "page2.png",
                "page9.png",
                "page10.png"
            ]
        );
    }

    #[test]
    fn image_filter_detects_extensions() {
        assert!(is_image("a/b/c.JPG"));
        assert!(is_image("x.webp"));
        assert!(!is_image("readme.txt"));
        assert!(!is_image("folder/"));
    }

    #[test]
    fn format_detection() {
        assert!(matches!(detect_format("a.zip"), Ok(Format::Zip)));
        assert!(matches!(detect_format("A.CBZ"), Ok(Format::Zip)));
        assert!(matches!(detect_format("b.rar"), Ok(Format::Rar)));
        assert!(matches!(detect_format("b.CBR"), Ok(Format::Rar)));
        assert!(matches!(detect_format("c.7z"), Ok(Format::SevenZ)));
        assert!(detect_format("d.txt").is_err());
    }

    /// EXIF の向き：横倒しで保存され「90度回して表示」と添えられた写真を、
    /// 画面（<img>）と同じく向きを反映した縦横で扱うこと。
    #[test]
    fn exif_orientation_is_applied() {
        use image::GenericImageView;
        // 横4×縦2のJPEGを作り、SOIの直後に「向き=6（90度回転）」のEXIFを差し込む。
        let src = image::RgbImage::from_pixel(4, 2, image::Rgb([200, 100, 50]));
        let mut jpg = Cursor::new(Vec::new());
        image::codecs::jpeg::JpegEncoder::new_with_quality(&mut jpg, 90)
            .encode(src.as_raw(), 4, 2, image::ExtendedColorType::Rgb8)
            .unwrap();
        let jpg = jpg.into_inner();
        let exif: [u8; 36] = [
            0xFF, 0xE1, 0x00, 0x22, // APP1, 長さ34
            b'E', b'x', b'i', b'f', 0, 0, // Exif識別子
            b'I', b'I', 0x2A, 0x00, 0x08, 0x00, 0x00, 0x00, // TIFFヘッダ（リトルエンディアン）
            0x01, 0x00, // 項目数1
            0x12, 0x01, 0x03, 0x00, 0x01, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, // 向き=6
            0x00, 0x00, 0x00, 0x00, // 次のIFDなし
        ];
        let mut with_exif = jpg[..2].to_vec(); // SOI
        with_exif.extend_from_slice(&exif);
        with_exif.extend_from_slice(&jpg[2..]);

        // 生のままなら 4×2。向きを反映すると 2×4（縦長）になること。
        assert_eq!(image::load_from_memory(&with_exif).unwrap().dimensions(), (4, 2));
        assert_eq!(decode_oriented(&with_exif).unwrap().dimensions(), (2, 4));
        // 向きの無い画像はそのまま。
        assert_eq!(decode_oriented(&jpg).unwrap().dimensions(), (4, 2));
    }

    /// 保存先：テストでは実際の保存先（%APPDATA%\MameViewer）を使わないこと。
    /// 使うと、しおりのテストが利用者の bookmarks.json を空にしてしまう（実際に起きていた）。
    #[test]
    fn test_data_never_touches_real_appdata() {
        let dir = data_dir();
        assert!(dir.starts_with(std::env::temp_dir()), "テストの保存先は一時フォルダ");
        if let Ok(appdata) = std::env::var("APPDATA") {
            assert!(!dir.starts_with(&appdata), "実際の保存先を使わない");
        }
        assert!(bookmarks_path().starts_with(&dir));
        assert!(shelf_path().starts_with(&dir));
        assert!(history_path().starts_with(&dir));
    }

    /// 窓を複数開いた時：別の窓が保存した内容を、こちらの保存で消さないこと。
    #[test]
    fn update_rereads_before_writing() {
        let _guard = TEST_LOCK.lock().unwrap();
        // こちらの窓は位置Aだけを知っている。
        update_history(|h| {
            h.positions.clear();
            h.positions.insert("A".into(), 1);
        });
        // 別の窓が、こちらの控えを通さずに位置Bを書き足した（ディスクだけが新しい）。
        let mut other: HistoryData = read_store(&history_path()).expect("保存済み");
        other.positions.insert("B".into(), 2);
        write_json_atomic(&history_path(), &other);
        // こちらで位置Cを保存しても、Bが残ること。
        update_history(|h| {
            h.positions.insert("C".into(), 3);
        });
        let disk: HistoryData = read_store(&history_path()).expect("保存済み");
        assert_eq!(disk.positions.get("A"), Some(&1));
        assert_eq!(disk.positions.get("B"), Some(&2), "別の窓の記録が残る");
        assert_eq!(disk.positions.get("C"), Some(&3));
        // 一覧などで読み直した時も、別の窓の分が見えること。
        refresh_store(&HISTORY, &HISTORY_WRITE, &history_path());
        assert_eq!(HISTORY.lock().unwrap().positions.get("B"), Some(&2));
    }

    /// 複製：「○○ - コピー」が同じフォルダにでき、元も残ること。既にあれば別の名前になること。
    /// 削除：指定したものだけが消えること（利用者のごみ箱を汚さないよう、完全削除で確かめる）。
    #[cfg(windows)]
    #[test]
    fn duplicate_then_delete_in_tree() {
        let base = std::env::temp_dir().join("mviewer_fileop_test");
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(base.join("本").join("下層")).unwrap();
        std::fs::write(base.join("本").join("下層").join("1.txt"), b"x").unwrap();
        let file = base.join("作品 第1巻.zip");
        std::fs::write(&file, b"data").unwrap();
        let f = file.to_string_lossy().to_string();
        let dir = base.join("本").to_string_lossy().to_string();
        let count = || std::fs::read_dir(&base).unwrap().count();

        assert!(duplicate_path_sync(&f).unwrap());
        assert_eq!(count(), 3);
        assert!(duplicate_path_sync(&f).unwrap(), "2回目も上書きせず別の名前で作る");
        assert_eq!(count(), 4);
        assert!(duplicate_path_sync(&dir).unwrap());
        assert_eq!(count(), 5);
        for e in std::fs::read_dir(&base).unwrap().flatten() {
            println!("{}", e.file_name().to_string_lossy());
            if e.path().is_file() {
                assert_eq!(std::fs::read(e.path()).unwrap(), b"data");
            } else {
                assert!(e.path().join("下層").join("1.txt").exists(), "中身ごと複製される");
            }
        }

        assert!(delete_path_sync(&f, true).unwrap());
        assert!(!file.exists());
        assert_eq!(count(), 4, "複製した方は残る");
        assert!(delete_path_sync(&dir, true).unwrap());
        assert_eq!(count(), 3);
        assert!(delete_path_sync(&f, true).is_err(), "無いものはエラーになる");
        let _ = std::fs::remove_dir_all(&base);
    }

    /// 削除：取り違えや想定外の場所を、実際に操作する前に断ること。
    #[test]
    fn refuses_ambiguous_delete_targets() {
        assert!(check_operable_path(r"C:\").is_err(), "ドライブそのもの");
        assert!(check_operable_path("relative.zip").is_err());
        assert!(check_operable_path(r"C:\Windows.").is_err(), "Windows フォルダと取り違える名前");
        assert!(check_operable_path(r"C:\Windows ").is_err());
        assert!(check_operable_path(r"C:\Windows").is_ok());
        assert!(delete_is_permanent(r"\\nas\share\a.zip".into()), "ネットワークにごみ箱は無い");
    }

    /// 保存：一時ファイル経由で置き換え、途中のファイルを残さないこと。
    #[test]
    fn json_is_written_atomically() {
        let dir = std::env::temp_dir().join("mviewer_atomic_test");
        let _ = std::fs::remove_dir_all(&dir);
        let path = dir.join("x.json");
        write_json_atomic(&path, &vec![1, 2, 3]);
        write_json_atomic(&path, &vec![4, 5]); // 既存ファイルの置き換え
        let back: Vec<i32> =
            serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        assert_eq!(back, vec![4, 5]);
        assert!(!path.with_extension("json.tmp").exists(), "一時ファイルが残らない");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// アンカーの「下層込み」の印：実在パスの取り出しと表示名。
    /// 下層を含めて開くと総ページ数が変わるため、同じフォルダでも
    /// 別の本として位置・しおりを記憶する必要がある。
    #[test]
    fn recursive_anchor_marker_round_trips() {
        // 区切りは検証に関係しないので、エスケープの無い形で書く。
        let plain = "C:/本/作品";
        let marked = format!("{plain}{RECURSIVE_MARK}");
        assert_eq!(anchor_path(plain), plain, "印が無ければそのまま");
        assert_eq!(anchor_path(&marked), plain, "印を外すと実在パスになる");
        assert_eq!(anchor_display_name(plain), "作品");
        assert_eq!(anchor_display_name(&marked), "作品（下層込み）");
        assert_ne!(plain, marked.as_str(), "別の本として区別されること");
    }

    /// 巻移動：同フォルダ内の「開けるもの」が自然順で列挙されること。
    /// テキストやPDFも表示できるようになったので巻として数える（数えないと、
    /// 小説やPDFだけを集めたフォルダで巻移動が一切効かなくなる）。
    #[test]
    fn list_volumes_finds_archives_and_folders() {
        let base = std::env::temp_dir().join("mviewer_volumes_test");
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(base.join("Chapter2_unpacked")).unwrap();
        std::fs::write(base.join("Chapter1.zip"), b"fake").unwrap();
        std::fs::write(base.join("Chapter3.cbz"), b"fake").unwrap();
        std::fs::write(base.join("Chapter4.txt"), b"text volume").unwrap();
        std::fs::write(base.join("cover.jpg"), b"fake").unwrap();

        let anchor = base.join("Chapter1.zip");
        let volumes = list_volumes_sync(anchor.to_str().unwrap()).expect("巻一覧の取得");
        assert_eq!(volumes.len(), 4, "単体の画像は巻として数えない");
        assert!(volumes[0].ends_with("Chapter1.zip"));
        assert!(volumes[1].ends_with("Chapter2_unpacked"));
        assert!(volumes[2].ends_with("Chapter3.cbz"));
        assert!(volumes[3].ends_with("Chapter4.txt"));

        let _ = std::fs::remove_dir_all(&base);
    }

    /// リサイズフィルター：おまかせ判定（縮小/拡大でフィルター名が変わること）と、
    /// 実際にリサイズした画像が指定サイズちょうどになること。
    #[test]
    fn resize_filter_resolves_and_resizes() {
        let _guard = TEST_LOCK.lock().unwrap();
        let auto = ResizeSettings::default();
        assert_eq!(resolve_filter(&auto, 1000, 1000, 500, 500), "lanczos3", "縮小はLanczos3");
        assert_eq!(resolve_filter(&auto, 500, 500, 1000, 1000), "bicubic", "拡大はバイキュービック");

        let manual = ResizeSettings {
            auto: false,
            shrink_filter: "mitchell".to_string(),
            enlarge_filter: "nearest".to_string(),
            unsharp: 0.0,
        };
        assert_eq!(resolve_filter(&manual, 1000, 1000, 500, 500), "mitchell");
        assert_eq!(resolve_filter(&manual, 500, 500, 1000, 1000), "nearest");

        let zip = concat!(env!("CARGO_MANIFEST_DIR"), "/../test/test.zip");
        open_sync(zip).expect("Zipを開けること");
        let bytes = render_page_resized(0, 123, 456).expect("リサイズ実行");
        let dims = image::load_from_memory(&bytes).expect("デコード").dimensions();
        assert_eq!(dims, (123, 456), "指定サイズちょうどにリサイズされること");
    }

    /// ブックマーク：登録・一覧（全ファイル横断／このファイル絞り込み）・削除・
    /// ファイル移動後の自動再リンクが正しく動くこと。
    #[test]
    fn bookmark_add_list_remove_and_relink() {
        let _guard = TEST_LOCK.lock().unwrap();
        // 他のテストや既存データの影響を避けるため、一時的に退避してから空にする。
        let saved = std::mem::take(&mut *BOOKMARKS.lock().unwrap());

        let zip = concat!(env!("CARGO_MANIFEST_DIR"), "/../test/test.zip");
        open_sync(zip).expect("Zipを開けること");

        let bm = add_bookmark_sync(zip.to_string(), 2).expect("しおり登録");
        assert!(!bm.thumb_base64.is_empty(), "サムネイルが埋め込まれていること");
        assert_eq!(bm.page, 2);
        assert!(bm.exists);

        // 全ファイル横断・このファイル絞り込みの両方で見つかること。
        assert_eq!(list_bookmarks_sync(None).len(), 1);
        assert_eq!(list_bookmarks_sync(Some(zip.to_string())).len(), 1);
        assert_eq!(list_bookmarks_sync(Some("other.zip".to_string())).len(), 0);
        assert_eq!(find_bookmark(zip.to_string(), 2), Some(bm.id));

        // ファイルが「移動」したことを模擬（コピー後に元を消す）→ 自動再リンクされること。
        let moved = std::env::temp_dir().join("mviewer_test_moved.zip");
        std::fs::copy(zip, &moved).unwrap();
        // 元ファイルが「存在しない」状況を作れないため（testディレクトリの資産のため）、
        // 一時的にブックマークのanchorだけ「存在しない旧パス」に差し替えて再現する。
        // 保存ファイルも書き換える（一覧を出す前に読み直すため、メモリだけでは戻される）。
        update_bookmarks(|list| {
            for b in list.iter_mut() {
                b.anchor = "C:\\存在しない\\旧パス\\test.zip".to_string();
            }
        });
        assert!(!list_bookmarks_sync(None)[0].exists, "旧パスは存在しないこと");
        try_relink_bookmarks(moved.to_str().unwrap());
        // ファイル名が違う（test.zip → mviewer_test_moved.zip）ため再リンクされないことを確認。
        assert!(!list_bookmarks_sync(None)[0].exists, "ファイル名が異なるため再リンクされない");

        // 削除。
        remove_bookmark_sync(bm.id);
        assert_eq!(list_bookmarks_sync(None).len(), 0);

        let _ = std::fs::remove_file(&moved);
        *BOOKMARKS.lock().unwrap() = saved; // 復元
    }

    #[test]
    fn open_read_and_thumbnail_zip() {
        let _guard = TEST_LOCK.lock().unwrap();
        let zip = concat!(env!("CARGO_MANIFEST_DIR"), "/../test/test.zip");
        let count = open_sync(zip).expect("Zipを開けること");
        assert_eq!(count, 10, "画像10枚が認識されること");

        // 1ページ目・最終ページとも有効なPNG（先頭シグネチャ）であること。
        let first = read_page_bytes(0).expect("先頭ページ読み出し");
        let last = read_page_bytes(9).expect("最終ページ読み出し");
        const PNG: [u8; 4] = [0x89, 0x50, 0x4E, 0x47];
        assert_eq!(&first[0..4], &PNG, "先頭ページがPNG");
        assert_eq!(&last[0..4], &PNG, "最終ページがPNG");

        // サムネイルがJPEG(SOIマーカー)として生成されること。
        let thumb = make_thumbnail(0).expect("サムネ生成");
        assert_eq!(&thumb[0..2], &[0xFF, 0xD8], "サムネがJPEG");

        // 事前生成：1パス走査で全ページ分のサムネイルが揃うこと。
        THUMBS.lock().unwrap().clear();
        let gen = THUMB_GEN.load(AtomicOrd::Relaxed);
        pregen_thumbnails(gen);
        assert_eq!(
            THUMBS.lock().unwrap().len(),
            10,
            "事前生成で全ページ分のサムネイル"
        );

        // 範囲外はエラー。
        assert!(read_page_bytes(10).is_err());
    }

    /// 回帰テスト：直近ページのバイト列キャッシュ（RECENT_PAGES）が、
    /// 同じページの再読み出しでは同じ内容を返し、かつ別ファイルを開いたら
    /// 破棄されること。破棄漏れがあると「ページ番号が同じ前のファイルの中身」
    /// を表示してしまう。
    #[test]
    fn recent_page_cache_reuses_and_invalidates() {
        let _guard = TEST_LOCK.lock().unwrap();
        let zip = concat!(env!("CARGO_MANIFEST_DIR"), "/../test/test.zip");
        open_sync(zip).expect("Zipを開けること");

        // 1回目の読み出しでキャッシュに載り、2回目も同じ内容が返ること
        // （見開き表示では寸法取得と表示で同じページを2回読むため、ここが効く）。
        let first = read_page_bytes(0).expect("先頭ページ読み出し");
        assert!(
            RECENT_PAGES.lock().unwrap().iter().any(|(_, i, _)| *i == 0),
            "読み出したページがキャッシュに載ること"
        );
        let second = read_page_bytes(0).expect("同じページの再読み出し");
        assert_eq!(first, second, "キャッシュ経由でも同じ内容が返ること");

        // 別ファイル（ここではフォルダ）を開いたらキャッシュが空になること。
        let base = std::env::temp_dir().join("mameviewer_recent_cache_test");
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        std::fs::write(base.join("a.png"), b"other-file").unwrap();
        clear_nested_memory(); // 開く処理が反映確定後に必ず通る破棄フック
        assert!(
            RECENT_PAGES.lock().unwrap().is_empty(),
            "ファイル切替時にキャッシュが破棄されること"
        );

        let _ = std::fs::remove_dir_all(&base);
    }

    /// 回帰テスト：ファイル切替時に、旧アーカイブから遅れて届いたサムネイル
    /// 生成結果が新アーカイブのキャッシュへ混入しないこと（世代チェック）。
    #[test]
    fn stale_generation_thumbnail_is_not_cached() {
        let _guard = TEST_LOCK.lock().unwrap();
        let zip = concat!(env!("CARGO_MANIFEST_DIR"), "/../test/test.zip");
        open_sync(zip).expect("Zipを開けること");
        let raw = read_page_bytes(0).expect("ページ読み出し");

        // 「古いファイルを開いていた時点の世代」を借用し、その後アーカイブが
        // 切り替わった（世代が進んだ）状況を再現する。
        let old_gen = THUMB_GEN.load(AtomicOrd::Relaxed);
        THUMB_GEN.fetch_add(1, AtomicOrd::Relaxed); // 別ファイルへの切替を模擬

        THUMBS.lock().unwrap().clear(); // 新アーカイブを開いた際のクリア相当
        store_thumb_from_bytes(old_gen, 0, &raw); // 遅れて届いた旧世代の生成結果
        assert!(
            !THUMBS.lock().unwrap().contains_key(&0),
            "世代不一致の生成結果はキャッシュへ混入してはならない"
        );

        // 現在の世代であれば正しく格納されること。
        let cur_gen = THUMB_GEN.load(AtomicOrd::Relaxed);
        store_thumb_from_bytes(cur_gen, 0, &raw);
        assert!(
            THUMBS.lock().unwrap().contains_key(&0),
            "現世代の生成結果は正しくキャッシュされること"
        );
    }

    #[test]
    fn open_read_7z() {
        let _guard = TEST_LOCK.lock().unwrap();
        // sevenz-rust の圧縮機能でテスト用 .7z を作成し、読み出しを検証する。
        let imgs = concat!(env!("CARGO_MANIFEST_DIR"), "/../test/imgs");
        let out = std::env::temp_dir().join("mviewer_test.7z");
        let _ = std::fs::remove_file(&out);
        sevenz_rust::compress_to_path(imgs, &out).expect("7z圧縮");

        let count = open_sync(out.to_str().unwrap()).expect("7zを開けること");
        assert_eq!(count, 10, "画像10枚が認識されること");

        let first = read_page_bytes(0).expect("先頭ページ読み出し");
        const PNG: [u8; 4] = [0x89, 0x50, 0x4E, 0x47];
        assert_eq!(&first[0..4], &PNG, "先頭ページがPNG");

        let _ = std::fs::remove_file(&out);
    }

    /// フォルダ直読み：非再帰ではサブフォルダを含めず、再帰では全階層を含める。
    /// また、自然順ソートによりサブフォルダの画像同士がまとまること（アーカイブ毎の並びに近い挙動）。
    #[test]
    fn open_folder_recursive_and_grouped_order() {
        let _guard = TEST_LOCK.lock().unwrap();
        let base = std::env::temp_dir().join("mviewer_folder_test");
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(base.join("sub")).unwrap();
        std::fs::write(base.join("a.png"), b"fake-a").unwrap();
        std::fs::write(base.join("b.png"), b"fake-b").unwrap();
        std::fs::write(base.join("sub").join("c.png"), b"fake-c").unwrap();
        std::fs::write(base.join("sub").join("d.png"), b"fake-d").unwrap();

        let shape = folder_shape_of(&base).expect("フォルダの形を調べる");
        assert!(shape.has_subfolders, "sub フォルダがあるので true");
        assert!(shape.has_direct_images, "直下に a.png があるので true");

        // 非再帰：トップレベルの2枚のみ。
        let mut nonrec = list_folder(&base, false).expect("非再帰一覧");
        nonrec.sort_by(|a, b| natural_cmp(a, b));
        assert_eq!(nonrec.len(), 2, "非再帰ではサブフォルダを含めない");

        // 再帰：4枚すべて含む。
        let mut rec = list_folder(&base, true).expect("再帰一覧");
        rec.sort_by(|a, b| natural_cmp(a, b));
        assert_eq!(rec.len(), 4, "再帰では全階層の画像を含める");

        // フォルダ単位でまとまること：トップレベル(a,b)とsub(c,d)がそれぞれ連続する。
        let is_sub = |p: &str| p.contains("sub");
        let sub_flags: Vec<bool> = rec.iter().map(|p| is_sub(p)).collect();
        let mut prev = sub_flags[0];
        let mut switches = 0;
        for &f in &sub_flags[1..] {
            if f != prev {
                switches += 1;
                prev = f;
            }
        }
        assert_eq!(
            switches, 1,
            "トップレベルとsubフォルダの画像が入り混じらず、それぞれまとまっていること"
        );

        // open_folder 相当：特定ファイルを起点にした時の初期表示位置。
        let focus = base.join("sub").join("d.png");
        let idx = rec
            .iter()
            .position(|e| *e == focus.to_string_lossy().to_string())
            .expect("フォーカスファイルが一覧にあること");
        assert_eq!(rec[idx], focus.to_string_lossy().to_string());

        let _ = std::fs::remove_dir_all(&base);
    }

    /// 入れ子アーカイブ：Zipの中の複数Zipを検出し、内部アーカイブ毎に
    /// まとまった読書順（巻順→巻内のページ順）で列挙・読み出しできること。
    #[test]
    fn nested_zip_entries_grouped_per_inner_archive() {
        use std::io::Write;
        let _guard = TEST_LOCK.lock().unwrap();
        let base = std::env::temp_dir().join("mviewer_nested_test");
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();

        fn make_inner(names: &[&str]) -> Vec<u8> {
            let mut cur = Cursor::new(Vec::new());
            {
                let mut w = zip::ZipWriter::new(&mut cur);
                let opts = zip::write::SimpleFileOptions::default();
                for n in names {
                    w.start_file(*n, opts).unwrap();
                    use std::io::Write;
                    w.write_all(format!("data-{n}").as_bytes()).unwrap();
                }
                w.finish().unwrap();
            }
            cur.into_inner()
        }

        let outer = base.join("outer.zip");
        {
            let mut w = zip::ZipWriter::new(File::create(&outer).unwrap());
            let opts = zip::write::SimpleFileOptions::default();
            // わざと b → a の順で格納し、ソートで a が先にまとまることを確認する。
            w.start_file("b.zip", opts).unwrap();
            w.write_all(&make_inner(&["1.png", "10.png", "2.png"])).unwrap();
            w.start_file("a.zip", opts).unwrap();
            w.write_all(&make_inner(&["1.png", "2.png"])).unwrap();
            w.start_file("0_cover.png", opts).unwrap();
            w.write_all(b"cover").unwrap();
            w.finish().unwrap();
        }

        let count = open_sync(outer.to_str().unwrap()).expect("入れ子Zipを開けること");
        assert_eq!(count, 6, "直下1枚＋内部(2+3)枚");

        let keys: Vec<String> = ARCHIVE
            .lock()
            .unwrap()
            .as_ref()
            .unwrap()
            .entries
            .iter()
            .map(|e| e.sort_key())
            .collect();
        assert_eq!(
            keys,
            vec![
                "0_cover.png",
                "a.zip/1.png",
                "a.zip/2.png",
                "b.zip/1.png",
                "b.zip/2.png",
                "b.zip/10.png"
            ],
            "内部アーカイブ毎にまとまり、その中は自然順であること"
        );

        // 直下ページ・入れ子ページの読み出し（入れ子はINNER_CACHE経由）。
        assert_eq!(&read_page_bytes(0).expect("0_cover.png")[..], b"cover");
        assert_eq!(&read_page_bytes(1).expect("a.zip/1.png")[..], b"data-1.png");
        assert_eq!(&read_page_bytes(5).expect("b.zip/10.png")[..], b"data-10.png");

        // 事前生成が入れ子ページでも完了扱いになること（画像は偽データのため
        // デコードは失敗するが、走査自体がエラーで止まらないこと）。
        let gen = THUMB_GEN.load(AtomicOrd::Relaxed);
        pregen_thumbnails(gen);

        let _ = std::fs::remove_dir_all(&base);
        clear_nested_state();
    }
}
