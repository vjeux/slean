//! Region archives on the import path: [`crate::reader::read_file`] maps an archived region from
//! its directory's archive instead of opening its file (the format and the builder are
//! [`slean_olean::archive`]). `SLEAN_REGION_ARCHIVES=0` turns them off.

pub use slean_olean::archive::{Archive, BuildStats, Entry, FILE_NAME, FileId, build};
use std::collections::HashMap;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock};

/// Archives by directory (`None`: the directory has none), opened once per process.
fn archives() -> &'static Mutex<HashMap<Vec<u8>, Option<Arc<Archive>>>> {
    static A: OnceLock<Mutex<HashMap<Vec<u8>, Option<Arc<Archive>>>>> = OnceLock::new();
    A.get_or_init(|| Mutex::new(HashMap::new()))
}

/// Whether archives are used (`SLEAN_REGION_ARCHIVES=0` turns them off).
fn enabled() -> bool {
    static E: OnceLock<bool> = OnceLock::new();
    *E.get_or_init(|| std::env::var_os("SLEAN_REGION_ARCHIVES").is_none_or(|v| v != "0"))
}

static HITS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Counts a region mapped from an archive (see [`hits`]).
pub(crate) fn note_hit() {
    HITS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// How many regions this process mapped from archives.
pub fn hits() -> u64 {
    HITS.load(std::sync::atomic::Ordering::Relaxed)
}

/// The archived region of the file `path`, if an archive in one of its directories holds it and
/// the file still has the identity the archive recorded. Returns the archive and the entry.
pub fn lookup(path: &str) -> Option<(Arc<Archive>, Entry)> {
    if !enabled() || !path.starts_with('/') {
        return None;
    }
    let bytes = path.as_bytes();
    let mut map = archives().lock().unwrap();
    // the file's directories, innermost first
    let mut end = bytes.len();
    while let Some(slash) = bytes[..end].iter().rposition(|&c| c == b'/') {
        let dir = &bytes[..slash.max(1)];
        let a = match map.get(dir) {
            Some(a) => a.clone(),
            None => {
                let a = Archive::open(Path::new(std::ffi::OsStr::from_bytes(dir))).map(Arc::new);
                map.insert(dir.to_vec(), a.clone());
                a
            }
        };
        if let Some(a) = a {
            drop(map);
            let e = a.find(&bytes[slash + 1..])?;
            let id = FileId::of_path(bytes)?;
            return (id == e.source).then_some((a, e));
        }
        if slash == 0 {
            break;
        }
        end = slash;
    }
    None
}
