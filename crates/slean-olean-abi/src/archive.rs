//! Region archives on the import path: [`crate::reader::read_file_with`] maps an archived region from
//! its directory's archive instead of opening its file (the format and the builder are
//! [`slean_olean::archive`]). `SLEAN_REGION_ARCHIVES=0` turns them off.

use rustc_hash::FxHashMap;
pub use slean_olean::archive::{Archive, BuildStats, Entry, FILE_NAME, FileId, build};
use std::sync::{Arc, Mutex, OnceLock};

/// The archives seen so far: by directory (`None`: the directory has none), opened once per
/// process; and, for each directory a looked-up file is in, the archive serving it (the innermost
/// directory up from it that has one, with the length of that directory's path) or `None`, so a
/// file's directories are walked once per directory rather than once per file (about 12,000
/// lookups for a no-image `import Lean`, each hashing every ancestor directory).
#[derive(Default)]
struct Archives {
    by_dir: FxHashMap<Vec<u8>, Option<Arc<Archive>>>,
    serving: FxHashMap<Vec<u8>, Option<(Arc<Archive>, usize)>>,
}

fn archives() -> &'static Mutex<Archives> {
    static A: OnceLock<Mutex<Archives>> = OnceLock::new();
    A.get_or_init(|| Mutex::new(Archives::default()))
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

static RECORDED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Counts a region taken as a `SLEAN_DB` database recorded it (see [`recorded_hits`]).
pub(crate) fn note_recorded() {
    RECORDED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// The regions taken as a database recorded them so far (no `stat`, no validation, the recorded
/// root), a subset of [`hits`].
pub fn recorded_hits() -> u64 {
    RECORDED.load(std::sync::atomic::Ordering::Relaxed)
}

/// The archived region of the file `path`, if an archive in one of its directories holds it and
/// the file still has the identity the archive recorded, or the archive is content-addressed (spec
/// 038 DEC-2: a region cache entry, whose regions have no file of their own). Returns the archive
/// and the entry.
pub fn lookup(path: &str) -> Option<(Arc<Archive>, Entry)> {
    let (a, e) = archived(path)?;
    if a.content_addressed() {
        return Some((a, e));
    }
    let id = FileId::of_path(path.as_bytes())?;
    (id == e.source).then_some((a, e))
}

/// The archived region of the file `path` if an archive in one of its directories holds it with
/// the identity `id` (recorded by whoever vouches for the file, such as a `SLEAN_DB` database):
/// [`lookup`] without its `stat`.
pub fn lookup_recorded(path: &str, id: FileId) -> Option<(Arc<Archive>, Entry)> {
    let (a, e) = archived(path)?;
    (id == e.source).then_some((a, e))
}

/// The entry an archive in one of `path`'s directories holds for it, whatever its identity.
fn archived(path: &str) -> Option<(Arc<Archive>, Entry)> {
    if !enabled() || !path.starts_with('/') {
        return None;
    }
    let bytes = path.as_bytes();
    let first = bytes.iter().rposition(|&c| c == b'/')?;
    let mut st = archives().lock().unwrap();
    let serving = match st.serving.get(&bytes[..first]) {
        Some(s) => s.clone(),
        None => {
            let s = serving_archive(&mut st.by_dir, bytes, first);
            st.serving.insert(bytes[..first].to_vec(), s.clone());
            s
        }
    };
    drop(st);
    let (a, slash) = serving?;
    let e = a.find(&bytes[slash + 1..])?;
    Some((a, e))
}

/// The archive serving the file `bytes` (its last `/` at `first`): that of the innermost of the
/// file's directories that has one, with the position of the `/` ending that directory.
fn serving_archive(
    by_dir: &mut FxHashMap<Vec<u8>, Option<Arc<Archive>>>,
    bytes: &[u8],
    first: usize,
) -> Option<(Arc<Archive>, usize)> {
    let mut slash = first;
    loop {
        let dir = &bytes[..slash.max(1)];
        let a = match by_dir.get(dir) {
            Some(a) => a.clone(),
            None => {
                // Opened once per process, shared with the region cache (spec 038 DEC-2).
                let a = slean_olean::archive::shared(dir);
                by_dir.insert(dir.to_vec(), a.clone());
                a
            }
        };
        if let Some(a) = a {
            return Some((a, slash));
        }
        if slash == 0 {
            return None;
        }
        slash = bytes[..slash].iter().rposition(|&c| c == b'/')?;
    }
}
