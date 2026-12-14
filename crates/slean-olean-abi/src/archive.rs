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
    let serving = match st.serving.get(&bytes[..first]).cloned() {
        Some(s) if !s.as_ref().is_some_and(|(a, _)| a.is_gone()) => s,
        stale => {
            // Not looked up yet, or its archive gone (removed or replaced since its file closed:
            // spec 017 FR22 reads nothing more from it): looked up afresh.
            if let Some(Some((_, slash))) = stale {
                st.by_dir.remove(&bytes[..slash.max(1)]);
            }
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 038 FR7: a region looked up after its archive was found gone (removed or replaced since
    /// its file closed: spec 017 FR22 reads nothing more from it) comes from the archive now in its
    /// directory, not from the one this process opened first.
    #[test]
    fn a_region_of_a_gone_archive_is_looked_up_afresh() {
        let dir = std::env::temp_dir().join(format!("slean-abi-gone-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let region = |fill: u8| {
            let mut b = vec![fill; 3000];
            b[..5].copy_from_slice(b"olean");
            b[80..88].copy_from_slice(&(7u64 << 40).to_le_bytes());
            b
        };
        slean_olean::archive::write_content_addressed(&dir, &[("m.olean", &region(1))]).unwrap();
        let path = dir.join("m.olean");
        let path = path.to_str().unwrap();
        let (first, e) = lookup(path).unwrap();
        // Its one region mapped: its file closed.
        assert!(first.map_anywhere(&e).is_some());
        slean_olean::archive::write_content_addressed(&dir, &[("m.olean", &region(2))]).unwrap();
        // The next map finds it replaced: nothing, and the archive gone.
        assert!(first.map_anywhere(&e).is_none());
        assert!(first.is_gone());
        let (second, e2) = lookup(path).unwrap();
        assert!(!Arc::ptr_eq(&first, &second));
        assert_ne!(e.source, e2.source);
        assert_eq!(second.read_at(&e2, 5, 1).unwrap(), [2]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
