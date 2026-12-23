//! Region archives on the import path: [`crate::reader::read_file_with`] maps an archived region from
//! its directory's archive instead of opening its file (the format and the builder are
//! [`slean_olean::archive`]).

use rustc_hash::FxHashMap;
use slean_base::sync::{Arc, OnceLock, RwLock};
pub use slean_olean::archive::{
    Archive, BuildStats, Entry, FILE_NAME, FileId, Policy, SETTLED, Told, build, refresh,
    written_since,
};

/// For each directory a looked-up file is in, the archive serving it (the innermost directory up
/// from it that has one, with the length of that directory's path) or `None`, so a file's
/// directories are walked once per directory rather than once per file (about 12,000 lookups for
/// a no-image `import Lean`, each hashing every ancestor directory). The archives themselves are
/// slean-olean's, opened once per process ([`slean_olean::archive::shared`]).
/// Read under a shared lock: the import's threads look their files up at once, and with one mutex
/// they waited on each other (half an `import Mathlib` image hit's 55 M instructions of archive
/// lookups were the lock's spinning); written once per directory.
#[derive(Default)]
struct Archives {
    serving: FxHashMap<Vec<u8>, Option<(Arc<Archive>, usize)>>,
}

fn archives() -> &'static RwLock<Archives> {
    static A: OnceLock<RwLock<Archives>> = OnceLock::new();
    A.get_or_init(|| RwLock::new(Archives::default()))
}

type Serving = Option<(Arc<Archive>, usize)>;

thread_local! {
    /// The directory this thread looked up last and what serves it: a module's parts come one
    /// after the other, and they need no lock then.
    static LAST: std::cell::RefCell<Option<(Vec<u8>, Serving)>> = const { std::cell::RefCell::new(None) };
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
    let (a, e) = archived(path)?;
    let id = FileId::of_path(path.as_bytes())?;
    (id == e.source).then_some((a, e))
}

fn is_sep_byte(c: u8) -> bool {
    c == b'/' || (cfg!(windows) && c == b'\\')
}

fn is_abs_path(bytes: &[u8]) -> bool {
    if cfg!(windows) {
        bytes.first().is_some_and(|&c| is_sep_byte(c))
            || (bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':')
    } else {
        bytes.first() == Some(&b'/')
    }
}

/// The entry an archive in one of `path`'s directories holds for it, whatever its identity.
pub(crate) fn archived(path: &str) -> Option<(Arc<Archive>, Entry)> {
    let bytes = path.as_bytes();
    if !is_abs_path(bytes) {
        return None;
    }
    let first = bytes.iter().rposition(|&c| is_sep_byte(c))?;
    let dir = &bytes[..first];
    let last = LAST.with(|l| {
        l.borrow()
            .as_ref()
            .filter(|(d, _)| d.as_slice() == dir)
            .map(|(_, s)| s.clone())
    });
    let serving = match last {
        Some(s) => s,
        None => {
            let known = archives().read().unwrap().serving.get(dir).cloned();
            let s = match known {
                Some(s) => s,
                None => {
                    let s = serving_archive(bytes, first);
                    archives()
                        .write()
                        .unwrap()
                        .serving
                        .insert(dir.to_vec(), s.clone());
                    s
                }
            };
            LAST.with(|l| *l.borrow_mut() = Some((dir.to_vec(), s.clone())));
            s
        }
    };
    let (a, slash) = serving?;
    let rel = &bytes[slash + 1..];
    let e = if cfg!(windows) && rel.contains(&b'\\') {
        let norm: Vec<u8> = rel
            .iter()
            .map(|&b| if b == b'\\' { b'/' } else { b })
            .collect();
        a.find(&norm)?
    } else {
        a.find(rel)?
    };
    Some((a, e))
}

/// The archive serving the file `bytes` (its last separator at `first`): that of the innermost of
/// the file's directories that has one, with the position of the separator ending that directory.
fn serving_archive(bytes: &[u8], first: usize) -> Option<(Arc<Archive>, usize)> {
    let mut slash = first;
    loop {
        // Opened once per process (slean-olean's memo).
        if let Some(a) = slean_olean::archive::shared(&bytes[..slash.max(1)]) {
            return Some((a, slash));
        }
        if slash == 0 {
            return None;
        }
        slash = bytes[..slash].iter().rposition(|&c| is_sep_byte(c))?;
    }
}
