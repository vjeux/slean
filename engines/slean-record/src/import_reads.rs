//! spec 043 FR13: a run's reads of the state its imports hold, whatever frame is current (none, a
//! command's, a task's): what a later `lake build` checks against what its imports' rebuild
//! changed (spec 043 FR14's import delta), to keep the module's outputs instead of elaborating it
//! again.
//!
//! The frames' recordings (spec 031 FR88) leave out every read of an imported constant (within
//! one file the imports never change) and every read made outside a command; this sink, kept per
//! session (spec 044 FR3: a Lake worker builds modules at once as sessions of one process), takes
//! both. A thread first checks a read against the reads it already sank for the bound session,
//! so that a constant read a million times costs one thread-local lookup after the first.

use crate::{ConstPart, Fp, Read};
use rustc_hash::FxHashSet;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

/// What a run read of its imports' state.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImportReads {
    /// The reads: imported constants by name and part, extensions (whole, by key), and the
    /// iterations and indexes recorded as such.
    pub reads: FxHashSet<Read>,
    /// Why the run's outputs may depend on what no read records (a process, the clock, an
    /// environment variable, commands a snapshot gave back): such a module is always elaborated
    /// again.
    pub poisoned: Option<String>,
    /// The files and directories the run read through I/O, with the digest of what it saw
    /// ([`content_fp`]): a later build relies on the reads only while each still has it.
    pub files: BTreeMap<String, Option<Fp>>,
}

/// What a run sees of the path `p`: a file's bytes, a directory's entry names, `None` for
/// nothing there.
pub fn content_fp(p: &std::path::Path) -> Option<Fp> {
    let meta = std::fs::metadata(p).ok()?;
    if meta.is_dir() {
        let mut names: Vec<Vec<u8>> = std::fs::read_dir(p)
            .ok()?
            .flatten()
            .map(|e| e.file_name().as_encoded_bytes().to_vec())
            .collect();
        names.sort();
        let mut b = b"dir\0".to_vec();
        for n in names {
            b.extend_from_slice(&n);
            b.push(0);
        }
        Some(crate::fp_bytes(&b))
    } else {
        let mut b = b"file\0".to_vec();
        b.extend_from_slice(&std::fs::read(p).ok()?);
        Some(crate::fp_bytes(&b))
    }
}

/// The bound session's run read the file or directory `path` through I/O: its content as the
/// run sees it is kept with the reads (once per path).
pub fn record_file(path: &[u8]) {
    if !on() {
        return;
    }
    let Ok(s) = std::str::from_utf8(path) else {
        poison("it read a path that is not UTF-8 through I/O");
        return;
    };
    let known = SINK.with(|r| r.as_ref().is_some_and(|r| r.files.contains_key(s)));
    if known {
        return;
    }
    let fp = content_fp(std::path::Path::new(s));
    SINK.with(|r| {
        if let Some(r) = r.as_mut() {
            r.files.entry(s.to_string()).or_insert(fp);
        }
    });
}

/// [`ImportReads`] as decoded for a check: the reads in a list.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadsList {
    pub reads: Vec<Read>,
    pub poisoned: Option<String>,
    pub files: Vec<(String, Option<Fp>)>,
}

/// The sessions sinking their reads (a relaxed load decides when none does).
static SINKING: AtomicUsize = AtomicUsize::new(0);

/// Moves whenever a session starts sinking: the threads' filters ([`SEEN`]) start over.
static GENERATION: AtomicU64 = AtomicU64::new(1);

/// The bound session's reads, while it sinks them (`None` otherwise).
static SINK: crate::PerSession<Option<ImportReads>> = crate::PerSession::new();

thread_local! {
    /// This thread's reads already sunk: (bound session, generation, reads).
    static SEEN: RefCell<(u64, u64, FxHashSet<Read>)> =
        RefCell::new((0, 0, FxHashSet::default()));
}

/// Starts sinking the bound session's reads of imported state (the process's outside any
/// session), from nothing.
pub fn start() {
    let was = SINK.with(|s| s.replace(ImportReads::default()).is_some());
    if !was {
        SINKING.fetch_add(1, Ordering::SeqCst);
    }
    GENERATION.fetch_add(1, Ordering::SeqCst);
}

/// Stops sinking the bound session's reads and returns them (`None` when it did not sink).
pub fn take() -> Option<ImportReads> {
    let r = SINK.with(|s| s.take());
    if r.is_some() {
        SINKING.fetch_sub(1, Ordering::SeqCst);
        GENERATION.fetch_add(1, Ordering::SeqCst);
    }
    r
}

/// Whether some session sinks its reads (one relaxed load), and this thread records at all
/// (not under [`crate::unrecorded`]): callers check it before computing a read's key.
#[inline]
pub fn on() -> bool {
    SINKING.load(Ordering::Relaxed) != 0 && crate::not_suppressed()
}

/// Sinks `read` for the bound session, when it sinks.
#[inline]
pub fn sink(read: Read) {
    if on() {
        sink_slow(read);
    }
}

#[cold]
fn sink_slow(read: Read) {
    let sid = slean_rt_core::session::bound_session_id();
    let generation = GENERATION.load(Ordering::Relaxed);
    let new = SEEN.with(|s| {
        let mut s = s.borrow_mut();
        if s.0 != sid || s.1 != generation {
            s.0 = sid;
            s.1 = generation;
            s.2.clear();
        }
        s.2.insert(read)
    });
    if !new {
        return;
    }
    SINK.with(|s| {
        if let Some(r) = s.as_mut() {
            if let Some(why) = poison_reason(&read)
                && r.poisoned.is_none()
            {
                r.poisoned = Some(why.to_string());
            }
            r.reads.insert(read);
        }
    });
}

/// The bound session's reads so far, when it sinks: what an import it made read, for a session
/// that takes the import as its own (spec 044 FR17's bases, [`merge`]).
pub fn snapshot() -> Option<ImportReads> {
    SINK.with(|s| s.clone())
}

/// spec 043 FR13: the reads another session made of an import the bound session takes as its own
/// ([`snapshot`]), sunk as the bound session's: they are what its environment depends on, though
/// it did not make them. `None` (the maker did not sink) poisons the bound session's reads.
pub fn merge(made: Option<&ImportReads>) {
    SINK.with(|s| {
        let Some(r) = s.as_mut() else {
            return;
        };
        let Some(m) = made else {
            if r.poisoned.is_none() {
                r.poisoned = Some("took an import another run made without its reads".into());
            }
            return;
        };
        r.reads.extend(m.reads.iter().copied());
        for (p, fp) in &m.files {
            r.files.entry(p.clone()).or_insert(*fp);
        }
        if r.poisoned.is_none() {
            r.poisoned = m.poisoned.clone();
        }
    });
}

/// Marks the bound session's reads poisoned: its outputs depend on `why`, which no read records.
pub fn poison(why: &str) {
    SINK.with(|s| {
        if let Some(r) = s.as_mut()
            && r.poisoned.is_none()
        {
            r.poisoned = Some(why.to_string());
        }
    });
}

/// A read of `part` of the imported constant `name` (spec 043 FR13): sunk only, never recorded in
/// a frame (within one file imported constants never change).
#[inline]
pub fn record_imported(name: Fp, part: ConstPart) {
    sink(Read::Const { name, part });
}

/// Why a read leaves the run's outputs to what no read records, if it does.
pub fn poison_reason(read: &Read) -> Option<&'static str> {
    match read {
        // Kept by content instead ([`record_file`]).
        Read::IoFile { .. } => None,
        Read::IoEnv { .. } => Some("it read an environment variable"),
        Read::Volatile => Some("it spawned a process or read the clock"),
        Read::Global { .. } => Some("it read a global reference another command wrote"),
        _ => None,
    }
}

/// The file's magic and its version.
const MAGIC: &[u8; 8] = b"SLNIRD02";

impl ImportReads {
    /// The reads as bytes: [`MAGIC`], the poison reason (its length and its UTF-8 bytes, 0 for
    /// none), the number of reads, then each read's key ([`Read::key_bytes`]), in their key
    /// order (the same reads give the same bytes).
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 + self.reads.len() * 34);
        out.extend_from_slice(MAGIC);
        let why = self.poisoned.as_deref().unwrap_or("");
        out.extend_from_slice(&(why.len() as u32).to_le_bytes());
        out.extend_from_slice(why.as_bytes());
        let mut keys: Vec<Vec<u8>> = self
            .reads
            .iter()
            .map(|r| {
                let mut b = Vec::with_capacity(34);
                r.key_bytes(&mut b);
                b
            })
            .collect();
        keys.sort_unstable();
        out.extend_from_slice(&(keys.len() as u64).to_le_bytes());
        for k in keys {
            out.extend_from_slice(&k);
        }
        out.extend_from_slice(&(self.files.len() as u64).to_le_bytes());
        for (p, fp) in &self.files {
            out.extend_from_slice(&(p.len() as u32).to_le_bytes());
            out.extend_from_slice(p.as_bytes());
            match fp {
                Some(f) => {
                    out.push(1);
                    out.extend_from_slice(&f.to_le_bytes());
                }
                None => out.push(0),
            }
        }
        out
    }

    /// The reads [`ImportReads::encode`] wrote, as a list (no table built: what a check of them
    /// against a delta needs), `None` for bytes it did not write.
    pub fn decode_list(bytes: &[u8]) -> Option<ReadsList> {
        let rest = bytes.strip_prefix(MAGIC.as_slice())?;
        let (len, rest) = rest.split_at_checked(4)?;
        let len = u32::from_le_bytes(len.try_into().ok()?) as usize;
        let (why, rest) = rest.split_at_checked(len)?;
        let why = std::str::from_utf8(why).ok()?;
        let (n, mut rest) = rest.split_at_checked(8)?;
        let n = u64::from_le_bytes(n.try_into().ok()?);
        let mut reads = Vec::with_capacity(n.min(1 << 24) as usize);
        for _ in 0..n {
            reads.push(Read::from_key_bytes(&mut rest)?);
        }
        let (n, mut rest) = rest.split_at_checked(8)?;
        let n = u64::from_le_bytes(n.try_into().ok()?);
        let mut files = Vec::new();
        for _ in 0..n {
            let (len, r) = rest.split_at_checked(4)?;
            let len = u32::from_le_bytes(len.try_into().ok()?) as usize;
            let (p, r) = r.split_at_checked(len)?;
            let p = std::str::from_utf8(p).ok()?.to_string();
            let (tag, r) = r.split_first()?;
            let (fp, r) = match tag {
                1 => {
                    let (f, r) = r.split_at_checked(16)?;
                    (Some(u128::from_le_bytes(f.try_into().ok()?)), r)
                }
                _ => (None, r),
            };
            files.push((p, fp));
            rest = r;
        }
        rest.is_empty().then_some(ReadsList {
            reads,
            poisoned: (!why.is_empty()).then(|| why.to_string()),
            files,
        })
    }

    /// The reads [`ImportReads::encode`] wrote, `None` for bytes it did not write.
    pub fn decode(bytes: &[u8]) -> Option<ImportReads> {
        let rest = bytes.strip_prefix(MAGIC.as_slice())?;
        let (len, rest) = rest.split_at_checked(4)?;
        let len = u32::from_le_bytes(len.try_into().ok()?) as usize;
        let (why, rest) = rest.split_at_checked(len)?;
        let why = std::str::from_utf8(why).ok()?;
        let (n, mut rest) = rest.split_at_checked(8)?;
        let n = u64::from_le_bytes(n.try_into().ok()?);
        let mut reads = FxHashSet::default();
        for _ in 0..n {
            reads.insert(Read::from_key_bytes(&mut rest)?);
        }
        let (n, mut rest) = rest.split_at_checked(8)?;
        let n = u64::from_le_bytes(n.try_into().ok()?);
        let mut files = BTreeMap::new();
        for _ in 0..n {
            let (len, r) = rest.split_at_checked(4)?;
            let len = u32::from_le_bytes(len.try_into().ok()?) as usize;
            let (p, r) = r.split_at_checked(len)?;
            let p = std::str::from_utf8(p).ok()?.to_string();
            let (tag, r) = r.split_first()?;
            let (fp, r) = match tag {
                1 => {
                    let (f, r) = r.split_at_checked(16)?;
                    (Some(u128::from_le_bytes(f.try_into().ok()?)), r)
                }
                _ => (None, r),
            };
            files.insert(p, fp);
            rest = r;
        }
        if !rest.is_empty() {
            return None;
        }
        Some(ImportReads {
            reads,
            poisoned: (!why.is_empty()).then(|| why.to_string()),
            files,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 043 FR13: a session's reads of imported state are sunk once each, whatever frame is
    /// current (none here), a poisoning read marks them, and they encode and decode as they were.
    #[test]
    fn import_reads_are_sunk_once_and_round_trip() {
        start();
        record_imported(7, ConstPart::Interface);
        record_imported(7, ConstPart::Interface);
        record_imported(7, ConstPart::Body);
        sink(Read::Ext { ext: 9 });
        crate::unrecorded(|| sink(Read::Ext { ext: 10 }));
        sink(Read::IoFile { path: 3 });
        let dir = std::env::temp_dir().join(format!("slean-record-ir-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("f.txt");
        std::fs::write(&file, "one").unwrap();
        record_file(file.to_string_lossy().as_bytes());
        record_file(dir.join("absent").to_string_lossy().as_bytes());
        sink(Read::Volatile);
        let r = take().expect("the session sank");
        assert!(take().is_none());
        assert_eq!(r.reads.len(), 5);
        assert!(r.reads.contains(&Read::Const {
            name: 7,
            part: ConstPart::Body
        }));
        assert!(!r.reads.contains(&Read::Ext { ext: 10 }));
        assert_eq!(
            r.poisoned.as_deref(),
            Some("it spawned a process or read the clock"),
            "a file read is kept by content, a process poisons"
        );
        assert_eq!(r.files.len(), 2);
        assert_eq!(
            r.files.get(file.to_string_lossy().as_ref()),
            Some(&content_fp(&file))
        );
        std::fs::write(&file, "two").unwrap();
        assert_ne!(
            r.files.get(file.to_string_lossy().as_ref()),
            Some(&content_fp(&file))
        );
        let _ = std::fs::remove_dir_all(&dir);
        let bytes = r.encode();
        assert_eq!(ImportReads::decode(&bytes), Some(r.clone()));
        let list = ImportReads::decode_list(&bytes).expect("a list");
        assert_eq!(list.reads.len(), r.reads.len());
        assert!(list.reads.iter().all(|x| r.reads.contains(x)));
        assert_eq!(list.files.len(), r.files.len());
        assert_eq!(ImportReads::decode(&bytes[..bytes.len() - 1]), None);
        // Not sinking: nothing is kept.
        sink(Read::Ext { ext: 11 });
        assert!(take().is_none());
    }
}
