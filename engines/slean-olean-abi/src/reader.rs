//! Loading a region file: the file handling of `lean_compacted_region_read` (lean4
//! `src/library/module.cpp`) and `region_reader` (`src/runtime/compact.cpp`), v4.36.0.
//!
//! The file is mapped copy-on-write at the base address its header names; when that fails it is
//! read into a heap buffer. Unless the region and all its dependency regions sit at their base
//! addresses, every object is then walked and its pointers fixed.

use crate::RegionView;
use crate::archive::{FileId, Told};
use crate::libs::loaded_libs;
use crate::validate::{Dep, Policy, Starts, object_starts, validate};
use slean_base::sync::OnceLock;
use slean_olean::summary::Summary;
use slean_rt::lean::*;
#[cfg(unix)]
use std::ffi::{CStr, CString};

/// `olean_header`'s size: slean-olean's.
pub use slean_olean::header::HEADER_SIZE;

/// A loaded region: the whole file's bytes at `buffer` (a mapping at `base_addr` when
/// `is_mmap`), and its root object.
#[derive(Debug)]
pub struct Loaded {
    pub root: *mut lean_object,
    pub buffer: *mut u8,
    pub size: usize,
    pub base_addr: usize,
    pub is_mmap: bool,
}

/// The calling thread's `errno` (portable: glibc's `__errno_location`, macOS's `__error`).
#[cfg(unix)]
fn errno() -> libc::c_int {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}

#[cfg(unix)]
fn strerror() -> String {
    // SAFETY: `strerror` returns a valid C string.
    unsafe {
        CStr::from_ptr(libc::strerror(errno()))
            .to_string_lossy()
            .into_owned()
    }
}

/// `readn`: read until `buf` is full, end of file or an error (then -1).
#[cfg(unix)]
fn readn(fd: libc::c_int, buf: &mut [u8]) -> isize {
    let mut done = 0usize;
    while done < buf.len() {
        // SAFETY: the destination range is inside `buf`.
        let r = unsafe {
            libc::read(
                fd,
                buf.as_mut_ptr().add(done) as *mut libc::c_void,
                buf.len() - done,
            )
        };
        if r < 0 {
            if errno() == libc::EINTR {
                continue;
            }
            return -1;
        }
        if r == 0 {
            break;
        }
        done += r as usize;
    }
    done as isize
}

#[cfg(unix)]
struct Fd(libc::c_int);

#[cfg(unix)]
impl Drop for Fd {
    fn drop(&mut self) {
        // SAFETY: our descriptor.
        unsafe { libc::close(self.0) };
    }
}

// ----- spec 011 FR32: regions shared by the reads of a process -----

/// spec 011 FR32: what a region file is, as [`read_file_with`] reads it: its directory's archive's
/// entry (the archive's identity, the entry's place and base address, its source file's identity),
/// or the file's identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    File(FileId),
    /// Made in memory ([`read_bytes_with`]): its bytes' digest.
    Bytes([u8; 32]),
    Archived {
        archive: FileId,
        offset: u64,
        size: u64,
        base_addr: u64,
        source: FileId,
    },
}

/// The [`Source`] of the region file `path`, asked of it now (one rewritten in place leaves its
/// directory as it was); `None` when there is none.
fn source_of(path: &str) -> Option<Source> {
    match crate::archive::lookup(path) {
        Some((a, e)) => Some(archived_source(&a, &e)),
        None => FileId::of_path(path.as_bytes()).map(Source::File),
    }
}

/// The [`Source`] of the region `e` of the archive `a`.
fn archived_source(a: &crate::archive::Archive, e: &crate::archive::Entry) -> Source {
    Source::Archived {
        archive: a.id(),
        offset: e.offset,
        size: e.size,
        base_addr: e.base_addr,
        source: e.source,
    }
}

/// spec 011 FR32: the region a read loaded under [`Policy::DATA`], for later reads of the file with
/// the same dependencies, whether its reader freed it or not (its bytes stay: spec 003 FR17): what
/// was read, the dependency regions it was read with (their addresses, in order), and what it loaded:
/// its root's and bytes' addresses, size, base address and whether mapped.
struct SharedRegion {
    read: Read,
    /// The [`IMPORT_CLOCK`] when its file was last asked, of what found it the same.
    same_at: std::sync::atomic::AtomicU64,
    /// What an import's walk took it to say, for a later import's first walk to go by ([`gone_by`]).
    summary: OnceLock<std::sync::Arc<Summary>>,
    deps: Vec<usize>,
    root: usize,
    buffer: usize,
    size: usize,
    base_addr: usize,
    is_mmap: bool,
}

/// What a read read, for a later one to ask whether the file still holds it ([`same_identity`],
/// [`same_digest`]).
#[derive(Clone)]
struct Read {
    source: Source,
    /// What the file's identity told of its later changes, asked before its bytes were read. `None`: it
    /// wasn't ([`told_if_needed`]).
    told: Option<Told>,
    /// The digest of the region's bytes, where one is taken: that tells where its identity doesn't tell all.
    digest: Option<std::sync::Arc<Digest>>,
    /// Which of the process's reads it is.
    nth: u64,
}

/// The digest of a region's bytes, by which its file is known again.
struct Digest {
    /// `None` inside: the region is not known again ([`Read::take_digest`], [`Bytes::digest`]).
    of: OnceLock<Option<[u8; 32]>>,
    /// What it's taken of when it is first asked for ([`Later`]).
    bytes: Bytes,
    /// The [`IMPORT_CLOCK`] when the last comparison that found the file's the same began; locked while one
    /// is made.
    compared: slean_base::sync::Mutex<u64>,
}

impl Digest {
    /// `of`, or, without one, that of `bytes` when it is first asked for.
    fn new(of: Option<Option<[u8; 32]>>, bytes: Bytes) -> std::sync::Arc<Digest> {
        std::sync::Arc::new(Digest {
            of: of.map(OnceLock::from).unwrap_or_default(),
            bytes,
            compared: slean_base::sync::Mutex::new(0),
        })
    }
}

/// The bytes a region's file begins with, by which the region is made: the header, and the 16 bytes after
/// it (a version 3 or 4 region's data length, the root slot), as many as the file has.
#[derive(Clone, Copy)]
struct Head {
    bytes: [u8; HEADER_SIZE + 16],
    len: usize,
}

impl Head {
    fn new(began: &[u8]) -> Head {
        let mut head = Head {
            bytes: [0; HEADER_SIZE + 16],
            len: began.len(),
        };
        head.bytes[..began.len()].copy_from_slice(began);
        head
    }
}

/// A region's bytes, that nothing has written to.
#[derive(Clone, Copy)]
struct Bytes {
    at: usize,
    size: usize,
    is_mmap: bool,
    /// Those the region was made by, read from the file.
    head: Head,
}

impl Bytes {
    /// Their digest: of what the region holds itself, not of the file read again (a mount can serve a mapping
    /// older bytes than a read). `None` when they don't begin as the file did when the region was made: its
    /// root would be another version's. A mapping's pages are given back, as after a walk ([`finish`]).
    fn digest(&self) -> Option<[u8; 32]> {
        // SAFETY: a region's bytes, which stay (spec 003 FR17).
        let bytes = unsafe { std::slice::from_raw_parts(self.at as *const u8, self.size) };
        let (first, rest) = bytes.split_at(self.head.len);
        let first = first.to_vec();
        let same = first == self.head.bytes[..self.head.len];
        let digest = same.then(|| crate::valid_cache::digest_parts(&[&first, rest]));
        #[cfg(unix)]
        if self.is_mmap {
            // SAFETY: drops only pages of the file's private mapping that nothing wrote.
            unsafe { libc::madvise(self.at as *mut _, self.size, libc::MADV_DONTNEED) };
        }
        digest
    }
}

/// The process's imports, counted as each begins (spec 044 FR22): what was asked of a file at a value of
/// it answers for every import that began by then.
pub static IMPORT_CLOCK: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

thread_local! {
    /// The [`IMPORT_CLOCK`] value of the import whose files this thread reads ([`reading_for`]); 0: it
    /// reads for none.
    static IMPORT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The files that the import's first walk leaves to be asked after it. `None`: a file is asked when it's
    /// read, as in an import's second walk.
    static LATER: std::cell::RefCell<Option<Left>> = const { std::cell::RefCell::new(None) };
}

/// The files that an import's first walk leaves to be asked after it, and the place of each region among them:
/// by its file's key and its root, for a module's `.olean.private` can have its `.olean`'s root.
#[derive(Default)]
struct Left {
    files: Vec<Later>,
    at: rustc_hash::FxHashMap<(u128, usize), usize>,
    /// Another walk has to follow, whatever files it leaves ([`going_round`]).
    again: bool,
}

/// A file whose whole bytes are read after the first walk of an import that reads it.
#[derive(Clone)]
struct Later {
    path: String,
    key: u128,
    read: Read,
    /// To compare them with those of an earlier read, whose region the walk was given; else for their digest.
    compare: bool,
}

impl Later {
    /// Asks the file whether it holds the region's bytes. The region is known by that from then on.
    fn ask(&self) -> bool {
        match self.compare {
            true => same_digest(&self.path, self.key, &self.read),
            false => self.read.take_digest().is_some(),
        }
    }
}

/// This thread reads files for the import that began at a value of the [`IMPORT_CLOCK`], while this lives.
struct ReadsFor(u64);

impl ReadsFor {
    fn new(since: u64) -> ReadsFor {
        ReadsFor(IMPORT.replace(since))
    }
}

impl Drop for ReadsFor {
    fn drop(&mut self) {
        IMPORT.set(self.0);
    }
}

/// Runs `walk`, which reads, on this thread, files for the import that began at `since` of the
/// [`IMPORT_CLOCK`]: twice where files have to be asked by their bytes (spec 011 FR32). The first walk only finds
/// which ones: they are asked after it, side by side, and what it returned is thrown away, so that the import
/// uses nothing read of a file before the file was asked. What any import's thread asked of one from `since`
/// on answers for this import too ([`SharedRegion::found_the_same`], [`same_digest`]).
pub fn reading_for<R>(since: u64, mut walk: impl FnMut() -> R) -> R {
    /// What a walk around this one left, put back when this one ends.
    struct Outer(Option<Left>);
    impl Drop for Outer {
        fn drop(&mut self) {
            LATER.set(self.0.take());
        }
    }
    let _import = ReadsFor::new(since);
    let _outer = Outer(LATER.replace((since != 0).then(Left::default)));
    let found = walk();
    let left = LATER.take().unwrap_or_default();
    if left.files.is_empty() && !left.again {
        import_ended();
        return found;
    }
    drop(found);
    slean_base::concurrency::par_for(left.files.len(), |i| {
        let _import = ReadsFor::new(since);
        left.files[i].ask();
    });
    walk()
}

/// Whether the walk that this thread makes is an import's first, for one that has come again to a module that
/// it is in the middle of: it goes no further there, and another walk follows. (What one version of a
/// module's file imports, and what is guessed of another's, can lead round where no version does.) The
/// import's own walk goes round where the files do, as stock Lean's.
pub fn going_round() -> bool {
    LATER.with_borrow_mut(|l| l.as_mut().map(|l| l.again = true).is_some())
}

impl Read {
    /// Of `source`, which told `told`, with the digest `digest` of its bytes.
    fn new(source: Source, told: Option<Told>, digest: Option<std::sync::Arc<Digest>>) -> Read {
        static READS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let nth = READS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Read {
            source,
            told,
            digest,
            nth,
        }
    }

    /// The digest of the region's bytes, taken now if it was left for later. `None`: it has none, or isn't known
    /// again: a file recorded valid whose bytes are others is read again, and walked (spec 017 FR22).
    fn take_digest(&self) -> Option<[u8; 32]> {
        let (Source::File(id), Some(digest)) = (self.source, &self.digest) else {
            return None;
        };
        *digest.of.get_or_init(|| {
            let of = digest.bytes.digest()?;
            let (_, recorded) = crate::valid_cache::recorded_digest(&id, Policy::DATA);
            recorded.is_none_or(|r| r == of).then_some(of)
        })
    }
}

/// spec 017 FR27: the summary, `made` of the region's root, of the file `path` that an import's walk has read,
/// whose region has the root `root` and whose identity doesn't tell of every change: all that a walk reads of
/// such a region's bytes, the root's own header too, it reads here. In an import's first walk ([`reading_for`]) it is
/// a guess, for a file that is asked after it: what an earlier import's walk took the region to say. Where there
/// is none, the file is asked before its region is read. (Recorded by the identity, like the others', it was
/// another version's: the environment had one version's constants, and the modules that the other imports.
/// Dec 22.)
pub fn gone_by(
    path: &str,
    root: usize,
    made: impl FnOnce(&lean_obj::Obj) -> Summary,
) -> std::sync::Arc<Summary> {
    let key = slean_olean::archive::path_key(path.as_bytes());
    let table = || shared().read().unwrap_or_else(|e| e.into_inner());
    let left = LATER.with_borrow(|l| {
        let l = l.as_ref()?;
        l.at.get(&(key, root)).map(|&i| l.files[i].clone())
    });
    if let Some(file) = left {
        let guess = {
            let t = table();
            let r = t.get(&key).filter(|r| r.root == root);
            r.and_then(|r| r.summary.get().cloned())
        };
        if let Some(guess) = guess {
            return guess;
        }
        // (one that this process reads for the first time is recorded valid)
        if file.compare && !file.ask() {
            return std::sync::Arc::new(Summary::new(false, &[]));
        }
    }
    let at = root as *mut lean_object;
    // SAFETY: a region's root, which stays (spec 003 FR17), its bytes a valid region's when it was asked.
    let summary = std::sync::Arc::new(made(unsafe { lean_obj::ffi::borrow(&at) }));
    if let Some(r) = table().get(&key).filter(|r| r.root == root) {
        let _ = r.summary.set(summary.clone());
    }
    summary
}

impl SharedRegion {
    /// Whether its file was found the same since the import began whose files this thread reads
    /// ([`reading_for`]): what one import asked answers for those that had begun (spec 044 FR22).
    fn found_the_same(&self) -> bool {
        let since = IMPORT.get();
        since != 0 && self.same_at.load(std::sync::atomic::Ordering::Acquire) >= since
    }

    /// Whether it was read with the dependency regions `deps`, in order.
    fn is_of(&self, deps: &[RegionView]) -> bool {
        self.deps.len() == deps.len() && self.deps.iter().zip(deps).all(|(a, d)| *a == d.begin)
    }

    fn loaded(&self) -> Loaded {
        Loaded {
            root: self.root as *mut lean_object,
            buffer: self.buffer as *mut u8,
            size: self.size,
            base_addr: self.base_addr,
            is_mmap: self.is_mmap,
        }
    }
}

/// The latest region of each file ([`slean_olean::archive::path_key`] of its path), read by every
/// read of an import's walk under a shared lock (a mutex, taken twice a read, was the walk's
/// contended lock: perf-daemon's cold cone profile, Dec 19).
type SharedRegions = rustc_hash::FxHashMap<u128, SharedRegion>;

fn shared() -> &'static slean_base::sync::RwLock<SharedRegions> {
    static S: OnceLock<slean_base::sync::RwLock<SharedRegions>> = OnceLock::new();
    S.get_or_init(Default::default)
}

/// How many reads a region an earlier read loaded served (spec 011 FR32).
static SHARED_READS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Whether this process is known to read the same files again and again ([`share_regions`]).
static SHARING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether the import that comes is likely this process's only one ([`expect_one_import`]).
static ONE_IMPORT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 011 FR32: this process imports again and again (the REPL, verify-batch's worker, a lake
/// worker, the session server), and calls this before its first import.
pub fn share_regions() {
    SHARING.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// spec 011 FR32: `lean` on a file (a language server's file worker too) imports the file's header, and
/// then nothing more, as a rule. What a later read needs to know a file unchanged ([`Read`]) takes
/// time at the first one, 0.2 s for all of Mathlib, or the whole files read; it is left out for that
/// import, a later one of the same files loading its own. Any other program asks from its first import
/// on: it may import again after a free, and a region of its own would then be a second copy in memory.
pub fn expect_one_import() {
    ONE_IMPORT.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// The import expected ([`expect_one_import`]) ended, unless this was its first walk, which another may
/// follow ([`reading_for`]).
pub fn import_ended() {
    if LATER.with_borrow(Option::is_none) {
        ONE_IMPORT.store(false, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Whether what a read reads may be read again.
fn again_and_again() -> bool {
    use std::sync::atomic::Ordering::Relaxed;
    SHARING.load(Relaxed) || !ONE_IMPORT.load(Relaxed)
}

/// What the identity `id` of the file `path`, about to be read as data, tells of its later changes: asked
/// where a later read needs it, or what may be recorded of the file, valid or its imports (`may_tell`:
/// [`slean_olean::archive::may_tell_all`]), isn't yet.
fn told_if_needed(
    path: &str,
    id: &FileId,
    policy: Policy,
    may_tell: impl Fn() -> bool,
) -> Option<Told> {
    let recorded = || {
        crate::valid_cache::known(id, Policy::DATA)
            && (slean_olean::summary::recorded(path.as_bytes(), id) || !may_tell())
    };
    let needed = !policy.allow_code && (again_and_again() || !recorded());
    needed.then(|| slean_olean::archive::told(path.as_bytes(), id))
}

/// Whether the region's root `root` has the count of an object in a region, 0, so that a reference to it is
/// taken and dropped without a store. (Where another version's bytes lie by now, dropping one could free it: a
/// walk is given no such region before its file is asked.)
fn uncounted(root: *mut lean_object) -> bool {
    // SAFETY: a region's root, which stays (spec 003 FR17).
    unsafe { lean_is_scalar(root) || (*root).m_rc == 0 }
}

/// Leaves the file `path`, of key `key`, to be asked after the walk that is given its region, of the root `root`,
/// which `read` read, if that is an import's first walk: whether it is.
fn leave(path: &str, key: u128, root: usize, read: &Read, compare: bool) -> bool {
    LATER.with_borrow_mut(|l| {
        let Some(l) = l else {
            return false;
        };
        l.at.insert((key, root), l.files.len());
        l.files.push(Later {
            path: path.to_owned(),
            key,
            read: read.clone(),
            compare,
        });
        true
    })
}

/// spec 011 FR32: the region an earlier read of `path` loaded, when `deps` are the regions it was
/// read with, in order, and the file, asked now, holds the bytes it held then ([`same_identity`],
/// [`same_digest`]; an import's first walk leaves the second to be asked after it: [`leave`]): nothing mapped,
/// validated or fixed up again (a second fixup of the bytes the first one fixed would corrupt them). So an
/// address in a region stands for one content for the process's life, whatever is kept by it.
fn shared_read(path: &str, key: u128, deps: &[RegionView]) -> Option<Loaded> {
    let (read, loaded, known) = {
        let t = shared().read().unwrap_or_else(|e| e.into_inner());
        let r = t.get(&key).filter(|r| r.is_of(deps))?;
        (r.read.clone(), r.loaded(), r.found_the_same())
    };
    let leave = |compare| leave(path, key, loaded.root as usize, &read, compare);
    // (the file is asked outside the table's lock)
    let same = if known {
        // (its digest isn't taken yet where another import's first walk has just read it, and left it)
        let taken = |d: &Digest| d.of.get().is_some();
        let known_by = read.digest.as_deref();
        known_by.is_none_or(|d| !taken(d) && leave(false) || read.take_digest().is_some())
    } else {
        same_identity(path, key, &read).unwrap_or_else(|| {
            uncounted(loaded.root) && leave(true) || same_digest(path, key, &read)
        })
    };
    if !same {
        return None;
    }
    SHARED_READS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    Some(loaded)
}

/// spec 011 FR32: the first of `regions`, the path and the root of each region of an import that this
/// process keeps, whose file, asked now as a read asks it, doesn't hold the bytes that it read; or of
/// whose path a later read made another region. `other` answers for the regions, by their place, that
/// no read of this process loaded from a file of their own (a part built from a pack's rows, or decoded
/// from one). `None`: the import stands.
pub fn first_changed(
    regions: &[(String, usize)],
    mut other: impl FnMut(usize) -> bool,
) -> Option<usize> {
    let mut by_digest = Vec::new();
    for (i, (path, root)) in regions.iter().enumerate() {
        let key = slean_olean::archive::path_key(path.as_bytes());
        let latest = {
            let t = shared().read().unwrap_or_else(|e| e.into_inner());
            t.get(&key)
                .map(|r| (r.read.clone(), r.root == *root, r.found_the_same()))
        };
        let same = match latest {
            None => other(i),
            Some((r, ..)) if matches!(r.source, Source::Bytes(_)) => other(i),
            Some((_, latest, true)) => latest,
            Some((r, latest, false)) => {
                latest
                    && same_identity(path, key, &r).unwrap_or_else(|| {
                        by_digest.push((i, key, r));
                        true
                    })
            }
        };
        if !same {
            return Some(i);
        }
    }
    // Side by side (all of Mathlib's take 2 s of CPU), and each check from another place on, so that those
    // of imports begun together compare different files, and find the others' done.
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static CHECKS: AtomicUsize = AtomicUsize::new(0);
    let n = by_digest.len();
    let from = CHECKS.fetch_add(1, Relaxed).wrapping_mul(0x9e37_79b9) % n.max(1);
    let (first, since) = (AtomicUsize::new(usize::MAX), IMPORT.get());
    slean_base::concurrency::par_for(n, |k| {
        let _import = ReadsFor::new(since);
        let (i, key, r) = &by_digest[(from + k) % n];
        if *i < first.load(Relaxed) && !same_digest(&regions[*i].0, *key, r) {
            first.fetch_min(*i, Relaxed);
        }
    });
    Some(first.into_inner()).filter(|i| *i != usize::MAX)
}

/// The identity of the file that the region of root `root`, of the path `path`, was read from (that of
/// the file opened, or that its archive copied), and whether that told of every later change to the file
/// before its bytes were read: only then may what is found out of them be recorded by it.
/// `Some(None)` when a later read of the path made another region: which file this one is of isn't
/// known any more. `None`: no read of this process loaded a region of it from a file of its own (a part
/// built from a pack's rows, or decoded from one).
///
/// (By the path alone, one of two imports at once was given the identity of the version that the other
/// had read since: what was found out of the old bytes was kept, and recorded, as of the new.)
pub fn identity_of(path: &str, root: usize) -> Option<Option<(FileId, bool)>> {
    let key = slean_olean::archive::path_key(path.as_bytes());
    let t = shared().read().unwrap_or_else(|e| e.into_inner());
    let r = t.get(&key)?;
    let id = match r.read.source {
        Source::File(id) | Source::Archived { source: id, .. } => id,
        Source::Bytes(_) => return None,
    };
    let tells = r.read.told == Some(Told::All);
    Some((r.root == root).then_some((id, tells)))
}

/// What stands, in another process too, for the bytes that a region of an import was read from ([`stand_for`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Known {
    /// Its file's identity, which tells of every change.
    File(FileId),
    /// Their digest, or a pack's content id.
    Bytes([u8; 32]),
}

/// spec 011 FR32: for each of `regions` (its path, its root, and the content id of the pack it was read from, if
/// it was), its path and what stands for its bytes in what is recorded of the import for other
/// processes. Of a file: its identity where that tells of every change, as it does of a file whose
/// summary was recorded ([`slean_olean::summary`]); else the digest of its bytes, taken now where it wasn't
/// yet, side by side. `None` when nothing stands for one: another version of its file was read since, or it
/// isn't of a file of its own ([`identity_of`]).
pub fn stand_for(regions: Vec<(String, usize, Option<[u8; 32]>)>) -> Option<Vec<(String, Known)>> {
    let known = slean_base::concurrency::par_map(regions.len(), |i| {
        let (path, root, pack) = &regions[i];
        if let Some(id) = pack {
            return Some(Known::Bytes(*id));
        }
        let (id, tells) = identity_of(path, *root)??;
        if tells || slean_olean::summary::tells(path.as_bytes(), &id) {
            return Some(Known::File(id));
        }
        let (read, at, size) = {
            let t = shared().read().unwrap_or_else(|e| e.into_inner());
            let r = t.get(&slean_olean::archive::path_key(path.as_bytes()))?;
            (r.root == *root).then(|| (r.read.clone(), r.buffer, r.size))?
        };
        if read.digest.is_some() {
            return read.take_digest().map(Known::Bytes);
        }
        // (the one import of a `lean`, whose regions are mapped, and not asked to be known again)
        // SAFETY: the region's bytes, which stay (spec 003 FR17).
        let bytes = unsafe { std::slice::from_raw_parts(at as *const u8, size) };
        Some(Known::Bytes(crate::valid_cache::digest(bytes)))
    });
    (regions.into_iter().zip(known))
        .map(|((path, ..), known)| Some((path, known?)))
        .collect()
}

/// spec 011 FR32: whether the file `path`, of key `key`, is what it was at the read `read`, and so holds
/// the bytes it held: `None` when its identity doesn't tell, being the same, and its bytes' digest does. A
/// read whose file neither tells of is not known again.
fn same_identity(path: &str, key: u128, read: &Read) -> Option<bool> {
    let at = IMPORT_CLOCK.load(std::sync::atomic::Ordering::Acquire);
    if source_of(path) != Some(read.source) {
        return Some(false);
    }
    if read.told != Some(Told::All) {
        return read.digest.is_none().then_some(false);
    }
    found_the_same(key, read, at);
    Some(true)
}

/// Notes that the file of key `key`, asked from `at` of the [`IMPORT_CLOCK`] on, is as the read `read` had it.
fn found_the_same(key: u128, read: &Read, at: u64) {
    let t = shared().read().unwrap_or_else(|e| e.into_inner());
    if let Some(r) = t.get(&key).filter(|r| r.read.nth == read.nth) {
        r.same_at.fetch_max(at, std::sync::atomic::Ordering::AcqRel);
    }
}

/// spec 011 FR32: whether the file `path`, of key `key`, holds the bytes it held at the read `read`: all of
/// them are read again, unless that was done since the import that asks began ([`reading_for`]), and their
/// digest is the region's.
fn same_digest(path: &str, key: u128, read: &Read) -> bool {
    use std::sync::atomic::Ordering::Acquire;
    let (Source::File(id), Some(digest)) = (read.source, &read.digest) else {
        return false;
    };
    let mut compared = digest.compared.lock().unwrap_or_else(|e| e.into_inner());
    let since = IMPORT.get();
    if since != 0 && *compared >= since {
        return true;
    }
    let at = IMPORT_CLOCK.load(Acquire);
    let told = slean_olean::archive::told(path.as_bytes(), &id);
    let of = read.take_digest();
    if of.is_none() || crate::valid_cache::digest_file(path, &id) != of {
        return false;
    }
    *compared = at;
    drop(compared);
    found_the_same(key, read, at);
    // (by its identity from now on, once that tells)
    if read.told != Some(told) {
        let mut t = shared().write().unwrap_or_else(|e| e.into_inner());
        if let Some(r) = t.get_mut(&key).filter(|r| r.read.nth == read.nth) {
            r.read.told = Some(told);
        }
    }
    true
}

/// spec 011 FR32: notes the region a read of the file of key `key`, begun at `at` of the [`IMPORT_CLOCK`],
/// loaded as data, `read` of it, with its dependencies `deps`, for later reads.
fn shared_note(key: u128, at: u64, read: Read, deps: &[RegionView], loaded: &Loaded) {
    let region = SharedRegion {
        read,
        same_at: at.into(),
        summary: OnceLock::new(),
        deps: deps.iter().map(|d| d.begin).collect(),
        root: loaded.root as usize,
        buffer: loaded.buffer as usize,
        size: loaded.size,
        base_addr: loaded.base_addr,
        is_mmap: loaded.is_mmap,
    };
    let mut t = shared().write().unwrap_or_else(|e| e.into_inner());
    t.insert(key, region);
}

/// Frees the bytes of a region refused by its read ([`finish`]), which nothing refers to.
///
/// # Safety
/// `buffer`/`size`/`is_mmap` must come from the read being refused.
unsafe fn release(buffer: *mut u8, size: usize, is_mmap: bool) {
    // SAFETY: see the caller's contract.
    unsafe {
        if is_mmap {
            slean_olean::archive::unmap_at(buffer, size);
        } else {
            libc::free(buffer as *mut libc::c_void);
        }
    }
}

/// Lean's `OLEAN_VERSION` check: v4.36.0 writes and reads version 2 (plain data) and version 3
/// (`allowClosures`). Region files and archived regions alike.
fn known_version(version: u8) -> bool {
    version == 2 || version == 3
}

/// A region's header as `lean_compacted_region_read` checks it (lean4 `src/library/module.cpp`):
/// its marker, then a version this Lean reads and this build's flags. Its version and base
/// address, or the message Lean gives, `path` naming the file.
fn region_header(path: &str, header: &[u8]) -> Result<(u8, usize), String> {
    if header.len() < HEADER_SIZE || &header[..5] != b"olean" {
        return Err(format!("failed to read file '{path}', invalid header"));
    }
    // (spec 017 FR54: a snapshot's part referring to pack-built objects, [`Reader::fix`])
    if !known_version(header[5])
        || (header[6] != crate::FLAGS
            && header[6] != crate::FLAGS | slean_olean::header::FLAG_PACK_REFS)
    {
        return Err(format!("failed to read file '{path}', incompatible header"));
    }
    let base = u64::from_le_bytes(header[80..88].try_into().unwrap());
    Ok((header[5], base as usize))
}

/// spec 017 FR54: the object row `row` of table `table` of the `dep`-th pack the bound reader was
/// given builds, by address (slean-lean's `pack_read`, during a snapshot's load): what a region
/// word [`crate::live::pack_ref`] wrote stands for.
static PACK_RESOLVE_HOOK: slean_base::sync::OnceLock<fn(u16, u8, u32) -> Result<usize, String>> =
    slean_base::sync::OnceLock::new();

/// Sets the hook a reader asks for the object a pack reference stands for ([`PACK_RESOLVE_HOOK`]).
pub fn set_pack_resolve_hook(hook: fn(u16, u8, u32) -> Result<usize, String>) {
    let _ = PACK_RESOLVE_HOOK.set(hook);
}

/// spec 017 FR54: given the data section of a region holding pack references before the reader
/// fixes its pointers, so that the rows they refer to can be built ahead (on threads) rather than
/// one by one as the fixup meets them.
static PACK_PREBUILD_HOOK: slean_base::sync::OnceLock<fn(&[u8])> =
    slean_base::sync::OnceLock::new();

/// Sets the hook a reader gives a region's data before resolving its pack references
/// ([`PACK_PREBUILD_HOOK`]).
pub fn set_pack_prebuild_hook(hook: fn(&[u8])) {
    let _ = PACK_PREBUILD_HOOK.set(hook);
}

/// Load the region file `path`, whose pointers may refer to the regions `deps`, under `policy`
/// (spec 017 FR22: [`Policy::DATA`] for every `.olean`, `.ir`, pickle and exact-index region,
/// [`Policy::SEALED`] only for a snapshot this user's slean sealed). Errors carry the exact messages of
/// Lean's C++ implementation; a region that fails validation is refused with [`REFUSED`] in its
/// message. A file this process already read as data, unchanged since and with the same `deps`, is
/// that read's region (spec 011 FR32).
///
/// # Safety
/// `deps` must describe regions that stay loaded as long as the result is used.
pub unsafe fn read_file_with(
    path: &str,
    deps: Vec<RegionView>,
    policy: Policy,
) -> Result<Loaded, String> {
    // spec 011 FR32: an unchanged file a read of this process loaded as data is that read's region
    // (snapshots with closures are read each time)
    let shareable = !policy.allow_code;
    let key = slean_olean::archive::path_key(path.as_bytes());
    let at = IMPORT_CLOCK.load(std::sync::atomic::Ordering::Acquire);
    if shareable && let Some(l) = shared_read(path, key, &deps) {
        return Ok(l);
    }
    let dep_views = deps.clone();
    // The read of the file (or its archive's entry), and what it read. `None`, but at the `last` try: the
    // file changed under it.
    let fresh = |last: bool| -> Result<Option<(Loaded, Read)>, String> {
        // An archived region maps from the directory's archive, without opening its file; its header
        // and the 16 bytes after it read from the archive file first, as a file's are (spec 017 FR26).
        if let Some((archive, e)) = crate::archive::lookup(path) {
            let mut first = [0u8; HEADER_SIZE + 16];
            let want = first.len().min(e.size as usize);
            let first = (want >= HEADER_SIZE + 8
                && archive.read_region_bytes(&e, 0, &mut first[..want]))
            .then_some(first);
            if let Some(buffer) = archive.map_anywhere(&e)
                // SAFETY: the mapping holds the region's bytes.
                && let Some(r) = unsafe { from_archive(path, buffer, &e, deps.clone(), policy, first) }
            {
                // (an archive is written once, then moved into place)
                let source = archived_source(&archive, &e);
                return r.map(|l| Some((l, Read::new(source, Some(Told::All), None))));
            }
        }
        #[cfg(unix)]
        let (file_id, told, size, version, base_addr, buffer, is_mmap, head, began) = {
            let cpath = CString::new(path)
                .map_err(|_| format!("failed to open file '{path}': invalid path"))?;
            // SAFETY: a valid C string.
            let fd = unsafe { libc::open(cpath.as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC) };
            if fd < 0 {
                return Err(format!("failed to open file '{path}': {}", strerror()));
            }
            let fd = Fd(fd);
            // SAFETY: `st` is written by fstat.
            let mut st: libc::stat = unsafe { std::mem::zeroed() };
            if unsafe { libc::fstat(fd.0, &mut st) } == -1 {
                return Err(format!("failed to stat file '{path}': {}", strerror()));
            }
            let file_id = FileId::of_stat(&st);
            // (before its bytes are read)
            let may_tell = || slean_olean::archive::may_tell_all(fd.0, st.st_uid);
            let told = told_if_needed(path, &file_id, policy, may_tell);
            let size = st.st_size as usize;
            // The header, and the 16 bytes after it (a version 3 or 4 region's data length, the root
            // slot): read from the file, not through the mapping, so that loading a region touches none
            // of its pages (each first touch maps the 64 KiB around it: 2 GB of `import Mathlib`'s
            // resident memory was the first page of each of its 44,000 region files).
            let mut header = [0u8; HEADER_SIZE + 16];
            let n = readn(fd.0, &mut header);
            if n < 0 {
                return Err(format!("failed to read file '{path}': {}", strerror()));
            }
            let (version, base_addr) =
                region_header(path, &header[..(n as usize).min(HEADER_SIZE)])?;
            // A region file shorter than that (a module's 96-byte `.olean.server` or `.olean.private`:
            // the root slot alone) gives the bytes it has, the rest zero ([`finish`] reads only those
            // inside the file).
            let head: Option<[u8; 16]> = (n as usize >= HEADER_SIZE + 8)
                .then(|| header[HEADER_SIZE..].try_into().expect("16 bytes"));
            let began = Head::new(&header[..(n as usize).min(size)]);

            // Map copy-on-write at the base address (slean-olean's mapping, as an archive's regions); the
            // fixup walk may write into the mapping.
            let mut buffer = slean_olean::archive::map_at(fd.0, 0, size, base_addr as u64, false)
                .unwrap_or(std::ptr::null_mut());
            let is_mmap = !buffer.is_null();
            if buffer.is_null() {
                // SAFETY: a heap buffer of `size` bytes, filled from the file.
                unsafe {
                    buffer = libc::malloc(size.max(1)) as *mut u8;
                    if buffer.is_null() {
                        return Err(format!("failed to read file '{path}'"));
                    }
                    libc::lseek(fd.0, 0, libc::SEEK_SET);
                    let r = readn(fd.0, std::slice::from_raw_parts_mut(buffer, size));
                    if r < 0 || r as usize != size {
                        libc::free(buffer as *mut libc::c_void);
                        return Err(format!("failed to read file '{path}'"));
                    }
                }
            }
            (
                file_id, told, size, version, base_addr, buffer, is_mmap, head, began,
            )
        };
        #[cfg(windows)]
        let (file_id, told, size, version, base_addr, buffer, is_mmap, head, began) = {
            use std::io::{Read, Seek, SeekFrom};
            use std::os::windows::io::AsRawHandle;
            let mut file = std::fs::File::open(path)
                .map_err(|e| format!("failed to open file '{path}': {e}"))?;
            let meta = file
                .metadata()
                .map_err(|e| format!("failed to stat file '{path}': {e}"))?;
            let file_id = FileId::of_metadata(&meta);
            let told = told_if_needed(path, &file_id, policy, || false);
            let size = meta.len() as usize;
            let mut header = [0u8; HEADER_SIZE];
            let mut n = 0usize;
            while n < HEADER_SIZE {
                let r = file
                    .read(&mut header[n..])
                    .map_err(|e| format!("failed to read file '{path}': {e}"))?;
                if r == 0 {
                    break;
                }
                n += r;
            }
            let (version, base_addr) = region_header(path, &header[..n])?;
            let began = Head::new(&header[..n.min(size)]);
            let mut buffer = slean_olean::archive::map_at(
                file.as_raw_handle() as isize,
                0,
                size,
                base_addr as u64,
                false,
            )
            .unwrap_or(std::ptr::null_mut());
            let is_mmap = !buffer.is_null();
            if buffer.is_null() {
                // SAFETY: allocates a `size`-byte buffer via `libc::malloc`, filled from `file`.
                unsafe {
                    buffer = libc::malloc(size.max(1)) as *mut u8;
                    if buffer.is_null() {
                        return Err(format!("failed to read file '{path}'"));
                    }
                    let ok = file.seek(SeekFrom::Start(0)).is_ok()
                        && file
                            .read_exact(std::slice::from_raw_parts_mut(buffer, size))
                            .is_ok();
                    if !ok {
                        libc::free(buffer as *mut libc::c_void);
                        return Err(format!("failed to read file '{path}'"));
                    }
                }
            }
            (
                file_id,
                told,
                size,
                version,
                base_addr,
                buffer,
                is_mmap,
                None::<[u8; 16]>,
                began,
            )
        };
        // What will tell else, its digest: of any file that may be read again ([`again_and_again`]), or that
        // had to be copied. It's of the region's own bytes, whatever the file holds by then, and taken before
        // anything is read of them that an import uses: a mapping can show newer ones later, never older ones.
        let tells_all = told == Some(Told::All);
        let wanted = shareable && !tells_all && (!is_mmap || again_and_again());
        let at_base = is_mmap && deps.iter().all(|d| d.begin == d.base_addr);
        // (in an import's first walk, that of a file the process reads for the first time, recorded valid, is
        // taken after the walk, before the second one reads any of the region)
        let later = wanted
            && at_base
            && LATER.with_borrow(Option::is_some)
            && told != Some(Told::None)
            && crate::valid_cache::known(&file_id, Policy::DATA)
            && !shared()
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .contains_key(&key);
        let bytes = Bytes {
            at: buffer as usize,
            size,
            is_mmap,
            head: began,
        };
        let digest = (wanted && !later).then(|| bytes.digest());
        if digest == Some(None) && !last {
            // SAFETY: nothing refers to the bytes yet.
            unsafe { release(buffer, size, is_mmap) };
            return Ok(None);
        }
        let digested = wanted.then(|| Digest::new(digest, bytes));
        let read = Read::new(Source::File(file_id), told, digested);
        // (at the last try, one that changed under each read is known by no identity: it's walked, spec 017
        // FR22, and nothing is recorded of it)
        let id = (digest != Some(None)).then_some(file_id);
        let lasting = told != Some(Told::None);
        // SAFETY: the buffer holds the file's `size` bytes.
        unsafe {
            finish(
                path,
                buffer,
                size,
                is_mmap,
                version,
                base_addr,
                deps.clone(),
                policy,
                id,
                head,
                digest.flatten(),
                lasting,
            )
        }
        .map(|l| {
            if later {
                leave(path, key, l.root as usize, &read, false);
            }
            Some((l, read))
        })
    };
    let mut tries = 1..;
    let (loaded, read) = loop {
        if let Some(read) = fresh(tries.next() == Some(8))? {
            break read;
        }
    };
    if shareable {
        shared_note(key, at, read, &dep_views, &loaded);
    }
    Ok(loaded)
}

/// spec 017 FR44: a region given as its file's bytes (a part of a `.slean`, decoded in memory),
/// loaded as [`read_file_with`] loads a file: at its base address in a fresh anonymous mapping when
/// that address is free, else in a heap buffer that the fixup walk relocates, and validated (spec
/// 017 FR22) under `policy`, with `path` naming it in messages. Nothing is read from or written to
/// the disk. The same bytes read again as data under the same name are the same region (spec 011
/// FR32).
///
/// # Safety
/// `deps` must describe regions that stay loaded as long as the result is used.
pub unsafe fn read_bytes_with(
    path: &str,
    bytes: &[u8],
    deps: Vec<RegionView>,
    policy: Policy,
) -> Result<Loaded, String> {
    let source = (!policy.allow_code).then(|| Source::Bytes(crate::valid_cache::digest(bytes)));
    let key = slean_olean::archive::path_key(path.as_bytes());
    if let Some(source) = source {
        let t = shared().read().unwrap_or_else(|e| e.into_inner());
        if let Some(r) = t
            .get(&key)
            .filter(|r| r.read.source == source && r.is_of(&deps))
        {
            SHARED_READS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return Ok(r.loaded());
        }
    }
    let dep_views = deps.clone();
    let (version, base_addr) = region_header(path, bytes)?;
    let size = bytes.len();
    // A fresh private anonymous mapping at the base address (slean-olean's), else a heap buffer.
    let mut buffer = slean_olean::archive::map_at(-1, 0, size, base_addr as u64, false)
        .unwrap_or(std::ptr::null_mut());
    let is_mmap = !buffer.is_null();
    // SAFETY: the mapping or a heap buffer of `size` bytes, filled with `bytes` before anything
    // reads it, then owned by `finish` (released on its failure).
    unsafe {
        if buffer.is_null() {
            buffer = libc::malloc(size.max(1)) as *mut u8;
            if buffer.is_null() {
                return Err(format!("failed to read file '{path}'"));
            }
        }
        std::ptr::copy_nonoverlapping(bytes.as_ptr(), buffer, size);
        let loaded = finish(
            path, buffer, size, is_mmap, version, base_addr, deps, policy, None, None, None, false,
        )?;
        if let Some(source) = source {
            let read = Read::new(source, Some(Told::All), None);
            shared_note(key, 0, read, &dep_views, &loaded);
        }
        Ok(loaded)
    }
}

/// A region from an archive (see [`crate::archive`]), mapped at its base address: the header
/// checks of a file, then the same processing. `None` when the mapped bytes are not the region
/// the entry describes (the caller reads the file instead).
///
/// # Safety
/// `buffer` is the start of the archive entry `e`'s `e.size` bytes, mapped at the entry's base
/// address for the process's life; `deps` are the regions the module's earlier parts were read
/// into.
unsafe fn from_archive(
    path: &str,
    buffer: *mut u8,
    e: &crate::archive::Entry,
    deps: Vec<RegionView>,
    policy: Policy,
    first: Option<[u8; HEADER_SIZE + 16]>,
) -> Option<Result<Loaded, String>> {
    // SAFETY: the function's contract.
    unsafe {
        let size = e.size as usize;
        // The header read from the archive file when it was (the mapping's pages untouched).
        let header = match &first {
            Some(f) => &f[..HEADER_SIZE],
            None => std::slice::from_raw_parts(buffer, size.min(HEADER_SIZE)),
        };
        let ok = region_header(path, header).is_ok_and(|(_, base)| base as u64 == e.base_addr);
        if !ok {
            slean_olean::archive::unmap_at(buffer, size);
            return None;
        }
        crate::archive::note_hit();
        let version = header[5];
        Some(finish(
            path,
            buffer,
            size,
            true,
            version,
            e.base_addr as usize,
            deps,
            policy,
            Some(e.source),
            first.map(|f| f[HEADER_SIZE..].try_into().expect("16 bytes")),
            None,
            true,
        ))
    }
}

/// spec 017 FR22: whether the region files `parts` validate as Lean's reader would read them (a
/// module's `.olean` then its `.olean.server` and `.olean.private`, or its `.ir.sig` then `.ir`:
/// each with the earlier ones as dependency regions), reading them from disk without mapping
/// them. A part recorded before ([`crate::valid_cache`]) is not walked unless a later one needs
/// its object starts; the parts that validate are recorded. Lake counts a module whose files do
/// not validate as unbuilt, and rebuilds it from its source.
pub fn parts_validate(parts: &[&str]) -> Result<(), String> {
    let ids: Vec<Option<FileId>> = parts
        .iter()
        .map(|p| FileId::of_path(p.as_bytes()))
        .collect();
    if ids.iter().all(|i| {
        i.as_ref()
            .is_some_and(|i| crate::valid_cache::known(i, Policy::DATA))
    }) {
        return Ok(());
    }
    // (data section base, size, object starts) of the parts read so far.
    let mut deps: Vec<(u64, u64, std::sync::Arc<Starts>)> = Vec::new();
    for path in parts {
        let read = || {
            use std::io::Read as _;
            let mut file = std::fs::File::open(path)?;
            let id = FileId::of_metadata(&file.metadata()?);
            let told = slean_olean::archive::told(path.as_bytes(), &id);
            let mut bytes = Vec::with_capacity(id.size as usize);
            file.read_to_end(&mut bytes)?;
            Ok(((told != Told::None).then_some(id), bytes))
        };
        let (id, bytes) =
            read().map_err(|e: std::io::Error| format!("failed to read '{path}': {e}"))?;
        if bytes.len() < HEADER_SIZE || &bytes[..5] != b"olean" || bytes[6] != crate::FLAGS {
            return Err(format!("failed to read file '{path}', invalid header"));
        }
        let version = bytes[5];
        let data = if known_version(version) {
            data_section(&bytes, version)
        } else {
            Err(format!(
                "a version {version} region this Lean does not read"
            ))
        }
        .map_err(|r| format!("failed to read '{path}': {REFUSED}: {r}"))?;
        let base = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) + data.start as u64;
        let views: Vec<Dep> = deps
            .iter()
            .map(|(b, s, st)| Dep {
                base: *b,
                size: *s,
                starts: Some(st.clone()),
            })
            .collect();
        let starts = validate(&bytes[data.clone()], base, &views, Policy::DATA)
            .map_err(|r| format!("failed to read '{path}': {REFUSED}: {r}"))?;
        if let Some(i) = &id {
            // With the digest of the bytes walked, as `finish` records a file it walks (spec 011
            // FR27): an import key then finds it recorded instead of reading the file again. A
            // cold `import Mathlib` read each region file three times, here, mapped by the import,
            // and for its key (olean/db, Dec 17).
            let d = match crate::valid_cache::known_bytes(i, Policy::DATA, &bytes) {
                crate::valid_cache::Seen::Known => crate::valid_cache::NO_DIGEST,
                _ => crate::valid_cache::digest(&bytes),
            };
            crate::valid_cache::note(i, Policy::DATA, &d);
        }
        deps.push((base, data.len() as u64, std::sync::Arc::new(starts)));
    }
    Ok(())
}

/// The data section of a region file's `bytes` in format `version`, as Lake's check reads it: from
/// the header on in format 2 (up to v4.36); in format 4 (v4.37, spec 036 FR3) its length-prefixed
/// data, whose closure table must be empty (a data region holds no code: spec 017 FR22). Its range
/// in `bytes`, or why the file has none.
fn data_section(bytes: &[u8], version: u8) -> Result<std::ops::Range<usize>, String> {
    match version {
        2 => Ok(HEADER_SIZE..bytes.len()),
        4 => {
            let word = |o: usize, n: usize| bytes.get(o..o + n);
            let size = word(HEADER_SIZE, 8)
                .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                .ok_or("a truncated version 4 header")?;
            let start = HEADER_SIZE + 8;
            let end = usize::try_from(size)
                .ok()
                .and_then(|s| start.checked_add(s))
                .filter(|&e| e <= bytes.len())
                .ok_or("a data size past the end of the file")?;
            let closures = word(end, 4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
                .ok_or("a truncated closure table")?;
            if closures != 0 {
                return Err(format!(
                    "a version 4 region with {closures} closures outside a snapshot slean sealed"
                ));
            }
            Ok(start..end)
        }
        v => Err(format!(
            "a version {v} region outside a snapshot slean sealed"
        )),
    }
}

/// spec 017 FR22: the marker in the message of a region refused by validation (Lake rebuilds the
/// module from its source when its `.olean` carries it).
pub const REFUSED: &str = "refused (spec 017 FR22)";

/// A validated region, for the regions read later with it as a dependency: where
/// its data section was written, its size, and its object starts (`None`: vouched for by its
/// reader without a walk).
#[derive(Clone)]
struct Validated {
    data_base: u64,
    data_size: u64,
    /// Where the data section's bytes are in memory.
    data_at: usize,
    /// The policy it was read under.
    policy: Policy,
    starts: StartsOf,
}

/// What a validated region tells the regions read later with it as a dependency.
#[derive(Clone)]
enum StartsOf {
    /// Its object starts, from its walk.
    Walked(std::sync::Arc<Starts>),
    /// Validated in an earlier process (by file identity, [`crate::valid_cache`]): its starts are
    /// computed when a dependent region first needs them.
    Cached,
    /// Vouched for without a walk (a snapshot this user's slean sealed, unchanged since): a
    /// pointer into it is only checked to be aligned and inside it.
    Vouched,
}

/// The last dependency list views were built for ([`dep_views`]): its regions (by where their
/// bytes are) and the views.
type DepCache = Option<(Vec<usize>, std::sync::Arc<Vec<Dep>>)>;

fn dep_cache() -> &'static slean_base::sync::Mutex<DepCache> {
    static C: OnceLock<slean_base::sync::Mutex<DepCache>> = OnceLock::new();
    C.get_or_init(Default::default)
}

static DEP_VIEWS_BUILT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// How many times dependency views were built rather than reused ([`dep_views`]).
pub fn dep_views_built() -> u64 {
    DEP_VIEWS_BUILT.load(std::sync::atomic::Ordering::Relaxed)
}

/// The dependency views of the regions `deps`, sorted by base, for validating a region read with
/// them: each one's data section and object starts (walked on demand for one validated in an
/// earlier process). Kept for the last list asked for: an import reads every part, and
/// kernel-perf's library-search slices 11,000 regions, with the same `header.regions()` (spec 017
/// FR22). A dependency that was not validated is refused.
fn dep_views(deps: &[RegionView]) -> Result<std::sync::Arc<Vec<Dep>>, String> {
    let cache = dep_cache();
    if let Some((k, v)) = cache.lock().unwrap().as_ref()
        && k.len() == deps.len()
        && k.iter().zip(deps).all(|(a, d)| *a == d.begin)
    {
        return Ok(v.clone());
    }
    let records: Vec<Option<Validated>> = {
        let v = validated().lock().unwrap();
        deps.iter().map(|d| v.get(&d.begin).cloned()).collect()
    };
    let mut views = Vec::with_capacity(deps.len());
    for (d, rec) in deps.iter().zip(records) {
        let Some(r) = rec else {
            return Err(format!(
                "a dependency region at {:#x} that was not validated",
                d.base_addr
            ));
        };
        let starts = starts_of(d.begin, &r).map_err(|e| format!("a dependency region: {e}"))?;
        views.push(Dep {
            base: r.data_base,
            size: r.data_size,
            starts,
        });
    }
    views.sort_by_key(|d| d.base);
    let views = std::sync::Arc::new(views);
    DEP_VIEWS_BUILT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    *cache.lock().unwrap() = Some((deps.iter().map(|d| d.begin).collect(), views.clone()));
    Ok(views)
}

/// The object starts of the validated region `r`, computed (and kept) on first need for a region
/// validated in an earlier process.
fn starts_of(key: usize, r: &Validated) -> Result<Option<std::sync::Arc<Starts>>, String> {
    match &r.starts {
        StartsOf::Walked(s) => Ok(Some(s.clone())),
        StartsOf::Vouched => Ok(None),
        StartsOf::Cached => {
            // SAFETY: a validated region's bytes stay for the process's life; the walk reads its
            // headers and sizes, which relocation never writes.
            let data =
                unsafe { std::slice::from_raw_parts(r.data_at as *const u8, r.data_size as usize) };
            let s = std::sync::Arc::new(
                object_starts(data, r.data_base, r.policy).map_err(|e| e.to_string())?,
            );
            if let Some(v) = validated().lock().unwrap().get_mut(&key) {
                v.starts = StartsOf::Walked(s.clone());
            }
            Ok(Some(s))
        }
    }
}

/// The validated regions, by where their bytes are (`RegionView::begin`), which stay.
fn validated() -> &'static slean_base::sync::Mutex<rustc_hash::FxHashMap<usize, Validated>> {
    static V: OnceLock<slean_base::sync::Mutex<rustc_hash::FxHashMap<usize, Validated>>> =
        OnceLock::new();
    V.get_or_init(Default::default)
}

/// The processing common to a region read from its file and from an archive: validation (spec
/// 017 FR22), the v3 closure and library tables, then the pointer fixup (`region_reader`). `head`:
/// the 16 bytes after the header, read from the file, which the region's pages need not be touched
/// for. `digest`: its bytes', when its identity may be that of other bytes too. `lasting`: whether it
/// tells of any later change, by this machine's clock: the file, found valid, is recorded so by it
/// for other processes (spec 017 FR22).
#[allow(clippy::too_many_arguments)]
unsafe fn finish(
    path: &str,
    buffer: *mut u8,
    size: usize,
    is_mmap: bool,
    version: u8,
    base_addr: usize,
    deps: Vec<RegionView>,
    policy: Policy,
    id: Option<FileId>,
    head: Option<[u8; 16]>,
    digest: Option<[u8; 32]>,
    lasting: bool,
) -> Result<Loaded, String> {
    let fail = |m: String| -> Result<Loaded, String> {
        // SAFETY: the buffer was set up above and nothing refers to it yet.
        unsafe { release(buffer, size, is_mmap) };
        Err(format!("failed to read '{path}': {m}"))
    };
    // SAFETY: `buffer` holds `size` bytes.
    let bytes = unsafe { std::slice::from_raw_parts(buffer, size) };
    let mut data_off = HEADER_SIZE;
    let mut data_sz = size - HEADER_SIZE;
    // The closure table (8-byte offsets), read in place: one entry per closure.
    let mut closure_table: &[u8] = &[];
    let mut lib_relocs: Vec<(usize, isize)> = Vec::new();
    let mut policy = policy;
    // Versions 3 and 4 hold the data length-prefixed, then the closure and library tables (spec 036 FR3).
    if version >= 3 {
        let u32_at = |o: usize| {
            bytes
                .get(o..o + 4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        };
        let u64_at = |o: usize| {
            head.filter(|_| (HEADER_SIZE..=HEADER_SIZE + 8).contains(&o) && o + 8 <= size)
                .map(|h| {
                    u64::from_le_bytes(h[o - HEADER_SIZE..o - HEADER_SIZE + 8].try_into().unwrap())
                })
                .or_else(|| {
                    bytes
                        .get(o..o + 8)
                        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                })
        };
        let Some(ds) = u64_at(HEADER_SIZE) else {
            return fail(format!("truncated v{version} header"));
        };
        data_off = HEADER_SIZE + 8;
        // spec 017 FR22: the data's length, the file's word, ends inside the file before anything
        // after the data is read (a length that wrapped `data_off + data_sz` read the tables from
        // the header)
        let Some(end) = usize::try_from(ds)
            .ok()
            .and_then(|ds| data_off.checked_add(ds))
            .filter(|&e| e <= size)
        else {
            return fail("data section out of bounds".into());
        };
        data_sz = end - data_off;
        let mut p = end;
        let Some(nc) = u32_at(p) else {
            return fail("truncated closure table".into());
        };
        p += 4;
        // A version-3 region, or a version-4 region carrying closures (`nc > 0`), holds code
        // pointers: only a snapshot this user's slean saved (Lean's `--incr-save`, sealed when
        // written) and unchanged since is read with them, as its own (spec 017 FR22, spec 036
        // FR3). Any other is refused before its tables are read: the libraries they name are
        // loaded below.
        if (version == 3 || nc > 0) && !policy.allow_code {
            if !id
                .as_ref()
                .is_some_and(|i| crate::valid_cache::snapshot_sealed(path, i))
            {
                return fail(format!(
                    "{REFUSED}: a version {version} region (closures) that this user's slean did not save"
                ));
            }
            policy = Policy::SEALED;
        }
        if nc > 0 {
            let len = 8 * nc as usize;
            let Some(t) = p.checked_add(len).and_then(|e| bytes.get(p..e)) else {
                return fail("truncated closure table".into());
            };
            closure_table = t;
            p += len;
            let Some(nl) = u32_at(p) else {
                return fail("truncated library table".into());
            };
            p += 4;
            let mut table: Vec<(u64, String, Option<String>)> = Vec::new();
            for _ in 0..nl {
                let (Some(old), Some(len)) = (u64_at(p), u32_at(p + 8)) else {
                    return fail("truncated library table".into());
                };
                p += 12;
                let Some(id) = bytes.get(p..p + len as usize) else {
                    return fail("truncated library table".into());
                };
                let id = String::from_utf8_lossy(id).into_owned();
                p += len as usize;
                let (path, identity) = crate::libs::split_library_id(&id);
                table.push((old, path.to_string(), identity.map(str::to_string)));
            }
            // spec 043 FR10: a library linked again since the save refuses the region (its code
            // moved by the base address alone would land elsewhere), before anything is loaded.
            for (_, path, identity) in &table {
                if let Some(identity) = identity
                    && crate::libs::library_identity(path).as_deref() != Some(identity.as_str())
                {
                    return fail(if path.is_empty() {
                        "saved by another build of slean (its code is elsewhere)".to_string()
                    } else {
                        format!("library changed since the region was saved: '{path}'")
                    });
                }
            }
            // The ones this process has not loaded: the packages' ahead-of-time libraries load as
            // for an import of their modules (`externs::set_region_library_hook`).
            let mut current = loaded_libs();
            let missing: Vec<&std::path::Path> = table
                .iter()
                .filter(|(_, path, _)| !current.iter().any(|l| l.id == *path))
                .map(|(_, path, _)| std::path::Path::new(path.as_str()))
                .collect();
            if !missing.is_empty()
                && let Some(hook) = crate::externs::region_library_hook()
            {
                hook(&missing);
                current = loaded_libs();
            }
            for (old, path, _) in &table {
                let Some(lib) = current.iter().find(|l| l.id == *path) else {
                    return fail(format!(
                        "library required for closure relocation is not loaded in this process: '{path}'"
                    ));
                };
                lib_relocs.push((*old as usize, lib.base_addr as isize - *old as isize));
            }
            lib_relocs.sort();
        }
    }
    // spec 017 FR54: a snapshot's references to pack-built objects (only in a region this user's
    // slean sealed: its writer's), refused in any other before it is walked.
    let pack_refs = bytes[6] & slean_olean::header::FLAG_PACK_REFS != 0;
    if pack_refs && !policy.allow_code {
        return fail("pack row references in a region slean did not seal".into());
    }
    // spec 017 FR22: the data's addresses, from the header's base address, are addresses (a base
    // the data's end would wrap past is no region's)
    let Some(data_base) = base_addr
        .checked_add(data_off)
        .filter(|b| b.checked_add(data_sz).is_some())
    else {
        return fail("base address out of range".into());
    };
    // spec 017 FR22: every object and pointer checked before any is read through, whether or not
    // the region is at its base address.
    let data_base = data_base as u64;
    // A file validated in an earlier process (unchanged since: its identity is the same) is not
    // walked again, and needs nothing of its dependencies.
    // One whose change time alone moved (a hard link made or removed) and whose bytes have the
    // digest recorded with it is not walked either. One whose identity does not tell its bytes is
    // known by their digest alone.
    let check = || match &id {
        Some(i) if digest.is_some() && !policy.allow_code => {
            match crate::valid_cache::recorded_digest(i, Policy::DATA) == (true, digest) {
                true => crate::valid_cache::Seen::Known,
                false => crate::valid_cache::Seen::New,
            }
        }
        Some(i) if !policy.allow_code => {
            crate::valid_cache::known_file(i, Policy::DATA, path, bytes, lasting)
        }
        _ => crate::valid_cache::Seen::New,
    };
    let mut seen = check();
    // spec 017 FR28: a file a worker is validating ahead is waited for rather than walked twice.
    if seen != crate::valid_cache::Seen::Known
        && !policy.allow_code
        && slean_olean::prevalidate::before_walk(path)
    {
        seen = check();
    }
    let cached = seen == crate::valid_cache::Seen::Known;
    let starts = if policy.allow_code {
        // A sealed snapshot (spec 017 FR22): its seal vouches for its bytes, and no region is read
        // with a snapshot as a dependency.
        StartsOf::Vouched
    } else if cached {
        StartsOf::Cached
    } else {
        let views = match dep_views(&deps) {
            Ok(v) => v,
            Err(e) => return fail(format!("{REFUSED}: {e}")),
        };
        match validate(
            &bytes[data_off..data_off + data_sz],
            data_base,
            &views,
            policy,
        ) {
            Ok(s) => StartsOf::Walked(std::sync::Arc::new(s)),
            Err(r) => return fail(format!("{REFUSED}: {r}")),
        }
    };
    // Recorded once walked, with the digest of the bytes (taken before the reader relocates them, a
    // region mapped away from its base address): its next move of change time is checked by them
    // (spec 017 FR22). A first walk hashes the bytes it just
    // walked (resident); a file whose change time moved, through the page cache when mapped.
    let walked = (!cached && policy == Policy::DATA && id.is_some()).then(|| {
        if let Some(d) = digest {
            d
        } else if seen == crate::valid_cache::Seen::Moved {
            id.as_ref()
                .filter(|_| is_mmap)
                .and_then(|i| crate::valid_cache::digest_file(path, i))
                .unwrap_or_else(|| crate::valid_cache::digest(bytes))
        } else {
            crate::valid_cache::digest(bytes)
        }
    });
    let mut r = Reader {
        size: data_sz,
        // SAFETY: in bounds (checked above).
        begin: unsafe { buffer.add(data_off) },
        base: data_base as usize,
        deps,
        pack_refs,
        // The root slot, the data section's first word, as read from the file.
        root: head
            .filter(|_| data_off + 8 <= (HEADER_SIZE + 16).min(size) && data_sz >= 8)
            .map(|h| {
                let o = data_off - HEADER_SIZE;
                u64::from_le_bytes(h[o..o + 8].try_into().unwrap()) as usize
            }),
    };
    // Counted for `SLEAN_LOG=region-stats` ([`read_counts`]): whether it and its dependencies sit at
    // their base addresses (else the reader fixes its every pointer; a snapshot's closures moved
    // with their library are fixed through its offset table alone), and how it was vouched for.
    let at_base =
        r.begin as usize == r.base && r.deps.iter().all(|d| d.begin == d.base_addr) && !r.pack_refs;
    note_read(at_base, matches!(starts, StartsOf::Walked(_)));
    // A region file walked here, mapped from its file at its base address with each dependency at
    // its own (the reader's fast path: nothing in it is written), gives back the pages the walk
    // touched: the walk reads every one, Lean only those it needs, which fault in again from the
    // page cache (a cold import counted every region of its closure in its resident memory).
    let release_pages = is_mmap
        && id.is_some()
        && matches!(starts, StartsOf::Walked(_))
        && at_base
        && lib_relocs.iter().all(|l| l.1 == 0);
    // SAFETY: the reader stays inside the data section; `madvise` drops only pages of the file's
    // private mapping that nothing wrote (`release_pages`), which read the file again when touched.
    match unsafe {
        let root = r.read(&lib_relocs, closure_table);
        if release_pages && root.is_ok() {
            #[cfg(unix)]
            libc::madvise(buffer.cast(), size, libc::MADV_DONTNEED);
        }
        root
    } {
        Ok(root) => {
            validated().lock().unwrap().insert(
                buffer as usize,
                Validated {
                    data_base,
                    data_size: data_sz as u64,
                    data_at: buffer as usize + data_off,
                    policy,
                    starts,
                },
            );
            if let (Some(d), Some(i), true) = (&walked, &id, lasting) {
                crate::valid_cache::note(i, policy, d);
            }
            // spec 017 FR27: an IR file at its base address, found by its arrays' addresses
            // (slean-ir's declaration lookups).
            if let Some(i) = id
                && at_base
                && (path.ends_with(".ir") || path.ends_with(".ir.sig"))
            {
                slean_olean::archive::note_ir_region(buffer as usize, size, path.as_bytes(), i);
            }
            Ok(Loaded {
                root,
                buffer,
                size,
                base_addr,
                is_mmap,
            })
        }
        Err(m) => fail(m),
    }
}

/// Regions this process read: all of them, those away from their base address (or with a
/// dependency away from its), whose every pointer the reader fixed, and those walked to validate
/// them (spec 017 FR22), the others vouched for by the record of validated files or by their reader.
static READS: [std::sync::atomic::AtomicU64; 3] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 3];

fn note_read(at_base: bool, walked: bool) {
    use std::sync::atomic::Ordering::Relaxed;
    READS[0].fetch_add(1, Relaxed);
    if !at_base {
        READS[1].fetch_add(1, Relaxed);
    }
    if walked {
        READS[2].fetch_add(1, Relaxed);
        // spec 017 FR28: a cold import; the import walk validates the files it discovers ahead.
        slean_olean::prevalidate::set_validator(parts_validate);
        slean_olean::prevalidate::note_walk();
    }
}

/// What this process's region reads were (spec 017 FR47's `SLEAN_LOG=region-stats`): how many
/// regions it read, how many of them it relocated (mapped or read away from their base address),
/// how many it walked to validate, and how many reads a region an earlier read loaded served
/// (spec 011 FR32, counted apart from the others).
pub fn read_counts() -> (u64, u64, u64, u64) {
    use std::sync::atomic::Ordering::Relaxed;
    (
        READS[0].load(Relaxed),
        READS[1].load(Relaxed),
        READS[2].load(Relaxed),
        SHARED_READS.load(Relaxed),
    )
}

/// `region_reader` over one data section.
struct Reader {
    size: usize,
    begin: *mut u8,
    base: usize,
    deps: Vec<RegionView>,
    /// spec 017 FR54: it refers to pack-built objects ([`PACK_RESOLVE_HOOK`]): every pointer is
    /// fixed, whatever the addresses.
    pack_refs: bool,
    /// The root slot's value, when it was read from the file (the fast path then reads nothing
    /// through the region's pages).
    root: Option<usize>,
}

impl Reader {
    fn fix(&self, o: *mut lean_object) -> Result<*mut lean_object, String> {
        if lean_is_scalar(o) {
            return Ok(o);
        }
        let a = o as usize;
        if a >= self.base && a < self.base + self.size {
            return Ok(self.begin.wrapping_add(a - self.base) as *mut lean_object);
        }
        let i = self.deps.partition_point(|d| d.base_addr <= a);
        if let Some(d) = i.checked_sub(1).map(|i| &self.deps[i])
            && a < d.base_addr + d.size
        {
            return Ok((d.begin + (a - d.base_addr)) as *mut lean_object);
        }
        if self.pack_refs
            && let Some((dep, table, row)) = crate::live::pack_ref_parts(a as u64)
        {
            let Some(resolve) = PACK_RESOLVE_HOOK.get() else {
                return Err(format!(
                    "pointer {a:#x} is a pack row reference, and no pack resolves it"
                ));
            };
            return resolve(dep, table, row).map(|p| p as *mut lean_object);
        }
        Err(format!(
            "pointer {a:#x} is outside the region and its dependencies"
        ))
    }

    unsafe fn read(
        &mut self,
        lib_relocs: &[(usize, isize)],
        closure_table: &[u8],
    ) -> Result<*mut lean_object, String> {
        if self.size == 0 {
            return Ok(std::ptr::null_mut());
        }
        // Closure code pointers first, through the offset table.
        if lib_relocs.iter().any(|r| r.1 != 0) {
            // The shift of the library holding the code address `a` of the saving process.
            let shift = |a: usize| {
                let i = lib_relocs.partition_point(|r| r.0 <= a);
                (i > 0).then(|| lib_relocs[i - 1].1).filter(|&d| d != 0)
            };
            for c in closure_table.chunks_exact(8) {
                let off = u64::from_le_bytes(c.try_into().unwrap()) as usize;
                if off.checked_add(8).is_none_or(|e| e > self.size) {
                    return Err("closure offset out of bounds".into());
                }
                // SAFETY: in bounds (checked above).
                unsafe {
                    let field = self.begin.add(off) as *mut usize;
                    let f = field.read_unaligned();
                    let Some(d) = shift(f) else { continue };
                    let fun = (f as isize + d) as usize;
                    field.write_unaligned(fun);
                    // spec 017 FR22: a zero-sized Rust closure's Lean closure (lean-obj's
                    // `Closure::zst`) runs a trampoline whose first fixed argument is its entry's
                    // address, boxed: code too, moved by its own library's shift. The closure's
                    // `m_num_fixed` is 2 bytes after `m_arity` (8 bytes after `m_fun`), and its
                    // fixed arguments start 16 bytes after `m_fun`.
                    if lean_obj::closure::is_unboxed_trampoline(fun) && off + 24 <= self.size {
                        let num_fixed = (self.begin.add(off + 10) as *const u16).read_unaligned();
                        let slot = self.begin.add(off + 16) as *mut usize;
                        let boxed = slot.read_unaligned();
                        if num_fixed >= 1 && boxed & 1 == 1 {
                            let entry = boxed >> 1;
                            if let Some(e) = shift(entry) {
                                slot.write_unaligned((((entry as isize + e) as usize) << 1) | 1);
                            }
                        }
                    }
                }
            }
        }
        // Fast path: the region and every dependency are at their base addresses (and no word of it
        // refers to a pack-built object, spec 017 FR54).
        if !self.pack_refs
            && self.begin as usize == self.base
            && self.deps.iter().all(|d| d.begin == d.base_addr)
        {
            if let Some(root) = self.root {
                return Ok(root as *mut lean_object);
            }
            // SAFETY: the root slot is the first word of the data section.
            return Ok(unsafe { (self.begin as *const *mut lean_object).read() });
        }
        // Slow path: fix every pointer, object by object.
        if self.pack_refs
            && let Some(prebuild) = PACK_PREBUILD_HOOK.get()
        {
            // SAFETY: the data section's `size` bytes, read only here.
            prebuild(unsafe { std::slice::from_raw_parts(self.begin, self.size) });
        }
        self.deps.sort_by_key(|d| d.base_addr);
        for w in self.deps.windows(2) {
            if w[0].base_addr + w[0].size > w[1].base_addr {
                return Err(
                    "region_reader: dep regions have overlapping `base_addr` ranges".into(),
                );
            }
        }
        for d in &self.deps {
            if self.base < d.base_addr + d.size && d.base_addr < self.base + self.size {
                return Err(
                    "region_reader: own region overlaps a dep region's `base_addr` range".into(),
                );
            }
        }
        // SAFETY: the root slot is in bounds; every object is checked to lie inside the data
        // section before it is fixed.
        unsafe {
            let root = self.fix((self.begin as *const *mut lean_object).read())?;
            let end = self.size;
            let mut next = 8usize;
            while next < end {
                if next + 8 > end {
                    return Err("truncated object".into());
                }
                let o = self.begin.add(next) as *mut lean_object;
                let tag = lean_ptr_tag(o);
                // spec 017 FR22: the fields each kind of object is sized by (and the pointers it
                // holds in place) are inside the data section before any is read or fixed: a
                // string or a thunk starting 8 bytes before its end read past it
                let fixed = match tag {
                    0..=LeanMaxCtorTag => 8,
                    LeanClosure | LeanArray | LeanScalarArray | LeanMPZ | LeanThunk | LeanTask => {
                        24
                    }
                    LeanString => 32,
                    LeanRef | LeanPromise => 16,
                    t => return Err(format!("object with tag {t} in a compacted region")),
                };
                if next.saturating_add(fixed) > end {
                    return Err("truncated object".into());
                }
                let sz = match tag {
                    0..=LeanMaxCtorTag => {
                        let n = lean_ctor_num_objs(o) as usize;
                        let sz = (*o).m_cs_sz as usize;
                        if sz < 8 + 8 * n || next + sz > end {
                            return Err("bad constructor size".into());
                        }
                        let fields = lean_ctor_obj_cptr(o);
                        for i in 0..n {
                            *fields.add(i) = self.fix(*fields.add(i))?;
                        }
                        sz
                    }
                    LeanClosure => {
                        let n = lean_closure_num_fixed(o) as usize;
                        let sz = 24 + 8 * n;
                        if next + sz > end {
                            return Err("bad closure size".into());
                        }
                        let args = lean_closure_arg_cptr(o);
                        for i in 0..n {
                            *args.add(i) = self.fix(*args.add(i))?;
                        }
                        sz
                    }
                    LeanArray => {
                        let cap = (*lean_to_array(o)).m_capacity;
                        let n = (*lean_to_array(o)).m_size;
                        let sz = 24usize.saturating_add(cap.saturating_mul(8));
                        if n > cap || next.saturating_add(sz) > end {
                            return Err("bad array size".into());
                        }
                        let p = lean_array_cptr(o);
                        for i in 0..n {
                            *p.add(i) = self.fix(*p.add(i))?;
                        }
                        sz
                    }
                    LeanScalarArray => {
                        let cap = (*lean_to_sarray(o)).m_capacity;
                        24usize.saturating_add(cap.saturating_mul(lean_ptr_other(o) as usize))
                    }
                    LeanString => 32usize.saturating_add((*lean_to_string(o)).m_capacity),
                    LeanMPZ => {
                        let m = &mut *(o as *mut mpz_object);
                        let n = m.m_size.unsigned_abs() as usize;
                        let d = m.m_digits as usize;
                        m.m_digits = self.begin.wrapping_add(d.wrapping_sub(self.base)) as *mut u64;
                        24 + 8 * n
                    }
                    LeanThunk => {
                        let t = &*lean_to_thunk(o);
                        let v = t.m_value.load(std::sync::atomic::Ordering::Relaxed);
                        t.m_value
                            .store(self.fix(v)?, std::sync::atomic::Ordering::Relaxed);
                        24
                    }
                    LeanRef => {
                        let r = &mut *lean_to_ref(o);
                        r.m_value = self.fix(r.m_value)?;
                        16
                    }
                    LeanTask => {
                        let t = &*lean_to_task(o);
                        let v = t.m_value.load(std::sync::atomic::Ordering::Relaxed);
                        t.m_value
                            .store(self.fix(v)?, std::sync::atomic::Ordering::Relaxed);
                        24
                    }
                    LeanPromise => {
                        let p = &mut *lean_to_promise(o);
                        p.m_result =
                            self.fix(p.m_result as *mut lean_object)? as *mut lean_task_object;
                        16
                    }
                    _ => unreachable!("every other tag was refused above"),
                };
                if next.saturating_add(sz) > end {
                    return Err("object out of bounds".into());
                }
                next += sz.next_multiple_of(8);
            }
            Ok(root)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_olean::writer::{Child, Compactor, Node, ObjGraph};

    struct One;
    impl ObjGraph for One {
        type Id = u32;
        fn node(&self, _: u32) -> slean_olean::Result<Node<'_, u32>> {
            Ok(Node::String(b"x", 1))
        }
    }

    fn part(version: u8) -> Vec<u8> {
        Compactor::new(0x1000_0000)
            .write_part(&One, Child::Obj(0), "4.37.0", &"0".repeat(40), 1, version)
            .unwrap()
    }

    /// spec 017 FR22, spec 036 FR3: Lake's check of a module's files reads a v4.37 (format 4)
    /// region's length-prefixed data, which validates, and refuses one whose closure table is not
    /// empty; a format 2 region's data starts after its header.
    #[test]
    fn a_format_4_region_is_checked_on_its_data() {
        let v4 = part(4);
        let data = data_section(&v4, 4).unwrap();
        assert_eq!(data.start, HEADER_SIZE + 8);
        assert_eq!(
            v4.len(),
            data.end + 8,
            "the closure and library tables follow the data"
        );
        let base = u64::from_le_bytes(v4[80..88].try_into().unwrap()) + data.start as u64;
        assert!(validate(&v4[data], base, &[], Policy::DATA).is_ok());
        let mut closures = v4.clone();
        let n = closures.len() - 8;
        closures[n..n + 4].copy_from_slice(&1u32.to_le_bytes());
        assert!(
            data_section(&closures, 4)
                .unwrap_err()
                .contains("1 closures")
        );
        let v2 = part(2);
        assert_eq!(data_section(&v2, 2).unwrap(), HEADER_SIZE..v2.len());
        assert!(data_section(&v2, 3).is_err());
    }

    /// A region `read_bytes_with` reads (this build's flags): format 2 as written, or format 3 (a
    /// snapshot's), laid out as format 4 is (its data length-prefixed, then its tables).
    fn readable(version: u8) -> Vec<u8> {
        let written = if version == 3 { 4 } else { version };
        let mut b = Compactor::new(0x1000_0000)
            .write_part(
                &One,
                Child::Obj(0),
                "4.36.0",
                &"0".repeat(40),
                crate::FLAGS,
                written,
            )
            .unwrap();
        b[5] = version;
        b
    }

    /// A region file whose root is the string `text`, of the base address `base`.
    fn region_of(text: &'static [u8], base: u64) -> Vec<u8> {
        struct Text(&'static [u8]);
        impl ObjGraph for Text {
            type Id = u32;
            fn node(&self, _: u32) -> slean_olean::Result<Node<'_, u32>> {
                Ok(Node::String(self.0, 1))
            }
        }
        let version = &"0".repeat(40);
        Compactor::new(base)
            .write_part(
                &Text(text),
                Child::Obj(0),
                "4.36.0",
                version,
                crate::FLAGS,
                2,
            )
            .unwrap()
    }

    /// A module's two files, of the base addresses `base` and `next`. The first holds the strings `texts`, and its
    /// root is the one of them that `root` says; the second holds nothing, and has the first's first string as its
    /// root (a module's `.olean.private` can have its `.olean`'s).
    fn parts_of(texts: [&'static [u8]; 2], root: usize, base: u64, next: u64) -> [Vec<u8>; 2] {
        struct Pair([&'static [u8]; 2]);
        impl ObjGraph for Pair {
            type Id = usize;
            fn node(&self, at: usize) -> slean_olean::Result<Node<'_, usize>> {
                Ok(match at {
                    0 => Node::Ctor {
                        tag: 0,
                        fields: vec![Child::Obj(1), Child::Obj(2)],
                        scalars: &[],
                    },
                    _ => Node::String(self.0[at - 1], 1),
                })
            }
        }
        let version = &"0".repeat(40);
        let mut first = Compactor::new(base)
            .write_part(
                &Pair(texts),
                Child::Obj(0),
                "4.36.0",
                version,
                crate::FLAGS,
                2,
            )
            .unwrap();
        let word = |b: &[u8], at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
        let pair = (word(&first, HEADER_SIZE) - base) as usize;
        let strings = [0, 1].map(|i| word(&first, pair + 8 * (1 + i)));
        let mut second = first[..HEADER_SIZE + 8].to_vec();
        second[HEADER_SIZE - 8..HEADER_SIZE].copy_from_slice(&next.to_le_bytes());
        second[HEADER_SIZE..].copy_from_slice(&strings[0].to_le_bytes());
        first[HEADER_SIZE..HEADER_SIZE + 8].copy_from_slice(&strings[root].to_le_bytes());
        [first, second]
    }

    /// The digest `of` of a region's bytes, taken.
    fn taken(of: [u8; 32]) -> std::sync::Arc<Digest> {
        let bytes = Bytes {
            at: 0,
            size: 0,
            is_mmap: false,
            head: Head::new(&[]),
        };
        Digest::new(Some(Some(of)), bytes)
    }

    /// The string at `root`, a region's.
    fn text_at(root: usize) -> String {
        // SAFETY: the root of a region of `region_of`'s is a string object, which stays.
        let s = unsafe { CStr::from_ptr(lean_string_cstr(root as *mut lean_object).cast()) };
        s.to_str().unwrap().to_string()
    }

    /// The [`IMPORT_CLOCK`] value of an import that begins now (the tests share the clock).
    fn an_import() -> u64 {
        IMPORT_CLOCK.fetch_add(1, std::sync::atomic::Ordering::AcqRel) + 1
    }

    /// spec 011 FR32, spec 017 FR27: a program goes on writing a module's file through a mapping of it, on
    /// file systems that don't date it (tmpfs, an overlay) and others. Every read, and every import, has what
    /// the file holds then, and nothing of a version before; what another import's first walk has read, only
    /// once the digest of its bytes is taken.
    #[test]
    #[cfg(target_os = "linux")]
    fn a_file_written_through_a_mapping_is_what_it_holds() {
        let dirs = [std::env::temp_dir(), "/dev/shm".into()];
        for (i, dir) in dirs.iter().filter(|d| d.is_dir()).enumerate() {
            let path = dir.join(format!("slean-mapped-{}.olean", std::process::id()));
            let key = slean_olean::archive::path_key(path.to_str().unwrap().as_bytes());
            let region = |text| region_of(text, 0x3000_0000 + 0x10_0000 * i as u64);
            std::fs::write(&path, region(b"x")).unwrap();
            let file = std::fs::File::options()
                .read(true)
                .write(true)
                .open(&path)
                .unwrap();
            let mut map = slean_olean::archive::map_writable(&file).unwrap();
            drop(file);
            let hold = |map: &mut slean_olean::archive::WritableMap, text| {
                map.copy_from_slice(&region(text));
            };
            hold(&mut map, b"x");
            // (as an earlier process may have recorded it, at the identity it keeps)
            let path = path.to_str().unwrap().to_string();
            let recorded = || {
                let id = FileId::of_path(path.as_bytes()).unwrap();
                crate::valid_cache::note(&id, Policy::DATA, &crate::valid_cache::NO_DIGEST);
            };
            recorded();
            // SAFETY: regions of the test's own.
            let read = || unsafe { read_file_with(&path, vec![], Policy::DATA) }.unwrap();
            // what a walk goes by, and what the import then finds
            let went_by = || {
                let root = read().root as usize;
                let made = move |_: &lean_obj::Obj| Summary::new(text_at(root) == "y", &[]);
                (gone_by(&path, root, made).is_module, root)
            };
            let import = |since| {
                let (by, root) = reading_for(since, went_by);
                (by, text_at(root), root)
            };
            let digested = || {
                let t = shared().read().unwrap();
                let digest = t[&key].read.digest.clone();
                digest.is_none_or(|d| d.of.get().is_some())
            };

            // an import's walk has not ended when another import, which began with it, has
            let both = an_import();
            let (by, root) = reading_for(both, || {
                let r = went_by();
                slean_base::sync::scope(|s| {
                    let other = s.spawn(|| (import(both), digested()));
                    assert_eq!(other.join().unwrap(), ((false, "x".into(), r.1), true));
                });
                r
            });
            assert_eq!((by, text_at(root)), (false, "x".into()));
            let mut before = root;
            for (n, text) in [b"y", b"x", b"y"].into_iter().enumerate() {
                hold(&mut map, text);
                recorded();
                let want = String::from_utf8(text.to_vec()).unwrap();
                let (by, found, root) = import(an_import());
                assert_eq!((by, &found), (want == "y", &want), "import {n} in {dir:?}");
                assert_ne!(root, before, "a region of its own");
                assert_eq!(text_at(read().root as usize), want, "read in {dir:?}");
                before = root;
            }
            // read by no import before, and another for the moment in which the first walk asks it: what that
            // walk went by, which no version of it said, is not the import's
            hold(&mut map, b"x");
            assert_eq!(text_at(read().root as usize), "x");
            let mut walks = 0;
            let by_x = reading_for(an_import(), || {
                walks += 1;
                let root = read().root as usize;
                if walks == 1 {
                    hold(&mut map, b"y");
                }
                let by = gone_by(&path, root, move |_| {
                    Summary::new(text_at(root) == "x", &[])
                });
                hold(&mut map, b"x");
                by.is_module
            });
            assert_eq!((by_x, walks), (true, 2), "in {dir:?}");
            // damaged: none of its bytes is read before they are compared
            assert_eq!(text_at(read().root as usize), "x");
            shared().write().unwrap().remove(&key);
            assert_eq!(text_at(read().root as usize), "x");
            map[HEADER_SIZE..].fill(0x12);
            let refused = reading_for(an_import(), || {
                // SAFETY: as `read`'s.
                let l = unsafe { read_file_with(&path, vec![], Policy::DATA) }?;
                let root = l.root as usize;
                gone_by(&path, root, move |_| {
                    Summary::new(text_at(root) == "y", &[])
                });
                Ok::<_, String>(root)
            });
            assert!(refused.is_err_and(|e| e.contains(REFUSED)), "in {dir:?}");
            drop(map);
            std::fs::remove_file(&path).unwrap();
        }
    }

    /// spec 011 FR32: the rule of an import, held at each of its steps. Another version of a module's file is
    /// stored through a mapping before the n-th step of an import's walks, for every n: one that holds something
    /// else at the root, or has its root elsewhere. A later import that finds the regions unchanged, and so may
    /// be given the first one's environment, finds in them what the first went by; and it has what the file
    /// holds by then. The module has a second file, whose root is the first one's.
    #[test]
    #[cfg(target_os = "linux")]
    fn what_an_import_goes_by_is_what_its_files_were_asked_for() {
        let shm = std::path::PathBuf::from("/dev/shm");
        let dir = [shm, std::env::temp_dir()].into_iter().find(|d| d.is_dir());
        let dir = dir
            .unwrap()
            .join(format!("slean-steps-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        // whether the file was read before: not at all, by a read alone, or by an import; what the other version
        // has at the root of its own; and the step before which it's stored
        const STEPS: usize = 8;
        let ways = |a, b, n| {
            (0..a).flat_map(move |i| (0..b).flat_map(move |j| (0..=n).map(move |k| (i, j, k))))
        };
        let mut modules = Vec::new();
        for (n, (before, moved, at)) in ways(3, 2, STEPS).enumerate() {
            let base = 0x5000_0000 + 0x4_0000 * n as u64;
            let parts = |texts, root| parts_of(texts, root, base, base + 0x2_0000);
            let one = parts([b"x", b"y"], 0);
            let other = [parts([b"y", b"x"], 0), parts([b"x", b"y"], 1)][moved].clone();
            assert_eq!((one[0].len(), &one[1]), (other[0].len(), &other[1]));
            let paths = ["olean", "olean.private"].map(|x| dir.join(format!("M{n}.{x}")));
            for (path, bytes) in paths.iter().zip(&one) {
                std::fs::write(path, bytes).unwrap();
            }
            let file = std::fs::File::options()
                .read(true)
                .write(true)
                .open(&paths[0]);
            let mut map = slean_olean::archive::map_writable(&file.unwrap()).unwrap();
            // (tmpfs dates the first store, and no later one)
            map.copy_from_slice(&one[0]);
            let paths = paths.map(|p| p.to_str().unwrap().to_string());
            modules.push((before, moved, at, map, paths, other));
        }
        // (a file that changed just now is asked when it's first read)
        std::thread::sleep(slean_olean::archive::SETTLED + std::time::Duration::from_millis(200));
        for (before, moved, at, map, paths, other) in modules {
            let what =
                format!("read before: {before}, root moved: {moved}, stored before step {at}");
            for p in &paths {
                let id = FileId::of_path(p.as_bytes()).unwrap();
                crate::valid_cache::note(&id, Policy::DATA, &crate::valid_cache::NO_DIGEST);
            }
            let map = std::cell::RefCell::new(map);
            let step = std::cell::Cell::new(usize::MAX);
            let next = || {
                if step.get() == at {
                    map.borrow_mut().copy_from_slice(&other[0]);
                }
                step.set(step.get().wrapping_add(1));
            };
            let read = |p: &str, deps| {
                next();
                // SAFETY: regions of the test's own.
                unsafe { read_file_with(p, deps, Policy::DATA) }.unwrap()
            };
            let walk = || {
                let a = read(&paths[0], vec![]);
                let view = RegionView {
                    begin: a.buffer as usize,
                    size: a.size,
                    base_addr: a.base_addr,
                };
                let b = read(&paths[1], vec![view]);
                let roots = [a.root as usize, b.root as usize];
                let went_by = [0, 1].map(|i| {
                    next();
                    let is_y = |o: &lean_obj::Obj| text_at(o.addr()) == "y";
                    gone_by(&paths[i], roots[i], |o| Summary::new(is_y(o), &[])).is_module
                });
                (went_by, roots)
            };
            match before {
                0 => {}
                1 => drop(walk()),
                _ => drop(reading_for(an_import(), walk)),
            }
            step.set(0);
            let (went_by, roots) = reading_for(an_import(), walk);
            if dir.starts_with("/dev/shm") {
                assert_eq!(step.get(), STEPS, "{what}: two walks");
            }
            next();
            let regions = [0, 1].map(|i| (paths[i].clone(), roots[i]));
            let changed = reading_for(an_import(), || first_changed(&regions, |_| false));
            // (the second file's root holds "y" too, but where the first's moved away from it)
            let held = |y: bool| [y, y && moved == 0];
            if changed.is_none() {
                assert_eq!(went_by, held(map.borrow()[..] == other[0][..]), "{what}");
            }
            if at < STEPS / 2 {
                // (in the first walk: the files were asked after it, and nothing changed since)
                assert_eq!((went_by, changed), (held(true), None), "{what}");
            }
            let (went_by, roots) = reading_for(an_import(), walk);
            assert_eq!(
                (went_by, text_at(roots[0]).as_str()),
                (held(true), "y"),
                "{what}, later"
            );
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR32: a file that has the identity it had when it was read, which tells nothing (here:
    /// the table made to say so), is known by its bytes, all of them: it is the earlier read's
    /// region when they are those it read, by their digest. Else it is another region, at an address of
    /// its own. An import's first walk is given the earlier region, and the second what the bytes, asked
    /// between the two, said.
    #[test]
    #[cfg(unix)]
    fn a_file_that_may_have_changed_unseen_is_known_by_its_bytes() {
        let region = |text| region_of(text, 0x2000_0000);
        let dir = std::env::temp_dir().join(format!("slean-same-bytes-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("M.ir").to_str().unwrap().to_string();
        let key = slean_olean::archive::path_key(path.as_bytes());
        let read = || {
            // SAFETY: regions of the test's own.
            unsafe { read_file_with(&path, vec![], Policy::DATA) }
        };
        let text = |l: &Loaded| text_at(l.root as usize);
        // The file has the identity it had, which told little then; the digest of `was` was taken, if any.
        let unseen = |was: Option<&[u8]>| {
            let now = Source::File(FileId::of_path(path.as_bytes()).unwrap());
            let mut t = shared().write().unwrap();
            let r = &mut t.get_mut(&key).expect("read before").read;
            (r.source, r.told) = (now, Some(Told::Most));
            r.digest = was.map(|b| taken(crate::valid_cache::digest(b)));
        };
        let (x, y) = (region(b"x"), region(b"y"));

        std::fs::write(&path, &x).unwrap();
        let first = read().unwrap();
        assert_eq!((text(&first).as_str(), first.is_mmap), ("x", true));
        unseen(Some(&x));
        let again = read().unwrap();
        assert_eq!((again.buffer, again.root), (first.buffer, first.root));

        std::fs::write(&path, &y).unwrap();
        unseen(Some(&x));
        let second = read().unwrap();
        assert_ne!(second.buffer, first.buffer, "other bytes");
        assert_eq!((text(&second).as_str(), second.is_mmap), ("y", false));
        unseen(None);
        let third = read().unwrap();
        assert!(
            ![first.buffer, second.buffer].contains(&third.buffer),
            "no digest"
        );
        // a copy's digest was taken: it is not copied again
        unseen(Some(&y));
        assert_eq!(read().unwrap().buffer, third.buffer);

        // an import: the file's bytes are looked at after its first walk, and nothing is left then
        let walks = std::cell::Cell::new(0);
        let walk = || {
            walks.set(walks.get() + 1);
            read().unwrap()
        };
        let recorded = |b: &[u8]| {
            let id = FileId::of_path(path.as_bytes()).unwrap();
            crate::valid_cache::note(&id, Policy::DATA, &crate::valid_cache::digest(b));
        };
        recorded(&y);
        unseen(Some(&y));
        assert_eq!(reading_for(an_import(), walk).buffer, third.buffer);
        assert_eq!(walks.take(), 2);
        std::fs::write(&path, &x).unwrap();
        recorded(&x);
        unseen(Some(&y));
        let fourth = reading_for(an_import(), walk);
        assert_eq!((text(&fourth).as_str(), walks.take()), ("x", 2));
        assert_ne!(fourth.buffer, first.buffer);
        assert!(LATER.take().is_none() && IMPORT.get() == 0);

        // no region now: walked again, though the identity's bytes were found valid, and refused
        let mut bad = y.clone();
        bad[HEADER_SIZE..].fill(0xff);
        std::fs::write(&path, &bad).unwrap();
        unseen(Some(&y));
        let e = read().unwrap_err();
        assert!(e.contains(REFUSED), "{e}");
        assert_eq!(text(&third), "y", "the earlier ones stay");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR32, spec 017 FR22: a file whose bytes change under each read of it, and whose identity doesn't
    /// tell: what is used at last is walked, though the identity was recorded valid, and refused where it is
    /// damaged. (Red first: the last read, whose beginning had changed too, was taken for what was recorded.)
    #[test]
    #[cfg(target_os = "linux")]
    fn a_file_that_never_stops_changing_is_walked() {
        use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
        let shm = std::path::Path::new("/dev/shm");
        let temp = std::env::temp_dir();
        let dir = if shm.is_dir() { shm } else { &temp };
        let path = dir.join(format!("slean-restless-{}.olean", std::process::id()));
        std::fs::write(&path, region_of(b"x", 0x4000_0000)).unwrap();
        let file = std::fs::File::options()
            .read(true)
            .write(true)
            .open(&path)
            .unwrap();
        let mut map = slean_olean::archive::map_writable(&file).unwrap();
        let path = path.to_str().unwrap();
        import_ended();
        let stop = AtomicBool::new(false);
        let (begun, begins) = std::sync::mpsc::channel::<()>();
        let taken = slean_base::sync::scope(|s| {
            let stop = &stop;
            s.spawn(move || {
                map[HEADER_SIZE..].fill(0x12);
                begun.send(()).unwrap();
                while !stop.load(Relaxed) {
                    for damage in [0x13, 0x12] {
                        std::hint::black_box(&mut map)[HEADER_SIZE..].fill(damage);
                    }
                }
            });
            begins.recv().unwrap();
            let read = |_: &u32| {
                let id = FileId::of_path(path.as_bytes()).unwrap();
                crate::valid_cache::note(&id, Policy::DATA, &crate::valid_cache::NO_DIGEST);
                // SAFETY: a region of the test's own, which nothing looks into.
                let r = unsafe { read_file_with(path, vec![], Policy::DATA) };
                !r.is_err_and(|e| e.contains(REFUSED))
            };
            let taken = (0..5000).find(read);
            stop.store(true, Relaxed);
            taken
        });
        std::fs::remove_file(path).unwrap();
        assert_eq!(taken, None, "a read that was not walked");
    }

    /// spec 044 FR22: what one import asked of a file, its identity or its bytes, answers for every import
    /// that had begun, and for no later one, nor for a read that is no import's.
    #[test]
    fn what_an_import_asked_answers_for_those_that_had_begun() {
        let path = std::env::current_exe().unwrap();
        let path = path.to_str().unwrap();
        let id = FileId::of_path(path.as_bytes()).unwrap();
        let key = slean_olean::archive::path_key(path.as_bytes());
        let of = crate::valid_cache::digest_file(path, &id).unwrap();
        let read = |of| Read::new(Source::File(id), Some(Told::Most), Some(taken(of)));
        let loaded = Loaded {
            root: std::ptr::null_mut(),
            buffer: std::ptr::null_mut(),
            size: id.size as usize,
            base_addr: 0,
            is_mmap: true,
        };
        let its = read(of);
        shared_note(key, 0, its.clone(), &[], &loaded);
        assert_eq!(same_identity(path, key, &its), None, "its bytes tell");
        assert!(same_digest(path, key, &its));
        let other = read([7; 32]);
        assert!(!same_digest(path, key, &other), "other bytes");
        // (imports later than any that the tests begin)
        let at = an_import() + 1_000_000;
        *other.digest.as_ref().unwrap().compared.lock().unwrap() = at;
        let same_for = |import| reading_for(import, || same_digest(path, key, &other));
        assert!(same_for(at - 1) && same_for(at) && !same_for(at + 1) && !same_for(0));
        found_the_same(key, &its, at);
        let known_to = |import| {
            let t = shared().read().unwrap();
            reading_for(import, || t.get(&key).unwrap().found_the_same())
        };
        assert!(known_to(at - 1) && known_to(at) && !known_to(at + 1) && !known_to(0));
        shared().write().unwrap().remove(&key);
    }

    /// `bytes` read as a region file's (`read_bytes_with`, nothing recorded), under `policy`: the
    /// error it was refused with.
    fn refused(bytes: &[u8], policy: Policy) -> String {
        // SAFETY: a region of the test's own, refused before any object is read through.
        match unsafe { read_bytes_with("crafted.olean", bytes, vec![], policy) } {
            Ok(_) => panic!("a crafted region was read"),
            Err(e) => e,
        }
    }

    /// spec 017 FR22: a version 3 region's data length, the file's word, is checked to end inside
    /// the file before anything after the data is read: a length that wraps `data_off + data_sz`
    /// read the closure and library tables from the header (a panic in a build with overflow
    /// checks); a base address the data's end would wrap past is no region's.
    #[test]
    fn a_data_length_or_base_past_the_end_is_refused() {
        let v3 = readable(3);
        for ds in [
            u64::MAX - (HEADER_SIZE as u64 + 8) + 1,
            u64::MAX - (HEADER_SIZE as u64 + 8) + 5,
            u64::MAX,
            v3.len() as u64,
        ] {
            let mut b = v3.clone();
            b[HEADER_SIZE..HEADER_SIZE + 8].copy_from_slice(&ds.to_le_bytes());
            let e = refused(&b, Policy::SEALED);
            assert!(e.contains("data section out of bounds"), "{ds:#x}: {e}");
        }
        let mut b = readable(2);
        b[80..88].copy_from_slice(&(u64::MAX - 16).to_le_bytes());
        let e = refused(&b, Policy::DATA);
        assert!(e.contains("base address out of range"), "{e}");
    }

    static HOOK_CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    fn count_hook(_: &[&std::path::Path]) {
        HOOK_CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    /// spec 017 FR22, spec 043 FR10: a version 3 region (closures) that this user's slean did not
    /// save is refused before its library table is read: the libraries the table names are not
    /// asked of the region-library hook, which loads them.
    #[test]
    fn a_region_with_closures_is_refused_before_its_libraries_load() {
        crate::externs::set_region_library_hook(count_hook);
        let v3 = readable(3);
        let data = data_section(&v3, 4).unwrap();
        let mut b = v3[..data.end].to_vec();
        b.extend_from_slice(&1u32.to_le_bytes());
        b.extend_from_slice(&8u64.to_le_bytes());
        b.extend_from_slice(&1u32.to_le_bytes());
        let lib = b"/nonexistent/libcrafted.slean.so";
        b.extend_from_slice(&0x1000u64.to_le_bytes());
        b.extend_from_slice(&(lib.len() as u32).to_le_bytes());
        b.extend_from_slice(lib);
        let e = refused(&b, Policy::DATA);
        assert!(e.contains(REFUSED) && e.contains("closures"), "{e}");
        assert_eq!(
            HOOK_CALLS.load(std::sync::atomic::Ordering::Relaxed),
            0,
            "the crafted region's library was asked for"
        );
    }

    /// spec 017 FR22: a closure table's offset near the end of the address space is out of
    /// bounds, not a wrapped offset into the region (a panic with overflow checks, a write
    /// anywhere without them).
    #[test]
    fn a_closure_offset_past_the_end_is_refused() {
        let mut data = [0u8; 32];
        let mut r = Reader {
            size: data.len(),
            begin: data.as_mut_ptr(),
            base: 0x1000_0000,
            deps: vec![],
            pack_refs: false,
            root: None,
        };
        let table = (usize::MAX as u64 - 3).to_le_bytes();
        // SAFETY: a reader over the test's own 32 bytes, refused before any is read through.
        let e = unsafe { r.read(&[(0, 0x10)], &table) }.unwrap_err();
        assert!(e.contains("closure offset out of bounds"), "{e}");
    }

    /// spec 017 FR22: an object whose fixed fields (the ones its size is read from) do not fit in
    /// the data section is refused before any is read: a string starting 8 bytes before the end of
    /// a data section followed by an unreadable page read its capacity from that page. (Unix: the
    /// page is made unreadable with `mprotect`.)
    #[cfg(unix)]
    #[test]
    fn an_object_cut_by_the_end_of_the_data_is_refused() {
        // SAFETY: two fresh anonymous pages, the second made unreadable; the data section is the
        // first one's last 16 bytes, which the test writes; both are unmapped at the end.
        unsafe {
            let page = 4096;
            let m = libc::mmap(
                std::ptr::null_mut(),
                2 * page,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            );
            assert_ne!(m, libc::MAP_FAILED);
            assert_eq!(
                libc::mprotect((m as *mut u8).add(page).cast(), page, libc::PROT_NONE),
                0
            );
            let begin = (m as *mut u8).add(page - 16);
            // the root slot (a scalar), then a string's header and nothing after it
            begin.cast::<u64>().write(1);
            let header: [u8; 8] = [0, 0, 0, 0, 0, 0, 0, LeanString];
            std::ptr::copy_nonoverlapping(header.as_ptr(), begin.add(8), 8);
            let mut r = Reader {
                size: 16,
                begin,
                base: 0x1000_0000,
                deps: vec![],
                pack_refs: false,
                root: None,
            };
            let e = r.read(&[], &[]).unwrap_err();
            assert!(e.contains("truncated object"), "{e}");
            libc::munmap(m, 2 * page);
        }
    }
}
