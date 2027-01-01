//! Loading a region file: the file handling of `lean_compacted_region_read` (lean4
//! `src/library/module.cpp`) and `region_reader` (`src/runtime/compact.cpp`), v4.36.0.
//!
//! The file is mapped copy-on-write at the base address its header names; when that fails it is
//! read into a heap buffer. Unless the region and all its dependency regions sit at their base
//! addresses, every object is then walked and its pointers fixed.

use crate::RegionView;
use crate::libs::loaded_libs;
use crate::validate::{Dep, Policy, Starts, object_starts, validate, validate_file};
use slean_base::file::{FileId, of_open};
use slean_base::names::Name;
use slean_base::part::Part;
use slean_base::sync::OnceLock;
use slean_olean::file::Told;
use slean_rt::lean::*;
use slean_rt::turns::{Turn, Turns};
use std::collections::hash_map::Entry;
#[cfg(unix)]
use std::ffi::CString;
#[cfg(unix)]
use std::os::fd::{AsRawFd as _, FromRawFd as _};

/// `olean_header`'s size: slean-olean's.
pub use slean_olean::header::HEADER_SIZE;
use slean_olean::header::Header;

/// A loaded region: the whole file's bytes at `buffer` (a mapping at `base_addr` when
/// `is_mmap`), and its root object.
#[derive(Debug)]
pub struct Loaded {
    pub root: *mut lean_object,
    pub buffer: *mut u8,
    pub size: usize,
    pub base_addr: usize,
    pub is_mmap: bool,
    /// The seal at the file's end, of a region with closures: this user's.
    pub sealed: Option<std::sync::Arc<str>>,
}

/// What the system says of the last call's failure.
#[cfg(unix)]
fn failure() -> String {
    slean_base::os_error::text(&std::io::Error::last_os_error())
}

/// spec 036 FR3: the error of a region file whose mapping failed (`mmap_errno`: the failed `mmap`'s
/// error number, 0 for none) and whose `size`-byte buffer could not be allocated either, in Lean
/// v4.37's words (src/library/module.cpp): why the mapping failed and, on Linux when it ran out of
/// memory, a hint at the limit on mappings, each `.olean` taking one.
fn allocation_failed(path: &str, size: usize, mmap_errno: libc::c_int) -> String {
    let mut m = format!("failed to allocate {size} bytes for file '{path}'");
    if mmap_errno != 0 {
        m += &format!(
            " after mapping it failed: {}",
            slean_rt::io::c_words(mmap_errno)
        );
    }
    if cfg!(target_os = "linux") && mmap_errno == libc::ENOMEM {
        m += "; the process may have reached its memory mapping limit, which can be raised with \
              `sysctl vm.max_map_count=1048576`";
    }
    m
}

/// spec 036 FR3: the error of a region file read into a buffer that came out short (`error`:
/// the read's error when it failed, `None` at the end of the file), in Lean v4.37's words: the error
/// named when there is one.
#[cfg(any(unix, test))]
fn read_failed(path: &str, error: Option<String>) -> String {
    match error {
        Some(e) => format!("failed to read file '{path}': {e}"),
        None => format!("failed to read file '{path}'"),
    }
}

/// Lean's words where the file at `path` can't be opened, or something else that's to be done with it (`what`) fails with `e`: on Windows Lean's runtime gives
/// the system's number for the first, and the C library's words for all others.
fn failed_to(what: &str, path: &str, e: &std::io::Error) -> String {
    let why = match e.raw_os_error() {
        Some(number) if cfg!(windows) && what == "open" => number.to_string(),
        _ => crate::externs::words(e),
    };
    format!("failed to {what} file '{path}': {why}")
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
            if std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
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

// ----- spec 011 FR32: regions shared by the reads of a process -----

/// spec 011 FR32: what a region is, as [`read_file_with`] reads it: its file's identity, or its bytes' digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    File(FileId),
    /// Made in memory ([`read_bytes_with`]): its bytes' digest.
    Bytes([u8; 32]),
}

/// The [`Source`] of the region file `path`, asked of it now (one rewritten in place leaves its
/// directory as it was); `None` when there is none.
fn source_of(path: &str) -> Option<Source> {
    slean_base::observe::file_id(path).map(Source::File)
}

/// spec 011 FR32: the region a read loaded under [`Policy::DATA`], for later reads of the file with
/// the same dependencies, whether its reader freed it or not (its bytes stay: spec 003 FR17): what
/// was read, the dependency regions it was read with (their addresses, in order), and what it loaded:
/// its root's and bytes' addresses, size, base address and whether mapped.
struct SharedRegion {
    read: Read,
    /// The [`IMPORT_CLOCK`] when its file was last asked, of what found it the same.
    same_at: std::sync::atomic::AtomicU64,
    /// When this version was read, by its number ([`saw_a_file`]).
    seen: u64,
    /// What an import's walk took it to say, for a later import's first walk to go by ([`gone_by`]).
    went_by: OnceLock<std::sync::Arc<WentBy>>,
    deps: Vec<usize>,
    root: usize,
    buffer: usize,
    size: usize,
    base_addr: usize,
    is_mmap: bool,
    sealed: Option<std::sync::Arc<str>>,
    /// On Windows: how often it was given to somebody who hasn't freed it ([`SharedRegion::is_read`]).
    readers: std::sync::atomic::AtomicUsize,
    /// The regions that earlier reads of the path made of a file, whose bytes stay, too ([`identity_of`]).
    earlier: Vec<SharedRegion>,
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

/// The digest of the bytes a region was read from, by which its file is known again.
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
    /// root would be another version's. A mapping's pages are given back, as after a walk ([`finish`]). `known`: what somebody has taken of them.
    fn digest(&self, known: Option<[u8; 32]>) -> Option<[u8; 32]> {
        // SAFETY: a region's bytes, which stay (spec 003 FR17).
        let bytes = unsafe { std::slice::from_raw_parts(self.at as *const u8, self.size) };
        let (first, rest) = bytes.split_at(self.head.len);
        let first = first.to_vec();
        let same = first == self.head.bytes[..self.head.len];
        let taken = || known.unwrap_or_else(|| slean_base::hash::digest_parts(&[&first, rest]));
        let digest = same.then(taken);
        #[cfg(unix)]
        if self.is_mmap {
            // SAFETY: drops only pages of the file's private mapping that nothing wrote.
            unsafe { libc::madvise(self.at as *mut _, self.size, libc::MADV_DONTNEED) };
        }
        digest
    }
}

/// Counted on as each of the process's imports begins (spec 044 FR22), and each time that a version of a file has been read first
/// ([`saw_a_file`]): what was asked of a file at a value of it answers for every import that began by then, unless that has taken a file that
/// was seen later ([`is_too_early`]).
pub static IMPORT_CLOCK: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

thread_local! {
    /// The [`IMPORT_CLOCK`] value of the import whose files this thread reads ([`reading_for`]); 0: it
    /// reads for none.
    static IMPORT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Of the files that this thread took for that import ([`takes`]): the latest number, and the latest of the others.
    static TOOK: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
    /// The files that the import's first walk leaves to be asked after it. `None`: a file is asked when it's
    /// read, as in an import's second walk.
    static LATER: std::cell::RefCell<Option<Left>> = const { std::cell::RefCell::new(None) };
}

/// The files that an import's first walk leaves to be asked after it, and the place of each region among them:
/// by its file's key and its root, for a module's `.olean.private` can have its `.olean`'s root.
#[derive(Default)]
struct Left {
    files: Vec<Later>,
    at: slean_base::hash::table::FxHashMap<(u128, usize), usize>,
    /// Another walk has to follow, whatever files it leaves ([`going_round`]).
    again: bool,
    /// On Windows: what it has read, each region by its file's key and where it lies ([`let_go`]).
    #[cfg(windows)]
    read: Vec<(u128, usize)>,
}

/// A file whose whole bytes are read after the first walk of an import that reads it.
#[derive(Clone)]
struct Later {
    path: String,
    key: u128,
    read: Read,
    /// To compare them with those of an earlier read, whose region the walk was given; else for their digest.
    compare: bool,
    /// The latest number that the import had taken where it came to the file ([`takes`]): the next walk takes the same ones before it.
    took: u64,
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

slean_base::noted! {
    /// The import whose files this thread reads, noted before an evaluation (`slean_base::scoped`).
    pub fn note { import: cell(IMPORT), took: cell(TOOK) }
}

/// The number of a version of a file that this process has just read, and hadn't before: a value of the [`IMPORT_CLOCK`] that nothing else has. What's asked from now on is asked at a later
/// one, or at this.
pub fn saw_a_file() -> u64 {
    IMPORT_CLOCK.fetch_add(1, std::sync::atomic::Ordering::AcqRel) + 1
}

/// spec 044 FR22: the import that this thread reads for takes the version of a file that has the number `seen` ([`saw_a_file`]).
pub fn takes(seen: u64) {
    if IMPORT.get() == 0 {
        return;
    }
    let (latest, next) = TOOK.get();
    TOOK.set(match seen > latest {
        true => (seen, latest),
        false if seen == latest => (latest, next),
        false => (latest, next.max(seen)),
    });
}

/// spec 044 FR22: whether what was asked at `at` of the [`IMPORT_CLOCK`], that a file is still its version `seen`, is no answer any more for the import that this thread reads for: it has
/// taken another one that was seen later than that. So the files that it takes are what somebody finds who reads them one after the other, as stock Lean does (proofs/MomentsOfAnImport.lean).
///
/// A build puts a new `Y` in its place and then a new `X`, which imports it. (Dec 28, 2026: of a process's imports that ran at once meanwhile, one had read the new `X`, and was given the
/// `Y` that another one had asked for before: the kernel took a proof of `994 = 996` from the two. And an import that's alone had a package's pack from before for all of that package's modules, and
/// the new `X` from another one: `50 = 52`.)
pub fn is_too_early(at: u64, seen: u64) -> bool {
    let (latest, next) = TOOK.get();
    at < if seen == latest { next } else { latest }
}

/// This thread reads files for the import that began at a value of the [`IMPORT_CLOCK`], while this lives.
struct ReadsFor(u64, (u64, u64));

impl ReadsFor {
    fn new(since: u64) -> ReadsFor {
        ReadsFor(IMPORT.replace(since), TOOK.replace((0, 0)))
    }
}

impl Drop for ReadsFor {
    fn drop(&mut self) {
        IMPORT.set(self.0);
        TOOK.set(self.1);
    }
}

/// Runs `walk`, which reads, on this thread, files for the import that began at `since` of the
/// [`IMPORT_CLOCK`]: twice where files have to be asked by their bytes (spec 011 FR32). The first walk only finds
/// which ones: they are asked after it, side by side, and what it returned is thrown away, so that the import
/// uses nothing read of a file before the file was asked. What any import's thread asked of one from `since`
/// on answers for this import too ([`SharedRegion::found_the_same`], [`same_digest`]).
pub fn reading_for<R>(since: u64, mut walk: impl FnMut() -> R) -> R {
    let _import = ReadsFor::new(since);
    // (what a walk around this one left is put back when this one ends)
    let _outer = slean_base::scoped::replace(&LATER, (since != 0).then(Left::default));
    let found = walk();
    let left = LATER.take().unwrap_or_default();
    if left.files.is_empty() && !left.again {
        import_ended();
        return found;
    }
    drop(found);
    slean_base::desks::each(left.files.len(), |i| {
        let _import = ReadsFor::new(since);
        takes(left.files[i].took);
        left.files[i].ask();
    });
    TOOK.set((0, 0));
    let found = walk();
    // (nobody has what the first walk returned, and nobody frees it. Only now: what both read stays there meanwhile)
    #[cfg(windows)]
    left.read.iter().for_each(|&(key, at)| let_go(key, at));
    found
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
            let of = digest.bytes.digest(None)?;
            let (_, recorded) = crate::valid_cache::recorded_digest(&id, Policy::DATA);
            recorded.is_none_or(|r| r == of).then_some(of)
        })
    }
}

/// What a walk of the import graph goes by of a module's file, in no object of the import that walks: whether the module
/// is in the module system, and its imports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WentBy {
    pub is_module: bool,
    pub imports: Vec<Imported>,
}

/// One import of a module, as its `ModuleData` holds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Imported {
    pub module: Name,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

/// spec 017 FR27: what the file `path` says that an import's walk has read, `made` of the region's root, where the region
/// has the root `root` and the file's identity doesn't tell of every change: all that a walk reads of
/// such a region's bytes, the root's own header too, it reads here. In an import's first walk ([`reading_for`]) it is
/// a guess, for a file that is asked after it: what an earlier import's walk took the region to say. Where there
/// is none, the file is asked before its region is read. (Kept by the file's identity, it was
/// another version's: the environment had one version's constants, and the modules that the other imports.
/// Dec 22.)
pub fn gone_by(
    path: &str,
    root: usize,
    made: impl FnOnce(&lean_obj::Obj) -> WentBy,
) -> std::sync::Arc<WentBy> {
    let key = slean_olean::archive::path_key(path.as_bytes());
    let is_its = |r: &&SharedRegion| r.root == root;
    let left = LATER.with_borrow(|l| {
        let l = l.as_ref()?;
        l.at.get(&(key, root)).map(|&i| l.files[i].clone())
    });
    if let Some(file) = left {
        let guess = SHARED.look(&key, |r| r.filter(is_its)?.went_by.get().cloned());
        if let Some(guess) = guess {
            return guess;
        }
        // (one that this process reads for the first time is recorded valid)
        if file.compare && !file.ask() {
            return std::sync::Arc::new(WentBy {
                is_module: false,
                imports: Vec::new(),
            });
        }
    }
    let at = root as *mut lean_object;
    // SAFETY: a region's root, which stays (spec 003 FR17), its bytes a valid region's when it was asked.
    let says = std::sync::Arc::new(made(unsafe { lean_obj::ffi::borrow(&at) }));
    SHARED.look(&key, |r| {
        if let Some(r) = r.filter(is_its) {
            let _ = r.went_by.set(says.clone());
        }
    });
    says
}

impl SharedRegion {
    /// Whether its file was found the same since the import began whose files this thread reads
    /// ([`reading_for`]), and since the others were seen that it has taken ([`is_too_early`]): what one import asked answers for those that had begun (spec 044 FR22).
    fn found_the_same(&self) -> bool {
        let since = IMPORT.get();
        let at = self.same_at.load(std::sync::atomic::Ordering::Acquire);
        since != 0 && at >= since && !is_too_early(at, self.seen)
    }

    /// This one, and the earlier ones of its path.
    fn all(&self) -> impl Iterator<Item = &SharedRegion> {
        std::iter::once(self).chain(&self.earlier)
    }

    /// The region of the path that has the root `root`: this one, or an earlier one.
    fn of_root(&self, root: usize) -> Option<&SharedRegion> {
        self.all().find(|r| r.root == root)
    }

    /// Whether it's Windows' and lies in its file, where nobody can shorten or replace that meanwhile. (`is_mmap` is also said of a copy at its base address, but none of a file's is
    /// made as one: [`Where::AtBase`].)
    fn is_in_its_file(&self) -> bool {
        cfg!(windows) && self.is_mmap && matches!(self.read.source, Source::File(_))
    }

    /// Whether it's there still: on Windows one that lies in its file goes from there once each who was given it has let go of it ([`let_go`]).
    fn is_there(&self) -> bool {
        let readers = || self.readers.load(std::sync::atomic::Ordering::Relaxed);
        !self.is_in_its_file() || readers() != 0
    }

    /// It's given to somebody. (While the table is locked, so that nobody takes it from its place.)
    fn is_read(&self) {
        if self.is_in_its_file() {
            self.readers
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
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
            sealed: self.sealed.clone(),
        }
    }
}

/// The latest region of each file, by [`slean_olean::archive::path_key`] of its path. In shares (spec 010 FR117): every read of an import's walk comes here,
/// 8.3 million in 1,000 small modules over Mathlib, only to look. That's no wait, but a write into the lock's word, which was one for 176 threads. Whoever asks for
/// several files finds each as it is at a moment of its own: what a file says is asked of the file, never of two entries at once.
static SHARED: slean_base::shares::Shares<u128, SharedRegion> = slean_base::shares::Shares::new();

/// How many reads a region an earlier read loaded served (spec 011 FR32).
static SHARED_READS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Whether this process is known to read the same files again and again ([`share_regions`]).
static SHARING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether the import that comes is likely this process's only one ([`expect_one_import`]).
static ONE_IMPORT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 011 FR32: this process imports again and again (the REPL, `slean check`'s worker, a lake
/// worker), and calls this before its first import.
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

/// Whether something is recorded of what this process imports for other processes to go by ([`told_identity`]).
static RECORDED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// From now on each file is asked what its identity tells before it's read, for [`told_identity`]: 4 us a file.
pub fn ask_each_file() {
    RECORDED.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// What the identity `id` of the file `path`, about to be read as data, tells of its later changes: asked
/// where a later read or another process needs it ([`ask_each_file`]), or what may be recorded of the file, that it's valid
/// or that its list of names is right (`may_tell`: [`slean_olean::file::may_tell_all`]), isn't yet.
fn told_if_needed(
    path: &str,
    id: &FileId,
    policy: Policy,
    may_tell: impl Fn() -> bool,
) -> Option<Told> {
    let known = |policy| crate::valid_cache::known(id, policy);
    let lists = || Part::split(path).is_some_and(|(_, part)| Part::DATA.contains(&part));
    let recorded = || known(Policy::DATA) && (!lists() || known(Policy::LISTED) || !may_tell());
    let asked = RECORDED.load(std::sync::atomic::Ordering::Relaxed) || again_and_again();
    let needed = !policy.allow_code && (asked || !recorded());
    needed.then(|| slean_olean::file::told(path.as_ref(), id))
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
            took: TOOK.get().0,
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
    let (read, loaded, known, seen) = SHARED.look(&key, |r| {
        let r = r.filter(|r| r.is_there() && r.is_of(deps))?;
        r.is_read();
        Some((r.read.clone(), r.loaded(), r.found_the_same(), r.seen))
    })?;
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
        #[cfg(windows)]
        let_go(key, loaded.buffer as usize);
        return None;
    }
    takes(seen);
    SHARED_READS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    Some(loaded)
}

/// spec 044 FR56: the files that threads read as data now ([`read_file_with`]), each by one.
static READING: Turns<u128> = Turns::new();

/// The region that an earlier read of the file made ([`shared_read`]), waited for where another thread reads the file now; else the
/// caller's turn to read it.
///
/// (Of imports that began together each mapped the file at the same moment. One got the file's place in memory and the others had to
/// copy it, all of them under the one lock that a process's memory has: a `lake build` of 96 modules over Mathlib's `.olean` files stood
/// nearly still for 0.8 s.)
fn shared_or_turn(path: &str, key: u128, deps: &[RegionView]) -> Result<Loaded, Turn<u128>> {
    READING.there_or_turn(key, || shared_read(path, key, deps))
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
        let latest = SHARED.look(&key, |r| {
            r.map(|r| {
                let is_it = r.root == *root && r.is_there();
                (r.read.clone(), is_it, r.found_the_same())
            })
        });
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
    slean_base::desks::each(n, |k| {
        let _import = ReadsFor::new(since);
        let (i, key, r) = &by_digest[(from + k) % n];
        if *i < first.load(Relaxed) && !same_digest(&regions[*i].0, *key, r) {
            first.fetch_min(*i, Relaxed);
        }
    });
    Some(first.into_inner()).filter(|i| *i != usize::MAX)
}

/// The identity of the file that the region of root `root`, of the path `path`, was read from (that of
/// the file opened), and what that told of later changes to the file, where it was asked, before its bytes were read
/// ([`told_if_needed`]): only of [`Told::All`] may what is found out of them be recorded by it.
/// `Some(None)` when the path has a region, and none of this root. `None`: no read of this process loaded a region of it from
/// a file of its own (a part built from a pack's rows, or decoded from one).
///
/// (By the path alone, one of two imports at once was given the identity of the version that the other
/// had read since: what was found out of the old bytes was kept, and recorded, as of the new. And an import's region was of no
/// known file any more once the process had read the same file again: a file that nobody had touched counted as changed.)
pub fn identity_of(path: &str, root: usize) -> Option<Option<(FileId, Option<Told>)>> {
    let key = slean_olean::archive::path_key(path.as_bytes());
    SHARED.look(&key, |r| {
        let r = r?;
        let Some(SharedRegion { read, .. }) = r.of_root(root) else {
            return matches!(r.read.source, Source::File(_)).then_some(None);
        };
        match read.source {
            Source::File(id) => Some(Some((id, read.told))),
            Source::Bytes(_) => None,
        }
    })
}

/// The packs that regions were made from whose paths name no file ([`pack_of`]), by the regions' roots. (In shares, spec 010 FR117: whoever writes a module asks for each region of
/// its import. Each is there before anybody has the region, and stays.)
static FROM_PACKS: slean_base::shares::Shares<usize, slean_pack::raw::Key> =
    slean_base::shares::Shares::new();

/// The region of root `root` was made of the bytes that `pack` has for its path.
pub(crate) fn note_pack(root: usize, pack: slean_pack::raw::Key) {
    FROM_PACKS.insert(root, pack);
}

/// spec 014 FR104: the pack that the region of root `root` was made from, where a program read a module's part by the path that its file
/// would have, and only a pack holds it (spec 017 FR57).
pub fn pack_of(root: usize) -> Option<slean_pack::raw::Key> {
    FROM_PACKS.get(&root)
}

/// The file that the region of root `root`, of the path `path`, was read from, whatever was read of the path since ([`identity_of`]);
/// `None` where nobody knows, or it was none of its own.
pub fn file_of(path: &str, root: usize) -> Option<FileId> {
    let (id, _) = identity_of(path, root)??;
    Some(id)
}

/// spec 011 FR32: the identity of the file that the region of root `root`, of the path `path`, was read from
/// ([`identity_of`]), if it told of every change, having been asked before ([`ask_each_file`]): then it stands for the
/// region's bytes in what is recorded for other processes.
pub fn told_identity(path: &str, root: usize) -> Option<FileId> {
    let (id, told) = identity_of(path, root)??;
    (told == Some(Told::All)).then_some(id)
}

/// spec 011 FR32: the digest of the bytes that the region of root `root` was read from, of the file `path`: read again from
/// the file where it wasn't taken yet, which has to be the same version still. `None` when nothing says it any more, or the
/// region isn't of a file of its own ([`identity_of`]). (Not of the region: its pointers were fixed there, if it isn't at
/// its base address.)
pub fn bytes_of(path: &str, root: usize) -> Option<[u8; 32]> {
    let id = file_of(path, root)?;
    let key = slean_olean::archive::path_key(path.as_bytes());
    let read = SHARED.look(&key, |r| Some(r?.of_root(root)?.read.clone()))?;
    let taken = read.digest.is_some().then(|| read.take_digest()).flatten();
    taken.or_else(|| crate::valid_cache::digest_file(path, &id))
}

/// spec 043 FR25: the seal at the end of the region file `path`, and what it says, this user's word for what is in the
/// file; or what stock Lean says of a file that is no region file, and else why slean reads no such snapshot.
pub fn seal_of(path: &str) -> Result<(String, Vec<String>), String> {
    let e = |what: &str, e: std::io::Error| failed_to(what, path, &e);
    let file = std::fs::File::open(path).map_err(|x| e("open", x))?;
    let size = file.metadata().map_err(|x| e("stat", x))?.len();
    let header = Header::of(&file, size).map_err(|x| e("read", x))?;
    header.map_err(|w| w.at(path))?;
    let why = |why: &str| format!("failed to read '{path}': {why}");
    let seal = slean_olean::seal::end_of(&file, size as usize).map_err(|x| e("read", x))?;
    let seal = seal.ok_or_else(|| why(OF_NO_SAVE))?;
    let key = slean_olean::seal::key().map_err(|e| why(&e))?;
    let said = slean_olean::seal::said_at_end(&key, &seal).map_err(why)?;
    Ok((seal, said))
}

/// Why a snapshot isn't read that has no seal at its end, or one that says what this slean doesn't know.
pub const OF_NO_SAVE: &str =
    "it was cut short, or official Lean or another version of slean saved it: save it again";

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
    SHARED.look(&key, |r| {
        if let Some(r) = r.filter(|r| r.read.nth == read.nth) {
            r.same_at.fetch_max(at, std::sync::atomic::Ordering::AcqRel);
        }
    });
}

/// spec 011 FR32: whether the file `path`, of key `key`, holds the bytes it held at the read `read`: all of
/// them are read again, unless that was done since the import that asks began ([`reading_for`]) and since each file that it has taken was seen ([`is_too_early`]), and their
/// digest is the region's.
fn same_digest(path: &str, key: u128, read: &Read) -> bool {
    use std::sync::atomic::Ordering::Acquire;
    let (Source::File(id), Some(digest)) = (read.source, &read.digest) else {
        return false;
    };
    let mut compared = digest.compared.lock().unwrap_or_else(|e| e.into_inner());
    let since = IMPORT.get();
    if since != 0 && *compared >= since && !is_too_early(*compared, 0) {
        return true;
    }
    let at = IMPORT_CLOCK.load(Acquire);
    let told = slean_olean::file::told(path.as_ref(), &id);
    let of = read.take_digest();
    if of.is_none() || crate::valid_cache::digest_file(path, &id) != of {
        return false;
    }
    *compared = at;
    drop(compared);
    found_the_same(key, read, at);
    // (by its identity from now on, once that tells)
    if read.told != Some(told) {
        SHARED.change(key, |mut its| {
            if let Entry::Occupied(its) = &mut its
                && its.get().read.nth == read.nth
            {
                its.get_mut().read.told = Some(told);
            }
        });
    }
    true
}

/// spec 011 FR32: notes the region a read of the file of key `key`, begun at `at` of the [`IMPORT_CLOCK`],
/// loaded as data, `read` of it, with its dependencies `deps`, for later reads.
fn shared_note(key: u128, at: u64, read: Read, deps: &[RegionView], loaded: &Loaded) {
    let seen = saw_a_file();
    takes(seen);
    let region = SharedRegion {
        read,
        same_at: at.into(),
        seen,
        went_by: OnceLock::new(),
        deps: deps.iter().map(|d| d.begin).collect(),
        root: loaded.root as usize,
        buffer: loaded.buffer as usize,
        size: loaded.size,
        base_addr: loaded.base_addr,
        is_mmap: loaded.is_mmap,
        sealed: loaded.sealed.clone(),
        readers: 0.into(),
        earlier: Vec::new(),
    };
    region.is_read();
    SHARED.change(key, |its| {
        let mut its = match its {
            Entry::Occupied(its) => its,
            Entry::Vacant(its) => {
                its.insert(region);
                return;
            }
        };
        let mut was = its.insert(region);
        let mut earlier = std::mem::take(&mut was.earlier);
        if matches!(was.read.source, Source::File(_)) {
            earlier.push(was);
        }
        // (what lay where this one does was the same)
        earlier.retain(|e| e.buffer != loaded.buffer as usize);
        its.get_mut().earlier = earlier;
    });
}

/// Where a region's bytes lie.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Where {
    /// In the file, which is mapped at the region's base address.
    File,
    /// The same, where a region of the same bytes was that all who read it have freed ([`map_again`]).
    #[cfg(windows)]
    Again,
    /// In a copy at its base address: only of bytes that were given ([`read_bytes_with`]).
    AtBase,
    /// In a copy at another address, as something else lies at its base address.
    Elsewhere,
    /// In a copy on the heap, where the process has as many mappings as it may.
    Heap,
}

impl Where {
    /// `CompactedRegion.isMemoryMapped`
    fn is_mmap(self) -> bool {
        self.is_file() || self == Where::AtBase
    }

    fn is_file(self) -> bool {
        #[cfg(windows)]
        if self == Where::Again {
            return true;
        }
        self == Where::File
    }
}

/// Memory for a region of `size` bytes whose base address `base` isn't free: pages that nothing else is on, so that they can
/// be made read-only (spec 003 FR32), or else the heap's.
fn elsewhere(size: usize, base: u64) -> Option<(*mut u8, Where)> {
    if let Ok(p) = slean_olean::archive::map_at(-1, 0, size, base, true) {
        return Some((p, Where::Elsewhere));
    }
    // SAFETY: a heap buffer, which [`release`] frees.
    let p = unsafe { libc::malloc(size.max(1)) } as *mut u8;
    (!p.is_null()).then_some((p, Where::Heap))
}

/// spec 003 FR17: whether a region that a program frees can't be read any more (`SLEAN_DEBUG=freed-gone`).
fn freed_are_gone() -> bool {
    slean_base::debug("freed-gone")
}

/// The program is done with the region of `size` bytes at `buffer`, which it read from `path`: nothing can be read there any more, where [`freed_are_gone`].
/// (One on the heap, which shares its pages, stays as it is.) On Windows it's one less who was given it ([`let_go`]).
///
/// # Safety
/// A region that a read gave, once for each time that it was given. Nobody else was given it, where [`freed_are_gone`].
pub(crate) unsafe fn close_freed(path: &str, buffer: usize, size: usize) {
    #[cfg(unix)]
    if freed_are_gone() && buffer.is_multiple_of(slean_os::page_size()) {
        // SAFETY: whole pages, of a mapping of this region alone: the caller's contract.
        let done = unsafe { slean_olean::archive::close(buffer as *mut u8, size) };
        done.expect("a freed region is still readable");
    }
    let _ = (path, size);
    #[cfg(windows)]
    let_go(slean_olean::archive::path_key(path.as_bytes()), buffer);
}

/// spec 003 FR17: on Windows one who was given the region at `buffer` of the file of key `key` is done with it. With the last of them a region that lies in
/// its file goes from there, so that the program may write over the file. Its place stays taken, with nothing there: what slean keeps by an address means that
/// region still, as on the other systems, where it stays.
#[cfg(windows)]
fn let_go(key: u128, buffer: usize) {
    let its = SHARED.look(&key, |r| {
        let mut all = r?.all();
        let its = all.find(|r| r.buffer == buffer && r.is_in_its_file() && r.is_there())?;
        // (before it goes: the same bytes are known by it, should they be read again)
        Some(its.read.clone())
    });
    let Some(read) = its else {
        return;
    };
    read.take_digest();
    // (its place is this thread's alone: nobody is given it meanwhile)
    SHARED.change(key, |now| {
        let Entry::Occupied(now) = &now else {
            return;
        };
        let its = now
            .get()
            .all()
            .find(|r| r.read.nth == read.nth && r.is_there());
        let last =
            |r: &SharedRegion| r.readers.fetch_sub(1, std::sync::atomic::Ordering::Relaxed) == 1;
        if its.is_some_and(last) {
            // SAFETY: a view that `map_at` or `map_again` made, and nothing of slean's reads a region that all have let go of.
            unsafe { slean_olean::archive::take_out(buffer as *mut u8) };
        }
    });
}

/// spec 003 FR17: an import that this process keeps is given to somebody else as well: he was given its regions, too, `regions`, each by its path and its root, and
/// frees them by himself. `false`, and none is his, where one of them isn't there any more, which can only be on Windows.
pub fn are_read_again(regions: impl Iterator<Item = (String, usize)>) -> bool {
    if !cfg!(windows) {
        return true;
    }
    // (each is his from the moment that it's looked at, so nobody takes it from its place while the others are looked at. If one is gone, he gives back those that he had)
    let mut his = Vec::new();
    for (path, root) in regions {
        let key = slean_olean::archive::path_key(path.as_bytes());
        let is_his = SHARED.look(&key, |r| {
            // (what was made of a pack's rows is in no file)
            let Some(latest) = r else {
                return Some(None);
            };
            match latest.of_root(root) {
                Some(r) if r.is_there() => {
                    r.is_read();
                    Some(Some((key, r.buffer)))
                }
                None if matches!(latest.read.source, Source::Bytes(_)) => Some(None),
                _ => None,
            }
        });
        let Some(is_his) = is_his else {
            #[cfg(windows)]
            his.into_iter()
                .for_each(|(key, buffer)| let_go(key, buffer));
            return false;
        };
        his.extend(is_his);
    }
    true
}

/// What an import's first walk reads is let go of after the second ([`reading_for`]).
fn read_for_now(key: u128, loaded: Loaded) -> Loaded {
    let _ = key;
    #[cfg(windows)]
    LATER.with_borrow_mut(|l| {
        if let Some(l) = l {
            l.read.push((key, loaded.buffer as usize));
        }
    });
    loaded
}

/// On Windows: the file `file` of the path of key `key`, `size` bytes long, at its base address `base`, where nothing is but was once a region of the path's with
/// the same bytes that all have freed; and the digest of these. (It's this thread's turn to read the path, and nobody else puts anything there.)
#[cfg(windows)]
fn map_again(
    file: slean_olean::archive::RawFile,
    key: u128,
    size: usize,
    base: u64,
) -> Option<(*mut u8, [u8; 32])> {
    let was = SHARED.look(&key, |r| {
        let mut all = r?.all();
        let its = all.find(|r| r.buffer as u64 == base && r.size == size && !r.is_there())?;
        *its.read.digest.as_ref()?.of.get()?
    })?;
    let at = base as *mut u8;
    // SAFETY: an empty place, and what's put there is read while it's there.
    unsafe {
        let there = slean_olean::archive::put_back(file, size, at);
        let digest = || slean_base::hash::digest(std::slice::from_raw_parts(at, size));
        if there && digest() == was {
            return Some((at, was));
        }
        if there {
            slean_olean::archive::take_out(at);
        }
    }
    None
}

/// Frees the bytes of a region refused by its read ([`finish`]), which nothing refers to.
///
/// # Safety
/// `buffer`/`size`/`lies` must come from the read being refused.
unsafe fn release(buffer: *mut u8, size: usize, lies: Where) {
    // SAFETY: see the caller's contract.
    unsafe {
        match lies {
            Where::Heap => libc::free(buffer as *mut libc::c_void),
            #[cfg(windows)]
            Where::Again => slean_olean::archive::take_out(buffer),
            _ => slean_olean::archive::unmap_at(buffer, size),
        }
    }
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
/// (spec 017 FR22: [`Policy::DATA`] for every `.olean`, `.ir` and pickle region,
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
    let shareable = !policy.allow_code && !freed_are_gone();
    let key = slean_olean::archive::path_key(path.as_bytes());
    // (this thread's turn lasts until the region is noted, or refused)
    let _turn = match shareable.then(|| shared_or_turn(path, key, &deps)) {
        Some(Ok(l)) => return Ok(read_for_now(key, l)),
        Some(Err(turn)) => Some(turn),
        None => None,
    };
    let at = IMPORT_CLOCK.load(std::sync::atomic::Ordering::Acquire);
    let dep_views = deps.clone();
    // The read of the file, and what it read. `None`, but at the `last` try: the file changed under it, or ended before
    // the walk was through. (At the last it's walked where it's mapped, whatever becomes of it.)
    slean_base::toolchain::note_another_s_module(path.as_ref());
    let fresh = |last: bool| -> Result<Option<(Loaded, Read)>, String> {
        #[cfg(unix)]
        let (file, file_id, told, size, header, buffer, lies, head, began, known) = {
            let cpath = CString::new(path)
                .map_err(|_| format!("failed to open file '{path}': invalid path"))?;
            // SAFETY: a valid C string.
            let fd = unsafe { libc::open(cpath.as_ptr(), libc::O_RDONLY | libc::O_CLOEXEC) };
            if fd < 0 {
                return Err(format!("failed to open file '{path}': {}", failure()));
            }
            // SAFETY: the descriptor just opened, which nobody else has.
            let file = unsafe { std::fs::File::from_raw_fd(fd) };
            let fd = file.as_raw_fd();
            let is = of_open(&file);
            let (meta, file_id) =
                is.map_err(|_| format!("failed to stat file '{path}': {}", failure()))?;
            // (before its bytes are read)
            let may_tell = || slean_olean::file::may_tell_all(&file, &meta);
            let told = told_if_needed(path, &file_id, policy, may_tell);
            let size = meta.len() as usize;
            // The header, and the 16 bytes after it (a version 3 or 4 region's data length, the root
            // slot): read from the file, not through the mapping, so that loading a region touches none
            // of its pages (each first touch maps the 64 KiB around it: 2 GB of `import Mathlib`'s
            // resident memory was the first page of each of its 44,000 region files).
            let mut start = [0u8; HEADER_SIZE + 16];
            let n = readn(fd, &mut start);
            if n < 0 {
                return Err(format!("failed to read file '{path}': {}", failure()));
            }
            let header = Header::parse(&start[..n as usize]).map_err(|w| w.at(path))?;
            // A region file shorter than that (a module's 96-byte `.olean.server` or `.olean.private`:
            // the root slot alone) gives the bytes it has, the rest zero ([`finish`] reads only those
            // inside the file).
            let head: Option<[u8; 16]> = (n as usize >= HEADER_SIZE + 8)
                .then(|| start[HEADER_SIZE..].try_into().expect("16 bytes"));
            let began = Head::new(&start[..(n as usize).min(size)]);

            // At the base address (slean-olean's mapping), else a copy that the fixup walk relocates.
            let at_base = slean_olean::archive::map_at(fd, 0, size, header.base_addr, false);
            let (buffer, lies) = match at_base {
                Ok(p) => (p, Where::File),
                Err(errno) => {
                    let (p, lies) = elsewhere(size, header.base_addr)
                        .ok_or_else(|| allocation_failed(path, size, errno))?;
                    // SAFETY: a buffer of `size` bytes that nobody else has, filled from the file.
                    unsafe {
                        libc::lseek(fd, 0, libc::SEEK_SET);
                        let r = readn(fd, std::slice::from_raw_parts_mut(p, size));
                        if r < 0 || r as usize != size {
                            let error = (r < 0).then(failure);
                            release(p, size, lies);
                            return Err(read_failed(path, error));
                        }
                    }
                    (p, lies)
                }
            };
            (
                file, file_id, told, size, header, buffer, lies, head, began, None,
            )
        };
        #[cfg(windows)]
        let (file, file_id, told, size, header, buffer, lies, head, began, known) = {
            use std::io::{Read, Seek, SeekFrom};
            use std::os::windows::fs::OpenOptionsExt as _;
            use std::os::windows::io::AsRawHandle;
            use windows_sys::Win32::Storage::FileSystem::{FILE_SHARE_DELETE, FILE_SHARE_READ};
            // (not while somebody writes it)
            let mut how = std::fs::File::options();
            how.read(true)
                .share_mode(FILE_SHARE_READ | FILE_SHARE_DELETE);
            let mut file = how.open(path).map_err(|e| failed_to("open", path, &e))?;
            let (meta, file_id) = of_open(&file).map_err(|e| failed_to("stat", path, &e))?;
            let told = told_if_needed(path, &file_id, policy, || false);
            let size = meta.len() as usize;
            let mut start = [0u8; HEADER_SIZE];
            let mut n = 0usize;
            while n < HEADER_SIZE {
                let r = file.read(&mut start[n..]);
                let r = r.map_err(|e| failed_to("read", path, &e))?;
                if r == 0 {
                    break;
                }
                n += r;
            }
            let header = Header::parse(&start[..n]).map_err(|w| w.at(path))?;
            let began = Head::new(&start[..n.min(size)]);
            let handle = file.as_raw_handle() as isize;
            let base = header.base_addr;
            let at_base = slean_olean::archive::map_at(handle, 0, size, base, false);
            let again = || {
                let (p, digest) = map_again(handle, key, size, base)?;
                Some((p, Where::Again, Some(digest)))
            };
            let at_base = match at_base {
                Ok(p) => Some((p, Where::File, None)),
                Err(_) => shareable.then(again).flatten(),
            };
            let (buffer, lies, known) = match at_base {
                Some(it) => it,
                None => {
                    // (Lean's Windows reader names no mapping error.)
                    let (p, lies) = elsewhere(size, header.base_addr)
                        .ok_or_else(|| allocation_failed(path, size, 0))?;
                    // SAFETY: a buffer of `size` bytes that nobody else has, filled from `file`.
                    unsafe {
                        let ok = file.seek(SeekFrom::Start(0)).is_ok()
                            && file
                                .read_exact(std::slice::from_raw_parts_mut(p, size))
                                .is_ok();
                        if !ok {
                            release(p, size, lies);
                            return Err(format!("failed to read file '{path}'"));
                        }
                    }
                    (p, lies, None)
                }
            };
            (
                file,
                file_id,
                told,
                size,
                header,
                buffer,
                lies,
                None::<[u8; 16]>,
                began,
                known,
            )
        };
        // What will tell else, its digest: of any file that may be read again ([`again_and_again`]), or that
        // had to be copied. It's of the region's own bytes, whatever the file holds by then, and taken before
        // anything is read of them that an import uses: a mapping can show newer ones later, never older ones.
        let is_mmap = lies.is_mmap();
        let tells_all = told == Some(Told::All);
        let wanted = shareable && !tells_all && (!is_mmap || again_and_again());
        let at_base = is_mmap && deps.iter().all(|d| d.begin == d.base_addr);
        // (in an import's first walk, that of a file the process reads for the first time, recorded valid, is
        // taken after the walk, before the second one reads any of the region)
        let later = wanted
            && at_base
            && LATER.with_borrow(Option::is_some)
            && told.is_none_or(Told::lasts)
            && crate::valid_cache::known(&file_id, Policy::DATA)
            && SHARED.look(&key, |r| r.is_none());
        let bytes = Bytes {
            at: buffer as usize,
            size,
            is_mmap,
            head: began,
        };
        let digest = (wanted && !later).then(|| bytes.digest(known));
        if digest == Some(None) && !last {
            // SAFETY: nothing refers to the bytes yet.
            unsafe { release(buffer, size, lies) };
            return Ok(None);
        }
        let digested = wanted.then(|| Digest::new(digest, bytes));
        let read = Read::new(Source::File(file_id), told, digested);
        // (at the last try, one that changed under each read is known by no identity: it's walked, spec 017
        // FR22, and nothing is recorded of it)
        let id = (digest != Some(None)).then_some(file_id);
        let lasting = told.is_none_or(Told::lasts);
        // SAFETY: the buffer holds the file's `size` bytes.
        let finished = unsafe {
            finish(
                path,
                buffer,
                size,
                lies,
                &header,
                deps.clone(),
                policy,
                id,
                id.filter(|_| !last).map(|_| &file),
                head,
                digest.flatten(),
                lasting,
            )
        };
        let Some(finished) = finished.transpose() else {
            return Ok(None);
        };
        finished.map(|l| {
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
    Ok(read_for_now(key, loaded))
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
    let shareable = !policy.allow_code && !freed_are_gone();
    let source = shareable.then(|| Source::Bytes(slean_base::hash::digest(bytes)));
    let key = slean_olean::archive::path_key(path.as_bytes());
    if let Some(source) = source {
        let its = |r: &&SharedRegion| r.read.source == source && r.is_of(&deps);
        if let Some(loaded) = SHARED.look(&key, |r| r.filter(its).map(SharedRegion::loaded)) {
            SHARED_READS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return Ok(loaded);
        }
    }
    let dep_views = deps.clone();
    let header = Header::parse(bytes).map_err(|w| w.at(path))?;
    let size = bytes.len();
    // A fresh private anonymous mapping at the base address (slean-olean's), else at another.
    let at_base = slean_olean::archive::map_at(-1, 0, size, header.base_addr, false);
    let (buffer, lies) = at_base
        .ok()
        .map(|p| (p, Where::AtBase))
        .or_else(|| elsewhere(size, header.base_addr))
        .ok_or_else(|| format!("failed to read file '{path}'"))?;
    // SAFETY: a buffer of `size` bytes, filled with `bytes` before anything reads it, then owned by `finish` (released on
    // its failure).
    unsafe {
        std::ptr::copy_nonoverlapping(bytes.as_ptr(), buffer, size);
        let loaded = finish(
            path, buffer, size, lies, &header, deps, policy, None, None, None, None, false,
        )?;
        let loaded = loaded.expect("no file that could change");
        if let Some(source) = source {
            let read = Read::new(source, Some(Told::All), None);
            shared_note(key, 0, read, &dep_views, &loaded);
        }
        Ok(loaded)
    }
}

/// spec 017 FR22: whether the region files `parts` validate as Lean's reader would read them (a
/// module's `.olean` then its `.olean.server` and `.olean.private`, or its `.ir.sig` then `.ir`:
/// each with the earlier ones as dependency regions), reading them from disk without mapping
/// them ([`validate_file`]). Where each was recorded before ([`crate::valid_cache`]) none is walked; the parts that validate
/// are recorded. Lake counts a module whose files do not validate as unbuilt, and rebuilds it from its source.
pub fn parts_validate(parts: &[&str]) -> Result<(), String> {
    let ids: Vec<Option<FileId>> = parts.iter().map(slean_base::observe::file_id).collect();
    if ids.iter().all(|i| {
        i.as_ref()
            .is_some_and(|i| crate::valid_cache::known(i, Policy::DATA))
    }) {
        return Ok(());
    }
    // (data section base, size, object starts) of the parts read so far.
    let mut deps: Vec<(u64, u64, std::sync::Arc<Starts>)> = Vec::new();
    for path in parts {
        let failed = |e: std::io::Error| format!("failed to read '{path}': {e}");
        let file = std::fs::File::open(path).map_err(failed)?;
        let (id, told) = slean_olean::file::told_of(&file).map_err(failed)?;
        let lasting = told.lasts();
        let header = Header::of(&file, id.size()).map_err(failed)?;
        let header = header.map_err(|w| w.at(path))?;
        let refused = |r: String| format!("failed to read '{path}': {REFUSED}: {r}");
        let sections = header.sections_of(&file, id.size()).map_err(failed)?;
        let sections = sections.map_err(|r| refused(r.into()))?;
        if sections.code || header.pack_refs() {
            return Err(refused("code outside a snapshot slean sealed".into()));
        }
        let data = sections.data;
        let base = header.base_addr.checked_add(data.start as u64);
        let base = base.ok_or_else(|| refused("base address out of range".into()))?;
        let views: Vec<Dep> = deps
            .iter()
            .map(|(b, s, st)| Dep {
                base: *b,
                size: *s,
                starts: Some(st.clone()),
            })
            .collect();
        // (as [`finish`] records a file that it walks: one that changed meanwhile isn't)
        let seen = crate::valid_cache::known_file(&id, Policy::DATA, path, lasting);
        let starts = validate_file(&file, data.clone(), base, &views, Policy::DATA);
        let starts = starts
            .map_err(failed)?
            .map_err(|r| refused(r.to_string()))?;
        let same = || of_open(&file).is_ok_and(|(_, now)| now == id);
        if lasting && seen != crate::valid_cache::Seen::Known && same() {
            let digest = (seen == crate::valid_cache::Seen::Moved)
                .then(|| crate::valid_cache::digest_file(path, &id));
            let digest = digest.flatten().unwrap_or(crate::valid_cache::NO_DIGEST);
            crate::valid_cache::note(&id, Policy::DATA, &digest);
        }
        deps.push((base, data.len() as u64, std::sync::Arc::new(starts)));
    }
    Ok(())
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
    // (a region by itself leaves the list that is kept)
    if deps.is_empty() {
        return Ok(Default::default());
    }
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
fn validated()
-> &'static slean_base::sync::Mutex<slean_base::hash::table::FxHashMap<usize, Validated>> {
    static V: OnceLock<
        slean_base::sync::Mutex<slean_base::hash::table::FxHashMap<usize, Validated>>,
    > = OnceLock::new();
    V.get_or_init(Default::default)
}

/// How far each library has moved since a region with closures was saved, by its address then: from the library table,
/// which is what `b` begins with.
fn libraries_moved(b: &[u8]) -> Result<Vec<(usize, isize)>, String> {
    let truncated = || "truncated library table".to_string();
    let u32_at = |o: usize| {
        let b = b.get(o..).and_then(|b| b.first_chunk());
        b.map(|b| u32::from_le_bytes(*b)).ok_or_else(truncated)
    };
    let mut p = 4;
    let mut table: Vec<(u64, String, Option<String>)> = Vec::new();
    for _ in 0..u32_at(0)? {
        let old = b.get(p..).and_then(|b| b.first_chunk());
        let old = old.map(|b| u64::from_le_bytes(*b)).ok_or_else(truncated)?;
        let len = u32_at(p + 8)? as usize;
        p += 12;
        let id = String::from_utf8_lossy(b.get(p..p + len).ok_or_else(truncated)?);
        p += len;
        let (path, identity) = crate::libs::split_library_id(&id);
        table.push((old, path.to_string(), identity.map(str::to_string)));
    }
    // spec 043 FR10: a library linked again since the save refuses the region (its code
    // moved by the base address alone would land elsewhere), before anything is loaded.
    let mut other = table.iter().filter(|(_, path, saved)| {
        let now = crate::libs::library_identity(path);
        saved.is_some() && *saved != now
    });
    if let Some((_, path, _)) = other.next() {
        return Err(match path.as_str() {
            "" => "saved by another build of slean (its code is elsewhere)".to_string(),
            path => format!("library changed since the region was saved: '{path}'"),
        });
    }
    let current = loaded_libs();
    let moved = table.iter().map(|(old, path, _)| {
        let lib = current.iter().find(|l| l.id == *path).ok_or_else(|| {
            format!(
                "library required for closure relocation is not loaded in this process: '{path}'"
            )
        })?;
        Ok((*old as usize, lib.base_addr as isize - *old as isize))
    });
    let mut moved = moved.collect::<Result<Vec<_>, String>>()?;
    moved.sort();
    Ok(moved)
}

/// The processing common to a region read from its file and from memory: validation (spec
/// 017 FR22), the v3 closure and library tables, then the pointer fixup (`region_reader`). `head`:
/// the 16 bytes after the header, read from the file, which the region's pages need not be touched
/// for. `digest`: its bytes', when its identity may be that of other bytes too. `lasting`: whether it
/// tells of any later change, by this machine's clock: the file, found valid, is recorded so by it
/// for other processes (spec 017 FR22). `file`: that of the identity `id`, open; `None` is returned, and nothing loaded, when
/// it changed while it was walked.
#[allow(clippy::too_many_arguments)]
unsafe fn finish(
    path: &str,
    buffer: *mut u8,
    size: usize,
    lies: Where,
    header: &Header,
    deps: Vec<RegionView>,
    policy: Policy,
    id: Option<FileId>,
    file: Option<&std::fs::File>,
    head: Option<[u8; 16]>,
    digest: Option<[u8; 32]>,
    lasting: bool,
) -> Result<Option<Loaded>, String> {
    let fail = |m: String| -> Result<Option<Loaded>, String> {
        // SAFETY: the buffer was set up above and nothing refers to it yet.
        unsafe { release(buffer, size, lies) };
        Err(format!("failed to read '{path}': {m}"))
    };
    let is_mmap = lies.is_mmap();
    // SAFETY: `buffer` holds `size` bytes.
    let bytes = unsafe { std::slice::from_raw_parts(buffer, size) };
    let sections = match header.sections(bytes, head) {
        Ok(s) => s,
        Err(e) => return fail(e.into()),
    };
    let (data_off, data_sz) = (sections.data.start, sections.data.len());
    // A region that may hold code is read only if it's a snapshot that this user's slean saved (Lean's `--incr-save`,
    // sealed when written) and unchanged since, as its own (spec 017 FR22, spec 036 FR3). Any other is refused
    // before its tables are read: the libraries they name are loaded below.
    let mut policy = policy;
    let mut sealed = None;
    // (v4.37 writes one format, so what a region holds tells: closures, or references to a pack's objects, spec 017 FR54.
    // One with neither has a seal where it was saved with `allowClosures := true`: a reference may be in it, or a thunk.)
    if !policy.allow_code {
        let its = slean_olean::seal::split_end(bytes).and_then(|(region, seal)| {
            let key = slean_olean::seal::key().ok()?;
            let said = slean_olean::seal::said_at_end(&key, seal).ok()?;
            let of = slean_olean::seal::holds(&slean_base::hash::digest(region));
            (said.first() == Some(&of)).then(|| seal.into())
        });
        if its.is_none() && (sections.code || header.pack_refs()) {
            let what = if sections.code {
                "closures"
            } else {
                "references to packs"
            };
            return fail(format!(
                "{REFUSED}: a region with {what} that this user's slean did not save, or changed since"
            ));
        }
        if its.is_some() {
            sealed = its;
            policy = Policy::SEALED;
        }
    }
    // The closure table (8-byte offsets), read in place: one entry per closure.
    let closure_table = &bytes[sections.closures.clone()];
    let mut lib_relocs = Vec::new();
    if !closure_table.is_empty() {
        lib_relocs = match libraries_moved(&bytes[sections.closures.end..]) {
            Ok(moved) => moved,
            Err(e) => return fail(e),
        };
    }
    // spec 017 FR54: a snapshot's references to pack-built objects (sealed: above).
    let pack_refs = header.pack_refs();
    // spec 017 FR22: the data's addresses, from the header's base address, are addresses (a base
    // the data's end would wrap past is no region's)
    let Some(data_base) = (header.base_addr as usize)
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
            crate::valid_cache::known_file(i, Policy::DATA, path, lasting)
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
        let data = data_off..data_off + data_sz;
        let walked = match file.filter(|_| is_mmap) {
            // The file and not its mapping: what of that is read later comes from the page cache as before, and none of
            // it is this process's until then. The bytes are the same: the open file's, which didn't change meanwhile.
            Some(file) => {
                let walked = validate_file(file, data, data_base, &views, policy);
                let same = || of_open(file).ok().map(|(_, now)| now) == id;
                match walked {
                    Ok(walked) if same() => walked,
                    _ => {
                        // SAFETY: the buffer was set up by the caller and nothing refers to it yet.
                        unsafe { release(buffer, size, lies) };
                        return Ok(None);
                    }
                }
            }
            None => validate(&bytes[data], data_base, &views, policy),
        };
        match walked {
            Ok(s) => StartsOf::Walked(std::sync::Arc::new(s)),
            Err(r) => return fail(format!("{REFUSED}: {r}")),
        }
    };
    // Recorded once walked; with the digest of the bytes where its change time alone had moved since it was recorded last:
    // the next move is checked by that (spec 017 FR22).
    let walked = (!cached && policy == Policy::DATA && id.is_some()).then(|| match (digest, &id) {
        (Some(d), _) => d,
        (None, Some(id)) if seen == crate::valid_cache::Seen::Moved => {
            crate::valid_cache::digest_file(path, id).unwrap_or(crate::valid_cache::NO_DIGEST)
        }
        _ => crate::valid_cache::NO_DIGEST,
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
    // spec 017 FR28: (one that's walked for its digest alone was validated before, and so was what its module imports)
    if matches!(starts, StartsOf::Walked(_))
        && !id
            .as_ref()
            .is_some_and(|i| crate::valid_cache::known(i, Policy::DATA))
    {
        slean_olean::prevalidate::set_validator(parts_validate);
        slean_olean::prevalidate::is_new(path);
    }
    // spec 003 FR32: the reader writes what it fixes, and Lean's code a snapshot's `IO.Ref`s. Nothing else writes into a
    // region. (A file's mapping isn't writable before that, a copy is.)
    let fixed = !at_base || lib_relocs.iter().any(|l| l.1 != 0);
    let writes = |may: bool| match lies {
        Where::Heap => Ok(()),
        // SAFETY: the region's own mapping, the file's where `may` is true; nothing writes there once it's false.
        _ => unsafe { slean_olean::archive::let_write(buffer, size, may) },
    };
    if lies.is_file()
        && (fixed || policy.allow_code)
        && let Err(e) = writes(true)
    {
        return fail(slean_base::mem::why_not_mapped(&e));
    }
    // SAFETY: the reader stays inside the data section.
    match unsafe { r.read(&lib_relocs, closure_table) } {
        Ok(root) => {
            if (fixed || !lies.is_file())
                && !policy.allow_code
                && let Err(e) = writes(false)
            {
                return fail(slean_base::mem::why_not_mapped(&e));
            }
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
            Ok(Some(Loaded {
                root,
                buffer,
                size,
                base_addr: header.base_addr as usize,
                is_mmap,
                sealed,
            }))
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

    /// spec 036 FR3: a region file whose buffer cannot be allocated, or whose read into it comes out
    /// short, is reported in Lean v4.37's words: the size, why the mapping failed and on Linux a
    /// hint at the mapping limit, and the read's error.
    #[test]
    fn region_read_failures_are_told_in_lean_v4_37s_words() {
        use slean_rt::io::c_words;
        let enomem = c_words(libc::ENOMEM);
        assert_eq!(
            allocation_failed("M.olean", 4096, 0),
            "failed to allocate 4096 bytes for file 'M.olean'"
        );
        let after = allocation_failed("M.olean", 4096, libc::ENOMEM);
        assert!(after.starts_with(&format!(
            "failed to allocate 4096 bytes for file 'M.olean' after mapping it failed: {enomem}"
        )));
        assert_eq!(
            after.contains("`sysctl vm.max_map_count=1048576`"),
            cfg!(target_os = "linux")
        );
        assert_eq!(
            allocation_failed("M.olean", 4096, libc::EEXIST),
            format!(
                "failed to allocate 4096 bytes for file 'M.olean' after mapping it failed: {}",
                c_words(libc::EEXIST)
            )
        );
        assert_eq!(
            read_failed("M.olean", Some(c_words(libc::EIO))),
            format!("failed to read file 'M.olean': {}", c_words(libc::EIO))
        );
        assert_eq!(
            read_failed("M.olean", None),
            "failed to read file 'M.olean'"
        );
    }

    /// spec 017 FR22, spec 036 FR3: the data of a region whose sections follow it, as Lean writes it, is what validates,
    /// and its closure and library tables come after.
    #[test]
    fn a_region_with_tables_is_checked_on_its_data() {
        let v4 = readable();
        let header = Header::parse(&v4).unwrap();
        let sections = header.sections(&v4, None).unwrap();
        let data = sections.data;
        assert_eq!((data.start, sections.code), (HEADER_SIZE + 8, false));
        assert_eq!(
            v4.len(),
            data.end + 8,
            "the closure and library tables follow the data"
        );
        let base = u64::from_le_bytes(v4[80..88].try_into().unwrap()) + data.start as u64;
        assert!(validate(&v4[data], base, &[], Policy::DATA).is_ok());
    }

    /// spec 017 FR22: Lake's check of a module's files refuses one that may hold code, or that refers to a pack's objects.
    #[test]
    fn a_modules_files_hold_no_code() {
        let dir = std::env::temp_dir().join(format!("slean-no-code-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("A.olean");
        let checked = |bytes: &[u8]| {
            std::fs::write(&file, bytes).unwrap();
            parts_validate(&[file.to_str().unwrap()])
        };
        let good = readable();
        assert_eq!(checked(&good), Ok(()));
        let mut refs = good.clone();
        refs[6] |= slean_olean::header::FLAG_PACK_REFS;
        // (a closure's function, where the table of them has none in `good`)
        let mut code = good.clone();
        let table = code.len() - 8;
        code[table] = 1;
        code.splice(table + 4..table + 4, 0u64.to_le_bytes());
        for bytes in [refs, code] {
            let e = checked(&bytes).unwrap_err();
            assert!(
                e.contains("code outside a snapshot") && e.contains(REFUSED),
                "{e}"
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Where a region's data begins in its file: after the header and the data's length.
    const DATA: usize = HEADER_SIZE + 8;

    /// The data of the region file `file`, before its two tables, which are empty.
    fn data(file: &mut [u8]) -> &mut [u8] {
        let end = file.len() - 8;
        &mut file[DATA..end]
    }

    /// A region `read_bytes_with` reads: of this build's flags, in the only format Lean v4.37.0 reads.
    fn readable() -> Vec<u8> {
        Compactor::new(0x1000_0000)
            .write_part(
                &One,
                Child::Obj(0),
                slean_base::lean_release::VERSION,
                slean_base::lean_release::GITHASH,
                crate::FLAGS,
                4,
            )
            .unwrap()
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
        let version = slean_base::lean_release::GITHASH;
        Compactor::new(base)
            .write_part(
                &Text(text),
                Child::Obj(0),
                slean_base::lean_release::VERSION,
                version,
                crate::FLAGS,
                4,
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
        let version = slean_base::lean_release::GITHASH;
        let mut first = Compactor::new(base)
            .write_part(
                &Pair(texts),
                Child::Obj(0),
                slean_base::lean_release::VERSION,
                version,
                crate::FLAGS,
                4,
            )
            .unwrap();
        // The data's first word is the root; two empty tables follow the data.
        let data = DATA;
        let word = |b: &[u8], at: usize| u64::from_le_bytes(b[at..at + 8].try_into().unwrap());
        let pair = (word(&first, data) - base) as usize;
        let strings = [0, 1].map(|i| word(&first, pair + 8 * (1 + i)));
        let mut second = first[..HEADER_SIZE].to_vec();
        second[HEADER_SIZE - 8..].copy_from_slice(&next.to_le_bytes());
        second.extend(8u64.to_le_bytes());
        second.extend(strings[0].to_le_bytes());
        second.extend([0; 8]);
        first[data..data + 8].copy_from_slice(&strings[root].to_le_bytes());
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
        let s =
            unsafe { std::ffi::CStr::from_ptr(lean_string_cstr(root as *mut lean_object).cast()) };
        s.to_str().unwrap().to_string()
    }

    /// The [`IMPORT_CLOCK`] value of an import that begins now (the tests share the clock).
    fn an_import() -> u64 {
        IMPORT_CLOCK.fetch_add(1, std::sync::atomic::Ordering::AcqRel) + 1
    }

    fn in_modules(is_module: bool) -> WentBy {
        WentBy {
            is_module,
            imports: Vec::new(),
        }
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
                let id = slean_base::observe::file_id(&path).unwrap();
                crate::valid_cache::note(&id, Policy::DATA, &crate::valid_cache::NO_DIGEST);
            };
            recorded();
            // SAFETY: regions of the test's own.
            let read = || unsafe { read_file_with(&path, vec![], Policy::DATA) }.unwrap();
            // what a walk goes by, and what the import then finds
            let went_by = || {
                let root = read().root as usize;
                let made = move |_: &lean_obj::Obj| in_modules(text_at(root) == "y");
                (gone_by(&path, root, made).is_module, root)
            };
            let import = |since| {
                let (by, root) = reading_for(since, went_by);
                (by, text_at(root), root)
            };
            let digested = || {
                let digest = SHARED.look(&key, |r| r.unwrap().read.digest.clone());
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
                let by = gone_by(&path, root, move |_| in_modules(text_at(root) == "x"));
                hold(&mut map, b"x");
                by.is_module
            });
            assert_eq!((by_x, walks), (true, 2), "in {dir:?}");
            // damaged: none of its bytes is read before they are compared
            assert_eq!(text_at(read().root as usize), "x");
            SHARED.remove(&key);
            assert_eq!(text_at(read().root as usize), "x");
            data(&mut map).fill(0x12);
            let refused = reading_for(an_import(), || {
                // SAFETY: as `read`'s.
                let l = unsafe { read_file_with(&path, vec![], Policy::DATA) }?;
                let root = l.root as usize;
                gone_by(&path, root, move |_| in_modules(text_at(root) == "y"));
                Ok::<_, String>(root)
            });
            assert!(refused.is_err_and(|e| e.contains(REFUSED)), "in {dir:?}");
            drop(map);
            std::fs::remove_file(&path).unwrap();
        }
    }

    /// spec 003 FR17: on Windows a program may write over a file once the region was freed as often as it was given, and not before: to who read it, to an import,
    /// however often that walked over it, and to who got one again that was kept. What another version says lies elsewhere then, and the same bytes lie where
    /// they lay.
    #[test]
    #[cfg(windows)]
    fn a_region_goes_from_its_file_with_its_last_reader() {
        let base = 0x23_4500_0000;
        let dir = std::env::temp_dir().join(format!("slean-views-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("M.olean");
        let path = path.to_str().unwrap();
        let write = |text: &'static [u8]| std::fs::write(path, region_of(text, base));
        // SAFETY: regions of the test's own.
        let read = || unsafe { read_file_with(path, vec![], Policy::DATA) }.unwrap();
        // SAFETY: once for each that was read, and it isn't looked at afterwards.
        let free = |l: &Loaded| unsafe { close_freed(path, l.buffer as usize, l.size) };
        let says = |l: &Loaded| (text_at(l.root as usize), l.buffer as u64 == base);

        write(b"x").unwrap();
        let (one, two) = (read(), read());
        assert!(write(b"y").is_err());
        free(&one);
        assert_eq!(says(&two), ("x".into(), true));
        assert!(write(b"y").is_err());
        free(&two);
        write(b"x").unwrap();
        let import = || reading_for(an_import(), read);
        let first = import();
        let kept = || [(path.to_owned(), first.root as usize)].into_iter();
        assert!(import().buffer == first.buffer && are_read_again(kept()));
        for _ in 0..3 {
            assert_eq!(says(&first), ("x".into(), true));
            assert!(write(b"y").is_err());
            free(&first);
        }
        assert!(!are_read_again(kept()));
        write(b"y").unwrap();
        let other = read();
        assert_eq!(says(&other), ("y".into(), false));
        write(b"x").unwrap();
        let again = read();
        assert_eq!(says(&again), ("x".into(), true));
        assert_eq!(says(&other), ("y".into(), false));
        // while others read it and free it
        slean_base::sync::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| {
                    for _ in 0..200 {
                        let its = read();
                        assert_eq!(says(&its), ("x".into(), true));
                        free(&its);
                    }
                });
            }
        });
        free(&again);
        for _ in 0..200 {
            let its = read();
            assert_eq!(says(&its), ("x".into(), true));
            free(&its);
            write(b"y").unwrap();
            write(b"x").unwrap();
        }
        std::fs::remove_dir_all(&dir).unwrap();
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
        std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(200));
        for (before, moved, at, map, paths, other) in modules {
            let what =
                format!("read before: {before}, root moved: {moved}, stored before step {at}");
            for p in &paths {
                let id = slean_base::observe::file_id(&p).unwrap();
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
                    gone_by(&paths[i], roots[i], |o| in_modules(is_y(o))).is_module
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

    /// spec 044 FR22: two imports have begun, and one has asked for `Y`. Then a build puts a new `Y` there, and a new `X`, which imports it. The other import takes that `X`, and then `Y`: what was asked
    /// for before `X` was seen is no answer for it. On disk, and on tmpfs, where a file's bytes tell.
    #[test]
    #[cfg(target_os = "linux")]
    fn what_was_asked_before_a_file_was_seen_is_asked_again() {
        let dirs = [std::env::temp_dir(), "/dev/shm".into()];
        for dir in dirs.iter().filter(|d| d.is_dir()) {
            let dir = dir.join(format!("slean-too-early-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            let [x, y] = ["X", "Y"].map(|m| dir.join(m).to_str().unwrap().to_string());
            let put = |path: &str, text, base| {
                let next = format!("{path}.new");
                std::fs::write(&next, region_of(text, base)).unwrap();
                std::fs::rename(&next, path).unwrap();
            };
            let text = |path: &str| {
                // SAFETY: regions of the test's own.
                let l = unsafe { read_file_with(path, vec![], Policy::DATA) };
                text_at(l.unwrap().root as usize)
            };
            put(&y, b"o", 0x2910_0000);
            put(&x, b"o", 0x2920_0000);
            let [one, other] = [an_import(), an_import()];
            let _other = ReadsFor::new(other);
            {
                let _one = ReadsFor::new(one);
                assert_eq!(text(&y), "o");
            }
            put(&y, b"n", 0x2930_0000);
            put(&x, b"n", 0x2940_0000);
            assert_eq!([text(&x), text(&y)], ["n"; 2], "in {dir:?}");
            let _one = ReadsFor::new(one);
            assert_eq!([text(&y), text(&x)], ["n"; 2], "in {dir:?}");
            std::fs::remove_dir_all(&dir).unwrap();
        }
    }

    /// spec 044 FR22, spec 011 FR32: two imports have begun, and one has asked for `Y`. Then `Y` is changed by a store through a mapping, which leaves its identity as it is, and a new `X` put there, which
    /// goes by that. The other import takes that `X`, and then another region of `Y` than the first one: that somebody compared its bytes before `X` was seen says nothing. (Where the first one's
    /// file is mapped it shows the new bytes, too, which nobody has looked through. So it goes by where the regions lie.)
    #[test]
    #[cfg(target_os = "linux")]
    fn bytes_that_were_compared_before_a_file_was_seen_are_compared_again() {
        let shm = std::path::Path::new("/dev/shm");
        let temp = std::env::temp_dir();
        let dir = if shm.is_dir() { shm } else { &temp };
        let dir = dir.join(format!("slean-compared-early-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let [x, y, z] = ["X", "Y", "Z"].map(|m| dir.join(m).to_str().unwrap().to_string());
        let [old, new] = [b"o", b"n"].map(|text| region_of(text, 0x2950_0000));
        std::fs::write(&y, &old).unwrap();
        std::fs::write(&z, region_of(b"z", 0x2970_0000)).unwrap();
        let file = std::fs::File::options().read(true).write(true).open(&y);
        let mut map = slean_olean::archive::map_writable(&file.unwrap()).unwrap();
        // (the first store to the page is dated. And from three seconds on the identity tells enough for other processes, never for this one.)
        map[0] = old[0];
        std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(50));
        let at = |path: &str| {
            // SAFETY: regions of the test's own.
            let l = unsafe { read_file_with(path, vec![], Policy::DATA) };
            l.unwrap().root as usize
        };
        let is_y = || slean_base::observe::file_id(&y);
        let [one, other] = [an_import(), an_import()];
        let first = {
            let _one = ReadsFor::new(one);
            [at(&y), at(&z)]
        };
        let was = is_y();
        map.copy_from_slice(&new);
        assert_eq!(is_y(), was, "the store is dated by now: change this test");
        std::fs::write(&x, region_of(b"n", 0x2960_0000)).unwrap();
        // (both walks of it)
        let found = reading_for(other, || {
            let x = at(&x);
            (text_at(x), [at(&y), at(&z)])
        });
        assert_eq!(found.0, "n");
        assert_ne!(found.1[0], first[0], "the region that was compared early");
        assert_eq!(text_at(found.1[0]), "n");
        assert_eq!(found.1[1], first[1], "nobody has changed it");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 044 FR22: which answers count for an import, by the others that it has taken; and what one has taken counts for no other import, and for no other thread.
    #[test]
    fn an_answer_counts_unless_a_later_file_was_taken() {
        let _import = ReadsFor::new(an_import());
        let [a, b, c] = [(); 3].map(|()| saw_a_file());
        assert!(a < b && b < c);
        assert!(!is_too_early(a, a), "it has taken nothing");
        takes(b);
        assert!(is_too_early(a, a) && !is_too_early(b, a) && !is_too_early(c, a));
        assert!(
            !is_too_early(a, b),
            "its own number says nothing against it"
        );
        takes(a);
        takes(b);
        assert!(
            !is_too_early(a, b) && is_too_early(a - 1, b),
            "another's does"
        );
        {
            let _another = ReadsFor::new(an_import());
            assert!(!is_too_early(a, a));
            takes(c);
        }
        assert!(!is_too_early(b, a), "that's the other one's");
        takes(c);
        assert!(is_too_early(b, a) && is_too_early(a, c) && !is_too_early(b, c));
        let elsewhere = slean_base::sync::scope(|s| s.spawn(|| is_too_early(a, a)).join());
        assert!(!elsewhere.unwrap());
    }

    /// spec 003 FR32: a region's memory is read-only once it's read, whether its file is mapped at its base address, or its
    /// bytes were copied to another one and its pointers fixed; but for a snapshot's, whose `IO.Ref`s Lean's code writes.
    #[test]
    #[cfg(target_os = "linux")]
    fn a_region_that_was_read_is_read_only() {
        let access = |l: &Loaded| {
            let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
            let whole = |line: &&str| {
                let (from, to) = line.split(' ').next().unwrap().split_once('-').unwrap();
                let [from, to] = [from, to].map(|at| usize::from_str_radix(at, 16).unwrap());
                from <= l.buffer as usize && l.buffer as usize + l.size <= to
            };
            let line = maps.lines().find(whole).expect("one mapping has all of it");
            line.split(' ').nth(1).unwrap().to_string()
        };
        let dir = std::env::temp_dir().join(format!("slean-read-only-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = |name: &str| dir.join(name).to_str().unwrap().to_string();
        let read = |name: &str, bytes: Vec<u8>, policy| {
            std::fs::write(path(name), bytes).unwrap();
            // SAFETY: regions of the test's own.
            let l = unsafe { read_file_with(&path(name), vec![], policy) }.unwrap();
            (l.is_mmap, access(&l), text_at(l.root as usize))
        };
        let of = |name: &str, bytes: Vec<u8>| {
            // SAFETY: as above.
            let l = unsafe { read_bytes_with(name, &bytes, vec![], Policy::DATA) }.unwrap();
            (l.is_mmap, access(&l), text_at(l.root as usize))
        };
        let is = |at_base: bool, access: &str, text: &str| {
            (at_base, access.to_string(), text.to_string())
        };
        let (first, second, third) = (0x2400_0000, 0x2500_0000, 0x2600_0000);
        let file = |text, base| region_of(text, base);
        assert_eq!(
            read("A.olean", file(b"a", first), Policy::DATA),
            is(true, "r--p", "a")
        );
        assert_eq!(
            read("B.olean", file(b"b", first), Policy::DATA),
            is(false, "r--p", "b")
        );
        assert_eq!(of("C.olean", file(b"c", second)), is(true, "r--p", "c"));
        assert_eq!(of("D.olean", file(b"d", second)), is(false, "r--p", "d"));
        assert_eq!(
            read("E", file(b"e", third), Policy::SEALED),
            is(true, "rw-p", "e")
        );
        assert_eq!(
            read("F", file(b"f", third), Policy::SEALED),
            is(false, "rw-p", "f")
        );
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
        // (where nothing is on any system: a program for macOS has nothing below 4 GiB)
        let region = |text| region_of(text, 0x2000_2000_0000);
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
            let now = Source::File(slean_base::observe::file_id(&path).unwrap());
            SHARED.change(key, |its| {
                let Entry::Occupied(mut its) = its else {
                    panic!("read before");
                };
                let r = &mut its.get_mut().read;
                (r.source, r.told) = (now, Some(Told::Most));
                r.digest = was.map(|b| taken(slean_base::hash::digest(b)));
            });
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
            let id = slean_base::observe::file_id(&path).unwrap();
            crate::valid_cache::note(&id, Policy::DATA, &slean_base::hash::digest(b));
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
        data(&mut bad).fill(0xff);
        std::fs::write(&path, &bad).unwrap();
        unseen(Some(&y));
        let e = read().unwrap_err();
        assert!(e.contains(REFUSED), "{e}");
        assert_eq!(text(&third), "y", "the earlier ones stay");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR32: a region is known by the file that it was read from, and its bytes by their digest, whatever later reads of the
    /// path made: of the same file (the table made to say what `lean` finds of its import's: nothing that would know the file
    /// again), and of another version. Its bytes are asked of the file only while that's the same.
    #[test]
    #[cfg(unix)]
    fn an_earlier_region_is_known_by_the_file_it_was_read_from() {
        let region = |text| region_of(text, 0x2700_0000);
        let dir = std::env::temp_dir().join(format!("slean-earlier-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("M.olean").to_str().unwrap().to_string();
        let key = slean_olean::archive::path_key(path.as_bytes());
        let read = || {
            // SAFETY: regions of the test's own.
            let l = unsafe { read_file_with(&path, vec![], Policy::DATA) };
            let root = l.unwrap().root as usize;
            SHARED.change(key, |its| {
                let Entry::Occupied(mut its) = its else {
                    panic!("just read");
                };
                let r = &mut its.get_mut().read;
                (r.told, r.digest) = (None, None);
            });
            root
        };
        let now = || slean_base::observe::file_id(&path).unwrap();
        let known = |root: usize| identity_of(&path, root).unwrap().map(|(id, _)| id);
        let digest = |b: &[u8]| Some(slean_base::hash::digest(b));

        let (x, y) = (region(b"x"), region(b"y"));
        std::fs::write(&path, &x).unwrap();
        let of_x = now();
        let (first, second) = (read(), read());
        assert_ne!(first, second, "two regions of one file");
        assert_eq!([known(first), known(second)], [Some(of_x); 2]);
        assert_eq!(
            [bytes_of(&path, first), bytes_of(&path, second)],
            [digest(&x); 2]
        );

        // (another file, whatever the clock says)
        let next = dir.join("next");
        std::fs::write(&next, &y).unwrap();
        std::fs::rename(&next, &path).unwrap();
        let third = read();
        assert_ne!(now(), of_x);
        assert_eq!([known(first), known(second)], [Some(of_x); 2]);
        assert_eq!(known(third), Some(now()));
        assert_eq!([bytes_of(&path, first), bytes_of(&path, second)], [None; 2]);
        assert_eq!(bytes_of(&path, third), digest(&y));
        assert_eq!([known(0), told_identity(&path, first)], [None; 2]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 011 FR32: two regions of a file that was changed between their reads, and kept its identity (a store through a mapping, which
    /// tmpfs doesn't date, and a disk only if it has written the page back since the last one, whenever that is): what each was read from is
    /// what its own read found.
    #[test]
    #[cfg(target_os = "linux")]
    fn two_regions_of_one_identity_have_their_own_bytes() {
        let shm = std::path::Path::new("/dev/shm");
        let temp = std::env::temp_dir();
        let dir = if shm.is_dir() { shm } else { &temp };
        let dir = dir.join(format!("slean-one-identity-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("M.olean").to_str().unwrap().to_string();
        let (x, y) = (region_of(b"x", 0x2700_0000), region_of(b"y", 0x2700_0000));
        std::fs::write(&path, &x).unwrap();
        let file = std::fs::File::options()
            .read(true)
            .write(true)
            .open(&path)
            .unwrap();
        let mut map = slean_olean::archive::map_writable(&file).unwrap();
        // (the first store to the page is dated)
        map[0] = x[0];
        std::thread::sleep(std::time::Duration::from_millis(1100));
        let read = || {
            // SAFETY: regions of the test's own.
            let l = unsafe { read_file_with(&path, vec![], Policy::DATA) };
            l.unwrap().root as usize
        };
        let was = slean_base::observe::file_id(&path);
        let first = reading_for(an_import(), read);
        map.copy_from_slice(&y);
        assert_eq!(
            slean_base::observe::file_id(&path),
            was,
            "the store is dated by now: change this test"
        );
        let second = reading_for(an_import(), read);
        assert_ne!(first, second);
        let digest = |b: &[u8]| Some(slean_base::hash::digest(b));
        assert_eq!(
            [bytes_of(&path, first), bytes_of(&path, second)],
            [digest(&x), digest(&y)]
        );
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
                data(&mut map).fill(0x12);
                begun.send(()).unwrap();
                while !stop.load(Relaxed) {
                    for damage in [0x13, 0x12] {
                        data(std::hint::black_box(&mut map)).fill(damage);
                    }
                }
            });
            begins.recv().unwrap();
            let read = |_: &u32| {
                let id = slean_base::observe::file_id(&path).unwrap();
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

    /// spec 044 FR56: a file that many threads come to at once is read by one of them, at its own place, and the others have that
    /// region; one that is refused is refused for each, in the same words, and no thread waits for ever.
    #[test]
    fn threads_that_come_to_one_file_at_once_have_one_region() {
        let dir = std::env::temp_dir().join(format!("slean-at-once-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (i, damaged) in (0..40).flat_map(|i| [(i, false), (i, true)]) {
            let path = dir.join(format!("M{i}{damaged}.olean"));
            let base = 0x2000_6000_0000 + 0x2_0000 * i as u64;
            let mut bytes = region_of(b"x", base);
            if damaged {
                // (in the first object: from Lean v4.37 on the data's length stands before it, and more behind the data)
                bytes[HEADER_SIZE + 8..HEADER_SIZE + 16].fill(0x12);
            }
            std::fs::write(&path, bytes).unwrap();
            let path = path.to_str().unwrap();
            let all = std::sync::Barrier::new(8);
            let read = || {
                all.wait();
                // SAFETY: a region of the test's own.
                let l = unsafe { read_file_with(path, vec![], Policy::DATA) };
                l.map(|l| (l.root as usize, l.is_mmap))
            };
            let had: Vec<_> = slean_base::sync::scope(|s| {
                let threads = [(); 8].map(|()| s.spawn(read));
                threads.map(|t| t.join().unwrap()).into()
            });
            assert!(had.iter().all(|h| h == &had[0]), "{had:?}");
            match &had[0] {
                Ok((root, is_mmap)) => {
                    assert!(!damaged && *is_mmap, "copied: {had:?}");
                    assert_eq!(text_at(*root), "x");
                }
                Err(why) => assert!(damaged && why.contains(REFUSED), "{why}"),
            }
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 044 FR22: what one import asked of a file, its identity or its bytes, answers for every import
    /// that had begun, and for no later one, nor for a read that is no import's.
    #[test]
    fn what_an_import_asked_answers_for_those_that_had_begun() {
        let path = std::env::current_exe().unwrap();
        let path = path.to_str().unwrap();
        let id = slean_base::observe::file_id(&path).unwrap();
        let key = slean_olean::archive::path_key(path.as_bytes());
        let of = crate::valid_cache::digest_file(path, &id).unwrap();
        let read = |of| Read::new(Source::File(id), Some(Told::Most), Some(taken(of)));
        let loaded = Loaded {
            root: std::ptr::null_mut(),
            buffer: std::ptr::null_mut(),
            size: id.size() as usize,
            base_addr: 0,
            is_mmap: true,
            sealed: None,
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
            reading_for(import, || {
                SHARED.look(&key, |r| r.unwrap().found_the_same())
            })
        };
        assert!(known_to(at - 1) && known_to(at) && !known_to(at + 1) && !known_to(0));
        SHARED.remove(&key);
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

    /// spec 017 FR22: a region's data length, the file's word, is checked to end inside
    /// the file before anything after the data is read: a length that wraps `data_off + data_sz`
    /// read the closure and library tables from the header (a panic in a build with overflow
    /// checks); a base address the data's end would wrap past is no region's.
    #[test]
    fn a_data_length_or_base_past_the_end_is_refused() {
        let whole = readable();
        for ds in [
            u64::MAX - (HEADER_SIZE as u64 + 8) + 1,
            u64::MAX - (HEADER_SIZE as u64 + 8) + 5,
            u64::MAX,
            whole.len() as u64,
        ] {
            let mut b = whole.clone();
            b[HEADER_SIZE..HEADER_SIZE + 8].copy_from_slice(&ds.to_le_bytes());
            let e = refused(&b, Policy::SEALED);
            assert!(e.contains("data section out of bounds"), "{ds:#x}: {e}");
        }
        let mut b = readable();
        b[80..88].copy_from_slice(&(u64::MAX - 16).to_le_bytes());
        let e = refused(&b, Policy::DATA);
        assert!(e.contains("base address out of range"), "{e}");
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
            let page = slean_os::page_size();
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
