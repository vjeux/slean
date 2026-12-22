//! Loading a region file: the file handling of `lean_compacted_region_read` (lean4
//! `src/library/module.cpp`) and `region_reader` (`src/runtime/compact.cpp`), v4.36.0.
//!
//! The file is mapped copy-on-write at the base address its header names; when that fails it is
//! read into a heap buffer. Unless the region and all its dependency regions sit at their base
//! addresses, every object is then walked and its pointers fixed.

use crate::RegionView;
use crate::archive::FileId;
use crate::libs::loaded_libs;
use crate::validate::{Dep, Policy, Starts, object_starts, validate};
use slean_rt::lean::*;
#[cfg(unix)]
use std::ffi::{CStr, CString};
use std::sync::OnceLock;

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
    strerror_of(errno())
}

/// The C library's text for the error number `e` (`strerror`).
fn strerror_of(e: libc::c_int) -> String {
    // SAFETY: `strerror` returns a valid C string.
    unsafe {
        CStr::from_ptr(libc::strerror(e))
            .to_string_lossy()
            .into_owned()
    }
}

/// spec 036 FR3: the error of a region file whose mapping failed (`mmap_errno`: the failed `mmap`'s
/// error number, 0 for none) and whose `size`-byte buffer could not be allocated either, in Lean
/// v4.37's words (src/library/module.cpp): why the mapping failed and, on Linux when it ran out of
/// memory, a hint at the limit on mappings, each `.olean` taking one.
fn allocation_failed(path: &str, size: usize, mmap_errno: libc::c_int) -> String {
    let mut m = format!("failed to allocate {size} bytes for file '{path}'");
    if mmap_errno != 0 {
        m += &format!(" after mapping it failed: {}", strerror_of(mmap_errno));
    }
    if cfg!(target_os = "linux") && mmap_errno == libc::ENOMEM {
        m += "; the process may have reached its memory mapping limit, which can be raised with \
              `sysctl vm.max_map_count=1048576`";
    }
    m
}

/// spec 036 FR3: the error of a region file read into a buffer that came out short (`read_errno`:
/// the read's error number when it failed, `None` at the end of the file), in Lean v4.37's words:
/// the error named when there is one.
#[cfg(any(unix, test))]
fn read_failed(path: &str, read_errno: Option<libc::c_int>) -> String {
    match read_errno {
        Some(e) => format!("failed to read file '{path}': {}", strerror_of(e)),
        None => format!("failed to read file '{path}'"),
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

// ----- spec 011 FR32: regions shared by the imports of a process -----

/// spec 011 FR32: what a region file is now, as [`read_file_with`] reads it: its directory's
/// archive's entry (the archive's identity, the entry's place and base address, its source file's
/// identity), or the file's identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    File(FileId),
    Archived {
        archive: FileId,
        offset: u64,
        size: u64,
        base_addr: u64,
        source: FileId,
    },
}

/// The [`Source`] of the region file `path`; `None` when there is none.
fn source_of(path: &str) -> Option<Source> {
    match crate::archive::lookup(path) {
        Some((a, e)) => Some(Source::Archived {
            archive: a.id(),
            offset: e.offset,
            size: e.size,
            base_addr: e.base_addr,
            source: e.source,
        }),
        None => match IDENTITY.get() {
            Some(identity) => identity(path),
            None => FileId::of_path(path.as_bytes()),
        }
        .map(Source::File),
    }
}

/// spec 044 FR22: how [`source_of`] asks a region file's identity, when set: an import's view of
/// its directories (slean-lean's `fs_view::file_id`), which asks the file system once per
/// directory, not once per region file and import. Otherwise `FileId::of_path`.
static IDENTITY: std::sync::OnceLock<fn(&str) -> Option<FileId>> = std::sync::OnceLock::new();

/// spec 044 FR22: [`source_of`]'s identities come from `identity` (set once; later calls change
/// nothing).
pub fn set_identity(identity: fn(&str) -> Option<FileId>) {
    let _ = IDENTITY.set(identity);
}

/// spec 011 FR32: a region a read loaded under [`Policy::DATA`], which later reads of the same
/// unchanged file with the same dependencies share: its file, what the file was, the dependency
/// regions it was read with (their addresses, in order), what it loaded, and how many reads hold it.
struct SharedRegion {
    /// Its file's path ([`slean_olean::archive::path_key`]).
    path: u128,
    source: Source,
    deps: Vec<usize>,
    /// What it loaded: its root's and bytes' addresses, size, base address and whether mapped.
    root: usize,
    buffer: usize,
    size: usize,
    base_addr: usize,
    is_mmap: bool,
    /// How many reads hold it: taken under the table's shared lock ([`shared_read`]), let go of
    /// under its exclusive one ([`shared_release`]), which no taker then holds.
    refs: std::sync::atomic::AtomicUsize,
}

/// The shared regions by their buffer's address, and the latest one of each file.
#[derive(Default)]
struct SharedRegions {
    by_buffer: rustc_hash::FxHashMap<usize, SharedRegion>,
    latest: rustc_hash::FxHashMap<u128, usize>,
}

/// The shared regions, read by every read of an import's walk under a shared lock (a mutex,
/// taken twice a read, was the walk's contended lock: perf-daemon's cold cone profile, Dec 19).
fn shared() -> &'static std::sync::RwLock<SharedRegions> {
    static S: OnceLock<std::sync::RwLock<SharedRegions>> = OnceLock::new();
    S.get_or_init(Default::default)
}

/// How many reads a region an earlier read loaded served (spec 011 FR32).
static SHARED_READS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Whether this process shares its reads' regions ([`share_regions`]).
static SHARING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// spec 011 FR32: this process's reads of unchanged files share their regions from now on: a
/// process that imports several times (the REPL, verify-batch's worker, a lake worker, the session
/// server) calls it before its first import. A process that imports once
/// (`lean FILE`) reads each region file once and keeps no table (the startup gate: the table's
/// bookkeeping cost about 22M instructions on an image-less `import Lean`, whose region files are
/// each read once).
pub fn share_regions() {
    SHARING.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// spec 011 FR32: the region an earlier read of `path` loaded, when the file is what it was then and
/// `deps` are the regions it was read with, in order: held once more, nothing mapped, read,
/// validated or fixed up again (a second fixup of the bytes the first one fixed would corrupt them).
fn shared_read(path: &str, deps: &[RegionView]) -> Option<Loaded> {
    let key = slean_olean::archive::path_key(path.as_bytes());
    let &buffer = shared()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .latest
        .get(&key)?;
    // what the file is now, outside the lock (a `stat`, or the archive's lookup)
    let now = source_of(path)?;
    let t = shared().read().unwrap_or_else(|e| e.into_inner());
    let r = t.by_buffer.get(&buffer)?;
    let same_deps =
        r.deps.len() == deps.len() && r.deps.iter().zip(deps).all(|(a, d)| *a == d.begin);
    // the same file: between the two locks the region may have been released and its address
    // reused by another file's (a hard link, or two paths into one archive, share a source)
    if r.path != key || r.source != now || !same_deps {
        return None;
    }
    r.refs.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let loaded = Loaded {
        root: r.root as *mut lean_object,
        buffer: r.buffer as *mut u8,
        size: r.size,
        base_addr: r.base_addr,
        is_mmap: r.is_mmap,
    };
    SHARED_READS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    // the identity of the file read, as a read records it
    let (Source::File(id) | Source::Archived { source: id, .. }) = now;
    slean_olean::archive::note_read_identity(path.as_bytes(), id);
    Some(loaded)
}

/// spec 011 FR32: notes the region a read of `path` loaded (its file then `source`, its dependencies
/// `deps`) for later reads of the file to share, when it was read as data (not as a sealed
/// snapshot with closures).
fn shared_note(path: &str, source: Source, deps: &[RegionView], loaded: &Loaded) {
    let data = validated()
        .lock()
        .unwrap()
        .get(&(loaded.buffer as usize))
        .is_some_and(|v| v.policy == Policy::DATA);
    if !data {
        return;
    }
    let mut t = shared().write().unwrap_or_else(|e| e.into_inner());
    let key = slean_olean::archive::path_key(path.as_bytes());
    t.latest.insert(key, loaded.buffer as usize);
    t.by_buffer.insert(
        loaded.buffer as usize,
        SharedRegion {
            path: key,
            source,
            deps: deps.iter().map(|d| d.begin).collect(),
            root: loaded.root as usize,
            buffer: loaded.buffer as usize,
            size: loaded.size,
            base_addr: loaded.base_addr,
            is_mmap: loaded.is_mmap,
            refs: std::sync::atomic::AtomicUsize::new(1),
        },
    );
}

/// spec 011 FR32: one holder of the region at `buffer` lets it go: whether it was the last, its
/// bytes then to be released and everything kept by their address forgotten (true for a region no
/// read shared).
pub fn shared_release(buffer: *mut u8) -> bool {
    let mut t = shared().write().unwrap_or_else(|e| e.into_inner());
    let Some(r) = t.by_buffer.get_mut(&(buffer as usize)) else {
        return true;
    };
    if r.refs.fetch_sub(1, std::sync::atomic::Ordering::Relaxed) > 1 {
        return false;
    }
    let r = t.by_buffer.remove(&(buffer as usize)).expect("present");
    if t.latest.get(&r.path) == Some(&(buffer as usize)) {
        t.latest.remove(&r.path);
    }
    true
}

/// spec 011 FR32: how many reads the region at `buffer` is held by (0 for one no read shares).
pub fn shared_holders(buffer: *mut u8) -> usize {
    shared()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .by_buffer
        .get(&(buffer as usize))
        .map_or(0, |r| r.refs.load(std::sync::atomic::Ordering::Relaxed))
}

/// Free the bytes of a loaded region (`lean_compacted_region_free`'s second half).
///
/// # Safety
/// `buffer`/`size`/`is_mmap` must come from one [`read_file_with`], and nothing may use the region's
/// objects afterwards.
pub unsafe fn release(buffer: *mut u8, size: usize, is_mmap: bool) {
    // spec 011 FR32: never a region other reads still hold (the extern releases one at its last)
    debug_assert_eq!(
        shared_holders(buffer),
        0,
        "a shared region released while held"
    );
    if validated()
        .lock()
        .unwrap()
        .remove(&(buffer as usize))
        .is_some()
    {
        // Cached dependency views that include it no longer hold.
        let mut c = dep_cache().lock().unwrap();
        if c.as_ref().is_some_and(|e| e.0.contains(&(buffer as usize))) {
            *c = None;
        }
    }
    // SAFETY: see the caller's contract.
    unsafe {
        if is_mmap {
            slean_olean::archive::unmap_at(buffer, size);
        } else {
            libc::free(buffer as *mut libc::c_void);
        }
    }
}

/// Lean's `OLEAN_VERSION` check: v4.37 writes and reads only version 4 (length-prefixed, its `Expr`
/// hashes). Region files and archived regions alike.
fn known_version(version: u8) -> bool {
    version == 4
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
static PACK_RESOLVE_HOOK: std::sync::OnceLock<fn(u16, u8, u32) -> Result<usize, String>> =
    std::sync::OnceLock::new();

/// Sets the hook a reader asks for the object a pack reference stands for ([`PACK_RESOLVE_HOOK`]).
pub fn set_pack_resolve_hook(hook: fn(u16, u8, u32) -> Result<usize, String>) {
    let _ = PACK_RESOLVE_HOOK.set(hook);
}

/// spec 017 FR54: given the data section of a region holding pack references before the reader
/// fixes its pointers, so that the rows they refer to can be built ahead (on threads) rather than
/// one by one as the fixup meets them.
static PACK_PREBUILD_HOOK: std::sync::OnceLock<fn(&[u8])> = std::sync::OnceLock::new();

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
/// that read's region, held once more until each read frees it (spec 011 FR32).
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
    let shareable = !policy.allow_code && SHARING.load(std::sync::atomic::Ordering::Relaxed);
    if shareable && let Some(l) = shared_read(path, &deps) {
        return Ok(l);
    }
    let source = if shareable { source_of(path) } else { None };
    let dep_views = deps.clone();
    // The read of the file (or its archive's entry), shared by no earlier read.
    let fresh = || -> Result<Loaded, String> {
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
                return r;
            }
        }
        #[cfg(unix)]
        let (file_id, size, version, base_addr, buffer, is_mmap, head) = {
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
            let file_id = Some(FileId::of_stat(&st));
            slean_olean::archive::note_read_identity(path.as_bytes(), file_id.unwrap());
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

            // Map copy-on-write at the base address (slean-olean's mapping, as an archive's regions); the
            // fixup walk may write into the mapping.
            let mapped = slean_olean::archive::map_at(fd.0, 0, size, base_addr as u64, false);
            let mmap_errno = mapped.err().unwrap_or(0);
            let mut buffer = mapped.unwrap_or(std::ptr::null_mut());
            let is_mmap = !buffer.is_null();
            if buffer.is_null() {
                // SAFETY: a heap buffer of `size` bytes, filled from the file.
                unsafe {
                    buffer = libc::malloc(size.max(1)) as *mut u8;
                    if buffer.is_null() {
                        return Err(allocation_failed(path, size, mmap_errno));
                    }
                    libc::lseek(fd.0, 0, libc::SEEK_SET);
                    let r = readn(fd.0, std::slice::from_raw_parts_mut(buffer, size));
                    if r < 0 || r as usize != size {
                        let read_errno = (r < 0).then(errno);
                        libc::free(buffer as *mut libc::c_void);
                        return Err(read_failed(path, read_errno));
                    }
                }
            }
            (file_id, size, version, base_addr, buffer, is_mmap, head)
        };
        #[cfg(windows)]
        let (file_id, size, version, base_addr, buffer, is_mmap, head) = {
            use std::io::{Read, Seek, SeekFrom};
            use std::os::windows::io::AsRawHandle;
            let mut file = std::fs::File::open(path)
                .map_err(|e| format!("failed to open file '{path}': {e}"))?;
            let meta = file
                .metadata()
                .map_err(|e| format!("failed to stat file '{path}': {e}"))?;
            let file_id = Some(FileId::of_metadata(&meta));
            slean_olean::archive::note_read_identity(path.as_bytes(), file_id.unwrap());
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
                        // (Lean's Windows reader names no mapping error.)
                        return Err(allocation_failed(path, size, 0));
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
                size,
                version,
                base_addr,
                buffer,
                is_mmap,
                None::<[u8; 16]>,
            )
        };
        // SAFETY: the buffer holds the file's `size` bytes.
        unsafe {
            finish(
                path, buffer, size, is_mmap, version, base_addr, deps, policy, file_id, head,
            )
        }
    };
    let loaded = fresh()?;
    // what the file was before the read is what the read saw (a file's identity as its read
    // recorded it, from the descriptor it read): the read's region stands for it
    let seen = match source {
        Some(Source::File(_)) => read_identity(path).map(Source::File),
        Some(Source::Archived { .. }) => source_of(path),
        None => None,
    };
    if let Some(source) = source.filter(|s| seen == Some(*s)) {
        shared_note(path, source, &dep_views, &loaded);
    }
    Ok(loaded)
}

/// spec 017 FR44: a region given as its file's bytes (a part of a `.slean`, decoded in memory),
/// loaded as [`read_file_with`] loads a file: at its base address in a fresh anonymous mapping when
/// that address is free, else in a heap buffer that the fixup walk relocates, and validated (spec
/// 017 FR22) under `policy`, with `path` naming it in messages. Nothing is read from or written to
/// the disk, and nothing is recorded about it.
///
/// # Safety
/// `deps` must describe regions that stay loaded as long as the result is used.
pub unsafe fn read_bytes_with(
    path: &str,
    bytes: &[u8],
    deps: Vec<RegionView>,
    policy: Policy,
) -> Result<Loaded, String> {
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
        finish(
            path, buffer, size, is_mmap, version, base_addr, deps, policy, None, None,
        )
    }
}

/// The identities of the region files read so far (slean-olean's record, which an import's module
/// summaries are keyed by too).
fn identities() -> &'static std::sync::RwLock<rustc_hash::FxHashMap<u128, FileId>> {
    slean_olean::archive::read_identities()
}

/// The identity of the region file `path` when it was read, if it was.
pub fn read_identity(path: &str) -> Option<FileId> {
    slean_olean::archive::read_identity(path.as_bytes())
}

/// [`read_identity`] of each path, under one lock.
pub fn read_identities<'a>(paths: impl Iterator<Item = &'a [u8]>) -> Vec<Option<FileId>> {
    let ids = identities().read().unwrap_or_else(|e| e.into_inner());
    paths
        .map(|p| ids.get(&slean_olean::archive::path_key(p)).copied())
        .collect()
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
        slean_olean::archive::note_read_identity(path.as_bytes(), e.source);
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
    for (path, id) in parts.iter().zip(&ids) {
        let bytes = std::fs::read(path).map_err(|e| format!("failed to read '{path}': {e}"))?;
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
        if let Some(i) = id {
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

/// A validated region still loaded, for the regions read later with it as a dependency: where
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
/// bytes are) and the views. Dropped when one of those regions is released ([`release`]).
type DepCache = Option<(Vec<usize>, std::sync::Arc<Vec<Dep>>)>;

fn dep_cache() -> &'static std::sync::Mutex<DepCache> {
    static C: OnceLock<std::sync::Mutex<DepCache>> = OnceLock::new();
    C.get_or_init(Default::default)
}

static DEP_VIEWS_BUILT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// How many times dependency views were built rather than reused ([`dep_views`]).
pub fn dep_views_built() -> u64 {
    DEP_VIEWS_BUILT.load(std::sync::atomic::Ordering::Relaxed)
}

/// The dependency views of the regions `deps`, sorted by base, for validating a region read with
/// them: each one's data section and object starts (walked on demand for one validated in an
/// earlier process). Kept for the last list asked for while none of its regions is released: an
/// import reads every part, and kernel-perf's library-search slices 11,000 regions, with the same
/// `header.regions()` (spec 017 FR22). A dependency that was not validated is refused.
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
            // SAFETY: a dependency region stays loaded while the regions read with it are
            // (`read_file_with`'s contract), and its entry goes before its bytes do (`release`); the
            // walk reads its headers and sizes, which relocation never writes.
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

/// The validated regions, by where their bytes are (`RegionView::begin`); an entry goes with its
/// region ([`release`]).
fn validated() -> &'static std::sync::Mutex<rustc_hash::FxHashMap<usize, Validated>> {
    static V: OnceLock<std::sync::Mutex<rustc_hash::FxHashMap<usize, Validated>>> = OnceLock::new();
    V.get_or_init(Default::default)
}

/// The processing common to a region read from its file and from an archive: validation (spec
/// 017 FR22), the v3 closure and library tables, then the pointer fixup (`region_reader`). `head`:
/// the 16 bytes after the header, read from the file, which the region's pages need not be touched
/// for.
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
    // digest recorded with it is not walked either.
    let check = || match &id {
        Some(i) if !policy.allow_code && is_mmap => {
            crate::valid_cache::known_file(i, Policy::DATA, path, bytes)
        }
        Some(i) if !policy.allow_code => crate::valid_cache::known_bytes(i, Policy::DATA, bytes),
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
        if seen == crate::valid_cache::Seen::Moved {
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
            if let (Some(d), Some(i)) = (&walked, &id) {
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
                        if v.is_null() {
                            // an unevaluated thunk (a snapshot's): its closure
                            let c = t.m_closure.load(std::sync::atomic::Ordering::Relaxed);
                            t.m_closure
                                .store(self.fix(c)?, std::sync::atomic::Ordering::Relaxed);
                        } else {
                            t.m_value
                                .store(self.fix(v)?, std::sync::atomic::Ordering::Relaxed);
                        }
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

    /// spec 036 FR3: a region file whose buffer cannot be allocated, or whose read into it comes out
    /// short, is reported in Lean v4.37's words: the size, why the mapping failed and on Linux a
    /// hint at the mapping limit, and the read's error.
    #[test]
    fn region_read_failures_are_told_in_lean_v4_37s_words() {
        let enomem = strerror_of(libc::ENOMEM);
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
                strerror_of(libc::EEXIST)
            )
        );
        assert_eq!(
            read_failed("M.olean", Some(libc::EIO)),
            format!("failed to read file 'M.olean': {}", strerror_of(libc::EIO))
        );
        assert_eq!(
            read_failed("M.olean", None),
            "failed to read file 'M.olean'"
        );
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
