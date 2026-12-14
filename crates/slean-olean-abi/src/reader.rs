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
use std::ffi::{CStr, CString};
use std::sync::OnceLock;

/// `olean_header`: 5-byte marker, version, flags, 33-byte Lean version, 40-byte githash, base
/// address.
pub const HEADER_SIZE: usize = 88;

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

/// `MAP_FIXED_NOREPLACE` where the kernel has it (Linux); elsewhere (macOS) none: the base address
/// is a hint, and the caller unmaps a mapping the kernel placed elsewhere.
#[cfg(target_os = "linux")]
const MAP_NOREPLACE: libc::c_int = libc::MAP_FIXED_NOREPLACE;
#[cfg(not(target_os = "linux"))]
const MAP_NOREPLACE: libc::c_int = 0;

/// The calling thread's `errno` (portable: glibc's `__errno_location`, macOS's `__error`).
fn errno() -> libc::c_int {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}

fn strerror() -> String {
    // SAFETY: `strerror` returns a valid C string.
    unsafe {
        CStr::from_ptr(libc::strerror(errno()))
            .to_string_lossy()
            .into_owned()
    }
}

/// `readn`: read until `buf` is full, end of file or an error (then -1).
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

struct Fd(libc::c_int);

impl Drop for Fd {
    fn drop(&mut self) {
        // SAFETY: our descriptor.
        unsafe { libc::close(self.0) };
    }
}

/// Free the bytes of a loaded region (`lean_compacted_region_free`'s second half).
///
/// # Safety
/// `buffer`/`size`/`is_mmap` must come from one [`read_file_with`], and nothing may use the region's
/// objects afterwards.
pub unsafe fn release(buffer: *mut u8, size: usize, is_mmap: bool) {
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
            let r = libc::munmap(buffer as *mut libc::c_void, size);
            assert!(r == 0, "munmap of a compacted region failed");
        } else {
            libc::free(buffer as *mut libc::c_void);
        }
    }
}

/// Load the region file `path`, whose pointers may refer to the regions `deps`, under `policy`
/// (spec 017 FR22: [`Policy::DATA`] for every `.olean`, `.ir`, pickle and exact-index region,
/// [`Policy::IMAGE`] only for slean-image's own heap images). Errors carry the exact messages of
/// Lean's C++ implementation; a region that fails validation is refused with [`REFUSED`] in its
/// message.
///
/// # Safety
/// `deps` must describe regions that stay loaded as long as the result is used.
/// Lean's `OLEAN_VERSION` check: v4.37 writes and reads only version 4 (length-prefixed, its `Expr`
/// hashes); earlier releases version 2 (plain data) and version 3 (`allowClosures`). Region files and
/// archived regions alike.
fn known_version(version: u8) -> bool {
    if slean_version::HAS_OLEAN_V4 {
        version == 4
    } else {
        version == 2 || version == 3
    }
}

pub unsafe fn read_file_with(
    path: &str,
    deps: Vec<RegionView>,
    policy: Policy,
) -> Result<Loaded, String> {
    // A region a `SLEAN_DB` database vouches for (spec 018 FR9): no `stat`, no byte read.
    if let Some(rec) = slean_olean::recorded::get(path)
        && let Some(l) = read_recorded(path, &rec, &deps)
    {
        return Ok(l);
    }
    // An archived region maps from the directory's archive, without opening its file.
    if let Some((archive, e)) = crate::archive::lookup(path)
        && let Some(buffer) = archive.map_anywhere(&e)
        // SAFETY: the mapping holds the region's bytes.
        && let Some(r) = unsafe { from_archive(path, buffer, &e, deps.clone(), policy) }
    {
        return r;
    }
    let cpath =
        CString::new(path).map_err(|_| format!("failed to open file '{path}': invalid path"))?;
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
    identities()
        .lock()
        .unwrap()
        .insert(path.as_bytes().into(), file_id.unwrap());
    let size = st.st_size as usize;
    let mut header = [0u8; HEADER_SIZE];
    let n = readn(fd.0, &mut header);
    if n < 0 {
        return Err(format!("failed to read file '{path}': {}", strerror()));
    }
    if n as usize != HEADER_SIZE || &header[..5] != b"olean" {
        return Err(format!("failed to read file '{path}', invalid header"));
    }
    let version = header[5];
    if !known_version(version) || header[6] != crate::FLAGS {
        return Err(format!("failed to read file '{path}', incompatible header"));
    }
    let base_addr = u64::from_le_bytes(header[80..88].try_into().unwrap()) as usize;

    // Map copy-on-write at the base address; the fixup walk may write into the mapping.
    let mut buffer: *mut u8 = std::ptr::null_mut();
    let mut is_mmap = false;
    // SAFETY: a fresh private mapping of our file; MAP_FIXED_NOREPLACE never replaces an
    // existing mapping (without it, the address is a hint: a mapping placed elsewhere is unmapped).
    unsafe {
        let p = libc::mmap(
            base_addr as *mut libc::c_void,
            size,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | MAP_NOREPLACE,
            fd.0,
            0,
        );
        if p != libc::MAP_FAILED && p as usize == base_addr {
            buffer = p as *mut u8;
            is_mmap = true;
        } else if p != libc::MAP_FAILED {
            libc::munmap(p, size);
        }
    }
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
    // SAFETY: the buffer holds the file's `size` bytes.
    unsafe {
        finish(
            path, buffer, size, is_mmap, version, base_addr, deps, policy, file_id,
        )
    }
}

/// spec 038 FR1: a region given as its file's bytes (a part of a `.slean`, decoded in memory),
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
    if bytes.len() < HEADER_SIZE || &bytes[..5] != b"olean" {
        return Err(format!("failed to read file '{path}', invalid header"));
    }
    let version = bytes[5];
    if !known_version(version) || bytes[6] != crate::FLAGS {
        return Err(format!("failed to read file '{path}', incompatible header"));
    }
    let base_addr = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) as usize;
    let size = bytes.len();
    // SAFETY: a fresh private anonymous mapping (MAP_FIXED_NOREPLACE never replaces an existing
    // mapping; one placed elsewhere is unmapped) or a heap buffer of `size` bytes, filled with
    // `bytes` before anything reads it, then owned by `finish` (released on its failure).
    unsafe {
        let mut buffer: *mut u8 = std::ptr::null_mut();
        let mut is_mmap = false;
        let p = libc::mmap(
            base_addr as *mut libc::c_void,
            size,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | MAP_NOREPLACE,
            -1,
            0,
        );
        if p != libc::MAP_FAILED && p as usize == base_addr {
            buffer = p as *mut u8;
            is_mmap = true;
        } else if p != libc::MAP_FAILED {
            libc::munmap(p, size);
        }
        if buffer.is_null() {
            buffer = libc::malloc(size.max(1)) as *mut u8;
            if buffer.is_null() {
                return Err(format!("failed to read file '{path}'"));
            }
        }
        std::ptr::copy_nonoverlapping(bytes.as_ptr(), buffer, size);
        finish(
            path, buffer, size, is_mmap, version, base_addr, deps, policy, None,
        )
    }
}

/// A region file as a `SLEAN_DB` database recorded it (spec 018 FR9), mapped from its directory's
/// archive when the archive holds the recorded version of the file (the identities match, with
/// no `stat`): a version-2 region at its base address, its dependency regions at theirs, takes
/// the recorded root, so that no byte of it is read. `None` (the usual reading) otherwise.
fn read_recorded(
    path: &str,
    rec: &slean_olean::recorded::Recorded,
    deps: &[RegionView],
) -> Option<Loaded> {
    if rec.version != 2 || !deps.iter().all(|d| d.begin == d.base_addr) {
        return None;
    }
    let (archive, e) = crate::archive::lookup_recorded(path, rec.id)?;
    if e.size as usize != rec.size || e.base_addr as usize != rec.base_addr {
        return None;
    }
    // spec 017 FR22 (spec 003 FR14, gap 5): a database's hints are taken only as what the file
    // itself says. The file version the archive holds must have been validated before (else the
    // file is read, and so validated, the usual way), and the recorded root must be the root word
    // of its data section: a database built anywhere cannot hand the reader a pointer.
    if !crate::valid_cache::known(&rec.id, Policy::DATA) {
        return None;
    }
    let root_word = archive.read_at(&e, HEADER_SIZE as u64, 8)?;
    if u64::from_le_bytes(root_word.try_into().ok()?) != rec.root as u64 {
        return None;
    }
    let buffer = archive.map(&e)?;
    crate::archive::note_hit();
    crate::archive::note_recorded();
    // Validated in an earlier process: its later parts may point into it, its object starts
    // walked if one of them needs them.
    validated().lock().unwrap().insert(
        buffer as usize,
        Validated {
            data_base: (rec.base_addr + HEADER_SIZE) as u64,
            data_size: rec.size.saturating_sub(HEADER_SIZE) as u64,
            data_at: buffer as usize + HEADER_SIZE,
            policy: Policy::DATA,
            starts: StartsOf::Cached,
        },
    );
    identities()
        .lock()
        .unwrap()
        .insert(path.as_bytes().into(), rec.id);
    Some(Loaded {
        root: rec.root as *mut lean_object,
        buffer,
        size: rec.size,
        base_addr: rec.base_addr,
        is_mmap: true,
    })
}

/// The identities of the region files read so far (from the `fstat` of the open file, or the
/// `stat` that validated an archived region): the identity of the bytes this process mapped,
/// which a heap image's key records. Keyed by the path's bytes (an import key looks up every
/// region file of the import: 55,625 for Mathlib).
fn identities() -> &'static std::sync::Mutex<rustc_hash::FxHashMap<Box<[u8]>, FileId>> {
    static I: OnceLock<std::sync::Mutex<rustc_hash::FxHashMap<Box<[u8]>, FileId>>> =
        OnceLock::new();
    I.get_or_init(Default::default)
}

/// The identity of the region file `path` when it was read, if it was.
pub fn read_identity(path: &str) -> Option<FileId> {
    identities().lock().unwrap().get(path.as_bytes()).copied()
}

/// [`read_identity`] of each path, under one lock.
pub fn read_identities<'a>(paths: impl Iterator<Item = &'a [u8]>) -> Vec<Option<FileId>> {
    let ids = identities().lock().unwrap();
    paths.map(|p| ids.get(p).copied()).collect()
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
) -> Option<Result<Loaded, String>> {
    // SAFETY: the function's contract.
    unsafe {
        let size = e.size as usize;
        let header = std::slice::from_raw_parts(buffer, size.min(HEADER_SIZE));
        let ok = size >= HEADER_SIZE
            && &header[..5] == b"olean"
            && known_version(header[5])
            && header[6] == crate::FLAGS
            && u64::from_le_bytes(header[80..88].try_into().unwrap()) == e.base_addr;
        if !ok {
            libc::munmap(buffer as *mut libc::c_void, size);
            return None;
        }
        identities()
            .lock()
            .unwrap()
            .insert(path.as_bytes().into(), e.source);
        crate::archive::note_hit();
        let version = header[5];
        // A content-addressed archive recorded whole (its regions written and validated together)
        // stands for each of its regions: one seal checked a module (spec 017 FR22).
        let id = match e.whole {
            Some(w) if !policy.allow_code && crate::valid_cache::known(&w, Policy::DATA) => w,
            _ => e.source,
        };
        Some(finish(
            path,
            buffer,
            size,
            true,
            version,
            e.base_addr as usize,
            deps,
            policy,
            Some(id),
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
        if bytes[5] != 2 {
            return Err(format!(
                "failed to read '{path}': {REFUSED}: a version {} region outside slean's own heap images",
                bytes[5]
            ));
        }
        let base = u64::from_le_bytes(bytes[80..88].try_into().unwrap()) + HEADER_SIZE as u64;
        let views: Vec<Dep> = deps
            .iter()
            .map(|(b, s, st)| Dep {
                base: *b,
                size: *s,
                starts: Some(st.clone()),
            })
            .collect();
        let starts = validate(&bytes[HEADER_SIZE..], base, &views, Policy::DATA)
            .map_err(|r| format!("failed to read '{path}': {REFUSED}: {r}"))?;
        if let Some(i) = id {
            // With the digest of the bytes only when the change time moved since the last
            // validation (see `finish`).
            let d = match crate::valid_cache::known_bytes(i, Policy::DATA, &bytes) {
                crate::valid_cache::Seen::Moved => crate::valid_cache::digest(&bytes),
                _ => crate::valid_cache::NO_DIGEST,
            };
            crate::valid_cache::note(i, Policy::DATA, &d);
        }
        deps.push((
            base,
            (bytes.len() - HEADER_SIZE) as u64,
            std::sync::Arc::new(starts),
        ));
    }
    Ok(())
}

/// spec 017 FR22: the marker in the message of a region refused by validation (Lake rebuilds the
/// module from its source when its `.olean` carries it).
pub const REFUSED: &str = "refused (spec 017 FR22)";

/// A validated region still loaded, for the regions read later with it as a dependency: where
/// its data section was written, its size, and its object starts (`None`: vouched for by its
/// reader without a walk, a `SLEAN_DB` database's recorded region).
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
    /// Vouched for without a walk (a heap image, which slean-image authenticates): a pointer into
    /// it is only checked to be aligned and inside it.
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
/// 017 FR22), the v3 closure and library tables, then the pointer fixup (`region_reader`).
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
    // The closure table (8-byte offsets), read in place: a heap image has one entry per closure.
    let mut closure_table: &[u8] = &[];
    let mut lib_relocs: Vec<(usize, isize)> = Vec::new();
    let mut has_closures = version == 3;
    // Versions 3 and 4 hold the data length-prefixed, then the closure and library tables (spec 036 FR3).
    if version >= 3 {
        let u32_at = |o: usize| {
            bytes
                .get(o..o + 4)
                .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        };
        let u64_at = |o: usize| {
            bytes
                .get(o..o + 8)
                .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        };
        let Some(ds) = u64_at(HEADER_SIZE) else {
            return fail(format!("truncated v{version} header"));
        };
        data_off = HEADER_SIZE + 8;
        data_sz = ds as usize;
        let mut p = data_off + data_sz;
        let Some(nc) = u32_at(p) else {
            return fail("truncated closure table".into());
        };
        p += 4;
        if nc > 0 {
            has_closures = true;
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
            let current = loaded_libs();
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
                let Some(lib) = current.iter().find(|l| l.id == id) else {
                    return fail(format!(
                        "library required for closure relocation is not loaded in this process: '{id}'"
                    ));
                };
                lib_relocs.push((old as usize, lib.base_addr as isize - old as isize));
            }
            lib_relocs.sort();
        }
    }
    // A version-3 region, or a version-4 region carrying closures (`nc > 0`), holds code pointers:
    // only a snapshot this user's slean saved (Lean's `--incr-save`, sealed when written) and
    // unchanged since is read with them, as its own (spec 017 FR22, spec 036 FR3).
    let policy = if has_closures
        && !policy.allow_code
        && id
            .as_ref()
            .is_some_and(|i| crate::valid_cache::snapshot_sealed(path, i))
    {
        Policy::IMAGE
    } else {
        policy
    };
    if has_closures && !policy.allow_code {
        return fail(format!(
            "{REFUSED}: a version {version} region (closures) that this user's slean did not save"
        ));
    }
    if data_off.checked_add(data_sz).is_none_or(|e| e > size) {
        return fail("data section out of bounds".into());
    }
    // spec 017 FR22: every object and pointer checked before any is read through, whether or not
    // the region is at its base address.
    let data_base = (base_addr + data_off) as u64;
    // A file validated in an earlier process (unchanged since: its identity is the same) is not
    // walked again, and needs nothing of its dependencies.
    // One whose change time alone moved (a hard link made or removed) and whose bytes have the
    // digest recorded with it is not walked either.
    let seen = match &id {
        Some(i) if !policy.allow_code => crate::valid_cache::known_bytes(i, Policy::DATA, bytes),
        _ => crate::valid_cache::Seen::New,
    };
    let cached = seen == crate::valid_cache::Seen::Known;
    let starts = if policy.allow_code {
        // A heap image: slean-image authenticates it before reading it (spec 003 FR14's image
        // gap, runtime's), and no region is read with an image as a dependency.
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
    // Recorded once walked: with the digest of the bytes when the file's change time moved since
    // it was last validated (taken before the reader relocates them, a region mapped away from
    // its base address), so that its next move is checked by them; a first walk hashes nothing.
    let walked = (!cached && policy == Policy::DATA && id.is_some()).then(|| {
        if seen == crate::valid_cache::Seen::Moved {
            crate::valid_cache::digest(bytes)
        } else {
            crate::valid_cache::NO_DIGEST
        }
    });
    let mut r = Reader {
        size: data_sz,
        // SAFETY: in bounds (checked above).
        begin: unsafe { buffer.add(data_off) },
        base: base_addr + data_off,
        deps,
    };
    // A region file walked here, mapped from its file at its base address with each dependency at
    // its own (the reader's fast path: nothing in it is written), gives back the pages the walk
    // touched: the walk reads every one, Lean only those it needs, which fault in again from the
    // page cache (a cold import counted every region of its closure in its resident memory).
    let release_pages = is_mmap
        && id.is_some()
        && matches!(starts, StartsOf::Walked(_))
        && r.begin as usize == r.base
        && r.deps.iter().all(|d| d.begin == d.base_addr)
        && lib_relocs.iter().all(|l| l.1 == 0);
    // SAFETY: the reader stays inside the data section; `madvise` drops only pages of the file's
    // private mapping that nothing wrote (`release_pages`), which read the file again when touched.
    match unsafe {
        let root = r.read(&lib_relocs, closure_table);
        if release_pages && root.is_ok() {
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

/// `region_reader` over one data section.
struct Reader {
    size: usize,
    begin: *mut u8,
    base: usize,
    deps: Vec<RegionView>,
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
            for c in closure_table.chunks_exact(8) {
                let off = u64::from_le_bytes(c.try_into().unwrap()) as usize;
                if off + 8 > self.size {
                    return Err("closure offset out of bounds".into());
                }
                // SAFETY: in bounds (checked above).
                unsafe {
                    let field = self.begin.add(off) as *mut usize;
                    let f = field.read_unaligned();
                    let i = lib_relocs.partition_point(|r| r.0 <= f);
                    if i > 0 && lib_relocs[i - 1].1 != 0 {
                        field.write_unaligned((f as isize + lib_relocs[i - 1].1) as usize);
                    }
                }
            }
        }
        // Fast path: the region and every dependency are at their base addresses.
        if self.begin as usize == self.base && self.deps.iter().all(|d| d.begin == d.base_addr) {
            // SAFETY: the root slot is the first word of the data section.
            return Ok(unsafe { (self.begin as *const *mut lean_object).read() });
        }
        // Slow path: fix every pointer, object by object.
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
                            // an unevaluated thunk (heap images): its closure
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
                    t => return Err(format!("object with tag {t} in a compacted region")),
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
