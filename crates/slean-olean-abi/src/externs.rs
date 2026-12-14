//! The C symbols of `Lean.CompactedRegion` (lean4 `src/library/module.cpp`, v4.36.0):
//! `lean_compacted_region_save`, `lean_compacted_region_read`, `lean_compacted_region_free`.
//!
//! Error messages, file names and layouts are Lean's. Saving goes through slean-olean's
//! compactor on [`LiveGraph`]; a `Compactor` handle (an external object) carries its state from
//! one part of a module to the next.

use crate::libs::{LibInfo, loaded_libs, used_libs};
use crate::live::LiveGraph;
use crate::reader::{HEADER_SIZE, read_file_with, release};
use crate::{ALIGN, FLAGS, LEAN_SHORT_VERSION, RegionView};
use slean_olean::header::Header;
use slean_olean::writer::{Child, Compactor, base_address};
use slean_rt::lean::*;
use std::ffi::{CStr, c_void};
use std::io::Write;
use std::sync::OnceLock;

/// The state behind a Lean `Compactor` handle.
pub struct SaveState {
    pub compactor: Compactor<usize>,
    /// Dependency regions, sorted by `begin`.
    pub deps: Vec<RegionView>,
    /// The libraries loaded when the compactor was created (closure code pointers).
    pub libs: Vec<LibInfo>,
    /// Keep unevaluated thunks unevaluated (heap images; see [`LiveGraph::lazy_thunks`]).
    pub lazy_thunks: bool,
    /// Which of them may stay so ([`LiveGraph::keep_lazy`]).
    pub keep_lazy: fn(usize) -> bool,
    /// The replacements written for external objects, held as long as the compactor.
    pub replacements: crate::live::Replacements,
}

unsafe extern "C-unwind" fn finalize_state(p: *mut c_void) {
    // SAFETY: created by `Box::into_raw` in `new_state`.
    drop(unsafe { Box::from_raw(p as *mut SaveState) });
}

unsafe extern "C-unwind" fn foreach_state(_: *mut c_void, _: b_lean_obj_arg) {}

fn state_class() -> *mut lean_external_class {
    static CLASS: OnceLock<usize> = OnceLock::new();
    *CLASS.get_or_init(|| {
        lean_register_external_class(Some(finalize_state), Some(foreach_state)) as usize
    }) as *mut lean_external_class
}

// Fields of the Lean `CompactedRegion` structure: objects 0 `filePath`, 1 `root`; usize slots 2
// `size`, 3 `baseAddr`, 4 `bufferOffset`; uint8 `isMemoryMapped` at byte 8 * 5.
/// # Safety
/// `r` is a live `Lean.CompactedRegion` (borrowed).
unsafe fn region_root(r: b_lean_obj_arg) -> usize {
    unsafe { lean_ctor_get(r, 1) as usize }
}
/// # Safety
/// `r` is a live `Lean.CompactedRegion` (borrowed).
unsafe fn region_size(r: b_lean_obj_arg) -> usize {
    unsafe { lean_ctor_get_usize(r, 2) }
}
/// # Safety
/// `r` is a live `Lean.CompactedRegion` (borrowed).
unsafe fn region_base_addr(r: b_lean_obj_arg) -> usize {
    unsafe { lean_ctor_get_usize(r, 3) }
}
/// # Safety
/// `r` is a live `Lean.CompactedRegion` (borrowed).
unsafe fn region_buffer(r: b_lean_obj_arg) -> usize {
    // `root` may lie below the mapping (deduplicated into a dependency): integer arithmetic.
    unsafe { region_root(r).wrapping_sub(lean_ctor_get_usize(r, 4)) }
}

/// The address ranges of an `Array CompactedRegion`.
///
/// # Safety
/// `arr` is a live `Array CompactedRegion` (borrowed).
pub unsafe fn dep_regions(arr: b_lean_obj_arg) -> Vec<RegionView> {
    unsafe {
        (0..lean_array_size(arr))
            .map(|i| {
                let r = lean_array_get_core(arr, i);
                RegionView {
                    begin: region_buffer(r),
                    size: region_size(r),
                    base_addr: region_base_addr(r),
                }
            })
            .collect()
    }
}

/// # Safety
/// `s` is a live string object (borrowed).
unsafe fn str_of(s: b_lean_obj_arg) -> String {
    unsafe {
        let bytes = CStr::from_ptr(lean_string_cstr(s) as *const std::ffi::c_char).to_bytes();
        // valid UTF-8 (every path Lean builds): one validation pass, no lossy decoding
        match std::str::from_utf8(bytes) {
            Ok(s) => s.to_owned(),
            Err(_) => String::from_utf8_lossy(bytes).into_owned(),
        }
    }
}

fn io_error(msg: &str) -> lean_obj_res {
    // SAFETY: allocates a Lean string and an IO error result.
    unsafe { io_result_mk_error_str(msg) }
}

/// The githash of the linked Lean runtime (`LEAN_GITHASH`).
fn githash() -> String {
    // SAFETY: `lean_get_githash` returns an owned string.
    unsafe {
        let s = lean_get_githash(lean_box(0));
        let r = str_of(s);
        lean_dec(s);
        r
    }
}

/// Lay out the next part of `st`'s chain for `data` and return the file's bytes (the body of
/// `lean_compacted_region_save`).
pub unsafe fn save_part(
    st: &mut SaveState,
    data: b_lean_obj_arg,
    allow_closures: bool,
) -> Result<Vec<u8>, String> {
    // SAFETY: as this function's contract.
    unsafe { save_part_as(st, data, allow_closures, slean_version::HAS_OLEAN_V4) }
}

/// [`save_part`] in format 4 (v4.37's, `v4`) or in format 3 or 2 (v4.36's, by `allow_closures`).
pub unsafe fn save_part_as(
    st: &mut SaveState,
    data: b_lean_obj_arg,
    allow_closures: bool,
    v4: bool,
) -> Result<Vec<u8>, String> {
    let c = &mut st.compactor;
    let rem = c.data().len() % ALIGN;
    if rem != 0 {
        c.alloc(ALIGN - rem);
    }
    let file_offset = c.data().len();
    c.alloc(HEADER_SIZE);
    // v4.37 (spec 036 FR3): format 4 only, always laid out as format 3 (module.cpp's OLEAN_VERSION)
    let header = Header {
        version: if v4 {
            4
        } else if allow_closures {
            3
        } else {
            2
        },
        flags: FLAGS,
        lean_version: LEAN_SHORT_VERSION.to_owned(),
        githash: githash(),
        base_addr: c.base() + file_offset as u64,
    };
    let root = if lean_is_scalar(data) {
        Child::Scalar(data as usize as u64)
    } else {
        Child::Obj(data as usize)
    };
    let graph = LiveGraph {
        deps: &st.deps,
        lazy_thunks: st.lazy_thunks,
        keep_lazy: st.keep_lazy,
        replacements: &st.replacements,
    };
    let mut out = header.to_bytes().to_vec();
    if !allow_closures && !v4 {
        c.compact_root(&graph, root).map_err(|e| e.to_string())?;
        out.extend_from_slice(&c.data()[file_offset + HEADER_SIZE..]);
        return Ok(out);
    }
    // v3 and v4: data size, data, closure offsets, library table; each section also reserved in
    // the compactor's buffer so that a chained part stays at the right addresses.
    c.alloc(8);
    c.compact_root(&graph, root).map_err(|e| e.to_string())?;
    let data_offset = file_offset + HEADER_SIZE + 8;
    let data_size = c.data().len() - data_offset;
    out.extend_from_slice(&(data_size as u64).to_le_bytes());
    out.extend_from_slice(&c.data()[data_offset..]);
    let offsets = c.take_closure_offsets();
    let funs: Vec<usize> = offsets
        .iter()
        .map(|&o| u64::from_le_bytes(c.data()[o..o + 8].try_into().unwrap()) as usize)
        .collect();
    let libs = used_libs(&st.libs, funs.into_iter())?;
    let table: usize = 4 + libs.iter().map(|l| 12 + l.id.len()).sum::<usize>();
    if v4 {
        // One reservation for the whole trailer (each `alloc` rounds up to 8): without closures the
        // reserved size is the file's, from which `leantar` places the next part.
        c.alloc(4 + 8 * offsets.len() + table);
    } else {
        c.alloc(4);
        if !offsets.is_empty() {
            c.alloc(8 * offsets.len());
        }
        c.alloc(table);
    }
    out.extend_from_slice(&(offsets.len() as u32).to_le_bytes());
    for o in &offsets {
        out.extend_from_slice(&((o - data_offset) as u64).to_le_bytes());
    }
    out.extend_from_slice(&(libs.len() as u32).to_le_bytes());
    for l in &libs {
        out.extend_from_slice(&(l.base_addr as u64).to_le_bytes());
        out.extend_from_slice(&(l.id.len() as u32).to_le_bytes());
        out.extend_from_slice(l.id.as_bytes());
    }
    Ok(out)
}

/// A new compactor state for a module named by `key` (whose hash picks the base address).
///
/// # Safety
/// `key` is a live `Name` (borrowed).
pub unsafe fn new_state(
    key: b_lean_obj_arg,
    deps: Vec<RegionView>,
    allow_closures: bool,
) -> SaveState {
    let hash = unsafe { lean_name_hash(key) };
    let mut deps = deps;
    deps.sort_by_key(|d| d.begin);
    let mut compactor = Compactor::new(base_address(hash));
    compactor.allow_closures = allow_closures;
    SaveState {
        compactor,
        deps,
        libs: loaded_libs(),
        lazy_thunks: false,
        keep_lazy: |_| false,
        replacements: Default::default(),
    }
}

/// Write `bytes` to `path` through a temporary file renamed into place, as Lean does (so that a
/// partially written or still-mapped file is never exposed or modified).
fn write_atomically(path: &str, bytes: &[u8]) -> Result<(), String> {
    let tmp = format!("{path}.tmp.{}", std::process::id());
    let written = std::fs::File::create(&tmp).and_then(|mut f| {
        f.write_all(bytes)?;
        f.flush()
    });
    if written.is_err() {
        let _ = std::fs::remove_file(&tmp);
        return Err(format!("failed to write '{path}': failed to create file"));
    }
    if let Err(e) = std::fs::rename(&tmp, path) {
        let errno = e.raw_os_error().unwrap_or(0);
        // SAFETY: `strerror` returns a valid C string.
        let msg = unsafe { CStr::from_ptr(libc::strerror(errno)) }
            .to_string_lossy()
            .into_owned();
        return Err(format!("failed to write '{path}': {errno} {msg}"));
    }
    Ok(())
}

/// `Lean.CompactedRegion.save fname key data depRegions prev allowClosures : IO Compactor`. No `IO` world
/// argument: Lean's compiler passes none to an `IO` extern; v4.36's C definition declared one it never got,
/// which v4.37 dropped (its PR #16090; spec 036 FR3), as for `read` and `free`.
///
/// # Safety
/// Lean's `CompactedRegion.save` ABI: `fname` a live string, `key` a live `Name`, `data` a live
/// object and `deps` a live `Array CompactedRegion` (all borrowed); `prev` an owned `Option
/// Compactor` (a compactor this module made).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_compacted_region_save(
    fname: b_lean_obj_arg,
    key: b_lean_obj_arg,
    data: b_lean_obj_arg,
    deps: b_lean_obj_arg,
    prev: lean_obj_arg,
    allow_closures: u8,
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let allow = allow_closures != 0;
        let handle = if lean_is_scalar(prev) {
            let st = new_state(key, dep_regions(deps), allow);
            lean_alloc_external(state_class(), Box::into_raw(Box::new(st)) as *mut c_void)
        } else {
            let h = lean_ctor_get(prev, 0);
            lean_inc(h);
            lean_dec(prev);
            h
        };
        let st = &mut *(lean_get_external_data(handle) as *mut SaveState);
        let path = str_of(fname);
        let result = save_part(st, data, allow)
            .map_err(|e| format!("failed to write '{path}': {e}"))
            .and_then(|bytes| {
                // spec 038: kept in memory by a `.slean` writer (slean-env's `capture_saves`).
                let Some(bytes) = slean_env::native_slean::capture_save(&path, bytes) else {
                    return Ok(());
                };
                write_atomically(&path, &bytes)?;
                // spec 017 FR22: a region with closures is read back only as this user's own.
                if bytes.get(5) == Some(&3) || (allow && bytes.get(5) == Some(&4)) {
                    crate::valid_cache::seal_snapshot(&path);
                }
                Ok(())
            });
        match result {
            Ok(()) => lean_io_result_mk_ok(handle),
            Err(m) => {
                lean_dec(handle);
                io_error(&m)
            }
        }
    }
}

/// # Safety
/// `fname` is a live string (borrowed), `root` the root of the region read into the `size` bytes at
/// `buffer` (mapped at `base_addr` when `is_mmap`).
unsafe fn mk_compacted_region(
    fname: b_lean_obj_arg,
    root: *mut lean_object,
    buffer: *mut u8,
    base_addr: usize,
    size: usize,
    is_mmap: bool,
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let r = lean_alloc_ctor(0, 2, 8 * 3 + 1);
        lean_inc(fname);
        lean_ctor_set(r, 0, fname);
        lean_ctor_set(r, 1, root);
        lean_ctor_set_usize(r, 2, size);
        lean_ctor_set_usize(r, 3, base_addr);
        lean_ctor_set_usize(r, 4, (root as usize).wrapping_sub(buffer as usize));
        lean_ctor_set_uint8(r, 8 * 5, u8::from(is_mmap));
        r
    }
}

/// Called with the path of each module's main `.olean` as it is read, before any module
/// initializer runs: slean decides from the imported modules which ahead-of-time libraries to
/// load (`slean_build::aot::note_import`). Set once at startup.
static OLEAN_READ_HOOK: std::sync::OnceLock<fn(&std::path::Path)> = std::sync::OnceLock::new();

/// Sets the hook called with each module's main `.olean` path as it is read.
pub fn set_olean_read_hook(hook: fn(&std::path::Path)) {
    let _ = OLEAN_READ_HOOK.set(hook);
}

/// `Lean.CompactedRegion.read fname depRegions : IO (α × CompactedRegion)`.
///
/// # Safety
/// Lean's `CompactedRegion.read` ABI: `fname` a live string and `deps` a live `Array
/// CompactedRegion` (both borrowed); the world token unused.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_compacted_region_read(
    fname: b_lean_obj_arg,
    deps: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let path = str_of(fname);
        let deps = dep_regions(deps);
        // A module's main `.olean` (read with no earlier parts).
        if deps.is_empty()
            && path.ends_with(".olean")
            && let Some(hook) = OLEAN_READ_HOOK.get()
        {
            hook(std::path::Path::new(&path));
        }
        match read_file_with(&path, deps, crate::validate::Policy::DATA) {
            Ok(l) => {
                let pair = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(pair, 0, l.root);
                lean_ctor_set(
                    pair,
                    1,
                    mk_compacted_region(fname, l.root, l.buffer, l.base_addr, l.size, l.is_mmap),
                );
                lean_io_result_mk_ok(pair)
            }
            Err(m) => io_error(&m),
        }
    }
}

/// spec 038 FR1: `CompactedRegion.read`, the region given as its file's bytes (`bytes`, a
/// `ByteArray`: a part of a `.slean` decoded in memory) rather than read from `fname`, which only
/// names it ([`read_bytes_with`]: nothing touches the disk).
///
/// # Safety
/// `fname` a live string, `bytes` a live `ByteArray` and `deps` a live `Array CompactedRegion`
/// (all borrowed); the world token unused.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_compacted_region_read_bytes(
    fname: b_lean_obj_arg,
    bytes: b_lean_obj_arg,
    deps: b_lean_obj_arg,
    _world: lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: the function's contract (`bytes` holds `lean_sarray_size` bytes).
    unsafe {
        let path = str_of(fname);
        let deps = dep_regions(deps);
        let b = std::slice::from_raw_parts(lean_sarray_cptr(bytes), lean_sarray_size(bytes));
        match crate::reader::read_bytes_with(&path, b, deps, crate::validate::Policy::DATA) {
            Ok(l) => {
                let pair = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(pair, 0, l.root);
                lean_ctor_set(
                    pair,
                    1,
                    mk_compacted_region(fname, l.root, l.buffer, l.base_addr, l.size, l.is_mmap),
                );
                lean_io_result_mk_ok(pair)
            }
            Err(m) => io_error(&m),
        }
    }
}

/// `Lean.CompactedRegion.free region : IO Unit`.
///
/// # Safety
/// Lean's `CompactedRegion.free` ABI: `region` an owned `CompactedRegion` that
/// `lean_compacted_region_read` made, no longer used (its bytes are released); the world token
/// unused.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_compacted_region_free(region: lean_obj_arg) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let buffer = region_buffer(region) as *mut u8;
        let size = region_size(region);
        let is_mmap = lean_ctor_get_uint8(region, 8 * 5) != 0;
        // The root points into the bytes about to be released: replace it so that releasing the
        // structure (now or later) touches nothing freed. It has no reference count.
        lean_ctor_set(region, 1, lean_box(0));
        lean_dec_ref(region);
        release(buffer, size, is_mmap);
        lean_io_result_mk_ok(lean_box(0))
    }
}

/// The three externs, for a reference that keeps them in a link (Rust crates are linked only
/// when something references them).
pub fn entry_points() -> [*const (); 3] {
    [
        lean_compacted_region_read as *const (),
        lean_compacted_region_save as *const (),
        lean_compacted_region_free as *const (),
    ]
}
