//! The C symbols of `Lean.CompactedRegion` (lean4 `src/library/module.cpp`, v4.36.0):
//! `lean_compacted_region_save`, `lean_compacted_region_read`, `lean_compacted_region_free`.
//!
//! Error messages, file names and layouts are Lean's. Saving goes through slean-olean's
//! compactor on [`LiveGraph`]; a `Compactor` handle (an external object) carries its state from
//! one part of a module to the next.

use crate::libs::{LibInfo, loaded_libs, used_libs};
use crate::live::LiveGraph;
use crate::reader::read_file_with;
use crate::{FLAGS, LEAN_SHORT_VERSION, RegionView};
use slean_base::sync::OnceLock;
use slean_olean::header::Header;
use slean_olean::writer::{Compactor, base_address};
use slean_rt::lean::*;
use std::ffi::{CStr, c_void};
use std::io::Write;

/// The state behind a Lean `Compactor` handle.
pub struct SaveState {
    pub compactor: Compactor<usize>,
    /// Dependency regions, sorted by `begin`.
    pub deps: Vec<RegionView>,
    /// The libraries loaded when the compactor was created (closure code pointers).
    pub libs: Vec<LibInfo>,
    /// The replacements written for external objects, held as long as the compactor.
    pub replacements: crate::live::Replacements,
    /// spec 017 FR54: how many references to pack-built objects its parts wrote.
    pub pack_refs: std::cell::Cell<u64>,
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
    io_result_mk_error_str(msg)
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
    unsafe { save_part_as(st, data, allow_closures, false) }
}

/// [`save_part`] in format 4 (v4.37's, `v4`) or in format 3 or 2 (v4.36's, by `allow_closures`).
pub unsafe fn save_part_as(
    st: &mut SaveState,
    data: b_lean_obj_arg,
    allow_closures: bool,
    v4: bool,
) -> Result<Vec<u8>, String> {
    let c = &mut st.compactor;
    // v4.37 (spec 036 FR3): format 4 only, always laid out as format 3 (module.cpp's OLEAN_VERSION)
    let version = if v4 {
        4
    } else if allow_closures {
        3
    } else {
        2
    };
    // The part's layout: slean-olean's, as its own parts'.
    let p = c.begin_part(version);
    let before = st.pack_refs.get();
    let graph = LiveGraph {
        deps: &st.deps,
        replacements: &st.replacements,
        pack_refs: &st.pack_refs,
    };
    c.compact_root(&graph, graph.root(data))
        .map_err(|e| e.to_string())?;
    // spec 017 FR54: a part referring to pack-built objects says so: only a reader given the
    // packs reads it, and never at its base address untouched.
    let refs = st.pack_refs.get() > before;
    let header = Header {
        version,
        flags: FLAGS
            | if refs {
                slean_olean::header::FLAG_PACK_REFS
            } else {
                0
            },
        lean_version: LEAN_SHORT_VERSION.to_owned(),
        githash: githash(),
        base_addr: c.part_base(&p),
    };
    if version == 2 {
        return Ok(c.end_part(p, &header, &[]));
    }
    // v3 and v4: the closure offsets (from the part's data) and the library table.
    let data_offset = c.part_data(&p);
    let offsets = c.take_closure_offsets();
    let funs: Vec<usize> = offsets
        .iter()
        .map(|&o| u64::from_le_bytes(c.data()[o..o + 8].try_into().unwrap()) as usize)
        .collect();
    let libs = used_libs(&st.libs, funs.into_iter())?;
    let count = (offsets.len() as u32).to_le_bytes();
    let offs: Vec<u8> = offsets
        .iter()
        .flat_map(|o| ((o - data_offset) as u64).to_le_bytes())
        .collect();
    let mut table = (libs.len() as u32).to_le_bytes().to_vec();
    for l in &libs {
        // spec 043 FR10: each library's name with its file's identity.
        let identity = crate::libs::library_identity(&l.id);
        let identity = identity.as_deref().unwrap_or(crate::libs::UNKNOWN_IDENTITY);
        let id = format!("{}\0{identity}", l.id);
        table.extend_from_slice(&(l.base_addr as u64).to_le_bytes());
        table.extend_from_slice(&(id.len() as u32).to_le_bytes());
        table.extend_from_slice(id.as_bytes());
    }
    Ok(c.end_part(p, &header, &[&count, &offs, &table]))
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
        replacements: Default::default(),
        pack_refs: Default::default(),
    }
}

/// Write `bytes` to `path` through a temporary file renamed into place, as Lean does (so that a
/// partially written or still-mapped file is never exposed or modified). One for each write (spec 044
/// FR49): the modules of a build are threads of one process here.
fn write_atomically(path: &str, bytes: &[u8]) -> Result<(), String> {
    let tmp = slean_base::replace::beside(path.as_ref());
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
        let msg = slean_base::os_error::text(&e);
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
    let seen = slean_rt::observe::outside();
    // SAFETY: the function's contract.
    unsafe {
        save_region(
            seen,
            fname,
            key,
            data,
            dep_regions(deps),
            prev,
            (allow_closures != 0, false),
        )
    }
}

/// spec 017 FR75: [`lean_compacted_region_save`] of a part of a module that slean writes: a file that holds equal big
/// numbers once, as it does equal objects of every other kind. (Lean's holds one for each object that was in memory.
/// How many these are isn't the module's to say, and here it isn't the same in every run: `Meta`'s engine may give an
/// earlier question's term back.)
///
/// # Safety
/// As [`lean_compacted_region_save`]'s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_module_part_save(
    fname: b_lean_obj_arg,
    key: b_lean_obj_arg,
    data: b_lean_obj_arg,
    prev: lean_obj_arg,
) -> lean_obj_res {
    let seen = slean_rt::observe::outside();
    // SAFETY: the function's contract.
    unsafe { save_region(seen, fname, key, data, Vec::new(), prev, (false, true)) }
}

/// spec 043 FR25: the region of a snapshot, closures and all, saved at `fname`: [`lean_compacted_region_save`], but its
/// seal, which says more than what the region holds, is the caller's to write. Gives back the `Compactor` and what the
/// seal is to say of the region, the bytes written here, whatever stands at `fname` by then.
///
/// # Safety
/// As [`lean_compacted_region_save`]'s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_snapshot_region_save(
    fname: b_lean_obj_arg,
    key: b_lean_obj_arg,
    data: b_lean_obj_arg,
    deps: b_lean_obj_arg,
) -> lean_obj_res {
    let seen = slean_rt::observe::outside();
    // SAFETY: the function's contract; a pair of what is owned here.
    unsafe {
        let none = lean_box(0);
        match save_unsealed(
            seen,
            fname,
            key,
            data,
            dep_regions(deps),
            none,
            (true, false),
        ) {
            Ok((compactor, of)) => {
                let of = of.map_or_else(String::new, |of| slean_olean::seal::holds(&of));
                let pair = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(pair, 0, compactor);
                lean_ctor_set(
                    pair,
                    1,
                    lean_mk_string_from_bytes(of.as_ptr().cast(), of.len()),
                );
                lean_io_result_mk_ok(pair)
            }
            Err(m) => io_error(&m),
        }
    }
}

/// `data` saved at `fname`, after the parts of `prev`; whether closures may be in it, and whether equal big numbers
/// become one. `seen` is the effect that the caller told. A region with closures gets this user's seal.
///
/// # Safety
/// As [`lean_compacted_region_save`]'s.
unsafe fn save_region(
    seen: slean_rt::observe::Outside,
    fname: b_lean_obj_arg,
    key: b_lean_obj_arg,
    data: b_lean_obj_arg,
    deps: Vec<RegionView>,
    prev: lean_obj_arg,
    how: (bool, bool),
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        match save_unsealed(seen, fname, key, data, deps, prev, how) {
            Ok((compactor, of)) => {
                // (best effort: without a key it's refused when it's read)
                if let (Some(of), Ok(key)) = (of, slean_olean::seal::key()) {
                    let of = slean_olean::seal::holds(&of);
                    let _ = slean_olean::seal::seal(&key, str_of(fname).as_ref(), &[of]);
                }
                lean_io_result_mk_ok(compactor)
            }
            Err(m) => io_error(&m),
        }
    }
}

/// [`save_region`], with no seal: the `Compactor`, and, for a region with closures, which is read back only on the word
/// of this user's seal (spec 017 FR22), the digest of its bytes.
///
/// # Safety
/// As [`lean_compacted_region_save`]'s.
unsafe fn save_unsealed(
    seen: slean_rt::observe::Outside,
    fname: b_lean_obj_arg,
    key: b_lean_obj_arg,
    data: b_lean_obj_arg,
    deps: Vec<RegionView>,
    prev: lean_obj_arg,
    (allow, share_mpz): (bool, bool),
) -> Result<(lean_obj_res, Option<[u8; 32]>), String> {
    // SAFETY: the function's contract.
    unsafe {
        let handle = if lean_is_scalar(prev) {
            let mut st = new_state(key, deps, allow);
            st.compactor.share_mpz = share_mpz;
            lean_alloc_external(state_class(), Box::into_raw(Box::new(st)) as *mut c_void)
        } else {
            let h = lean_ctor_get(prev, 0);
            lean_inc(h);
            lean_dec(prev);
            h
        };
        let st = &mut *(lean_get_external_data(handle) as *mut SaveState);
        let path = str_of(fname);
        seen.is(|| slean_base::observe::Event::Mutate {
            what: "write",
            path: path.as_bytes(),
            changed: true,
        });
        let result = save_part(st, data, allow)
            .map_err(|e| format!("failed to write '{path}': {e}"))
            .and_then(|bytes| {
                // spec 017: kept in memory by a `.slean` writer ([`capture_saves`]).
                let Some(bytes) = capture_save(&path, bytes) else {
                    return Ok(None);
                };
                write_atomically(&path, &bytes)?;
                let closures = bytes.get(5) == Some(&3) || (allow && bytes.get(5) == Some(&4));
                Ok(closures.then(|| crate::valid_cache::digest(&bytes)))
            });
        result
            .map(|of| (handle, of))
            .inspect_err(|_| lean_dec(handle))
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

thread_local! {
    /// The regions saved on this thread while [`capture_saves`] runs: their paths and bytes.
    static CAPTURED: std::cell::RefCell<Option<Vec<(String, Vec<u8>)>>> =
        const { std::cell::RefCell::new(None) };
}

/// spec 017: runs `f` with the regions this thread saves (`CompactedRegion.save`, so
/// `saveModuleData` and `saveModuleDataParts`) kept in memory instead of written: their paths and
/// bytes, in the order they were saved. A `.slean` writer encodes them with no scratch file.
pub fn capture_saves<R>(f: impl FnOnce() -> R) -> (R, Vec<(String, Vec<u8>)>) {
    let prev = CAPTURED.with(|c| c.replace(Some(Vec::new())));
    let r = f();
    let got = CAPTURED.with(|c| c.replace(prev)).unwrap_or_default();
    (r, got)
}

/// A region about to be written at `path`: kept by [`capture_saves`] when it runs on this thread
/// (`None`), else given back to be written.
fn capture_save(path: &str, bytes: Vec<u8>) -> Option<Vec<u8>> {
    CAPTURED.with(|c| match c.borrow_mut().as_mut() {
        Some(v) => {
            v.push((path.to_owned(), bytes));
            None
        }
        None => Some(bytes),
    })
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
    let seen = slean_rt::observe::outside();
    // SAFETY: the function's contract.
    unsafe {
        let path = str_of(fname);
        // spec 031 FR106: a region file is what a recorded `lake build` read (its stamp, or its
        // absence: a part a store holds is observed through the store).
        seen.is(|| slean_base::observe::Event::Read {
            path: path.as_bytes(),
            stamp: slean_base::file::FileId::at(std::path::Path::new(&path), true),
        });
        let deps = dep_regions(deps);
        let read = match read_file_with(&path, deps.clone(), crate::validate::Policy::DATA) {
            // spec 017 FR57: a part file a pack holds, the file system none (a program compiled
            // against slean's runtime reading a pack-only build: its `.olean` paths, or a module
            // pack named as its `.slean`), made from the pack's rows in memory.
            Err(m) => match slean_pack::adapter::held_part_file(std::path::Path::new(&path)) {
                Some(b) => {
                    let b: std::sync::Arc<[u8]> = b.into();
                    crate::reader::read_bytes_with(&path, &b, deps, crate::validate::Policy::DATA)
                }
                None => Err(m),
            },
            ok => ok,
        };
        match read {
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

/// `Lean.CompactedRegion.free region : IO Unit`: lets go of the structure. The region's bytes stay
/// where they are for the process's life (spec 003 FR17): what slean keeps past a call may point
/// into them, on any thread, and their addresses are never another file's. A later read of the
/// unchanged file is given them again ([`crate::reader::read_file_with`]).
///
/// # Safety
/// Lean's `CompactedRegion.free` ABI: `region` an owned `CompactedRegion`; the world token unused.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_compacted_region_free(region: lean_obj_arg) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        // (a region of no bytes, spec 017 DEC-9, is a module built from a pack's rows: its root is
        // a counted object of the heap, released with the structure)
        if region_size(region) != 0 {
            // The program may write over the file from now on, or empty it: what slean kept of it
            // (`Kept`) is forgotten, and a structure that outlives this call has no root.
            slean_rt::containers::regions::note_freed();
            lean_ctor_set(region, 1, lean_box(0));
        }
        lean_dec_ref(region);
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
