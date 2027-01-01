//! The C symbols of `Lean.CompactedRegion` (lean4 `src/library/module.cpp`, v4.37.0):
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
use slean_olean::writer::{Compactor, Cut, base_address};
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

/// spec 036 FR3: v4.37's `OLEAN_VERSION` (module.cpp).
const OLEAN_VERSION: u8 = 4;

/// Lay out the next part of `st`'s chain for `data` and return the file's bytes (the body of
/// `lean_compacted_region_save`), in format 4, the only one Lean v4.37 writes, closures allowed
/// ([`new_state`]'s) or not. `module`: whether it's a part of the file of the module that is elaborated, whose run has asked for all
/// that lies in it (spec 043 FR34).
///
/// # Safety
/// `data` is a live object (borrowed) that `st`'s compactor may read.
pub unsafe fn save_part(
    st: &mut SaveState,
    data: b_lean_obj_arg,
    module: bool,
) -> Result<Vec<u8>, String> {
    let c = &mut st.compactor;
    let version = OLEAN_VERSION;
    // The part's layout: slean-olean's, as its own parts'.
    let p = c.begin_part(version);
    let before = st.pack_refs.get();
    let own = [data as usize];
    let graph = LiveGraph {
        deps: &st.deps,
        replacements: &st.replacements,
        pack_refs: &st.pack_refs,
        module: if module { &own } else { &[] },
    };
    // SAFETY: `data` is a borrowed object, as this function's contract says.
    let root = unsafe { graph.root(data) };
    let root = c.compact(&graph, root).map_err(|e| e.to_string())?;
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
    // The closure offsets (from the part's data) and the library table.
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
    Ok(c.end_part(p, root, &header, &[&count, &offs, &table]))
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

/// `bytes` written as the file at `path`, as Lean's `save` does ([`slean_base::replace::New`]; one for each write, spec
/// 044 FR49: the modules of a build are threads of one process here), with its words for what goes wrong.
pub fn write_whole(path: &str, bytes: &[u8]) -> Result<(), String> {
    let made = slean_base::replace::New::at(path.as_ref())
        .and_then(|mut new| new.write_all(bytes).map(|()| new));
    let Ok(new) = made else {
        return Err(format!("failed to write '{path}': failed to create file"));
    };
    let Err(e) = new.put() else {
        return Ok(());
    };
    #[cfg(windows)]
    if std::fs::symlink_metadata(path).is_ok() {
        return Err(why_it_stays(path, &e));
    }
    let errno = slean_rt::frame::errno_of(&e);
    Err(format!("failed to write '{path}': {errno} {}", words(&e)))
}

/// What Lean's runtime says on Windows of the file at `path`, which couldn't be replaced, for `e`: it opens it there to remove it first, as somebody else may have it mapped, and
/// says which number the system has for what goes wrong.
#[cfg(windows)]
fn why_it_stays(path: &str, e: &std::io::Error) -> String {
    use std::os::windows::fs::OpenOptionsExt as _;
    use windows_sys::Win32::Foundation::GENERIC_READ;
    use windows_sys::Win32::Storage::FileSystem::{DELETE, FILE_SHARE_DELETE, FILE_SHARE_READ};
    let mut how = std::fs::File::options();
    how.access_mode(GENERIC_READ | DELETE)
        .share_mode(FILE_SHARE_READ | FILE_SHARE_DELETE);
    let (what, e) = match &how.open(path) {
        Err(e) => ("open", e.raw_os_error()),
        Ok(_) => ("delete", e.raw_os_error()),
    };
    format!("failed to {what} '{path}': {}", e.unwrap_or(0))
}

/// What the C library says of `e`, which Lean's runtime puts into its messages.
pub(crate) fn words(e: &std::io::Error) -> String {
    slean_rt::io::c_words(slean_rt::frame::errno_of(e))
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
            (allow_closures != 0).then_some(&[]),
        )
    }
}

/// spec 017 FR75: the files of a module that slean writes, each of `parts` its path and what it holds: each one's path and bytes, a
/// chain as `lean_compacted_region_save` makes one of the regions of a `Compactor`. A file holds equal big numbers once, as it does
/// equal objects of every other kind. (Lean's holds one for each object that was in memory. How many these are isn't the module's to say,
/// and here it isn't the same in every run: `Meta`'s engine may give an earlier question's term back.)
///
/// Nothing is written: what the bytes say is compared first (spec 014 FR99).
pub fn module_files<'a>(
    key: &lean_obj::Obj,
    parts: impl Iterator<Item = (String, &'a lean_obj::Obj)>,
) -> Result<Vec<(String, Vec<u8>)>, String> {
    // (borrowed for the call)
    let raw = |o: &lean_obj::Obj| o.addr() as *mut lean_object;
    // SAFETY: `key` is a `Name` (its callers' type says so) and lives for the call.
    let mut st = unsafe { new_state(raw(key), Vec::new(), false) };
    st.compactor.share_mpz = true;
    if slean_base::debug("write-in-pieces") {
        st.compactor.cut = Cut::Always(5, 1 << 16);
    }
    let file = |(path, data): (String, &lean_obj::Obj)| {
        is_written(&path);
        // SAFETY: a live object, borrowed for the call.
        let bytes = unsafe { save_part(&mut st, raw(data), true) };
        let bytes = bytes.map_err(|e| format!("failed to write '{path}': {e}"))?;
        Ok((path, bytes))
    };
    parts.map(file).collect()
}

/// Says that the run writes the module's file at `path`. (No question of the module's, spec 043 FR34: the file is what its run makes.)
fn is_written(path: &str) {
    slean_rt::observe::own(|| {
        slean_rt::observe::outside().is(|| slean_base::observe::Event::Mutate {
            what: "write",
            path: path.as_bytes(),
            changed: true,
        })
    });
}

/// spec 017 DEC-15: the file of `module` made straight of Lean's objects, no official file on the way: `parts` are what each of these has, with its level and the
/// path that it would have; `keys` the names that their chains go by, the data's and the code's; `extra` what's beside them. `None` where something in them
/// can't be in such a file, or isn't what Lean keeps beside it: then the official files say why ([`module_files`]). An error is one that a program's own code
/// raised, asked for a value: it isn't asked again.
///
/// Nothing is written: what the bytes say is compared first (spec 014 FR99).
pub fn module_file(
    module: &slean_base::names::Name,
    keys: [&lean_obj::Obj; 2],
    parts: &[(String, u8, &lean_obj::Obj)],
    extra: &[slean_pack::write::Section],
) -> Result<Option<Vec<u8>>, String> {
    parts.iter().for_each(|(path, ..)| is_written(path));
    file_of(module, keys, parts, extra)
}

/// spec 043 FR39: `data`, a `ModuleData` that no module has, in the form of a module's own file ([`module_file`]), for whoever keeps it beside the module `module`; `key` is that
/// one's name in Lean's memory.
pub fn beside_a_module(
    module: &slean_base::names::Name,
    key: &lean_obj::Obj,
    data: &lean_obj::Obj,
) -> Result<Option<Vec<u8>>, String> {
    file_of(module, [key; 2], &[(String::new(), 0, data)], &[])
}

fn file_of(
    module: &slean_base::names::Name,
    keys: [&lean_obj::Obj; 2],
    parts: &[(String, u8, &lean_obj::Obj)],
    extra: &[slean_pack::write::Section],
) -> Result<Option<Vec<u8>>, String> {
    use slean_pack::format::{Level, Profile};
    let raw = |o: &lean_obj::Obj| o.addr() as *mut lean_object;
    let roots: Vec<usize> = parts.iter().map(|(_, _, data)| data.addr()).collect();
    let graph = LiveGraph {
        deps: &[],
        replacements: &Default::default(),
        pack_refs: &Default::default(),
        module: &roots,
    };
    let githash = githash();
    let of = |level: u8| {
        let (_, _, data) = parts.iter().find(|(_, its, _)| *its == level)?;
        let key = match level {
            0 => Some(keys[0]),
            level if level == Level::Ir as u8 => Some(keys[1]),
            _ => None,
        };
        // SAFETY: names (their callers' types say so) and a live object, borrowed for the call.
        let (hash, root) = unsafe {
            (
                key.map(|key| lean_name_hash(raw(key))),
                graph.root(raw(data)),
            )
        };
        Some(slean_pack::form::own::Official {
            level,
            version: OLEAN_VERSION,
            flags: FLAGS,
            base_addr: hash.map_or(0, base_address),
            lean_version: LEAN_SHORT_VERSION.to_owned(),
            githash: githash.clone(),
            root,
        })
    };
    use slean_pack::adapter::Error;
    match slean_pack::adapter::file_of_objects(Profile::Module, module, &graph, of, extra) {
        Ok(bytes) => Ok(Some(bytes)),
        Err((level, Error::Olean(e @ slean_olean::Error::Raised(_)))) => {
            let its = parts.iter().find(|(_, its, _)| *its == level);
            let path = its.map_or("", |(path, ..)| path);
            Err(format!("failed to write '{path}': {e}"))
        }
        Err(_) => Ok(None),
    }
}

/// spec 043 FR25: the region of a snapshot, closures and all, saved at `fname`: [`lean_compacted_region_save`], and the
/// seal at its end says `also` too, one thing a line.
///
/// # Safety
/// As [`lean_compacted_region_save`]'s; `also` a live string (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_snapshot_region_save(
    fname: b_lean_obj_arg,
    key: b_lean_obj_arg,
    data: b_lean_obj_arg,
    deps: b_lean_obj_arg,
    also: b_lean_obj_arg,
) -> lean_obj_res {
    let seen = slean_rt::observe::outside();
    // SAFETY: the function's contract.
    unsafe {
        let also: Vec<String> = str_of(also).lines().map(str::to_owned).collect();
        let (deps, prev) = (dep_regions(deps), lean_box(0));
        save_region(seen, fname, key, data, deps, prev, Some(&also))
    }
}

/// spec 014 FR105 (Lean v4.37): whether `data` can be the region of a snapshot at `fname`: the error with which [`slean_snapshot_region_save`] ends where it can't. Nothing is written.
///
/// # Safety
/// As [`slean_snapshot_region_save`]'s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_snapshot_region_is_data(
    fname: b_lean_obj_arg,
    key: b_lean_obj_arg,
    data: b_lean_obj_arg,
    deps: b_lean_obj_arg,
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let mut st = new_state(key, dep_regions(deps), true);
        match save_part(&mut st, data, false) {
            Ok(_) => lean_io_result_mk_ok(lean_box(0)),
            Err(e) => io_error(&format!("failed to write '{}': {e}", str_of(fname))),
        }
    }
}

/// `data` saved at `fname`, after the parts of `prev`. `seen` is the effect that the caller told. `closures`: whether there may be
/// any in the region, and what its seal says then besides what it holds: such a one is read back only on the word of this user's
/// seal (spec 017 FR22), which it gets at its end.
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
    closures: Option<&[String]>,
) -> lean_obj_res {
    let allow = closures.is_some();
    // SAFETY: the function's contract.
    unsafe {
        let handle = if lean_is_scalar(prev) {
            let st = new_state(key, deps, allow);
            lean_alloc_external(state_class(), Box::into_raw(Box::new(st)) as *mut c_void)
        } else {
            let h = lean_ctor_get(prev, 0);
            lean_inc(h);
            lean_dec(prev);
            h
        };
        let st = &mut *(lean_get_external_data(handle) as *mut SaveState);
        let path = str_of(fname);
        if let Err(why) = slean_rt::runs::asks_to_write(path.as_ref()) {
            lean_dec(handle);
            return io_error(&why);
        }
        seen.is(|| slean_base::observe::Event::Mutate {
            what: "write",
            path: path.as_bytes(),
            changed: true,
        });
        let sealed = |st: &mut SaveState, mut bytes: Vec<u8>, also: &[String]| {
            // (without a key it's refused when it's read)
            if let Ok(key) = slean_olean::seal::key() {
                let of = slean_base::hash::digest(&bytes);
                let end = slean_olean::seal::at_end(&key, &of, also)?;
                // (it takes room in the chain, as the part's other sections do)
                st.compactor.alloc(end.len());
                bytes.extend_from_slice(&end);
            }
            Ok(bytes)
        };
        let result = save_part(st, data, false)
            .and_then(|bytes| match closures {
                Some(also) => sealed(st, bytes, also),
                None => Ok(bytes),
            })
            .map_err(|e| format!("failed to write '{path}': {e}"))
            .and_then(|bytes| write_whole(&path, &bytes));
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
    unsafe { read_region(Some(seen), fname, deps, None) }
}

/// spec 043 FR25: [`lean_compacted_region_read`] of the snapshot at `fname`, which has to be the one with the seal `seal`
/// at its end ([`crate::reader::seal_of`]): an error where another was saved there meanwhile.
///
/// # Safety
/// As [`lean_compacted_region_read`]'s; `seal` a live string (borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn slean_snapshot_region_read(
    fname: b_lean_obj_arg,
    deps: b_lean_obj_arg,
    seal: b_lean_obj_arg,
) -> lean_obj_res {
    let seen = slean_rt::observe::outside();
    // SAFETY: the function's contract.
    unsafe { read_region(Some(seen), fname, deps, Some(&str_of(seal))) }
}

/// The region file `fname`, over `deps`; with `seal`, the one that has this seal at its end. `seen` is the effect that the
/// caller told.
///
/// # Safety
/// As [`lean_compacted_region_read`]'s.
unsafe fn read_region(
    mut seen: Option<slean_rt::observe::Outside>,
    fname: b_lean_obj_arg,
    deps: b_lean_obj_arg,
    seal: Option<&str>,
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let path = str_of(fname);
        let file = std::path::Path::new(&path);
        let before = seen.as_ref().map(|seen| seen.before_a_read(file));
        let deps = dep_regions(deps);
        let read = match read_file_with(&path, deps.clone(), crate::validate::Policy::DATA) {
            // spec 017 FR57: a part file a pack holds, the file system none (a program compiled
            // against slean's runtime reading a pack-only build: its `.olean` paths, or a module
            // pack named as its `.slean`), made from the pack's rows in memory.
            Err(m) => match slean_pack::adapter::held_part(file) {
                Some((b, pack)) => {
                    // (what it's served is no file's: `seen` says nothing)
                    drop(seen.take());
                    let b: std::sync::Arc<[u8]> = b.into();
                    let policy = crate::validate::Policy::DATA;
                    let read = crate::reader::read_bytes_with(&path, &b, deps, policy);
                    if let Ok(l) = &read {
                        crate::reader::note_pack(l.root as usize, pack);
                    }
                    read
                }
                None => Err(m),
            },
            ok => ok,
        };
        // spec 031 FR106: a region file is what a recorded `lake build` read (its stamp, or its absence).
        if let Some((seen, before)) = seen.zip(before) {
            seen.is_read(file, before);
        }
        let is_it = |l: &crate::reader::Loaded| seal.is_none_or(|s| l.sealed.as_deref() == Some(s));
        let read = read.and_then(|l| match is_it(&l) {
            true => Ok(l),
            false => Err(format!(
                "failed to read '{path}': it was saved again as it was read"
            )),
        });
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
/// unchanged file is given them again ([`crate::reader::read_file_with`]). (On Windows, where nobody can write over a file that's mapped, only the addresses
/// stay: [`crate::reader::close_freed`].)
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
            let path = str_of(lean_ctor_get(region, 0));
            crate::reader::close_freed(&path, region_buffer(region), region_size(region));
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
