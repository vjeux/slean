//! Module data files (Lean.Environment: `saveModuleData`, `saveModuleDataParts`,
//! `readModuleData`, `readModuleDataParts`), on `Lean.CompactedRegion`'s save and read (Rust,
//! crate::externs). Not on elaboration paths.

use super::MODULE;
use crate::externs::{lean_compacted_region_read, lean_compacted_region_save};
use crate::lean::data::{Obj, empty_array};
use slean_rt::lean::*;

/// `pure ()`.
unsafe fn io_unit() -> Obj {
    unsafe {
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, lean_box(0));
        r
    }
}

/// `CompactedRegion.save fname mod data #[] prev` (all borrowed but `prev`, an owned
/// `Option Compactor`): the compactor, or `Err` with the failed result.
unsafe fn save(fname: Obj, module: Obj, data: Obj, prev: Obj) -> Result<Obj, Obj> {
    unsafe {
        let r =
            lean_compacted_region_save(fname, module, data, empty_array(), prev, 0, lean_box(0));
        if lean_obj_tag(r) != 0 {
            return Err(r);
        }
        let cs = lean_ctor_get(r, 0);
        lean_inc(cs);
        lean_dec_ref(r);
        Ok(cs)
    }
}

entry!(unchecked "Lean.saveModuleData"; fn l_Lean_saveModuleData(fname: Obj, module: Obj, data: Obj) owned [] {
    match save(fname, module, data, lean_box(0)) {
        Ok(cs) => {
            lean_dec(cs);
            io_unit()
        }
        Err(e) => e,
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_saveModuleData___boxed(
    fname: Obj,
    module: Obj,
    data: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_saveModuleData(fname, module, data);
        lean_dec_ref(data);
        lean_dec(module);
        lean_dec_ref(fname);
        r
    }
}

entry!(unchecked "Lean.saveModuleDataParts"; fn l_Lean_saveModuleDataParts(module: Obj, parts: Obj) owned [] {
    // Each part's compactor continues the previous part's, so objects already written are shared.
    let mut cs = lean_box(0);
    for i in 0..lean_array_size(parts) {
        let part = lean_array_get_core(parts, i);
        match save(lean_ctor_get(part, 0), module, lean_ctor_get(part, 1), cs) {
            Ok(c) => {
                cs = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(cs, 0, c);
            }
            Err(e) => return e,
        }
    }
    lean_dec(cs);
    io_unit()
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_saveModuleDataParts___boxed(
    module: Obj,
    parts: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_saveModuleDataParts(module, parts);
        lean_dec_ref(parts);
        lean_dec(module);
        r
    }
}

entry!(unchecked "Lean.readModuleData"; fn l_Lean_readModuleData(fname: Obj) owned [] {
    lean_compacted_region_read(fname, empty_array(), lean_box(0))
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_readModuleData___boxed(fname: Obj, _w: Obj) -> Obj {
    unsafe {
        let r = l_Lean_readModuleData(fname);
        lean_dec_ref(fname);
        r
    }
}

entry!(unchecked "Lean.readModuleDataParts"; fn l_Lean_readModuleDataParts(fnames: Obj) owned [] {
    // Each part is read with the regions of the parts before it as dependencies.
    let n = lean_array_size(fnames);
    let mut deps = lean_alloc_array(0, n);
    let mut result = lean_alloc_array(0, n);
    for i in 0..n {
        let r = lean_compacted_region_read(lean_array_get_core(fnames, i), deps, lean_box(0));
        if lean_obj_tag(r) != 0 {
            lean_dec_ref(deps);
            lean_dec_ref(result);
            return r;
        }
        let part = lean_ctor_get(r, 0);
        lean_inc(part);
        lean_dec_ref(r);
        let region = lean_ctor_get(part, 1);
        lean_inc(region);
        result = lean_array_push(result, part);
        deps = lean_array_push(deps, region);
    }
    lean_dec_ref(deps);
    let ok = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(ok, 0, result);
    ok
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_readModuleDataParts___boxed(fnames: Obj, _w: Obj) -> Obj {
    unsafe {
        let r = l_Lean_readModuleDataParts(fnames);
        lean_dec_ref(fnames);
        r
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_saveModuleData___boxed as *const (),
        l_Lean_saveModuleDataParts___boxed as *const (),
        l_Lean_readModuleData___boxed as *const (),
        l_Lean_readModuleDataParts___boxed as *const (),
    ]
}
