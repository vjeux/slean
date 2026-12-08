//! The import path of `Lean.Environment` (Lean.Environment): `mkExtNameMap`, ...

use super::MODULE;
use crate::lean::data::{Obj, empty_hashmap, hashmap_insert};
use slean_rt::lean::*;

entry!(unchecked "Lean.mkExtNameMap"; fn l_Lean_mkExtNameMap(starting_at: Obj) owned [] {
    // The registered persistent extensions from `startingAt` on, by name.
    let descrs = lean_st_ref_get(super::l_Lean_persistentEnvExtensionsRef);
    let mut result = empty_hashmap();
    let from = if lean_is_scalar(starting_at) { lean_unbox(starting_at) } else { usize::MAX };
    for i in from..lean_array_size(descrs) {
        let name = lean_ctor_get(lean_array_get_core(descrs, i), 1);
        lean_inc(name);
        result = hashmap_insert(result, name, lean_usize_to_nat(i));
    }
    lean_dec(descrs);
    lean_dec(starting_at);
    let ok = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(ok, 0, result);
    ok
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkExtNameMap___boxed(starting_at: Obj, _w: Obj) -> Obj {
    unsafe { l_Lean_mkExtNameMap(starting_at) }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![l_Lean_mkExtNameMap___boxed as *const ()]
}
