//! `Lean.PersistentHashMap` (Lean/Data/PersistentHashMap.lean): the kernel track's
//! allocation-exact implementation in slean-leanobj (`containers::phash_map`) is the twin; this
//! module names it for slean-core's users. A map is its root `Node`: `entries` (constructor 0,
//! an array of 32 `Entry`s: `entry k v` = constructor 0, `ref node` = constructor 1,
//! `null` = box(2)) or `collision` (constructor 1: keys, values).

pub use slean_leanobj::containers::phash_map::{
    REUSE, Shape, contains, erase, find, insert, to_list,
};
pub use slean_leanobj::containers::{KeyOps, NAME, NAT};

/// `PersistentHashMap.foldl` order: every entry of `m` (borrowed), `f` receiving the key and the
/// value borrowed. An entries node visits its slots in order (an entry, then a nested node
/// recursively; null slots skipped); a collision node its keys and values in order.
pub unsafe fn for_each(
    m: *mut slean_rt::lean::lean_object,
    f: &mut impl FnMut(*mut slean_rt::lean::lean_object, *mut slean_rt::lean::lean_object),
) {
    use slean_rt::lean::*;
    unsafe fn node(n: *mut lean_object, f: &mut impl FnMut(*mut lean_object, *mut lean_object)) {
        unsafe {
            if lean_ptr_tag(n) == 1 {
                let keys = lean_ctor_get(n, 0);
                let vals = lean_ctor_get(n, 1);
                for i in 0..lean_array_size(keys) {
                    f(lean_array_get_core(keys, i), lean_array_get_core(vals, i));
                }
                return;
            }
            let entries = lean_ctor_get(n, 0);
            for i in 0..lean_array_size(entries) {
                let e = lean_array_get_core(entries, i);
                if lean_is_scalar(e) {
                    continue;
                }
                match lean_ptr_tag(e) {
                    0 => f(lean_ctor_get(e, 0), lean_ctor_get(e, 1)),
                    _ => node(lean_ctor_get(e, 0), f),
                }
            }
        }
    }
    unsafe { node(m, f) }
}
