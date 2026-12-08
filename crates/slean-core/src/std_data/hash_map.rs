//! `Std.HashMap`/`Std.DHashMap` (Std/Data/DHashMap/Internal/Defs.lean): the kernel track's
//! allocation-exact implementation in slean-leanobj (`containers::hash_map`) is the twin; this
//! module names it for slean-core's users. A map is its `Raw`: constructor 0 with fields size and
//! buckets (an array of `AssocList`s: `nil` = box(0), `cons k v tail` = constructor 1).

pub use slean_leanobj::containers::hash_map::{
    contains, expand, get_opt, insert, insert_if_new, keys,
};
pub use slean_leanobj::containers::{KeyOps, NAME, NAT};

/// `{}` : `Std.HashMap α β`: `emptyWithCapacity 8`, `(8 * 4 / 3).nextPowerOfTwo` = 16 empty
/// buckets.
pub unsafe fn empty() -> *mut slean_rt::lean::lean_object {
    use slean_rt::lean::*;
    unsafe {
        let buckets = lean_alloc_array(16, 16);
        for i in 0..16 {
            *lean_array_cptr(buckets).add(i) = lean_box(0);
        }
        let m = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(m, 0, lean_box(0));
        lean_ctor_set(m, 1, buckets);
        m
    }
}
