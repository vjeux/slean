//! `Std.HashMap`/`Std.DHashMap` (Std/Data/DHashMap/Internal/Defs.lean): the kernel track's
//! allocation-exact implementation in slean-leanobj (`containers::hash_map`) is the twin; this
//! module names it for slean-core's users. A map is its `Raw`: constructor 0 with fields size and
//! buckets (an array of `AssocList`s: `nil` = box(0), `cons k v tail` = constructor 1).

pub use slean_leanobj::containers::hash_map::{
    contains, expand, get_opt, insert, insert_if_new, keys,
};
pub use slean_leanobj::containers::{KeyOps, NAME, NAT};

/// `{}` : `Std.HashMap α β` is `emptyWithCapacity 8` (Std/Data/DHashMap/Basic.lean).
pub const DEFAULT_CAPACITY: usize = 8;

/// The number of buckets of `emptyWithCapacity capacity`: `(capacity * 4 / 3).nextPowerOfTwo`.
pub fn bucket_count(capacity: usize) -> usize {
    (capacity * 4 / 3).next_power_of_two()
}

/// `{}` : `Std.HashMap α β`: `emptyWithCapacity 8`, 16 empty buckets.
pub unsafe fn empty() -> *mut slean_rt::lean::lean_object {
    unsafe { empty_with_capacity(DEFAULT_CAPACITY) }
}

/// `Std.HashMap.emptyWithCapacity capacity`: `(capacity * 4 / 3).nextPowerOfTwo` empty buckets.
pub unsafe fn empty_with_capacity(capacity: usize) -> *mut slean_rt::lean::lean_object {
    use slean_rt::lean::*;
    let n = bucket_count(capacity);
    unsafe {
        let buckets = lean_alloc_array(n, n);
        for i in 0..n {
            *lean_array_cptr(buckets).add(i) = lean_box(0);
        }
        let m = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(m, 0, lean_box(0));
        lean_ctor_set(m, 1, buckets);
        m
    }
}

/// `for (k, v) in m`: the buckets in order, each `AssocList` from its head (`m` borrowed, `k` and
/// `v` borrowed).
pub unsafe fn for_each(
    m: *mut slean_rt::lean::lean_object,
    f: &mut impl FnMut(*mut slean_rt::lean::lean_object, *mut slean_rt::lean::lean_object),
) {
    use slean_rt::lean::*;
    unsafe {
        let buckets = lean_ctor_get(m, 1);
        for i in 0..lean_array_size(buckets) {
            let mut l = lean_array_get_core(buckets, i);
            while !lean_is_scalar(l) {
                f(lean_ctor_get(l, 0), lean_ctor_get(l, 1));
                l = lean_ctor_get(l, 2);
            }
        }
    }
}

/// `m[k]?` without the `Option` cell: the value of `k` in `m`, borrowed (`m` and `k` borrowed).
pub unsafe fn get_borrowed(
    ops: &KeyOps,
    m: *mut slean_rt::lean::lean_object,
    k: *mut slean_rt::lean::lean_object,
) -> Option<*mut slean_rt::lean::lean_object> {
    use slean_rt::lean::*;
    unsafe {
        let buckets = lean_ctor_get(m, 1);
        let n = lean_array_size(buckets);
        // `mkIdx`: the folded hash's low bits (the bucket count is a power of two).
        let hash = (ops.hash)(k);
        let fold = hash ^ (hash >> 32);
        let idx = ((fold ^ (fold >> 16)) as usize) & n.wrapping_sub(1);
        let mut l = lean_array_get_core(buckets, idx);
        while !lean_is_scalar(l) {
            if (ops.eq)(lean_ctor_get(l, 0), k) {
                return Some(lean_ctor_get(l, 1));
            }
            l = lean_ctor_get(l, 2);
        }
        None
    }
}

#[cfg(test)]
mod tests {
    /// spec 017 FR6: `{}` has 16 buckets, as Lean's `emptyWithCapacity 8` rounds `8 * 4 / 3` up
    /// to a power of two; the twin once allocated 8, which changed every later bucket index.
    #[test]
    fn empty_hash_map_has_16_buckets() {
        assert_eq!(super::bucket_count(super::DEFAULT_CAPACITY), 16);
        assert_eq!(super::bucket_count(1), 1);
        assert_eq!(super::bucket_count(64), 128);
    }
}
