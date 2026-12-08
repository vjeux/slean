//! `Std.HashMap`/`Std.HashSet` operations on Lean objects, as Lean's compiler specializes
//! `Std.DHashMap.Internal` (`src/Std/Data/DHashMap/Internal/{Defs,Index,AssocList/Basic}.lean`)
//! in the modules that use them: the same cells, reused when exclusive, and the same array
//! updates, so a port allocates exactly what the compiled module allocates.
//!
//! Layouts: a map is its `Raw` (constructor 0: `size : Nat`, `buckets : Array AssocList`); an
//! `AssocList` is `nil` (`box 0`) or `cons key value tail` (constructor 1, three fields). A new key
//! is consed at the head of its bucket; the bucket count is a power of two.

use super::KeyOps;
use crate::compiled::{build, take};
use slean_rt::lean::*;

/// `mkIdx`: the bucket of `hash` (`scrambleHash`, then the low bits) in `buckets`.
unsafe fn mk_idx(hash: u64, buckets: *mut lean_object) -> usize {
    let fold = hash ^ (hash >> 32);
    let h = fold ^ (fold >> 16);
    let sz = unsafe { lean_array_size(buckets) };
    (h as usize) & sz.wrapping_sub(1)
}

/// `AssocList.contains k l`: both borrowed.
pub unsafe fn contains(ops: &KeyOps, k: *mut lean_object, mut l: *mut lean_object) -> bool {
    unsafe {
        while !lean_is_scalar(l) {
            if (ops.eq)(lean_ctor_get(l, 0), k) {
                return true;
            }
            l = lean_ctor_get(l, 2);
        }
        false
    }
}

/// `expand.go`'s fold: moves each cell of `node` (owned) to the head of its bucket in `target`.
unsafe fn reinsert_all(
    ops: &KeyOps,
    mut target: *mut lean_object,
    mut node: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        while !lean_is_scalar(node) {
            let key = lean_ctor_get(node, 0);
            let value = lean_ctor_get(node, 1);
            let tail = lean_ctor_get(node, 2);
            let cell = take::<3>(node).0;
            let idx = mk_idx((ops.hash)(key), target);
            let b = lean_array_uget(target, idx);
            let cell = match cell {
                Some(c) => {
                    lean_ctor_set(c, 2, b);
                    c
                }
                None => build(None, 1, &[key, value, b]),
            };
            target = lean_array_uset(target, idx, cell);
            node = tail;
        }
        target
    }
}

/// `expand`: twice the buckets, every cell moved (`data` owned).
pub unsafe fn expand(ops: &KeyOps, data: *mut lean_object) -> *mut lean_object {
    unsafe {
        let n = lean_array_size(data);
        let target = lean_mk_array(lean_usize_to_nat(n * 2), lean_box(0));
        let mut target = lean_array_propagate_mark(data, target);
        let mut source = data;
        let mut i = 0;
        while i < lean_array_size(source) {
            let idx = lean_box(i);
            let es = lean_array_fget(source, idx);
            source = lean_array_fset(source, idx, lean_box(0));
            target = reinsert_all(ops, target, es);
            i += 1;
        }
        lean_dec_ref(source);
        target
    }
}

/// Grows `buckets` (owned) when `size` (borrowed) exceeds three quarters of the bucket count:
/// `if numBuckets * 3 / 4 < size then expand` in its compiled form `¬ size * 4 / 3 ≤ numBuckets`.
unsafe fn expand_if_necessary(
    ops: &KeyOps,
    size: *mut lean_object,
    buckets: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let x = lean_nat_mul(size, lean_box(4));
        let y = lean_nat_div(x, lean_box(3));
        lean_dec(x);
        let ok = lean_nat_dec_le(y, lean_array_get_size(buckets)) != 0;
        lean_dec(y);
        if ok { buckets } else { expand(ops, buckets) }
    }
}

/// `Raw₀.insertIfNew m k v`: all owned.
pub unsafe fn insert_if_new(
    ops: &KeyOps,
    m: *mut lean_object,
    k: *mut lean_object,
    v: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let size = lean_ctor_get(m, 0);
        let buckets = lean_ctor_get(m, 1);
        let idx = mk_idx((ops.hash)(k), buckets);
        let bkt = lean_array_uget_borrowed(buckets, idx);
        if contains(ops, k, bkt) {
            lean_dec(v);
            lean_dec(k);
            return m;
        }
        lean_inc_ref(buckets);
        lean_inc(size);
        let cell = if lean_is_exclusive(m) {
            lean_dec(lean_ctor_get(m, 1));
            lean_dec(lean_ctor_get(m, 0));
            Some(m)
        } else {
            lean_dec(m);
            None
        };
        let size2 = lean_nat_add(size, lean_box(1));
        lean_dec(size);
        lean_inc(bkt);
        let cons = lean_alloc_ctor(1, 3, 0);
        lean_ctor_set(cons, 0, k);
        lean_ctor_set(cons, 1, v);
        lean_ctor_set(cons, 2, bkt);
        let buckets = lean_array_uset(buckets, idx, cons);
        let buckets = expand_if_necessary(ops, size2, buckets);
        build(cell, 0, &[size2, buckets])
    }
}

unsafe fn u64_hash(k: *mut lean_object) -> u64 {
    unsafe { lean_unbox_uint64(k) }
}

unsafe fn u64_eq(a: *mut lean_object, b: *mut lean_object) -> bool {
    unsafe { lean_unbox_uint64(a) == lean_unbox_uint64(b) }
}

/// `UInt64` keys, boxed in the buckets (`hash a = a`). Probes take the key unboxed
/// ([`contains_u64`], [`insert_if_new_u64`]), as the specializations do.
pub const U64: KeyOps = KeyOps {
    hash: u64_hash,
    eq: u64_eq,
};

/// `AssocList.contains a l` for `UInt64` keys (`l` borrowed).
unsafe fn contains_u64_list(a: u64, mut l: *mut lean_object) -> bool {
    unsafe {
        while !lean_is_scalar(l) {
            if lean_unbox_uint64(lean_ctor_get(l, 0)) == a {
                return true;
            }
            l = lean_ctor_get(l, 2);
        }
        false
    }
}

/// `Raw₀.contains m a` for `UInt64` keys (`m` borrowed).
pub unsafe fn contains_u64(m: *mut lean_object, a: u64) -> bool {
    unsafe {
        let buckets = lean_ctor_get(m, 1);
        let idx = mk_idx(a, buckets);
        contains_u64_list(a, lean_array_uget_borrowed(buckets, idx))
    }
}

/// `Raw₀.insertIfNew m a v` for `UInt64` keys (`m`, `v` owned): the key is boxed only when it is
/// inserted.
pub unsafe fn insert_if_new_u64(
    m: *mut lean_object,
    a: u64,
    v: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let size = lean_ctor_get(m, 0);
        let buckets = lean_ctor_get(m, 1);
        let idx = mk_idx(a, buckets);
        let bkt = lean_array_uget_borrowed(buckets, idx);
        if contains_u64_list(a, bkt) {
            lean_dec(v);
            return m;
        }
        lean_inc_ref(buckets);
        lean_inc(size);
        let cell = if lean_is_exclusive(m) {
            lean_dec(lean_ctor_get(m, 1));
            lean_dec(lean_ctor_get(m, 0));
            Some(m)
        } else {
            lean_dec(m);
            None
        };
        let size2 = lean_nat_add(size, lean_box(1));
        lean_dec(size);
        let key = lean_box_uint64(a);
        lean_inc(bkt);
        let cons = lean_alloc_ctor(1, 3, 0);
        lean_ctor_set(cons, 0, key);
        lean_ctor_set(cons, 1, v);
        lean_ctor_set(cons, 2, bkt);
        let buckets = lean_array_uset(buckets, idx, cons);
        let buckets = expand_if_necessary(&U64, size2, buckets);
        build(cell, 0, &[size2, buckets])
    }
}

/// `AssocList.replace k v l`: all owned; `l` contains `k`.
unsafe fn replace(
    ops: &KeyOps,
    k: *mut lean_object,
    v: *mut lean_object,
    l: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        if lean_is_scalar(l) {
            lean_dec(v);
            lean_dec(k);
            return l;
        }
        let key = lean_ctor_get(l, 0);
        let value = lean_ctor_get(l, 1);
        let tail = lean_ctor_get(l, 2);
        let cell = take::<3>(l).0;
        if !(ops.eq)(key, k) {
            let tail = replace(ops, k, v, tail);
            match cell {
                Some(c) => {
                    lean_ctor_set(c, 2, tail);
                    c
                }
                None => build(None, 1, &[key, value, tail]),
            }
        } else {
            lean_dec(value);
            lean_dec(key);
            build(cell, 1, &[k, v, tail])
        }
    }
}

/// `Raw₀.insert m k v`: all owned; an existing key gets the new key and value in place.
pub unsafe fn insert(
    ops: &KeyOps,
    m: *mut lean_object,
    k: *mut lean_object,
    v: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let size = lean_ctor_get(m, 0);
        let buckets = lean_ctor_get(m, 1);
        let cell = take::<2>(m).0;
        let idx = mk_idx((ops.hash)(k), buckets);
        let bkt = lean_array_uget_borrowed(buckets, idx);
        if !contains(ops, k, bkt) {
            let size2 = lean_nat_add(size, lean_box(1));
            lean_dec(size);
            lean_inc(bkt);
            let cons = lean_alloc_ctor(1, 3, 0);
            lean_ctor_set(cons, 0, k);
            lean_ctor_set(cons, 1, v);
            lean_ctor_set(cons, 2, bkt);
            let buckets = lean_array_uset(buckets, idx, cons);
            let buckets = expand_if_necessary(ops, size2, buckets);
            build(cell, 0, &[size2, buckets])
        } else {
            lean_inc(bkt);
            let buckets = lean_array_uset(buckets, idx, lean_box(0));
            let bkt = replace(ops, k, v, bkt);
            let buckets = lean_array_uset(buckets, idx, bkt);
            match cell {
                Some(c) => {
                    lean_ctor_set(c, 1, buckets);
                    c
                }
                None => build(None, 0, &[size, buckets]),
            }
        }
    }
}

/// `Raw₀.Const.get? m k`: `some v` (a new cell) for the value of `k`, or `none` (`m` and `k`
/// borrowed).
pub unsafe fn get_opt(ops: &KeyOps, m: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
    unsafe {
        let buckets = lean_ctor_get(m, 1);
        let idx = mk_idx((ops.hash)(k), buckets);
        let mut l = lean_array_uget_borrowed(buckets, idx);
        while !lean_is_scalar(l) {
            if (ops.eq)(lean_ctor_get(l, 0), k) {
                let v = lean_ctor_get(l, 1);
                lean_inc(v);
                let r = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(r, 0, v);
                return r;
            }
            l = lean_ctor_get(l, 2);
        }
        lean_box(0)
    }
}

/// `HashSet.toArray`'s fold: the keys of every bucket, in bucket order, each bucket from its
/// head (`m` borrowed). The array starts with capacity `size`.
pub unsafe fn keys(m: *mut lean_object) -> *mut lean_object {
    unsafe {
        let size = lean_ctor_get(m, 0);
        let buckets = lean_ctor_get(m, 1);
        let mut arr = lean_mk_empty_array_with_capacity(size);
        for i in 0..lean_array_size(buckets) {
            let mut node = lean_array_uget(buckets, i);
            while !lean_is_scalar(node) {
                let key = lean_ctor_get(node, 0);
                lean_inc(key);
                let tail = lean_ctor_get(node, 2);
                lean_inc(tail);
                lean_dec_ref_known(node, 3);
                arr = lean_array_push(arr, key);
                node = tail;
            }
        }
        arr
    }
}
