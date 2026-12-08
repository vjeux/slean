//! `Std.HashMap` operations on Lean's own representation, for maps the ports keep in Lean objects
//! (the parser cache): a `Std.DHashMap.Raw` cell `⟨size, buckets⟩` whose buckets are `AssocList`s
//! (`nil` = scalar 0, `cons key value tail` = tag 1). Ported from
//! `src/Std/Data/DHashMap/Internal/{Defs,Index}.lean` and `AssocList/Basic.lean` of Lean v4.36.0
//! (Copyright Microsoft Corporation, Apache 2.0), so compiled Lean code sees the same map. (A
//! stand-in until olean/db's Lean.Data port provides it.)

use crate::ext::{O, own_cell};
use slean_rt::lean::*;

/// `scrambleHash`.
#[inline]
fn scramble(hash: u64) -> u64 {
    let fold = hash ^ (hash >> 32);
    fold ^ (fold >> 16)
}

/// `mkIdx sz _ hash` (`sz` a power of two).
#[inline]
fn idx(sz: usize, hash: u64) -> usize {
    (scramble(hash) as usize) & sz.wrapping_sub(1)
}

/// `Nat.nextPowerOfTwo`.
fn next_power_of_two(n: usize) -> usize {
    let mut p = 1;
    while p < n {
        p *= 2;
    }
    p
}

/// `emptyWithCapacity capacity`.
pub unsafe fn empty(capacity: usize) -> O {
    unsafe {
        let nbuckets = next_power_of_two(capacity * 4 / 3);
        let buckets = lean_alloc_array(nbuckets, nbuckets);
        for i in 0..nbuckets {
            *lean_array_cptr(buckets).add(i) = lean_box(0);
        }
        let m = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(m, 0, lean_box(0));
        lean_ctor_set(m, 1, buckets);
        m
    }
}

/// `m.get? key` with the key's hash `hash` and equality `beq` (all borrowed; the value is
/// borrowed from `m`).
pub unsafe fn get(m: O, key: O, hash: u64, beq: impl Fn(O, O) -> bool) -> Option<O> {
    unsafe {
        let buckets = lean_ctor_get(m, 1);
        let n = lean_array_size(buckets);
        if n == 0 {
            return None;
        }
        let mut l = lean_array_get_core(buckets, idx(n, hash));
        while !lean_is_scalar(l) {
            if beq(lean_ctor_get(l, 0), key) {
                return Some(lean_ctor_get(l, 1));
            }
            l = lean_ctor_get(l, 2);
        }
        None
    }
}

unsafe fn contains(mut l: O, key: O, beq: &impl Fn(O, O) -> bool) -> bool {
    unsafe {
        while !lean_is_scalar(l) {
            if beq(lean_ctor_get(l, 0), key) {
                return true;
            }
            l = lean_ctor_get(l, 2);
        }
        false
    }
}

unsafe fn assoc_cons(k: O, v: O, tail: O) -> O {
    unsafe {
        let c = lean_alloc_ctor(1, 3, 0);
        lean_ctor_set(c, 0, k);
        lean_ctor_set(c, 1, v);
        lean_ctor_set(c, 2, tail);
        c
    }
}

/// `AssocList.replace key value l`: everything owned.
unsafe fn replace(l: O, key: O, value: O, beq: &impl Fn(O, O) -> bool) -> O {
    unsafe {
        if lean_is_scalar(l) {
            lean_dec(key);
            lean_dec(value);
            return l;
        }
        let (k, v, tail) = (
            lean_ctor_get(l, 0),
            lean_ctor_get(l, 1),
            lean_ctor_get(l, 2),
        );
        lean_inc(tail);
        if beq(k, key) {
            lean_dec(l);
            assoc_cons(key, value, tail)
        } else {
            lean_inc(k);
            lean_inc(v);
            lean_dec(l);
            assoc_cons(k, v, replace(tail, key, value, beq))
        }
    }
}

/// `m.insert key value`: everything owned; `hash_of` hashes a stored key (for resizing).
pub unsafe fn insert(
    m: O,
    key: O,
    value: O,
    hash: u64,
    beq: impl Fn(O, O) -> bool,
    hash_of: impl Fn(O) -> u64,
) -> O {
    unsafe {
        let m = own_cell(m);
        let size = lean_unbox(lean_ctor_get(m, 0));
        let mut buckets = lean_ctor_get(m, 1);
        lean_ctor_set(m, 1, lean_box(0));
        let n = lean_array_size(buckets);
        if n == 0 {
            lean_dec(key);
            lean_dec(value);
            lean_ctor_set(m, 1, buckets);
            return m;
        }
        let i = idx(n, hash);
        buckets = lean_ensure_exclusive_array(buckets);
        let slot = lean_array_cptr(buckets).add(i);
        let bkt = *slot;
        if contains(bkt, key, &beq) {
            *slot = replace(bkt, key, value, &beq);
            lean_ctor_set(m, 1, buckets);
            return m;
        }
        *slot = assoc_cons(key, value, bkt);
        let size = size + 1;
        lean_ctor_set(m, 0, lean_box(size));
        // `expandIfNecessary`: `numBucketsForCapacity size ≤ buckets.size`, else `expand`.
        if size * 4 / 3 > n {
            buckets = expand(buckets, &hash_of);
        }
        lean_ctor_set(m, 1, buckets);
        m
    }
}

/// `expand`: the entries of `source` (owned) in twice as many buckets, each bucket's list read
/// front to back and each entry consed onto its new bucket.
unsafe fn expand(source: O, hash_of: &impl Fn(O) -> u64) -> O {
    unsafe {
        let n = lean_array_size(source);
        let target_n = n * 2;
        let target = lean_alloc_array(target_n, target_n);
        for i in 0..target_n {
            *lean_array_cptr(target).add(i) = lean_box(0);
        }
        for i in 0..n {
            let mut l = lean_array_get_core(source, i);
            while !lean_is_scalar(l) {
                let (k, v) = (lean_ctor_get(l, 0), lean_ctor_get(l, 1));
                lean_inc(k);
                lean_inc(v);
                let slot = lean_array_cptr(target).add(idx(target_n, hash_of(k)));
                *slot = assoc_cons(k, v, *slot);
                l = lean_ctor_get(l, 2);
            }
        }
        lean_dec(source);
        target
    }
}
