//! `Lean.SMap` (Lean/Data/SMap.lean): a `Std.HashMap` for the imported entries (stage 1) and a
//! `PersistentHashMap` for the local ones (stage 2). Constructor 0 with fields `map₁`, `map₂`
//! and the byte `stage₁`. The environment's constant map is an `SMap Name ConstantInfo`.

use crate::Obj;
use crate::data::persistent_hash_map as phash;
use crate::std_data::hash_map;
use slean_leanobj::containers::KeyOps;
use slean_leanobj::statics::ObjOnce;
use slean_rt::lean::*;

/// What an `SMap`'s operations need of its key type: hashing and equality, the cell reuse of the
/// `PersistentHashMap.insert` specialization, and its `mkEmptyEntries` closed term.
pub struct SMapOps {
    pub key: &'static KeyOps,
    pub shape: phash::Shape,
    pub empty: &'static ObjOnce,
}

/// `m.stage₁` (borrowed).
pub unsafe fn stage1(m: Obj) -> bool {
    unsafe { *lean_ctor_scalar_cptr(m) != 0 }
}

/// `SMap.fromHashMap m stage₁` (owned).
pub unsafe fn from_hash_map(m: Obj, stage1: bool) -> Obj {
    unsafe {
        let r = lean_alloc_ctor(0, 2, 1);
        lean_ctor_set(r, 0, m);
        lean_ctor_set(r, 1, phash_empty());
        *lean_ctor_scalar_cptr(r) = stage1 as u8;
        r
    }
}

/// `{}` : `PHashMap`, a fresh empty root (`Node.entries mkEmptyEntriesArray`).
unsafe fn phash_empty() -> Obj {
    unsafe {
        let a = lean_alloc_array(32, 32);
        for i in 0..32 {
            *lean_array_cptr(a).add(i) = lean_box(2);
        }
        let n = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(n, 0, a);
        n
    }
}

/// The fields of `m` (owned): new references to `map₁` and `map₂`, and `stage₁`; `m` released.
unsafe fn take(m: Obj) -> (Obj, Obj, bool) {
    unsafe {
        let (m1, m2, s) = (lean_ctor_get(m, 0), lean_ctor_get(m, 1), stage1(m));
        lean_inc(m1);
        lean_inc(m2);
        lean_dec(m);
        (m1, m2, s)
    }
}

unsafe fn mk(m1: Obj, m2: Obj, s: bool) -> Obj {
    unsafe {
        let r = lean_alloc_ctor(0, 2, 1);
        lean_ctor_set(r, 0, m1);
        lean_ctor_set(r, 1, m2);
        *lean_ctor_scalar_cptr(r) = s as u8;
        r
    }
}

/// `SMap.insert m k v` (and `insert'`, the same): into `map₁` in stage 1, `map₂` in stage 2 (all
/// owned).
pub unsafe fn insert(ops: &SMapOps, m: Obj, k: Obj, v: Obj) -> Obj {
    unsafe {
        let (m1, m2, s) = take(m);
        if s {
            mk(hash_map::insert(ops.key, m1, k, v), m2, s)
        } else {
            mk(
                m1,
                phash::insert(ops.key, ops.shape, ops.empty, m2, k, v),
                s,
            )
        }
    }
}

/// `Option` (owned) to a borrowed value: `None` for `none`; releases the cell.
unsafe fn unwrap(o: Obj) -> Option<Obj> {
    unsafe {
        if lean_is_scalar(o) {
            return None;
        }
        let v = lean_ctor_get(o, 0);
        lean_inc(v);
        lean_dec(o);
        Some(v)
    }
}

/// `SMap.find? m k`: `map₂` first in stage 2 (an owned value; `m`, `k` borrowed).
pub unsafe fn find(ops: &SMapOps, m: Obj, k: Obj) -> Option<Obj> {
    unsafe {
        let (m1, m2) = (lean_ctor_get(m, 0), lean_ctor_get(m, 1));
        if !stage1(m)
            && let Some(v) = unwrap(phash::find(ops.key, m2, k))
        {
            return Some(v);
        }
        unwrap(hash_map::get_opt(ops.key, m1, k))
    }
}

/// `SMap.find?' m k`: `map₁` first (an owned value; `m`, `k` borrowed).
pub unsafe fn find_prime(ops: &SMapOps, m: Obj, k: Obj) -> Option<Obj> {
    unsafe {
        let (m1, m2) = (lean_ctor_get(m, 0), lean_ctor_get(m, 1));
        if let Some(v) = unwrap(hash_map::get_opt(ops.key, m1, k)) {
            return Some(v);
        }
        if stage1(m) {
            None
        } else {
            unwrap(phash::find(ops.key, m2, k))
        }
    }
}

/// `SMap.contains m k` (borrowed).
pub unsafe fn contains(ops: &SMapOps, m: Obj, k: Obj) -> bool {
    unsafe {
        let (m1, m2) = (lean_ctor_get(m, 0), lean_ctor_get(m, 1));
        let in1 = hash_map::contains(
            ops.key,
            k,
            lean_array_get_core(lean_ctor_get(m1, 1), bucket(ops, m1, k)),
        );
        in1 || (!stage1(m) && phash::contains(ops.key, m2, k))
    }
}

/// The bucket of `k` in the `Raw` hash map `m1`.
unsafe fn bucket(ops: &SMapOps, m1: Obj, k: Obj) -> usize {
    unsafe {
        let n = lean_array_size(lean_ctor_get(m1, 1));
        let h = (ops.key.hash)(k);
        let f = h ^ (h >> 32);
        ((f ^ (f >> 16)) as usize) & (n - 1)
    }
}

/// `SMap.switch m`: stage 2 (owned).
pub unsafe fn switch(m: Obj) -> Obj {
    unsafe {
        let (m1, m2, _) = take(m);
        mk(m1, m2, false)
    }
}
