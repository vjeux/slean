//! Lean's data structures over Lean objects, as their compiled code walks them (lookups only
//! here): `Std.HashMap` (`Raw`: size, buckets of `AssocList`s), `Lean.PersistentHashMap` (its
//! root `Node`: `entries` of `Entry`s, or `collision` keys and values) and `Lean.SMap`
//! (`map₁`, `map₂`, `stage₁`). Keys are `Name`s compared with `Name.beq`.

use slean_rt::lean::*;

pub(crate) type Obj = *mut lean_object;

/// `Name.hash` (stored in the name; `anonymous` hashes to 1723).
pub(crate) unsafe fn name_hash(n: Obj) -> u64 {
    if lean_is_scalar(n) {
        1723
    } else {
        // SAFETY: `Name.str`/`Name.num` have two object fields, then the hash.
        unsafe { (lean_ctor_scalar_cptr(n) as *const u64).read_unaligned() }
    }
}

/// `Option.some v` with a new reference to `v`.
pub(crate) unsafe fn some(v: Obj) -> Obj {
    unsafe {
        lean_inc(v);
        let r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(r, 0, v);
        r
    }
}

/// `Std.DHashMap.Internal.Raw₀.Const.get?` on a `HashMap Name β` (borrowed map and key): the
/// value, borrowed.
pub(crate) unsafe fn hashmap_get(m: Obj, k: Obj) -> Option<Obj> {
    unsafe {
        let buckets = lean_ctor_get(m, 1);
        let n = lean_array_size(buckets);
        let h = name_hash(k);
        let fold = h ^ (h >> 32);
        let idx = ((fold ^ (fold >> 16)) as usize) & (n.wrapping_sub(1));
        let mut l = lean_array_get_core(buckets, idx);
        while !lean_is_scalar(l) {
            if lean_name_eq(lean_ctor_get(l, 0), k) != 0 {
                return Some(lean_ctor_get(l, 1));
            }
            l = lean_ctor_get(l, 2);
        }
        None
    }
}

/// `PersistentHashMap.find?` on a `PersistentHashMap Name β` (its root node and the key
/// borrowed): the value, borrowed.
pub(crate) unsafe fn phashmap_find(root: Obj, k: Obj) -> Option<Obj> {
    unsafe {
        let mut node = root;
        let mut h = name_hash(k) as usize;
        loop {
            if lean_obj_tag(node) == 0 {
                // `entries`: the slot of the next 5 bits.
                let es = lean_ctor_get(node, 0);
                let j = h & 31;
                if j >= lean_array_size(es) {
                    return None;
                }
                let e = lean_array_get_core(es, j);
                if lean_is_scalar(e) {
                    return None; // `null`
                }
                match lean_ptr_tag(e) {
                    0 => {
                        return (lean_name_eq(k, lean_ctor_get(e, 0)) != 0)
                            .then(|| lean_ctor_get(e, 1));
                    }
                    1 => {
                        node = lean_ctor_get(e, 0);
                        h >>= 5;
                    }
                    _ => return None,
                }
            } else {
                // `collision`: linear search of the keys.
                let ks = lean_ctor_get(node, 0);
                let vs = lean_ctor_get(node, 1);
                for i in 0..lean_array_size(ks) {
                    if lean_name_eq(k, lean_array_get_core(ks, i)) != 0 {
                        return Some(lean_array_get_core(vs, i));
                    }
                }
                return None;
            }
        }
    }
}

/// `SMap.find?'` on an `SMap Name β` (borrowed map and key): in stage 1 the hash map only;
/// afterwards the hash map, then the persistent one.
pub(crate) unsafe fn smap_find(m: Obj, k: Obj) -> Option<Obj> {
    unsafe {
        let stage1 = *lean_ctor_scalar_cptr(m) != 0;
        let map1 = lean_ctor_get(m, 0);
        if stage1 {
            hashmap_get(map1, k)
        } else {
            hashmap_get(map1, k).or_else(|| phashmap_find(lean_ctor_get(m, 1), k))
        }
    }
}
