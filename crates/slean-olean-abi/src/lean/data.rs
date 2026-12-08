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

/// A persistent `#[]`, as Lean's closed terms (allocated once).
pub(crate) fn empty_array() -> Obj {
    static EMPTY: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *EMPTY.get_or_init(|| unsafe {
        let a = lean_alloc_array(0, 0);
        lean_mark_persistent(a);
        a as usize
    }) as Obj
}

// `Lean.PersistentHashMap.insert` (Lean/Data/PersistentHashMap.lean) for `Name` keys: 32-way
// nodes (`shift` 5), collision nodes up to `maxCollisions` (4) keys above `maxDepth` (7). Cells,
// arrays and entries are updated in place when exclusive, as Lean's compiled code does.

const SHIFT: usize = 5;
const MAX_DEPTH: usize = 7;
const MAX_COLLISIONS: usize = 4;

/// `mkEmptyEntriesArray`: 32 `Entry.null`, persistent (a closed term).
fn empty_entries_array() -> Obj {
    static EMPTY: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *EMPTY.get_or_init(|| unsafe {
        let a = lean_alloc_array(32, 32);
        for i in 0..32 {
            *lean_array_cptr(a).add(i) = lean_box(2);
        }
        lean_mark_persistent(a);
        a as usize
    }) as Obj
}

/// `Node.entries mkEmptyEntriesArray`.
unsafe fn mk_empty_entries() -> Obj {
    unsafe {
        let n = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(n, 0, empty_entries_array());
        n
    }
}

/// A constructor cell for the result: `o` itself when exclusive (its fields' references are the
/// caller's), else a new cell with new references to the fields `o` (released) had.
unsafe fn take_cell(o: Obj) -> Option<Obj> {
    unsafe {
        if lean_is_exclusive(o) {
            return Some(o);
        }
        for i in 0..lean_ctor_num_objs(o) as u32 {
            lean_inc(lean_ctor_get(o, i));
        }
        lean_dec(o);
        None
    }
}

/// A two-field constructor `tag (a, b)` in `cell` (reused) or a new cell.
unsafe fn ctor2(cell: Option<Obj>, tag: u32, a: Obj, b: Obj) -> Obj {
    unsafe {
        let r = cell.unwrap_or_else(|| lean_alloc_ctor(tag, 2, 0));
        lean_ctor_set(r, 0, a);
        lean_ctor_set(r, 1, b);
        r
    }
}

/// `insertAtCollisionNode n k v` (all owned).
unsafe fn insert_at_collision_node(n: Obj, k: Obj, v: Obj) -> Obj {
    unsafe {
        let keys = lean_ctor_get(n, 0);
        let vals = lean_ctor_get(n, 1);
        let cell = take_cell(n);
        let size = lean_array_size(keys);
        for i in 0..size {
            if lean_name_eq(k, lean_array_get_core(keys, i)) != 0 {
                let keys = lean_array_uset(keys, i, k);
                let vals = lean_array_uset(vals, i, v);
                return ctor2(cell, 1, keys, vals);
            }
        }
        let keys = lean_array_push(keys, k);
        let vals = lean_array_push(vals, v);
        ctor2(cell, 1, keys, vals)
    }
}

/// `mkCollisionNode k₁ v₁ k₂ v₂` (owned).
unsafe fn mk_collision_node(k1: Obj, v1: Obj, k2: Obj, v2: Obj) -> Obj {
    unsafe {
        let ks = lean_array_push(lean_array_push(lean_alloc_array(0, MAX_COLLISIONS), k1), k2);
        let vs = lean_array_push(lean_array_push(lean_alloc_array(0, MAX_COLLISIONS), v1), v2);
        ctor2(None, 1, ks, vs)
    }
}

/// `insertAux node h depth k v` (owned `node`, `k`, `v`).
unsafe fn insert_aux(node: Obj, h: usize, depth: usize, k: Obj, v: Obj) -> Obj {
    unsafe {
        if lean_obj_tag(node) == 1 {
            let n = insert_at_collision_node(node, k, v);
            let keys = lean_ctor_get(n, 0);
            if depth >= MAX_DEPTH || lean_array_size(keys) < MAX_COLLISIONS {
                return n;
            }
            // Too many collisions: rebuild the keys as an entries node.
            let vals = lean_ctor_get(n, 1);
            let mut entries = mk_empty_entries();
            for i in 0..lean_array_size(keys) {
                let ki = lean_array_get_core(keys, i);
                let vi = lean_array_get_core(vals, i);
                lean_inc(ki);
                lean_inc(vi);
                let hi = (name_hash(ki) as usize) >> (SHIFT * (depth - 1));
                entries = insert_aux(entries, hi, depth, ki, vi);
            }
            lean_dec(n);
            return entries;
        }
        // `Node.entries (entries.modify j f)`
        let j = h & ((1 << SHIFT) - 1);
        let entries = lean_ctor_get(node, 0);
        let cell = take_cell(node);
        let e = lean_array_get_core(entries, j);
        lean_inc(e);
        let entries = lean_array_uset(entries, j, lean_box(0));
        let e = if lean_is_scalar(e) {
            // `Entry.null`
            ctor2(None, 0, k, v)
        } else if lean_ptr_tag(e) == 1 {
            // `Entry.ref node`
            let child = lean_ctor_get(e, 0);
            let ecell = if lean_is_exclusive(e) {
                Some(e)
            } else {
                lean_inc(child);
                lean_dec(e);
                None
            };
            let child = insert_aux(child, h >> SHIFT, depth + 1, k, v);
            let r = ecell.unwrap_or_else(|| lean_alloc_ctor(1, 1, 0));
            lean_ctor_set(r, 0, child);
            r
        } else {
            // `Entry.entry k' v'`
            let k1 = lean_ctor_get(e, 0);
            let v1 = lean_ctor_get(e, 1);
            let ecell = take_cell(e);
            if lean_name_eq(k, k1) != 0 {
                lean_dec(k1);
                lean_dec(v1);
                ctor2(ecell, 0, k, v)
            } else {
                if let Some(c) = ecell {
                    lean_free_object(c);
                }
                let r = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(r, 0, mk_collision_node(k1, v1, k, v));
                r
            }
        };
        let entries = lean_array_uset(entries, j, e);
        let r = cell.unwrap_or_else(|| lean_alloc_ctor(0, 1, 0));
        lean_ctor_set(r, 0, entries);
        r
    }
}

/// `PersistentHashMap.insert m k v` on a `PersistentHashMap Name β` (its root node; all owned).
pub(crate) unsafe fn phashmap_insert(root: Obj, k: Obj, v: Obj) -> Obj {
    unsafe {
        let h = name_hash(k) as usize;
        insert_aux(root, h, 1, k, v)
    }
}

/// `SMap.insert m k v` in stage 2 (`map₂.insert k v`) on an `SMap Name β` (all owned); `None`
/// (with nothing consumed) in stage 1, whose hash map insertion is not ported here.
pub(crate) unsafe fn smap_insert(m: Obj, k: Obj, v: Obj) -> Option<Obj> {
    unsafe {
        if *lean_ctor_scalar_cptr(m) != 0 {
            return None;
        }
        let m1 = lean_ctor_get(m, 0);
        let m2 = lean_ctor_get(m, 1);
        let cell = take_cell(m);
        let m2 = phashmap_insert(m2, k, v);
        let r = cell.unwrap_or_else(|| lean_alloc_ctor(0, 2, 1));
        lean_ctor_set(r, 0, m1);
        lean_ctor_set(r, 1, m2);
        *lean_ctor_scalar_cptr(r) = 0;
        Some(r)
    }
}

// `Std.HashMap.insert` (Std/Data/DHashMap/Internal/Defs.lean) for `Name` keys. `Raw`: size,
// buckets (an array of `AssocList`s: nil = box(0), cons k v tail = tag 1). A new key is consed
// at its bucket's head; an existing key is replaced in place in its list; the buckets double
// when `size * 4 / 3` exceeds their number, reinserting each bucket's entries in list order.

/// The bucket of hash `h` among `n` buckets (`mkIdx`).
fn bucket_of(h: u64, n: usize) -> usize {
    let f = h ^ (h >> 32);
    ((f ^ (f >> 16)) as usize) & (n - 1)
}

/// `AssocList.replace k v l` (all owned): the list with the first entry for `k` replaced.
unsafe fn assoc_replace(k: Obj, v: Obj, l: Obj) -> Obj {
    unsafe {
        if lean_is_scalar(l) {
            lean_dec(k);
            lean_dec(v);
            return l;
        }
        let k1 = lean_ctor_get(l, 0);
        let v1 = lean_ctor_get(l, 1);
        let tail = lean_ctor_get(l, 2);
        let found = lean_name_eq(k1, k) != 0;
        let cell = if lean_is_exclusive(l) {
            Some(l)
        } else {
            lean_inc(k1);
            lean_inc(v1);
            lean_inc(tail);
            lean_dec(l);
            None
        };
        let (k2, v2, tail2) = if found {
            lean_dec(k1);
            lean_dec(v1);
            (k, v, tail)
        } else {
            (k1, v1, assoc_replace(k, v, tail))
        };
        let r = cell.unwrap_or_else(|| lean_alloc_ctor(1, 3, 0));
        lean_ctor_set(r, 0, k2);
        lean_ctor_set(r, 1, v2);
        lean_ctor_set(r, 2, tail2);
        r
    }
}

/// `AssocList.cons k v l` (owned).
unsafe fn assoc_cons(k: Obj, v: Obj, l: Obj) -> Obj {
    unsafe {
        let c = lean_alloc_ctor(1, 3, 0);
        lean_ctor_set(c, 0, k);
        lean_ctor_set(c, 1, v);
        lean_ctor_set(c, 2, l);
        c
    }
}

/// `expand`: twice the buckets, each source bucket's entries reinserted in list order.
unsafe fn hashmap_expand(buckets: Obj) -> Obj {
    unsafe {
        let n = lean_array_size(buckets);
        let m = n * 2;
        let mut target = lean_alloc_array(m, m);
        for i in 0..m {
            *lean_array_cptr(target).add(i) = lean_box(0);
        }
        let mut source = buckets;
        for i in 0..n {
            let es = lean_array_get_core(source, i);
            lean_inc(es);
            source = lean_array_uset(source, i, lean_box(0));
            // `es.foldl (reinsertAux hash) target`
            let mut l = es;
            while !lean_is_scalar(l) {
                let k = lean_ctor_get(l, 0);
                let v = lean_ctor_get(l, 1);
                lean_inc(k);
                lean_inc(v);
                let j = bucket_of(name_hash(k), m);
                let b = lean_array_get_core(target, j);
                lean_inc(b);
                target = lean_array_uset(target, j, assoc_cons(k, v, b));
                let next = lean_ctor_get(l, 2);
                lean_inc(next);
                lean_dec(l);
                l = next;
            }
        }
        lean_dec(source);
        target
    }
}

/// `m.insert k v` on a `Std.HashMap Name β` (`Raw`; all owned).
pub(crate) unsafe fn hashmap_insert(m: Obj, k: Obj, v: Obj) -> Obj {
    unsafe {
        let size = lean_ctor_get(m, 0);
        let buckets = lean_ctor_get(m, 1);
        let cell = take_cell(m);
        let n = lean_array_size(buckets);
        let i = bucket_of(name_hash(k), n);
        let bkt = lean_array_get_core(buckets, i);
        let mut l = bkt;
        let mut contains = false;
        while !lean_is_scalar(l) {
            if lean_name_eq(lean_ctor_get(l, 0), k) != 0 {
                contains = true;
                break;
            }
            l = lean_ctor_get(l, 2);
        }
        lean_inc(bkt);
        let buckets = lean_array_uset(buckets, i, lean_box(0));
        let (size, buckets) = if contains {
            (size, lean_array_uset(buckets, i, assoc_replace(k, v, bkt)))
        } else {
            let size1 = lean_nat_add(size, lean_unsigned_to_nat(1));
            lean_dec(size);
            let buckets = lean_array_uset(buckets, i, assoc_cons(k, v, bkt));
            // `expandIfNecessary`: `numBucketsForCapacity size ≤ buckets.size`
            let cap = lean_unbox(size1) * 4 / 3;
            let buckets = if cap <= lean_array_size(buckets) {
                buckets
            } else {
                hashmap_expand(buckets)
            };
            (size1, buckets)
        };
        ctor2(cell, 0, size, buckets)
    }
}

/// `{}` : `Std.HashMap α β`, persistent (a closed term): `emptyWithCapacity 8`, whose
/// `(8 * 4 / 3).nextPowerOfTwo` = 16 buckets.
pub(crate) fn empty_hashmap() -> Obj {
    static EMPTY: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *EMPTY.get_or_init(|| unsafe {
        let buckets = lean_alloc_array(16, 16);
        for i in 0..16 {
            *lean_array_cptr(buckets).add(i) = lean_box(0);
        }
        let m = ctor2(None, 0, lean_unsigned_to_nat(0), buckets);
        lean_mark_persistent(m);
        m as usize
    }) as Obj
}
