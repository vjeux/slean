//! `Lean.PersistentHashMap` operations on Lean objects, as Lean's compiler specializes
//! `src/Lean/Data/PersistentHashMap.lean` into the modules that use them (for example
//! `MVarId.assign`'s insert into the metavariable context's `eAssignment`, or grind's theorem
//! sets): the same nodes, reused when exclusive, the same array updates, and the same calls into
//! the library's own helpers (`mkCollisionNode`, `getCollisionNodeSize`, `mkEmptyEntries`,
//! `isUnaryNode`, `Array.eraseIdx`), so a port allocates exactly what the compiled module
//! allocates.
//!
//! Layouts (Lean v4.36.0): a map is its root node (`PersistentHashMap` has one field). A node is
//! `entries es` (constructor 0, one field: an array of 32 entries) or `collision ks vs`
//! (constructor 1, two fields: parallel arrays). An entry is `entry k v` (constructor 0, two
//! fields), `ref node` (constructor 1, one field) or `null` (the scalar 2).

use super::KeyOps;
use crate::compiled::{build, free, take, take_some};
use crate::statics::ObjOnce;
use slean_rt::lean::*;

unsafe extern "C" {
    // `Lean.Data.PersistentHashMap` and `Init` (Lean code; the module's own port will use this).
    fn l_Lean_PersistentHashMap_mkCollisionNode___redArg(
        k1: *mut lean_object,
        v1: *mut lean_object,
        k2: *mut lean_object,
        v2: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(
        n: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_PersistentHashMap_mkEmptyEntries___redArg() -> *mut lean_object;
    fn l_Lean_PersistentHashMap_isUnaryNode___redArg(n: *mut lean_object) -> *mut lean_object;
    fn l_Array_eraseIdx___redArg(a: *mut lean_object, i: *mut lean_object) -> *mut lean_object;
}

/// Bits of the hash per level, and the depth from which collision nodes are never split.
const SHIFT: usize = 5;
const BRANCHING_MASK: usize = 31;
const MAX_DEPTH: usize = 7;
const MAX_COLLISIONS: usize = 4;
/// `Entry.null`.
const NULL: usize = 2;

/// The `mkEmptyEntries` closed term of one specialization of `insertAux` (each compiled module
/// has its own, built at its first use).
pub unsafe extern "C-unwind" fn empty_entries() -> *mut lean_object {
    unsafe { l_Lean_PersistentHashMap_mkEmptyEntries___redArg() }
}

/// Where a specialization's compiled code differs in cell reuse from the others (the compiler's
/// reset/reuse pass decides per specialization, so the same Lean function can reuse a cell in one
/// module and allocate in another). A port reads its specialization's generated C and picks the
/// shape.
#[derive(Clone, Copy)]
pub struct Shape {
    /// `insertAtCollisionNodeAux` appending a new pair: the node's cell is reused (as in
    /// `MVarId.assign`'s specialization), or freed and a new node allocated (as in grind's
    /// `Theorems.erase`, whose keys are `Origin`s).
    pub collision_append_reuses: bool,
}

/// The shape of most specializations: every cell reused where Lean's source allows it.
pub const REUSE: Shape = Shape {
    collision_append_reuses: true,
};

/// `insertAtCollisionNodeAux n i k v`: all owned; replaces the value of `k` or appends it.
unsafe fn insert_at_collision_node(
    ops: &KeyOps,
    shape: Shape,
    mut n: *mut lean_object,
    k: *mut lean_object,
    v: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let mut i = 0usize;
        loop {
            let ks = lean_ctor_get(n, 0);
            let vs = lean_ctor_get(n, 1);
            let cell = take::<2>(n).0;
            if i >= lean_array_size(ks) {
                let cell = if shape.collision_append_reuses {
                    cell
                } else {
                    free(cell);
                    None
                };
                let ks = lean_array_push(ks, k);
                let vs = lean_array_push(vs, v);
                return build(cell, 1, &[ks, vs]);
            }
            if !(ops.eq)(k, lean_array_get_core(ks, i)) {
                n = build(cell, 1, &[ks, vs]);
                i += 1;
                continue;
            }
            let ks = lean_array_fset(ks, lean_box(i), k);
            let vs = lean_array_fset(vs, lean_box(i), v);
            return build(cell, 1, &[ks, vs]);
        }
    }
}

/// `insertAux.traverse depth keys vals i entries`: reinserts a collision node's pairs (`keys`,
/// `vals` borrowed) into `entries` (owned), one level down.
unsafe fn traverse(
    ops: &KeyOps,
    shape: Shape,
    empty: &'static ObjOnce,
    depth: usize,
    keys: *mut lean_object,
    vals: *mut lean_object,
    mut entries: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        for i in 0..lean_array_size(keys) {
            let k = lean_array_get_core(keys, i);
            let v = lean_array_get_core(vals, i);
            let h = ((ops.hash)(k) as usize) >> (SHIFT.wrapping_mul(depth.wrapping_sub(1)));
            lean_inc(v);
            lean_inc(k);
            entries = insert_aux(ops, shape, empty, entries, h, depth, k, v);
        }
        entries
    }
}

/// `insertAux node h depth k v`: all owned.
unsafe fn insert_aux(
    ops: &KeyOps,
    shape: Shape,
    empty: &'static ObjOnce,
    node: *mut lean_object,
    h: usize,
    depth: usize,
    k: *mut lean_object,
    v: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        if lean_obj_tag(node) == 0 {
            let es = lean_ctor_get(node, 0);
            let j = h & BRANCHING_MASK;
            if j >= lean_array_size(es) {
                lean_dec(v);
                lean_dec(k);
                return node;
            }
            lean_inc_ref(es);
            let cell = take_some(node, [false; 1]).0;
            let jn = lean_box(j);
            let entry = lean_array_fget(es, jn);
            let es = lean_array_fset(es, jn, lean_box(0));
            let new_entry = match lean_obj_tag(entry) {
                0 => {
                    let key = lean_ctor_get(entry, 0);
                    let val = lean_ctor_get(entry, 1);
                    let c = take::<2>(entry).0;
                    if !(ops.eq)(k, key) {
                        free(c);
                        let n = l_Lean_PersistentHashMap_mkCollisionNode___redArg(key, val, k, v);
                        let r = lean_alloc_ctor(1, 1, 0);
                        lean_ctor_set(r, 0, n);
                        r
                    } else {
                        lean_dec(val);
                        lean_dec(key);
                        build(c, 0, &[k, v])
                    }
                }
                1 => {
                    let child = lean_ctor_get(entry, 0);
                    let c = take::<1>(entry).0;
                    let child = insert_aux(ops, shape, empty, child, h >> SHIFT, depth + 1, k, v);
                    build(c, 1, &[child])
                }
                _ => {
                    let r = lean_alloc_ctor(0, 2, 0);
                    lean_ctor_set(r, 0, k);
                    lean_ctor_set(r, 1, v);
                    r
                }
            };
            let es = lean_array_fset(es, jn, new_entry);
            return build(cell, 0, &[es]);
        }
        let ks = lean_ctor_get(node, 0);
        let vs = lean_ctor_get(node, 1);
        let cell = take::<2>(node).0;
        let node = build(cell, 1, &[ks, vs]);
        let n = insert_at_collision_node(ops, shape, node, k, v);
        if depth >= MAX_DEPTH {
            return n;
        }
        let size = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(n);
        let small = lean_nat_dec_lt(size, lean_box(MAX_COLLISIONS)) != 0;
        lean_dec(size);
        if small {
            return n;
        }
        let ks = lean_ctor_get(n, 0);
        lean_inc_ref(ks);
        let vs = lean_ctor_get(n, 1);
        lean_inc_ref(vs);
        lean_dec_ref(n);
        let r = traverse(ops, shape, empty, depth, ks, vs, empty.get(empty_entries));
        lean_dec_ref(vs);
        lean_dec_ref(ks);
        r
    }
}

/// `PersistentHashMap.insert m k v`: all owned. `shape` is the specialization's cell reuse and
/// `empty` its `mkEmptyEntries`
/// closed term (one per compiled module).
pub unsafe fn insert(
    ops: &KeyOps,
    shape: Shape,
    empty: &'static ObjOnce,
    m: *mut lean_object,
    k: *mut lean_object,
    v: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let h = (ops.hash)(k) as usize;
        insert_aux(ops, shape, empty, m, h, 1, k, v)
    }
}

/// The entry of hash `h` in the entries node's array `es` (borrowed; `Entry.null` past the end,
/// as `es[j]!`'s default).
unsafe fn entry_at(es: *mut lean_object, h: usize) -> *mut lean_object {
    unsafe {
        let j = h & BRANCHING_MASK;
        if j < lean_array_size(es) {
            lean_array_get_core(es, j)
        } else {
            lean_box(NULL)
        }
    }
}

/// `findAux` without the `some`: the value of `k` in the map rooted at `node` (borrowed), not
/// referenced.
unsafe fn find_core(
    ops: &KeyOps,
    mut node: *mut lean_object,
    mut h: usize,
    k: *mut lean_object,
) -> Option<*mut lean_object> {
    unsafe {
        loop {
            if lean_obj_tag(node) != 0 {
                let ks = lean_ctor_get(node, 0);
                let vs = lean_ctor_get(node, 1);
                for i in 0..lean_array_size(ks) {
                    if (ops.eq)(k, lean_array_get_core(ks, i)) {
                        return Some(lean_array_get_core(vs, i));
                    }
                }
                return None;
            }
            let e = entry_at(lean_ctor_get(node, 0), h);
            match lean_obj_tag(e) {
                0 => {
                    return (ops.eq)(k, lean_ctor_get(e, 0)).then(|| lean_ctor_get(e, 1));
                }
                1 => {
                    node = lean_ctor_get(e, 0);
                    h >>= SHIFT;
                }
                _ => return None,
            }
        }
    }
}

/// `PersistentHashMap.find? m k`: `some v` (a new cell) or `none` (`m`, `k` borrowed).
pub unsafe fn find(ops: &KeyOps, m: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
    unsafe {
        match find_core(ops, m, (ops.hash)(k) as usize, k) {
            Some(v) => {
                lean_inc(v);
                let r = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(r, 0, v);
                r
            }
            None => lean_box(0),
        }
    }
}

/// The key stored for `k` in the map rooted at `m` (all borrowed; the result not referenced), as
/// `PersistentHashMap.findEntry?` and `findKeyD` find it: the set's representative of `k`.
pub unsafe fn find_key(
    ops: &KeyOps,
    mut node: *mut lean_object,
    k: *mut lean_object,
) -> Option<*mut lean_object> {
    unsafe {
        let mut h = (ops.hash)(k) as usize;
        loop {
            if lean_obj_tag(node) != 0 {
                let ks = lean_ctor_get(node, 0);
                for i in 0..lean_array_size(ks) {
                    let stored = lean_array_get_core(ks, i);
                    if (ops.eq)(k, stored) {
                        return Some(stored);
                    }
                }
                return None;
            }
            let e = entry_at(lean_ctor_get(node, 0), h);
            match lean_obj_tag(e) {
                0 => {
                    let stored = lean_ctor_get(e, 0);
                    return (ops.eq)(k, stored).then_some(stored);
                }
                1 => {
                    node = lean_ctor_get(e, 0);
                    h >>= SHIFT;
                }
                _ => return None,
            }
        }
    }
}

/// `PersistentHashMap.contains m k` (`m`, `k` borrowed).
pub unsafe fn contains(ops: &KeyOps, m: *mut lean_object, k: *mut lean_object) -> bool {
    unsafe { find_core(ops, m, (ops.hash)(k) as usize, k).is_some() }
}

/// `Array.finIdxOf? ks k`: `some i` (a new cell) or `none` (both borrowed).
unsafe fn fin_idx_of(ops: &KeyOps, ks: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
    unsafe {
        for i in 0..lean_array_size(ks) {
            if (ops.eq)(lean_array_get_core(ks, i), k) {
                let r = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(r, 0, lean_box(i));
                return r;
            }
        }
        lean_box(0)
    }
}

/// `eraseAux node h k`: `node` owned, `k` borrowed.
unsafe fn erase_aux(
    ops: &KeyOps,
    node: *mut lean_object,
    h: usize,
    k: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        if lean_obj_tag(node) != 0 {
            let ks = lean_ctor_get(node, 0);
            let vs = lean_ctor_get(node, 1);
            let cell = take::<2>(node).0;
            let idx = fin_idx_of(ops, ks, k);
            if lean_is_scalar(idx) {
                return build(cell, 1, &[ks, vs]);
            }
            let i = lean_ctor_get(idx, 0);
            lean_dec_ref(idx);
            let ks = l_Array_eraseIdx___redArg(ks, i);
            let vs = l_Array_eraseIdx___redArg(vs, i);
            return build(cell, 1, &[ks, vs]);
        }
        let es = lean_ctor_get(node, 0);
        let jn = lean_box(h & BRANCHING_MASK);
        let entry = lean_array_get(lean_box(NULL), es, jn);
        match lean_obj_tag(entry) {
            0 => {
                let key = lean_ctor_get(entry, 0);
                lean_inc(key);
                lean_dec_ref(entry);
                let eq = (ops.eq)(k, key);
                lean_dec(key);
                if !eq {
                    return node;
                }
                lean_inc_ref(es);
                let cell = take_some(node, [false; 1]).0;
                let es = lean_array_set(es, jn, lean_box(NULL));
                build(cell, 0, &[es])
            }
            1 => {
                lean_inc_ref(es);
                let cell = take_some(node, [false; 1]).0;
                let child = lean_ctor_get(entry, 0);
                let c = take::<1>(entry).0;
                let es = lean_array_set(es, jn, lean_box(NULL));
                let child = erase_aux(ops, child, h >> SHIFT, k);
                lean_inc_ref(child);
                let unary = l_Lean_PersistentHashMap_isUnaryNode___redArg(child);
                let e = if lean_is_scalar(unary) {
                    build(c, 1, &[child])
                } else {
                    lean_dec_ref(child);
                    free(c);
                    let kv = lean_ctor_get(unary, 0);
                    lean_inc(kv);
                    lean_dec_ref(unary);
                    let key = lean_ctor_get(kv, 0);
                    let val = lean_ctor_get(kv, 1);
                    let c2 = take::<2>(kv).0;
                    build(c2, 0, &[key, val])
                };
                let es = lean_array_set(es, jn, e);
                build(cell, 0, &[es])
            }
            _ => node,
        }
    }
}

/// `PersistentHashMap.erase m k`: `m` owned, `k` borrowed.
pub unsafe fn erase(ops: &KeyOps, m: *mut lean_object, k: *mut lean_object) -> *mut lean_object {
    unsafe { erase_aux(ops, m, (ops.hash)(k) as usize, k) }
}

/// The pairs of the map rooted at `node` (borrowed), in `foldl`'s order: each entries node's
/// array from index 0, nodes below `ref`s depth first, collision nodes in array order.
unsafe fn for_each_pair(
    node: *mut lean_object,
    f: &mut impl FnMut(*mut lean_object, *mut lean_object),
) {
    unsafe {
        if lean_obj_tag(node) != 0 {
            let ks = lean_ctor_get(node, 0);
            let vs = lean_ctor_get(node, 1);
            for i in 0..lean_array_size(ks) {
                f(lean_array_get_core(ks, i), lean_array_get_core(vs, i));
            }
            return;
        }
        let es = lean_ctor_get(node, 0);
        for i in 0..lean_array_size(es) {
            let e = lean_array_get_core(es, i);
            match lean_obj_tag(e) {
                0 => f(lean_ctor_get(e, 0), lean_ctor_get(e, 1)),
                1 => for_each_pair(lean_ctor_get(e, 0), f),
                _ => {}
            }
        }
    }
}

/// `PersistentHashMap.toList m` (`m` borrowed): `(k, v) :: acc` for each pair in `foldl` order.
/// Like the compiled specialization, it first allocates `foldl`'s wrapper closure (`fun acc k v =>
/// f acc k v`), released at the end.
pub unsafe fn to_list(m: *mut lean_object) -> *mut lean_object {
    unsafe {
        let wrapper = lean_alloc_closure(fold_wrapper as *mut std::ffi::c_void, 4, 1);
        lean_closure_set(wrapper, 0, lean_box(0));
        let mut acc = lean_box(0);
        for_each_pair(m, &mut |k, v| {
            lean_inc(k);
            lean_inc(v);
            let p = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(p, 0, k);
            lean_ctor_set(p, 1, v);
            let c = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(c, 0, p);
            lean_ctor_set(c, 1, acc);
            acc = c;
        });
        lean_dec_ref(wrapper);
        acc
    }
}

/// The function of [`to_list`]'s wrapper closure (never called: the wrapper only accounts for
/// the compiled code's allocation).
unsafe extern "C" fn fold_wrapper(
    _f: *mut lean_object,
    _a: *mut lean_object,
    _k: *mut lean_object,
    _v: *mut lean_object,
) -> *mut lean_object {
    unreachable!("PersistentHashMap.toList's wrapper closure is never applied")
}
