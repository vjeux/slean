//! `Lean.PersistentArray` (Lean/Data/PersistentArray.lean): a 32-way trie of leaves plus a tail
//! array. Constructor 0 with object fields root, tail, size, tailOff and the `USize` field shift;
//! `PersistentArrayNode.node cs` is constructor 0 and `leaf vs` constructor 1, one field each.

use crate::Obj;
use slean_rt::lean::*;

const INIT_SHIFT: usize = 5;
const BRANCHING: usize = 32;
/// `tooBig`: `USize.size / 8`.
const TOO_BIG: usize = usize::MAX / 8 + 1;

/// `mkEmptyArray`: `Array.mkEmpty branching`.
unsafe fn mk_empty_array() -> Obj {
    unsafe { lean_alloc_array(0, BRANCHING) }
}

unsafe fn node(cs: Obj) -> Obj {
    unsafe {
        let n = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(n, 0, cs);
        n
    }
}

unsafe fn leaf(vs: Obj) -> Obj {
    unsafe {
        let n = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(n, 0, vs);
        n
    }
}

/// The single field of a node (owned), with a new reference; the node is released.
unsafe fn field(n: Obj) -> Obj {
    unsafe {
        let f = lean_ctor_get(n, 0);
        lean_inc(f);
        lean_dec(n);
        f
    }
}

/// A persistent array's fields.
struct Fields {
    root: Obj,
    tail: Obj,
    size: usize,
    shift: usize,
    tail_off: usize,
}

/// The fields of `t` (owned), with new references; `t` is released.
unsafe fn take(t: Obj) -> Fields {
    unsafe {
        let f = Fields {
            root: lean_ctor_get(t, 0),
            tail: lean_ctor_get(t, 1),
            size: lean_unbox(lean_ctor_get(t, 2)),
            tail_off: lean_unbox(lean_ctor_get(t, 3)),
            shift: lean_ctor_get_usize(t, 4),
        };
        lean_inc(f.root);
        lean_inc(f.tail);
        lean_dec(t);
        f
    }
}

unsafe fn mk(f: Fields) -> Obj {
    unsafe {
        let t = lean_alloc_ctor(0, 4, std::mem::size_of::<usize>() as u32);
        lean_ctor_set(t, 0, f.root);
        lean_ctor_set(t, 1, f.tail);
        lean_ctor_set(t, 2, lean_usize_to_nat(f.size));
        lean_ctor_set(t, 3, lean_usize_to_nat(f.tail_off));
        lean_ctor_set_usize(t, 4, f.shift);
        t
    }
}

/// `t.size` (borrowed).
pub unsafe fn size(t: Obj) -> usize {
    unsafe { lean_unbox(lean_ctor_get(t, 2)) }
}

/// `Array.modify a j f` (owned).
unsafe fn array_modify(a: Obj, j: usize, f: impl FnOnce(Obj) -> Obj) -> Obj {
    unsafe {
        if j >= lean_array_size(a) {
            return a;
        }
        let a = if lean_is_exclusive(a) {
            a
        } else {
            lean_copy_expand_array(a, false)
        };
        let x = lean_array_get_core(a, j);
        *lean_array_cptr(a).add(j) = lean_box(0);
        *lean_array_cptr(a).add(j) = f(x);
        a
    }
}

/// `Array.set! a j x` (owned).
unsafe fn array_set(a: Obj, j: usize, x: Obj) -> Obj {
    unsafe {
        array_modify(a, j, |old| {
            lean_dec(old);
            x
        })
    }
}

/// `mkNewPath shift a` (owned).
unsafe fn mk_new_path(shift: usize, a: Obj) -> Obj {
    unsafe {
        if shift == 0 {
            leaf(a)
        } else {
            node(lean_array_push(
                mk_empty_array(),
                mk_new_path(shift - INIT_SHIFT, a),
            ))
        }
    }
}

/// `insertNewLeaf n i shift a` (owned).
unsafe fn insert_new_leaf(n: Obj, i: usize, shift: usize, a: Obj) -> Obj {
    unsafe {
        if lean_ptr_tag(n) != 0 {
            lean_dec(a);
            return n;
        }
        let cs = field(n);
        if i < BRANCHING {
            return node(lean_array_push(cs, leaf(a)));
        }
        let j = i >> shift;
        let i = i & ((1 << shift) - 1);
        let shift = shift - INIT_SHIFT;
        if j < lean_array_size(cs) {
            node(array_modify(cs, j, |c| insert_new_leaf(c, i, shift, a)))
        } else {
            node(lean_array_push(cs, mk_new_path(shift, a)))
        }
    }
}

/// `mkNewTail t` (owned fields).
unsafe fn mk_new_tail(t: Fields) -> Fields {
    unsafe {
        if t.size <= 1 << (t.shift + INIT_SHIFT) {
            Fields {
                root: insert_new_leaf(t.root, t.size - 1, t.shift, t.tail),
                tail: mk_empty_array(),
                tail_off: t.size,
                ..t
            }
        } else {
            let n = lean_array_push(mk_empty_array(), t.root);
            Fields {
                root: node(lean_array_push(n, mk_new_path(t.shift, t.tail))),
                tail: lean_alloc_array(0, 0),
                shift: t.shift + INIT_SHIFT,
                tail_off: t.size,
                size: t.size,
            }
        }
    }
}

/// `PersistentArray.empty`.
pub unsafe fn empty() -> Obj {
    unsafe {
        mk(Fields {
            root: node(mk_empty_array()),
            tail: mk_empty_array(),
            size: 0,
            shift: INIT_SHIFT,
            tail_off: 0,
        })
    }
}

/// `t.push a` (owned).
pub unsafe fn push(t: Obj, a: Obj) -> Obj {
    unsafe {
        let f = take(t);
        let old_size = f.size;
        let r = Fields {
            tail: lean_array_push(f.tail, a),
            size: f.size + 1,
            ..f
        };
        if lean_array_size(r.tail) < BRANCHING || old_size >= TOO_BIG {
            mk(r)
        } else {
            mk(mk_new_tail(r))
        }
    }
}

/// `t.get! i` (borrowed; `None` out of bounds, where Lean panics).
pub unsafe fn get(t: Obj, i: usize) -> Option<Obj> {
    unsafe {
        let tail_off = lean_unbox(lean_ctor_get(t, 3));
        if i >= tail_off {
            let tail = lean_ctor_get(t, 1);
            return (i - tail_off < lean_array_size(tail))
                .then(|| lean_array_get_core(tail, i - tail_off));
        }
        let (mut n, mut i, mut shift) = (lean_ctor_get(t, 0), i, lean_ctor_get_usize(t, 4));
        loop {
            let cs = lean_ctor_get(n, 0);
            if lean_ptr_tag(n) == 1 {
                return (i < lean_array_size(cs)).then(|| lean_array_get_core(cs, i));
            }
            let j = i >> shift;
            if j >= lean_array_size(cs) {
                return None;
            }
            n = lean_array_get_core(cs, j);
            i &= (1 << shift) - 1;
            shift -= INIT_SHIFT;
        }
    }
}

/// `setAux n i shift a` (owned).
unsafe fn set_aux(n: Obj, i: usize, shift: usize, a: Obj) -> Obj {
    unsafe {
        let is_leaf = lean_ptr_tag(n) == 1;
        let cs = field(n);
        if is_leaf {
            return leaf(array_set(cs, i, a));
        }
        let j = i >> shift;
        node(array_modify(cs, j, |c| {
            set_aux(c, i & ((1 << shift) - 1), shift - INIT_SHIFT, a)
        }))
    }
}

/// `t.set i a` (owned).
pub unsafe fn set(t: Obj, i: usize, a: Obj) -> Obj {
    unsafe {
        let f = take(t);
        if i >= f.tail_off {
            let tail = array_set(f.tail, i - f.tail_off, a);
            mk(Fields { tail, ..f })
        } else {
            let root = set_aux(f.root, i, f.shift, a);
            mk(Fields { root, ..f })
        }
    }
}

/// `popLeaf n` (owned): the last leaf's values and the remaining children.
unsafe fn pop_leaf(n: Obj) -> (Option<Obj>, Obj) {
    unsafe {
        let is_leaf = lean_ptr_tag(n) == 1;
        let cs = field(n);
        if is_leaf {
            return (Some(cs), mk_empty_array());
        }
        let size = lean_array_size(cs);
        if size == 0 {
            lean_dec(cs);
            return (None, mk_empty_array());
        }
        let idx = size - 1;
        let last = lean_array_get_core(cs, idx);
        lean_inc(last);
        // `cs.set idx default` (`default` = `node #[]`).
        let cs = array_set(cs, idx, node(lean_alloc_array(0, 0)));
        match pop_leaf(last) {
            (None, e) => {
                lean_dec(e);
                lean_dec(cs);
                (None, mk_empty_array())
            }
            (Some(l), new_last) => {
                if lean_array_size(new_last) == 0 {
                    lean_dec(new_last);
                    let cs = lean_array_pop(cs);
                    if lean_array_size(cs) == 0 {
                        lean_dec(cs);
                        (Some(l), mk_empty_array())
                    } else {
                        (Some(l), cs)
                    }
                } else {
                    (Some(l), array_set(cs, idx, node(new_last)))
                }
            }
        }
    }
}

/// `t.pop` (owned).
pub unsafe fn pop(t: Obj) -> Obj {
    unsafe {
        if lean_array_size(lean_ctor_get(t, 1)) > 0 {
            let f = take(t);
            return mk(Fields {
                tail: lean_array_pop(f.tail),
                size: f.size - 1,
                ..f
            });
        }
        let root = lean_ctor_get(t, 0);
        lean_inc(root);
        match pop_leaf(root) {
            (None, e) => {
                lean_dec(e);
                t
            }
            (Some(last), new_roots) => {
                let f = take(t);
                lean_dec(f.root);
                lean_dec(f.tail);
                let last = lean_array_pop(last);
                let new_size = f.size - 1;
                let new_tail_off = new_size - lean_array_size(last);
                if lean_array_size(new_roots) == 1
                    && lean_ptr_tag(lean_array_get_core(new_roots, 0)) == 0
                {
                    let r = lean_array_get_core(new_roots, 0);
                    lean_inc(r);
                    lean_dec(new_roots);
                    mk(Fields {
                        root: r,
                        tail: last,
                        size: new_size,
                        shift: f.shift - INIT_SHIFT,
                        tail_off: new_tail_off,
                    })
                } else {
                    mk(Fields {
                        root: node(new_roots),
                        tail: last,
                        size: new_size,
                        shift: f.shift,
                        tail_off: new_tail_off,
                    })
                }
            }
        }
    }
}

/// `foldl` order: every element of `t` (borrowed), the trie's leaves left to right, then the
/// tail; `f` receives each element borrowed.
pub unsafe fn for_each(t: Obj, f: &mut impl FnMut(Obj)) {
    unsafe fn node(n: Obj, f: &mut impl FnMut(Obj)) {
        unsafe {
            let cs = lean_ctor_get(n, 0);
            for i in 0..lean_array_size(cs) {
                let c = lean_array_get_core(cs, i);
                if lean_ptr_tag(n) == 0 {
                    node(c, f);
                } else {
                    f(c);
                }
            }
        }
    }
    unsafe {
        node(lean_ctor_get(t, 0), f);
        let tail = lean_ctor_get(t, 1);
        for i in 0..lean_array_size(tail) {
            f(lean_array_get_core(tail, i));
        }
    }
}
