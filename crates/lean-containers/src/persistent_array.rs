//! `Lean.PersistentArray` (Lean/Data/PersistentArray.lean): a 32-way trie of leaves plus a tail
//! array. Constructor 0 with the object fields `root`, `tail`, `size`, `tailOff` (both `Nat`s) and
//! the `USize` field `shift`; `PersistentArrayNode.node cs` is constructor 0 and `leaf vs`
//! constructor 1, one field each.

use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::data::persistent_array::PersistentArray;

const INIT_SHIFT: usize = 5;
const BRANCHING: usize = 32;
/// `tooBig`: `USize.size / 8`.
const TOO_BIG: usize = usize::MAX / 8 + 1;

fn node(cs: LArray<Obj>) -> Obj {
    Obj::new_ctor(0, [cs.into_obj()], 0).finish()
}

fn leaf(vs: LArray<Obj>) -> Obj {
    Obj::new_ctor(1, [vs.into_obj()], 0).finish()
}

/// A node's array, borrowed, and whether it is a leaf.
fn node_ref(n: &Obj) -> (bool, &LArray<Obj>) {
    let c = n
        .ctor()
        .filter(|c| c.tag() <= 1 && c.has_shape(1, 0))
        .unwrap_or_else(|| panic!("PersistentArray: not a node: {n:?}"));
    (c.tag() == 1, LArray::cast_ref(c.field(0)))
}

fn nat(n: &Obj) -> usize {
    Nat::cast_ref(n)
        .to_small()
        .expect("a persistent array's size fits a scalar")
}

/// The fields of an array, borrowed: root, tail, size, tailOff, shift.
fn fields(t: &Obj) -> (&Obj, &LArray<Obj>, usize, usize, usize) {
    let c = t
        .ctor()
        .filter(|c| c.tag() == 0 && c.has_shape(4, 8))
        .unwrap_or_else(|| panic!("PersistentArray: not an array: {t:?}"));
    (
        c.field(0),
        LArray::cast_ref(c.field(1)),
        nat(c.field(2)),
        nat(c.field(3)),
        c.usize(0),
    )
}

fn mk(root: Obj, tail: LArray<Obj>, size: usize, tail_off: usize, shift: usize) -> Obj {
    Obj::new_ctor(
        0,
        [
            root,
            tail.into_obj(),
            Nat::small(size).into_obj(),
            Nat::small(tail_off).into_obj(),
        ],
        8,
    )
    .usize(0, shift)
    .finish()
}

/// `mkNewPath shift a`.
fn mk_new_path(shift: usize, a: LArray<Obj>) -> Obj {
    if shift == 0 {
        leaf(a)
    } else {
        node(LArray::new().push(mk_new_path(shift - INIT_SHIFT, a)))
    }
}

/// `insertNewLeaf n i shift a`.
fn insert_new_leaf(mut n: Obj, i: usize, shift: usize, a: LArray<Obj>) -> Obj {
    if node_ref(&n).0 {
        return n;
    }
    {
        let mut c = n.make_mut().expect("a node");
        let mut cs = LArray::<Obj>::from_obj(c.take(0));
        if i < BRANCHING {
            cs = cs.push(leaf(a));
        } else {
            let j = i >> shift;
            let i = i & ((1 << shift) - 1);
            let shift = shift - INIT_SHIFT;
            if j < cs.len() {
                let mut m = cs.make_mut();
                let child = m.take(j);
                m.set(j, insert_new_leaf(child, i, shift, a));
            } else {
                cs = cs.push(mk_new_path(shift, a));
            }
        }
        c.set(0, cs.into_obj());
    }
    n
}

/// `t.push a`.
fn push_obj(t: Obj, a: Obj) -> Obj {
    let (_, _, size, tail_off, shift) = fields(&t);
    let (root, tail) = {
        let mut t = t;
        let mut c = t.make_mut().expect("a persistent array");
        (c.take(0), LArray::<Obj>::from_obj(c.take(1)))
    };
    let tail = tail.push(a);
    let new_size = size + 1;
    if tail.len() < BRANCHING || size >= TOO_BIG {
        return mk(root, tail, new_size, tail_off, shift);
    }
    // `mkNewTail`.
    if new_size <= 1 << (shift + INIT_SHIFT) {
        let root = insert_new_leaf(root, new_size - 1, shift, tail);
        mk(root, LArray::new(), new_size, new_size, shift)
    } else {
        let root = node(LArray::new().push(root).push(mk_new_path(shift, tail)));
        mk(root, LArray::new(), new_size, new_size, shift + INIT_SHIFT)
    }
}

/// `getAux n i shift`.
fn get_aux(mut n: &Obj, mut i: usize, mut shift: usize) -> Option<&Obj> {
    loop {
        let (is_leaf, a) = node_ref(n);
        if is_leaf {
            return a.get(i);
        }
        n = a.get(i >> shift)?;
        i &= (1 << shift) - 1;
        shift = shift.wrapping_sub(INIT_SHIFT);
    }
}

/// `setAux n i shift a`: the leaf's slot replaced (`cs.set! i a`), each node on the path updated
/// through `Array.modify` (an index past a node's children leaves it as it is).
fn set_aux(mut n: Obj, i: usize, shift: usize, a: Obj) -> Obj {
    let is_leaf = node_ref(&n).0;
    {
        let mut c = n.make_mut().expect("a node");
        let mut cs = LArray::<Obj>::from_obj(c.take(0));
        if is_leaf {
            cs = cs.set(i, a);
        } else {
            let j = i >> shift;
            if j < cs.len() {
                let mut m = cs.make_mut();
                let child = m.take(j);
                m.set(
                    j,
                    set_aux(
                        child,
                        i & ((1 << shift) - 1),
                        shift.wrapping_sub(INIT_SHIFT),
                        a,
                    ),
                );
            }
        }
        c.set(0, cs.into_obj());
    }
    n
}

/// `t.set i a`: in the tail from `tailOff` on, else in the trie.
fn set_obj(t: Obj, i: usize, a: Obj) -> Obj {
    let (_, _, size, tail_off, shift) = fields(&t);
    let (root, tail) = {
        let mut t = t;
        let mut c = t.make_mut().expect("a persistent array");
        (c.take(0), LArray::<Obj>::from_obj(c.take(1)))
    };
    if i >= tail_off {
        mk(root, tail.set(i - tail_off, a), size, tail_off, shift)
    } else {
        mk(set_aux(root, i, shift, a), tail, size, tail_off, shift)
    }
}

/// `popLeaf n`: the last leaf's values, and the node's children left once it is gone (`#[]` when
/// none is).
fn pop_leaf(n: Obj) -> (Option<LArray<Obj>>, LArray<Obj>) {
    let (is_leaf, cs) = node_ref(&n);
    let cs = cs.clone();
    drop(n);
    if is_leaf {
        return (Some(cs), LArray::new());
    }
    let Some(idx) = cs.len().checked_sub(1) else {
        return (None, LArray::new());
    };
    let last = cs.get(idx).expect("in bounds").clone();
    // `cs.set idx default`: `node #[]`, so that `last` is not shared with `cs`
    let cs = cs.set(idx, node(LArray::new()));
    match pop_leaf(last) {
        (None, _) => (None, LArray::new()),
        (Some(l), new_last) if new_last.is_empty() => {
            let mut cs = cs;
            cs.make_mut().pop();
            if cs.is_empty() {
                (Some(l), LArray::new())
            } else {
                (Some(l), cs)
            }
        }
        (Some(l), new_last) => (Some(l), cs.set(idx, node(new_last))),
    }
}

/// `t.pop`: the tail's last value, else the trie's last leaf becomes the tail (minus its last
/// value), the root collapsing a level when one node is left.
fn pop_obj(t: Obj) -> Obj {
    let (root, tail, size, tail_off, shift) = fields(&t);
    let (tail_empty, root) = (tail.is_empty(), root.clone());
    if !tail_empty {
        drop(root);
        let (root, mut tail) = {
            let mut t = t;
            let mut c = t.make_mut().expect("a persistent array");
            (c.take(0), LArray::<Obj>::from_obj(c.take(1)))
        };
        tail.make_mut().pop();
        return mk(root, tail, size - 1, tail_off, shift);
    }
    match pop_leaf(root) {
        (None, _) => t,
        (Some(mut last), new_roots) => {
            drop(t);
            last.make_mut().pop();
            let new_size = size - 1;
            let new_tail_off = new_size - last.len();
            match new_roots.get(0) {
                Some(r) if new_roots.len() == 1 && !node_ref(r).0 => {
                    let r = r.clone();
                    mk(
                        r,
                        last,
                        new_size,
                        new_tail_off,
                        shift.wrapping_sub(INIT_SHIFT),
                    )
                }
                _ => mk(node(new_roots), last, new_size, new_tail_off, shift),
            }
        }
    }
}

fn foldl_node<V: Value, A>(n: &Obj, mut acc: A, f: &mut impl FnMut(A, &V) -> A) -> A {
    let (is_leaf, a) = node_ref(n);
    for x in a.iter() {
        acc = if is_leaf {
            f(acc, V::cast_ref(x))
        } else {
            foldl_node(x, acc, f)
        };
    }
    acc
}

/// `Lean.PersistentArray V` operations.
pub trait PersistentArrayExt<V: Value>: Sized {
    /// `{}` (`PersistentArray.empty`).
    fn empty() -> Self;
    /// `t.size`.
    fn size(&self) -> usize;
    /// `t.push a`.
    fn push(self, a: V) -> Self;
    /// `t.get! i` (`None` out of bounds, where Lean panics).
    fn get(&self, i: usize) -> Option<&V>;
    /// `t.set i a`.
    fn set(self, i: usize, a: V) -> Self;
    /// `t.pop`.
    fn pop(self) -> Self;
    /// `t.foldl f init`: the trie's leaves in order, then the tail.
    fn foldl<A>(&self, init: A, f: impl FnMut(A, &V) -> A) -> A;
}

impl<V: Value> PersistentArrayExt<V> for PersistentArray<V> {
    fn empty() -> Self {
        Self::from_obj(mk(node(LArray::new()), LArray::new(), 0, 0, INIT_SHIFT))
    }
    fn size(&self) -> usize {
        fields(self.obj()).2
    }
    fn push(self, a: V) -> Self {
        Self::from_obj(push_obj(self.into_obj(), a.into_obj()))
    }
    fn get(&self, i: usize) -> Option<&V> {
        let (root, tail, _, tail_off, shift) = fields(self.obj());
        let v = if i >= tail_off {
            tail.get(i - tail_off)
        } else {
            get_aux(root, i, shift)
        };
        v.map(V::cast_ref)
    }
    fn set(self, i: usize, a: V) -> Self {
        Self::from_obj(set_obj(self.into_obj(), i, a.into_obj()))
    }
    fn pop(self) -> Self {
        Self::from_obj(pop_obj(self.into_obj()))
    }
    fn foldl<A>(&self, init: A, mut f: impl FnMut(A, &V) -> A) -> A {
        let (root, tail, ..) = fields(self.obj());
        let acc = foldl_node(root, init, &mut f);
        tail.iter().fold(acc, |acc, x| f(acc, V::cast_ref(x)))
    }
}
