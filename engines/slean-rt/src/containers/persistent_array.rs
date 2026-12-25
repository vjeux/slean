//! `Lean.PersistentArray` (Lean/Data/PersistentArray.lean): a 32-way trie of leaves plus a tail
//! array. Constructor 0 with the object fields `root`, `tail`, `size`, `tailOff` (both `Nat`s) and
//! the `USize` field `shift`; `PersistentArrayNode.node cs` is constructor 0 and `leaf vs`
//! constructor 1, one field each.

use lean_obj::{LArray, LString, Nat, Obj, Value};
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

/// The fields of an array, borrowed: root, tail, size, tailOff, shift. The sizes of one made by hand
/// are any numbers (spec 002 FR36).
fn fields(t: &Obj) -> (&Obj, &LArray<Obj>, &Nat, &Nat, usize) {
    let c = t
        .ctor_of(0, 4, 8)
        .unwrap_or_else(|| panic!("PersistentArray: not an array: {t:?}"));
    (
        c.field(0),
        LArray::cast_ref(c.field(1)),
        Nat::cast_ref(c.field(2)),
        Nat::cast_ref(c.field(3)),
        c.usize(0),
    )
}

fn mk(root: Obj, tail: LArray<Obj>, size: Nat, tail_off: Nat, shift: usize) -> Obj {
    Obj::new_ctor(
        0,
        [root, tail.into_obj(), size.into_obj(), tail_off.into_obj()],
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
        node(LArray::new().push(mk_new_path(shift.wrapping_sub(INIT_SHIFT), a)))
    }
}

/// The child on the way to index `i` and the index in it: `div2Shift i shift` and
/// `mod2Shift i shift`, whose `USize` shifts take `shift` modulo 64.
fn child_of(i: usize, shift: usize) -> (usize, usize) {
    let mask = 1usize.wrapping_shl(shift as u32).wrapping_sub(1);
    (i.wrapping_shr(shift as u32), i & mask)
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
            let (j, i) = child_of(i, shift);
            let shift = shift.wrapping_sub(INIT_SHIFT);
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
    let (size, tail_off) = (size.clone(), tail_off.clone());
    let (root, tail) = {
        let mut t = t;
        let mut c = t.make_mut().expect("a persistent array");
        (c.take(0), LArray::<Obj>::from_obj(c.take(1)))
    };
    let tail = tail.push(a);
    let new_size = size.add(&Nat::small(1));
    let index = match size.to_small() {
        Some(n) if n < TOO_BIG && tail.len() >= BRANCHING => n,
        _ => return mk(root, tail, new_size, tail_off, shift),
    };
    // `mkNewTail`.
    let height = shift.wrapping_add(INIT_SHIFT);
    let (root, shift) = if index < 1usize.wrapping_shl(height as u32) {
        (insert_new_leaf(root, index, shift, tail), shift)
    } else {
        let path = mk_new_path(shift, tail);
        (node(LArray::new().push(root).push(path)), height)
    };
    mk(root, LArray::new(), new_size.clone(), new_size, shift)
}

/// `getAux n i shift`, `None` for an index a tree made by hand does not have: there Lean's, a
/// `partial` definition (nothing can be proved of it), goes round for ever in the default node.
fn get_aux(mut n: &Obj, mut i: usize, mut shift: usize) -> Option<&Obj> {
    loop {
        let (is_leaf, a) = node_ref(n);
        if is_leaf {
            return a.get(i);
        }
        let (j, rest) = child_of(i, shift);
        n = a.get(j)?;
        i = rest;
        shift = shift.wrapping_sub(INIT_SHIFT);
    }
}

/// `cs.set! i a`: Lean's panic, and `cs`, for an index it does not have.
fn set_bang(cs: LArray<Obj>, i: usize, a: Obj) -> LArray<Obj> {
    if i < cs.len() {
        return cs.set(i, a);
    }
    let msg = LString::new("Error: index out of bounds");
    lean_obj::lean_h::panic_fn_borrowed(&Obj::boxed(0), msg);
    cs
}

/// `setAux n i shift a`: the leaf's slot replaced (`cs.set! i a`), each node on the path updated
/// through `Array.modify` (an index past a node's children leaves it as it is).
fn set_aux(mut n: Obj, i: usize, shift: usize, a: Obj) -> Obj {
    let is_leaf = node_ref(&n).0;
    {
        let mut c = n.make_mut().expect("a node");
        let mut cs = LArray::<Obj>::from_obj(c.take(0));
        if is_leaf {
            cs = set_bang(cs, i, a);
        } else {
            let (j, i) = child_of(i, shift);
            if j < cs.len() {
                let mut m = cs.make_mut();
                let child = m.take(j);
                m.set(j, set_aux(child, i, shift.wrapping_sub(INIT_SHIFT), a));
            }
        }
        c.set(0, cs.into_obj());
    }
    n
}

/// `t.set i a`: in the tail from `tailOff` on, else in the trie.
fn set_obj(t: Obj, i: usize, a: Obj) -> Obj {
    let (_, _, size, tail_off, shift) = fields(&t);
    let (size, tail_off) = (size.clone(), tail_off.clone());
    let (root, tail) = {
        let mut t = t;
        let mut c = t.make_mut().expect("a persistent array");
        (c.take(0), LArray::<Obj>::from_obj(c.take(1)))
    };
    match tail_off.to_small() {
        Some(off) if i >= off => mk(root, set_bang(tail, i - off, a), size, tail_off, shift),
        _ => mk(set_aux(root, i, shift, a), tail, size, tail_off, shift),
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
    // `size - 1`, 0 for a size of 0
    let (new_size, tail_off) = (size.sub(&Nat::small(1)), tail_off.clone());
    if !tail_empty {
        drop(root);
        let (root, mut tail) = {
            let mut t = t;
            let mut c = t.make_mut().expect("a persistent array");
            (c.take(0), LArray::<Obj>::from_obj(c.take(1)))
        };
        tail.make_mut().pop();
        return mk(root, tail, new_size, tail_off, shift);
    }
    match pop_leaf(root) {
        (None, _) => t,
        (Some(mut last), new_roots) => {
            drop(t);
            last.make_mut().pop();
            let new_tail_off = new_size.sub(&Nat::small(last.len()));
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
    /// What `for x in t` goes through, in the order of [`PersistentArrayExt::foldl`]: the elements that are there, whatever `t.size` says.
    fn elems(&self) -> Vec<V>
    where
        V: Clone,
    {
        self.foldl(Vec::new(), |mut all, x| {
            all.push(x.clone());
            all
        })
    }
}

impl<V: Value> PersistentArrayExt<V> for PersistentArray<V> {
    fn empty() -> Self {
        let (size, tail_off) = (Nat::small(0), Nat::small(0));
        Self::from_obj(mk(
            node(LArray::new()),
            LArray::new(),
            size,
            tail_off,
            INIT_SHIFT,
        ))
    }
    fn size(&self) -> usize {
        let size = fields(self.obj()).2.to_small();
        size.expect("a persistent array's size fits a scalar")
    }
    fn push(self, a: V) -> Self {
        Self::from_obj(push_obj(self.into_obj(), a.into_obj()))
    }
    fn get(&self, i: usize) -> Option<&V> {
        let (root, tail, _, tail_off, shift) = fields(self.obj());
        let v = match tail_off.to_small() {
            Some(off) if i >= off => tail.get(i - off),
            _ => get_aux(root, i, shift),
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
