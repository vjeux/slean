//! Lean/Data/PersistentArray.lean: a 32-way trie of leaves (`root`), the last leaf being built
//! (`tail`), the size, the root's height (`shift`, in bits of the index) and the index where
//! `tail` starts (`tailOff`).

use crate::data::monad::Dict;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::core::{ForInStep, ForInStepApi};
use lean_types::init::prelude::{Inhabited, Monad};
use lean_types::lean::data::persistent_array::{
    PersistentArray, PersistentArrayNode, Stats, StatsApi,
};
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_base::number::Cut;
use slean_init::core_data::init::data::array::basic::{
    array_any_m, array_find_some_m_q, array_find_some_rev_m_q, array_foldl_m, array_foldr_m,
    array_for_in_prime_unsafe, array_map_m_unsafe,
};
use slean_init::core_data::init::data::list::control::for_in_step;

type LOption<T> = lean_types::Option<T>;
type PArr = PersistentArray<Obj>;
type PNode = PersistentArrayNode<Obj>;

const INIT_SHIFT: usize = 5;
const BRANCHING: usize = 32;

fn nat(n: usize) -> Nat {
    Nat::from_u64(n as u64)
}

/// `mul2Shift i shift`.
#[lean_obj::lean_export("Lean.PersistentArray.mul2Shift", boxed)]
pub fn shl(i: usize, s: usize) -> usize {
    i.wrapping_shl((s % usize::BITS as usize) as u32)
}

/// `div2Shift i shift`.
#[lean_obj::lean_export("Lean.PersistentArray.div2Shift", boxed)]
pub fn shr(i: usize, s: usize) -> usize {
    i.wrapping_shr((s % usize::BITS as usize) as u32)
}

/// `Array.get!`'s out-of-bounds panic, returning `default`.
fn out_of_bounds<T: Value>(default: &Inhabited<T>) -> T {
    lean_types::externs::init::prelude::panic_core(
        default,
        LString::new("Error: index out of bounds"),
    )
}

/// `a.set! i v`: unchanged, after Lean's panic message, when `i` is out of bounds.
fn set_bang(a: LArray<Obj>, i: impl Into<Cut>, v: Obj) -> LArray<Obj> {
    let i = i.into().min(a.len());
    if i < a.len() {
        a.set(i, v)
    } else {
        let _ = out_of_bounds(&Inhabited::<Obj>::mk(Obj::boxed(0)));
        a
    }
}

/// `a.modify i f`: unchanged when `i` is out of bounds; the element is taken out first, so an
/// exclusive array and element are updated in place.
fn with_element(mut a: LArray<Obj>, i: impl Into<Cut>, f: impl FnOnce(Obj) -> Obj) -> LArray<Obj> {
    let i = i.into().min(a.len());
    if i == a.len() {
        return a;
    }
    let mut m = a.make_mut();
    let v = m.take(i);
    m.set(i, f(v));
    a
}

// ----- Nodes -----

/// A node, borrowed: `node cs` (true) or `leaf vs`.
fn node_of(n: &Obj) -> (bool, &LArray<Obj>) {
    let c = n
        .ctor()
        .unwrap_or_else(|| panic!("PersistentArrayNode: not a node: {n:?}"));
    (c.tag() == 0, LArray::cast_ref(c.field(0)))
}

/// The node's array, owned (in place when the node is exclusive).
fn take_array(mut n: Obj) -> LArray<Obj> {
    let mut m = n.make_mut().expect("a node");
    LArray::from_obj(m.take(0))
}

fn mk_node(cs: LArray<Obj>) -> Obj {
    Obj::new_ctor(0, [cs.into_obj()], 0).finish()
}

fn mk_leaf(vs: LArray<Obj>) -> Obj {
    Obj::new_ctor(1, [vs.into_obj()], 0).finish()
}

/// `default : PersistentArrayNode α` (derived): `node #[]`.
fn default_node() -> Obj {
    mk_node(LArray::new())
}

/// `PersistentArrayNode.isNode n`.
#[lean_obj::lean_export("Lean.PersistentArrayNode.isNode", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn is_node(n: &PNode) -> bool {
    node_of(n.as_obj()).0
}

// ----- The array's fields -----

/// A persistent array taken apart: root, tail, size, shift, tailOff (owned; in place when the
/// array is exclusive), and the array's own cell, which `build` fills again: an update of an
/// exclusive array allocates no new cell, as Lean's `{ t with … }` does not.
struct Parts {
    cell: Obj,
    root: Obj,
    tail: LArray<Obj>,
    size: Nat,
    shift: usize,
    tail_off: Nat,
}

fn parts(t: PArr) -> Parts {
    let shift = t.shift();
    let mut o = t.into_obj();
    let (root, tail, size, tail_off) = {
        let mut m = o.make_mut().expect("a persistent array");
        (m.take(0), m.take(1), m.take(2), m.take(3))
    };
    Parts {
        cell: o,
        root,
        tail: LArray::from_obj(tail),
        size: Nat::from_obj(size),
        shift,
        tail_off: Nat::from_obj(tail_off),
    }
}

fn build(p: Parts) -> PArr {
    let mut o = p.cell;
    {
        // Exclusive since `parts`: no copy.
        let mut m = o.make_mut().expect("a persistent array");
        m.set(0, p.root);
        m.set(1, p.tail.into_obj());
        m.set(2, p.size.into_obj());
        m.set(3, p.tail_off.into_obj());
        m.set_u64(0, p.shift as u64);
    }
    PArr::from_obj(o)
}

// ----- Constants -----

/// `initShift`.
#[lean_obj::lean_export("Lean.PersistentArray.initShift", module = "Lean.Data.PersistentArray")]
pub fn init_shift() -> usize {
    INIT_SHIFT
}
/// `branching`.
#[lean_obj::lean_export("Lean.PersistentArray.branching", module = "Lean.Data.PersistentArray")]
pub fn branching() -> usize {
    BRANCHING
}
/// `tooBig`: `USize.size / 8`.
#[lean_obj::lean_export("Lean.PersistentArray.tooBig", module = "Lean.Data.PersistentArray")]
pub fn too_big() -> Nat {
    Nat::from_u64(1u64 << 61)
}
/// `mod2Shift i shift`.
#[lean_obj::lean_export("Lean.PersistentArray.mod2Shift", boxed)]
pub fn mod2_shift(i: usize, shift: usize) -> usize {
    i & shl(1, shift).wrapping_sub(1)
}
/// `mkEmptyArray`.
#[lean_obj::lean_export("Lean.PersistentArray.mkEmptyArray", erased = [0], red_arg(void), red_arg_boxed)]
pub fn mk_empty_array() -> LArray<Obj> {
    LArray::new()
}
/// `PersistentArray.empty`: a closed term in Lean, built once here and shared (an update copies
/// it, as it copies Lean's).
#[lean_obj::lean_export("Lean.PersistentArray.empty", erased = [0], red_arg(void), red_arg_boxed)]
pub fn empty() -> PArr {
    static EMPTY: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        PArr::mk(
            PNode::from_obj(mk_node(LArray::new())),
            LArray::new(),
            nat(0),
            INIT_SHIFT,
            nat(0),
        )
        .into_obj()
    });
    PArr::from_obj(EMPTY.get().clone())
}
/// `isEmpty a`.
#[lean_obj::lean_export("Lean.PersistentArray.isEmpty", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn is_empty(a: &PArr) -> bool {
    a.size().is_zero()
}

// ----- Access -----

fn get_aux_obj(inst: &Inhabited<Obj>, mut n: &Obj, mut i: usize, mut shift: usize) -> Obj {
    loop {
        let (is_node, a) = node_of(n);
        if !is_node {
            return match a.get(i) {
                Some(v) => v.clone(),
                None => out_of_bounds(inst),
            };
        }
        match a.get(shr(i, shift)) {
            Some(c) => {
                i = mod2_shift(i, shift);
                shift = shift.wrapping_sub(INIT_SHIFT);
                n = c;
            }
            None => {
                let _ = out_of_bounds(&Inhabited::<Obj>::mk(default_node()));
                return out_of_bounds(inst);
            }
        }
    }
}
/// `getAux n i shift`.
#[lean_obj::lean_export("Lean.PersistentArray.getAux", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3, x4), red_arg_boxed)]
pub fn get_aux(inst: &Inhabited<Obj>, n: &PNode, i: usize, shift: usize) -> Obj {
    get_aux_obj(inst, n.as_obj(), i, shift)
}
/// `get! t i`.
fn get_bang_obj(inst: &Inhabited<Obj>, t: &PArr, i: &Nat) -> Obj {
    if i >= t.tail_off() {
        match i.sub(t.tail_off()).cut().of(t.tail().as_slice()) {
            Some(v) => v.clone(),
            None => out_of_bounds(inst),
        }
    } else {
        get_aux_obj(inst, t.root().as_obj(), i.low_u64() as usize, t.shift())
    }
}

fn set_aux_obj(n: Obj, i: usize, shift: usize, a: Obj) -> Obj {
    if node_of(&n).0 {
        let j = shr(i, shift);
        let i = mod2_shift(i, shift);
        let shift = shift.wrapping_sub(INIT_SHIFT);
        mk_node(with_element(take_array(n), j, |c| {
            set_aux_obj(c, i, shift, a)
        }))
    } else {
        mk_leaf(set_bang(take_array(n), i, a))
    }
}
/// `setAux n i shift a`.
#[lean_obj::lean_export("Lean.PersistentArray.setAux", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
pub fn set_aux(n: PNode, i: usize, shift: usize, a: Obj) -> PNode {
    PNode::from_obj(set_aux_obj(n.into_obj(), i, shift, a))
}
/// `set t i a`.
fn set_obj(t: PArr, i: &Nat, a: Obj) -> PArr {
    let mut p = parts(t);
    if i >= &p.tail_off {
        let j = i.sub(&p.tail_off).cut();
        p.tail = set_bang(p.tail, j, a);
    } else {
        p.root = set_aux_obj(p.root, i.low_u64() as usize, p.shift, a);
    }
    build(p)
}

fn modify_aux_obj(f: &Closure, n: Obj, i: usize, shift: usize) -> Obj {
    if node_of(&n).0 {
        let j = shr(i, shift);
        let i = mod2_shift(i, shift);
        let shift = shift.wrapping_sub(INIT_SHIFT);
        mk_node(with_element(take_array(n), j, |c| {
            modify_aux_obj(f, c, i, shift)
        }))
    } else {
        mk_leaf(with_element(take_array(n), i, |v| f.apply1(v)))
    }
}
/// `modifyAux f n i shift`.
#[lean_obj::lean_export("Lean.PersistentArray.modifyAux", erased = [0], boxed, red_arg(x2, x3, x4, x5), red_arg_boxed)]
pub fn modify_aux(_inst: &Inhabited<Obj>, f: Obj, n: PNode, i: usize, shift: usize) -> PNode {
    let f = Closure::from_obj(f);
    PNode::from_obj(modify_aux_obj(&f, n.into_obj(), i, shift))
}
/// `modify t i f`.
#[lean_obj::lean_export("Lean.PersistentArray.modify", erased = [0], boxed, red_arg(x2, x3 borrowed, x4), red_arg_boxed)]
pub fn modify_(_inst: &Inhabited<Obj>, t: PArr, i: &Nat, f: Obj) -> PArr {
    let f = Closure::from_obj(f);
    let mut p = parts(t);
    if i >= &p.tail_off {
        let j = i.sub(&p.tail_off).cut();
        p.tail = with_element(p.tail, j, |v| f.into_apply1(v));
    } else {
        p.root = modify_aux_obj(&f, p.root, i.low_u64() as usize, p.shift);
    }
    build(p)
}

// ----- Growing and shrinking -----

fn mk_new_path_obj(shift: usize, a: LArray<Obj>) -> Obj {
    if shift == 0 {
        mk_leaf(a)
    } else {
        mk_node(LArray::new().push(mk_new_path_obj(shift.wrapping_sub(INIT_SHIFT), a)))
    }
}
/// `mkNewPath shift a`.
#[lean_obj::lean_export("Lean.PersistentArray.mkNewPath", erased = [0], boxed, red_arg(x1, x2), red_arg_boxed)]
pub fn mk_new_path(shift: usize, a: LArray<Obj>) -> PNode {
    PNode::from_obj(mk_new_path_obj(shift, a))
}

fn insert_new_leaf_obj(n: Obj, i: usize, shift: usize, a: LArray<Obj>) -> Obj {
    if !node_of(&n).0 {
        return n;
    }
    if i < BRANCHING {
        return mk_node(take_array(n).push(mk_leaf(a)));
    }
    let j = shr(i, shift);
    let i = mod2_shift(i, shift);
    let shift = shift.wrapping_sub(INIT_SHIFT);
    let cs = take_array(n);
    if j < cs.len() {
        mk_node(with_element(cs, j, |c| insert_new_leaf_obj(c, i, shift, a)))
    } else {
        mk_node(cs.push(mk_new_path_obj(shift, a)))
    }
}
/// `insertNewLeaf n i shift a`.
#[lean_obj::lean_export("Lean.PersistentArray.insertNewLeaf", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
pub fn insert_new_leaf(n: PNode, i: usize, shift: usize, a: LArray<Obj>) -> PNode {
    PNode::from_obj(insert_new_leaf_obj(n.into_obj(), i, shift, a))
}

fn mk_new_tail_parts(mut p: Parts) -> Parts {
    let limit = shl(1, p.shift.wrapping_add(INIT_SHIFT));
    if p.size <= nat(limit) {
        let tail = std::mem::replace(&mut p.tail, LArray::new());
        let last = p.size.sub(&nat(1)).low_u64() as usize;
        p.root = insert_new_leaf_obj(p.root, last, p.shift, tail);
    } else {
        let tail = std::mem::replace(&mut p.tail, LArray::new());
        let path = mk_new_path_obj(p.shift, tail);
        p.root = mk_node(LArray::new().push(p.root).push(path));
        p.shift = p.shift.wrapping_add(INIT_SHIFT);
    }
    p.tail_off = p.size.clone();
    p
}
/// `mkNewTail t`.
#[lean_obj::lean_export("Lean.PersistentArray.mkNewTail", erased = [0], red_arg(x1))]
pub fn mk_new_tail(t: PArr) -> PArr {
    build(mk_new_tail_parts(parts(t)))
}

fn push_parts(mut p: Parts, a: Obj) -> Parts {
    let old_size = p.size.clone();
    p.tail = p.tail.push(a);
    p.size = p.size.add(&nat(1));
    if p.tail.len() < BRANCHING || old_size >= too_big() {
        p
    } else {
        mk_new_tail_parts(p)
    }
}
/// `push t a`.
fn push_obj(t: PArr, a: Obj) -> PArr {
    build(push_parts(parts(t), a))
}

/// `popLeaf n`: the last leaf's array, and the node's children with it removed.
fn pop_leaf_obj(n: Obj) -> (Option<LArray<Obj>>, LArray<Obj>) {
    if !node_of(&n).0 {
        return (Some(take_array(n)), LArray::new());
    }
    let cs = take_array(n);
    if cs.len() == 0 {
        return (None, LArray::new());
    }
    let idx = cs.len() - 1;
    let mut cs = cs;
    let last = {
        let mut m = cs.make_mut();
        let last = m.take(idx);
        m.set(idx, default_node());
        last
    };
    match pop_leaf_obj(last) {
        (None, _) => (None, LArray::new()),
        (Some(l), new_last) => {
            if new_last.len() == 0 {
                let mut cs = cs;
                cs.make_mut().pop();
                if cs.len() == 0 {
                    (Some(l), LArray::new())
                } else {
                    (Some(l), cs)
                }
            } else {
                (Some(l), cs.set(idx, mk_node(new_last)))
            }
        }
    }
}
/// `popLeaf n`.
#[lean_obj::lean_export("Lean.PersistentArray.popLeaf", erased = [0], red_arg(x1))]
pub fn pop_leaf(n: PNode) -> Prod<LOption<LArray<Obj>>, LArray<PNode>> {
    let (l, cs) = pop_leaf_obj(n.into_obj());
    Prod::new(LOption::from_option(l), cs.assume_elems())
}
/// `pop t`.
#[lean_obj::lean_export("Lean.PersistentArray.pop", erased = [0], red_arg(x1))]
pub fn pop(t: PArr) -> PArr {
    let mut p = parts(t);
    if p.tail.len() > 0 {
        p.tail.make_mut().pop();
        p.size = p.size.sub(&nat(1));
        return build(p);
    }
    let root = std::mem::replace(&mut p.root, Obj::boxed(0));
    let (last, new_roots) = pop_leaf_obj(root.clone());
    let Some(mut last) = last else {
        p.root = root;
        return build(p);
    };
    drop(root);
    last.make_mut().pop();
    let new_size = p.size.sub(&nat(1));
    let new_tail_off = new_size.sub(&nat(last.len()));
    if new_roots.len() == 1 && node_of(new_roots.get(0).unwrap()).0 {
        PArr::mk(
            PNode::from_obj(new_roots.get(0).unwrap().clone()),
            last,
            new_size,
            p.shift.wrapping_sub(INIT_SHIFT),
            new_tail_off,
        )
    } else {
        p.root = mk_node(new_roots);
        p.size = new_size;
        p.tail = last;
        p.tail_off = new_tail_off;
        build(p)
    }
}

// ----- Folds -----

/// Every element of a node, in order.
fn for_each_node(n: &Obj, f: &mut impl FnMut(&Obj)) {
    let (is_node, a) = node_of(n);
    for x in a.iter() {
        if is_node {
            for_each_node(x, f);
        } else {
            f(x);
        }
    }
}

/// Every element from index `i` of a node of height `shift` (`foldlFromMAux`).
fn for_each_from(n: &Obj, i: usize, shift: usize, f: &mut impl FnMut(&Obj)) {
    let (is_node, a) = node_of(n);
    if !is_node {
        for x in a.iter().skip(i) {
            f(x);
        }
        return;
    }
    let j = shr(i, shift);
    match a.get(j) {
        Some(c) => for_each_from(c, mod2_shift(i, shift), shift.wrapping_sub(INIT_SHIFT), f),
        None => {
            let _ = out_of_bounds(&Inhabited::<Obj>::mk(default_node()));
        }
    }
    for c in a.iter().skip(j + 1) {
        for_each_node(c, f);
    }
}

/// The elements `foldl t f init start` visits, in order.
fn for_each(t: &PArr, start: &Nat, f: &mut impl FnMut(&Obj)) {
    if start.is_zero() {
        for_each_node(t.root().as_obj(), f);
        t.tail().iter().for_each(f);
    } else if start >= t.tail_off() {
        let from = start.sub(t.tail_off()).cut();
        from.skip(t.tail().iter()).for_each(f);
    } else {
        for_each_from(t.root().as_obj(), start.low_u64() as usize, t.shift(), f);
        t.tail().iter().for_each(f);
    }
}

/// The elements that a loop from `start` on goes through (`for_each`), of a typed array.
pub(crate) fn for_each_ref<T: Value>(t: &PersistentArray<T>, start: &Nat, f: &mut impl FnMut(&T)) {
    for_each(lean_obj::retype_ref(t), start, &mut |x| f(T::cast_ref(x)));
}

/// The elements, in order.
pub(crate) fn elems(t: &PArr) -> Vec<Obj> {
    let mut v = Vec::new();
    for_each(t, &nat(0), &mut |x| v.push(x.clone()));
    v
}

/// The elements by their index ([`elem_refs`]), if `get! i` finds the `i`th of them for each `i` below `size` (`getAux` goes by the
/// index's bits and by `shift`). So is every array but one that a program puts together by hand.
pub(crate) fn elems_by_index(t: &PArr) -> Option<Vec<&Obj>> {
    // How many a part of the tree has whose elements `getAux` finds one behind the other.
    fn count(n: &Obj, shift: usize) -> Option<usize> {
        let (is_node, a) = node_of(n);
        if !is_node {
            return Some(a.len());
        }
        if a.is_empty() {
            return Some(0);
        }
        let below = shift.checked_sub(INIT_SHIFT)?;
        let block = 1usize.checked_shl(shift as u32)?;
        let mut n = 0;
        for (i, c) in a.iter().enumerate() {
            let some = count(c, below)?;
            if some > block || (some < block && i + 1 < a.len()) {
                return None;
            }
            n += some;
        }
        Some(n)
    }
    let front = count(t.root().as_obj(), t.shift())?;
    let whole = t.tail_off().to_small() == Some(front)
        && t.size().to_small() == Some(front + t.tail().len());
    whole.then(|| elem_refs(t))
}

/// The elements, in order, borrowed from the array (no reference count changes): one walk over
/// the tree, where reading them by index descends from the root for each.
pub(crate) fn elem_refs(t: &PArr) -> Vec<&Obj> {
    fn node<'a>(n: &'a Obj, v: &mut Vec<&'a Obj>) {
        let (is_node, a) = node_of(n);
        if is_node {
            for c in a.iter() {
                node(c, v);
            }
        } else {
            v.extend(a.iter());
        }
    }
    let mut v = Vec::new();
    node(t.root().as_obj(), &mut v);
    v.extend(t.tail().iter());
    v
}

/// The first `some` that `f` gives, from the last element on where `BACK`, else from the first, each by reference. A search goes no
/// further than to that one, as Lean's (`findSome?`, `findSomeRev?`, `any`): the others aren't looked at.
pub(crate) fn find_map<'a, const BACK: bool, E: Value, T>(
    t: &'a PersistentArray<E>,
    f: &mut impl FnMut(&'a E) -> Option<T>,
) -> Option<T> {
    fn part<'a, const BACK: bool, E: Value, T>(
        n: &'a Obj,
        f: &mut impl FnMut(&'a E) -> Option<T>,
    ) -> Option<T> {
        let (is_node, a) = node_of(n);
        array::<BACK, T>(a, &mut |x| match is_node {
            true => part::<BACK, E, T>(x, f),
            false => f(E::cast_ref(x)),
        })
    }
    fn array<'a, const BACK: bool, T>(
        a: &'a LArray<Obj>,
        f: &mut dyn FnMut(&'a Obj) -> Option<T>,
    ) -> Option<T> {
        let mut xs = a.as_slice().iter();
        match BACK {
            true => xs.rev().find_map(f),
            false => xs.find_map(f),
        }
    }
    let (root, tail) = (t.root().as_obj(), lean_obj::retype_ref(t.tail()));
    let mut found = None;
    for of_tail in [BACK, !BACK] {
        found = found.or_else(|| match of_tail {
            true => array::<BACK, T>(tail, &mut |x| f(E::cast_ref(x))),
            false => part::<BACK, E, T>(root, f),
        });
    }
    found
}

/// `foldl t f init start`.
#[lean_obj::lean_export("Lean.PersistentArray.foldl", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5 borrowed), red_arg_boxed)]
pub fn foldl(t: PArr, f: Obj, init: Obj, start: &Nat) -> Obj {
    let f = Closure::from_obj(f);
    let mut acc = Some(init);
    for_each(&t, start, &mut |x| {
        acc = Some(f.clone().into_apply2(acc.take().unwrap(), x.clone()));
    });
    acc.unwrap()
}
/// `foldr t f init`: the tail from the right, then the root from the right.
#[lean_obj::lean_export("Lean.PersistentArray.foldr", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn foldr(t: PArr, f: Obj, init: Obj) -> Obj {
    let f = Closure::from_obj(f);
    elems(&t)
        .into_iter()
        .rev()
        .fold(init, |acc, x| f.apply2(x, acc))
}
/// `filter as p`.
#[lean_obj::lean_export("Lean.PersistentArray.filter", erased = [0], red_arg(x1, x2))]
pub fn filter(as_: PArr, p: Obj) -> PArr {
    let p = Closure::from_obj(p);
    let mut out = parts(empty());
    for x in elems(&as_) {
        if p.clone().into_apply1(x.clone()).unbox() == Some(1) {
            out = push_parts(out, x);
        }
    }
    build(out)
}
/// `toArray t`.
fn to_array_obj(t: &PArr) -> LArray<Obj> {
    LArray::from_vec(elems(t))
}
/// `append t₁ t₂`.
fn append_obj(t1: PArr, t2: &PArr) -> PArr {
    if t1.size().is_zero() {
        return t2.clone();
    }
    let mut p = parts(t1);
    for x in elems(t2) {
        p = push_parts(p, x);
    }
    build(p)
}
/// `findSome? t f`: the first `some` in order.
#[lean_obj::lean_export("Lean.PersistentArray.findSome?", erased = [0, 1], red_arg(x2, x3))]
pub fn find_some_q(t: PArr, f: Obj) -> LOption<Obj> {
    find_some::<false>(&t, Closure::from_obj(f))
}
fn find_some<const BACK: bool>(t: &PArr, f: Closure) -> LOption<Obj> {
    let r = find_map::<BACK, _, _>(t, &mut |x| {
        let r = LOption::<Obj>::from_obj(f.apply1(x.clone()));
        r.get().is_some().then_some(r)
    });
    r.unwrap_or_else(LOption::none)
}
/// `findSomeRev? t f`: the first `some` from the end.
#[lean_obj::lean_export("Lean.PersistentArray.findSomeRev?", erased = [0, 1], red_arg(x2, x3))]
pub fn find_some_rev_q(t: PArr, f: Obj) -> LOption<Obj> {
    find_some::<true>(&t, Closure::from_obj(f))
}
/// `toList t`.
fn to_list_obj(t: &PArr) -> List<Obj> {
    elems(t)
        .into_iter()
        .rev()
        .fold(List::nil(), |l, x| List::cons(x, l))
}
/// `any a p`: in order, stopping at the first `true`.
#[lean_obj::lean_export("Lean.PersistentArray.any", erased = [0], boxed, red_arg(x1, x2))]
pub fn any(a: PArr, p: Obj) -> bool {
    has(&a, p, 1)
}
/// Whether `p` says `answer` of an element, in order, up to the first.
fn has(a: &PArr, p: Obj, answer: usize) -> bool {
    let p = Closure::from_obj(p);
    let mut is = |x: &Obj| (p.apply1(x.clone()).unbox() == Some(answer)).then_some(());
    find_map::<false, _, _>(a, &mut is).is_some()
}
/// `all a p`: `!any a fun v => !p v`.
#[lean_obj::lean_export("Lean.PersistentArray.all", erased = [0], boxed, red_arg(x1, x2), red_arg_boxed)]
pub fn all(a: PArr, p: Obj) -> bool {
    !has(&a, p, 0)
}

fn map_node(f: &mut dyn FnMut(&Obj) -> Obj, n: &Obj) -> Obj {
    let (is_node, a) = node_of(n);
    if is_node {
        mk_node(LArray::from_vec(a.iter().map(|c| map_node(f, c)).collect()))
    } else {
        mk_leaf(LArray::from_vec(a.iter().map(f).collect()))
    }
}
/// `map f t`: the root, then the tail.
#[lean_obj::lean_export("Lean.PersistentArray.map", erased = [0, 1], red_arg(x2, x3))]
pub fn map(f: Obj, t: PArr) -> PArr {
    let f = Closure::from_obj(f);
    map_with(t, |x: &Obj| f.apply1(x.clone()))
}
/// [`map`] of a function that isn't a program's.
pub fn map_with<T: Value, U: Value>(
    t: PersistentArray<T>,
    mut f: impl FnMut(&T) -> U,
) -> PersistentArray<U> {
    let f: &mut dyn FnMut(&Obj) -> Obj = &mut |x| f(T::cast_ref(x)).into_obj();
    let mut p = parts(lean_obj::retype(t));
    p.root = map_node(f, &p.root);
    p.tail = LArray::from_vec(p.tail.iter().map(f).collect());
    lean_obj::retype(build(p))
}

/// Whether `t` has its elements where `push` puts them, one after the other. Then `size` says how many there are, `t[i]!` is the one that `for`
/// comes to after `i` others, and both stay so when another one is pushed or one is popped.
pub fn is_as_pushed<T: Value>(t: &PersistentArray<T>) -> bool {
    /// `n` elements below `x`, a node whose children have room for `2^shift` each, or a leaf: all but the last are full.
    fn is_full(x: &Obj, shift: usize, n: usize) -> bool {
        let (is_node, xs) = node_of(x);
        let Some(below) = shift.checked_sub(INIT_SHIFT) else {
            return !is_node && shift == 0 && xs.len() == n;
        };
        let room = 1 << shift;
        let is_full = |(i, x)| is_full(x, below, room.min(n - i * room));
        is_node && xs.len() == n.div_ceil(room) && xs.iter().enumerate().all(is_full)
    }
    let t: &PArr = lean_obj::retype_ref(t);
    let (tail, shift) = (t.tail().len(), t.shift());
    t.tail_off().to_small().is_some_and(|below| {
        tail < BRANCHING
            && below.is_multiple_of(BRANCHING)
            && *t.size() == Nat::small(below).add(&Nat::small(tail))
            && (INIT_SHIFT..usize::BITS as usize).contains(&shift)
            && is_full(t.root().as_obj(), shift, below)
    })
}

// ----- Loops in a monad -----
//
// They go through the tree as Lean's do, with a loop of `Array`'s at each level: a `Monad` need not keep a law, and one that
// counts its `bind`s tells a loop within a loop from a loop over all elements (spec 002 FR36).

/// What the loop over a level calls, and what it goes through: `f` itself for a leaf's elements, `aux` with `f` for a
/// node's children.
fn level(
    inst: &Monad<Obj>,
    f: &Obj,
    n: &Obj,
    arity: usize,
    aux: impl Fn(&Monad<Obj>, &Obj, Vec<Obj>) -> Obj + Send + Sync + 'static,
) -> (Obj, LArray<Obj>) {
    let (is_node, xs) = node_of(n);
    if !is_node {
        return (f.clone(), xs.clone());
    }
    let caps = [inst.as_obj().clone(), f.clone()];
    let f = Closure::from_fn_with(caps, arity, move |c, args| {
        aux(Monad::cast_ref(&c[0]), &c[1], args)
    });
    (f.into_obj(), xs.clone())
}

/// `foldlMAux f n b`; at `n`'s own level from element or child `start` on.
fn foldl_node(inst: &Monad<Obj>, f: &Obj, n: &Obj, start: &Nat, b: Obj) -> Obj {
    let (f, xs) = level(inst, f, n, 2, |inst, f, mut a| {
        let b = a[0].take();
        foldl_node(inst, f, &a[1], &nat(0), b)
    });
    foldl_array(inst, f, b, &xs, start)
}

/// `xs.foldlM f b start`
fn foldl_array(inst: &Monad<Obj>, f: Obj, b: Obj, xs: &LArray<Obj>, start: &Nat) -> Obj {
    array_foldl_m(inst.clone(), f, b, xs.clone(), start, &nat(xs.len()))
}

/// `foldlFromMAux f n i shift b`: from element `i` of a node of height `shift`.
fn foldl_from(inst: &Monad<Obj>, f: &Obj, n: &Obj, i: usize, shift: usize, b: Obj) -> Obj {
    let (is_node, cs) = node_of(n);
    if !is_node {
        return foldl_node(inst, f, n, &nat(i), b);
    }
    let j = shr(i, shift);
    let c = match cs.get(j) {
        Some(c) => c.clone(),
        None => out_of_bounds(&Inhabited::<Obj>::mk(default_node())),
    };
    let below = shift.wrapping_sub(INIT_SHIFT);
    let x = foldl_from(inst, f, &c, mod2_shift(i, shift), below, b);
    let next = nat(j).add(&nat(1)).into_obj();
    let caps = vec![inst.as_obj().clone(), f.clone(), n.clone(), next];
    Dict::new(inst).bind_with(x, caps, |c, b| {
        foldl_node(
            Monad::cast_ref(&c[0]),
            &c[1],
            &c[2],
            Nat::cast_ref(&c[3]),
            b,
        )
    })
}

/// `foldlM t f init start`.
#[lean_obj::lean_export("Lean.PersistentArray.foldlM", erased = [0, 1, 3], boxed, red_arg(x2, x4, x5, x6, x7 borrowed), red_arg_boxed)]
pub fn foldl_m(inst: Monad<Obj>, t: PArr, f: Obj, init: Obj, start: &Nat) -> Obj {
    if !start.is_zero() && start >= t.tail_off() {
        return foldl_array(&inst, f, init, t.tail(), &start.sub(t.tail_off()));
    }
    let root = t.root().as_obj();
    let x = match start.is_zero() {
        true => foldl_node(&inst, &f, root, &nat(0), init),
        false => foldl_from(&inst, &f, root, start.low_u64() as usize, t.shift(), init),
    };
    let caps = vec![inst.as_obj().clone(), f, t.tail().clone().into_obj()];
    Dict::new(&inst).bind_with(x, caps, |c, b| {
        let f = c[1].take();
        let (inst, tail) = (Monad::cast_ref(&c[0]), LArray::cast_ref(&c[2]));
        foldl_array(inst, f, b, tail, &nat(0))
    })
}

/// `fun _ => f`: `forM`'s loops are `foldlM`'s over nothing.
fn over_nothing(f: Obj) -> Obj {
    let f = Closure::from_fn_with([f], 2, |c, mut a| {
        Closure::from_obj(c[0].take()).into_apply1(a[1].take())
    });
    f.into_obj()
}

/// `forM t f start`: from 0 on `forMAux f t.root *> t.tail.forM f` (`forMFrom0`).
#[lean_obj::lean_export("Lean.PersistentArray.forM", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5 borrowed), red_arg_boxed)]
pub fn for_m(inst: Monad<Obj>, t: PArr, f: Obj, start: &Nat) -> Obj {
    let f = over_nothing(f);
    if !start.is_zero() {
        return foldl_m(inst, t, f, Obj::boxed(0), start);
    }
    let x = foldl_node(&inst, &f, t.root().as_obj(), start, Obj::boxed(0));
    let caps = vec![inst.as_obj().clone(), f, t.tail().clone().into_obj()];
    Dict::new(&inst).seq_right(x, caps, |c| {
        let (inst, tail) = (Monad::cast_ref(&c[0]), LArray::cast_ref(&c[2]));
        foldl_array(inst, c[1].clone(), Obj::boxed(0), tail, &nat(0))
    })
}

// ----- Statistics and construction -----

fn collect_stats_obj(n: &Obj, s: Stats, d: &Nat) -> Stats {
    let one = nat(1);
    let max = if d >= s.depth() {
        d.clone()
    } else {
        s.depth().clone()
    };
    let s = Stats::mk(s.num_nodes().add(&one), max, s.tail_size().clone());
    let (is_node, a) = node_of(n);
    if !is_node {
        return s;
    }
    let d1 = d.add(&one);
    a.iter().fold(s, |s, c| collect_stats_obj(c, s, &d1))
}
/// `collectStats n s d`.
#[lean_obj::lean_export("Lean.PersistentArray.collectStats", erased = [0], boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed)]
pub fn collect_stats(n: &PNode, s: Stats, d: Nat) -> Stats {
    collect_stats_obj(n.as_obj(), s, &d)
}
/// `stats r`.
#[lean_obj::lean_export("Lean.PersistentArray.stats", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn stats(r: &PArr) -> Stats {
    collect_stats_obj(
        r.root().as_obj(),
        Stats::mk(nat(0), nat(0), nat(r.tail().len())),
        &nat(0),
    )
}
/// `Stats.toString s`.
#[lean_obj::lean_export("Lean.PersistentArray.Stats.toString")]
pub fn stats_to_string(s: Stats) -> LString {
    LString::new(&format!(
        "{{nodes := {}, depth := {}, tail size := {}}}",
        s.num_nodes(),
        s.depth(),
        s.tail_size()
    ))
}
/// `mkPersistentArray n v`: `v` pushed `n` times.
#[lean_obj::lean_export("Lean.mkPersistentArray", erased = [0], red_arg(x1, x2))]
pub fn mk_persistent_array(n: Nat, v: Obj) -> Obj {
    let mut p = parts(empty());
    for () in n.cut().times() {
        p = push_parts(p, v.clone());
    }
    build(p).into_obj()
}
/// `mkPArray n v`.
#[lean_obj::lean_export("Lean.mkPArray", erased = [0], red_arg(x1, x2))]
pub fn mk_p_array(n: Nat, v: Obj) -> Obj {
    mk_persistent_array(n, v)
}
/// `List.toPArray' xs`.
#[lean_obj::lean_export("Lean.List.toPArray'", erased = [0], red_arg(x1))]
pub fn list_to_p_array(xs: List<Obj>) -> PArr {
    let mut p = parts(empty());
    for x in xs.iter() {
        p = push_parts(p, x.clone());
    }
    build(p)
}
/// `Array.toPArray' xs`.
#[lean_obj::lean_export("Lean.Array.toPArray'", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn array_to_p_array(xs: &LArray<Obj>) -> PArr {
    let mut p = parts(empty());
    for x in xs.iter() {
        p = push_parts(p, x.clone());
    }
    build(p)
}

/// `foldrMAux f n b`
fn foldr_node(inst: &Monad<Obj>, f: &Obj, n: &Obj, b: Obj) -> Obj {
    let (f, xs) = level(inst, f, n, 2, |inst, f, mut a| {
        let b = a[1].take();
        foldr_node(inst, f, &a[0], b)
    });
    array_foldr_m(inst.clone(), f, b, xs)
}

/// `foldrM t f init`: the tail from its end, then the root.
#[lean_obj::lean_export("Lean.PersistentArray.foldrM", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn foldr_m(inst: Monad<Obj>, t: PArr, f: Obj, init: Obj) -> Obj {
    let x = array_foldr_m(inst.clone(), f.clone(), init, t.tail().clone());
    let caps = vec![inst.as_obj().clone(), f, t.root().as_obj().clone()];
    Dict::new(&inst).bind_with(x, caps, |c, b| {
        foldr_node(Monad::cast_ref(&c[0]), &c[1], &c[2], b)
    })
}

/// `anyMAux p n`
fn any_node(inst: &Monad<Obj>, p: &Obj, n: &Obj) -> Obj {
    let (p, xs) = level(inst, p, n, 1, |inst, p, a| any_node(inst, p, &a[0]));
    array_any_m(inst.clone(), p, xs)
}

/// `anyM t p`: `anyMAux p t.root <||> t.tail.anyM p`.
#[lean_obj::lean_export("Lean.PersistentArray.anyM", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn any_m(inst: Monad<Obj>, t: PArr, p: Obj) -> Obj {
    let x = any_node(&inst, &p, t.root().as_obj());
    let caps = vec![inst.as_obj().clone(), p, t.tail().clone().into_obj()];
    Dict::new(&inst).bind_with(x, caps, |c, b| match b.unbox() {
        Some(1) => Dict::of(&c[0]).pure(b),
        _ => array_any_m(
            Monad::from_obj(c[0].take()),
            c[1].take(),
            LArray::from_obj(c[2].take()),
        ),
    })
}

/// `x`, and `rest` where that gives `none`: `match (← x) with | none => rest | some b => pure (some b)`.
fn or_else(
    inst: &Monad<Obj>,
    x: Obj,
    (f, xs): (Obj, Obj),
    rest: impl Fn(&Monad<Obj>, &Obj, &Obj) -> Obj + Send + Sync + 'static,
) -> Obj {
    let caps = vec![inst.as_obj().clone(), f, xs];
    Dict::new(inst).bind_with(x, caps, move |c, o| {
        if LOption::<Obj>::cast_ref(&o).get().is_some() {
            return Dict::of(&c[0]).pure(o);
        }
        rest(Monad::cast_ref(&c[0]), &c[1], &c[2])
    })
}

/// `findSomeMAux f n`
fn find_some_node(inst: &Monad<Obj>, f: &Obj, n: &Obj) -> Obj {
    let (f, xs) = level(inst, f, n, 1, |inst, f, a| find_some_node(inst, f, &a[0]));
    array_find_some_m_q(inst.clone(), f, xs)
}

/// `findSomeM? t f`: the root, then the tail.
#[lean_obj::lean_export("Lean.PersistentArray.findSomeM?", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn find_some_m_q(inst: Monad<Obj>, t: PArr, f: Obj) -> Obj {
    let x = find_some_node(&inst, &f, t.root().as_obj());
    let tail = t.tail().clone().into_obj();
    or_else(&inst, x, (f, tail), |inst, f, tail| {
        array_find_some_m_q(inst.clone(), f.clone(), LArray::from_obj(tail.clone()))
    })
}

/// `findSomeRevMAux f n`
fn find_some_rev_node(inst: &Monad<Obj>, f: &Obj, n: &Obj) -> Obj {
    let (f, xs) = level(inst, f, n, 1, |inst, f, a| {
        find_some_rev_node(inst, f, &a[0])
    });
    array_find_some_rev_m_q(inst.clone(), f, xs)
}

/// `findSomeRevM? t f`: the tail from its end, then the root.
#[lean_obj::lean_export("Lean.PersistentArray.findSomeRevM?", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn find_some_rev_m_q(inst: Monad<Obj>, t: PArr, f: Obj) -> Obj {
    let x = array_find_some_rev_m_q(inst.clone(), f.clone(), t.tail().clone());
    let root = t.root().as_obj().clone();
    or_else(&inst, x, (f, root), find_some_rev_node)
}

/// `for x in xs do match (← f x b) with | r@(.done _) => return r | .yield b' => b := b'`, then `return .yield b`; if not
/// `STEP`, `return` what's in the step (`forIn`'s own loop over the tail). A program's monad sees each state of the loop: what
/// is returned from inside it, if anything, and the `b` of that round.
fn for_in_array<const STEP: bool>(inst: &Monad<Obj>, f: Obj, xs: LArray<Obj>, b: Obj) -> Obj {
    let state = |r: LOption<Obj>, b: Obj| Prod::<Obj, Obj>::new(r.into_obj(), b).into_obj();
    let body = Closure::from_fn_with([inst.as_obj().clone(), f], 3, move |c, mut a| {
        let (x, s) = (a[0].take(), Prod::<Obj, Obj>::from_obj(a[2].take()));
        let b = s.into_pair().1;
        let r = Closure::from_obj(c[1].take()).into_apply2(x, b.clone());
        Dict::of(&c[0]).bind_with(r, vec![c[0].clone(), b], move |c, r| {
            let step = match for_in_step(r) {
                (true, value) => {
                    let r = if STEP {
                        ForInStep::done(value).into_obj()
                    } else {
                        value
                    };
                    ForInStep::done(state(LOption::some(r), c[1].take()))
                }
                (false, b) => ForInStep::r#yield(state(LOption::none(), b)),
            };
            Dict::of(&c[0]).pure(step.into_obj())
        })
    });
    let first = state(LOption::none(), b);
    let x = array_for_in_prime_unsafe(inst.clone(), xs, first, body.into_obj());
    Dict::new(inst).bind_with(x, vec![inst.as_obj().clone()], |c, s| {
        let (r, b) = Prod::<Obj, Obj>::from_obj(s).into_pair();
        let r = LOption::<Obj>::from_obj(r).get().cloned();
        let through = || {
            if STEP {
                ForInStep::r#yield(b).into_obj()
            } else {
                b
            }
        };
        Dict::of(&c[0]).pure(r.unwrap_or_else(through))
    })
}

/// `forInAux f n b`
fn for_in_node(inst: &Monad<Obj>, f: &Obj, n: &Obj, b: Obj) -> Obj {
    let (f, xs) = level(inst, f, n, 2, |inst, f, mut a| {
        let b = a[1].take();
        for_in_node(inst, f, &a[0], b)
    });
    for_in_array::<true>(inst, f, xs, b)
}

/// `PersistentArray.forIn t init f`: the root, then the tail, until a `.done`.
#[lean_obj::lean_export("Lean.PersistentArray.forIn", erased = [0, 1, 3], boxed, red_arg(x2, x4 borrowed, x5, x6), red_arg_boxed)]
pub fn for_in(inst: Monad<Obj>, t: &PArr, init: Obj, f: Obj) -> Obj {
    let x = for_in_node(&inst, &f, t.root().as_obj(), init);
    let caps = vec![inst.as_obj().clone(), f, t.tail().clone().into_obj()];
    Dict::new(&inst).bind_with(x, caps, |c, step| match for_in_step(step) {
        (true, b) => Dict::of(&c[0]).pure(b),
        (false, b) => {
            let (f, tail) = (c[1].take(), LArray::from_obj(c[2].take()));
            for_in_array::<false>(Monad::cast_ref(&c[0]), f, tail, b)
        }
    })
}

/// `mapMAux f n`: `node <$> cs.mapM (mapMAux f)`, `leaf <$> vs.mapM f`.
fn map_node_m(inst: &Monad<Obj>, f: &Obj, n: &Obj) -> Obj {
    let (f, xs) = level(inst, f, n, 1, |inst, f, a| map_node_m(inst, f, &a[0]));
    let ys = array_map_m_unsafe(inst.clone(), f, xs);
    let d = Dict::new(inst);
    match node_of(n).0 {
        true => d.map(|cs| mk_node(LArray::from_obj(cs)), ys),
        false => d.map(|vs| mk_leaf(LArray::from_obj(vs)), ys),
    }
}

/// `mapM f t`: the root, then the tail.
#[lean_obj::lean_export("Lean.PersistentArray.mapM", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn map_m(inst: Monad<Obj>, f: Obj, t: PArr) -> Obj {
    let x = map_node_m(&inst, &f, t.root().as_obj());
    let caps = vec![inst.as_obj().clone(), f, t.into_obj()];
    Dict::new(&inst).bind_with(x, caps, |c, root| {
        let (inst, f, t) = (Monad::from_obj(c[0].clone()), c[1].take(), c[2].take());
        let x = array_map_m_unsafe(inst, f, PArr::cast_ref(&t).tail().clone());
        let caps = vec![c[0].clone(), t, root];
        Dict::of(&c[0]).bind_with(x, caps, |c, tail| {
            let mut p = parts(PArr::from_obj(c[1].take()));
            p.root = c[2].take();
            p.tail = LArray::from_obj(tail);
            Dict::of(&c[0]).pure(build(p).into_obj())
        })
    })
}

// ----- The `…Aux` helpers on a node (src/Lean/Data/PersistentArray.lean) -----
//
// Lean exports `anyM`, `forIn`, `forM`, `foldlM`, `mapM`, ... for inlining, so compiled code that
// inlines one calls its helper by name (refscan's inline rule, spec 040).

/// `anyMAux p n`.
#[lean_obj::lean_export("Lean.PersistentArray.anyMAux", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn any_m_aux(inst: Monad<Obj>, p: Obj, n: PNode) -> Obj {
    any_node(&inst, &p, n.as_obj())
}

/// `findSomeMAux f n`.
#[lean_obj::lean_export("Lean.PersistentArray.findSomeMAux", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn find_some_m_aux(inst: Monad<Obj>, f: Obj, n: PNode) -> Obj {
    find_some_node(&inst, &f, n.as_obj())
}

/// `findSomeRevMAux f n`.
#[lean_obj::lean_export("Lean.PersistentArray.findSomeRevMAux", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn find_some_rev_m_aux(inst: Monad<Obj>, f: Obj, n: PNode) -> Obj {
    find_some_rev_node(&inst, &f, n.as_obj())
}

/// `forInAux f n b`.
#[lean_obj::lean_export("Lean.PersistentArray.forInAux", erased = [0, 1, 2], boxed, red_arg(x3, x5, x6 borrowed, x7), red_arg_boxed)]
pub fn for_in_aux(inst: Monad<Obj>, _inh: &Inhabited<Obj>, f: Obj, n: &PNode, b: Obj) -> Obj {
    for_in_node(&inst, &f, n.as_obj(), b)
}

/// `forMFrom0 t f`.
#[lean_obj::lean_export("Lean.PersistentArray.forMFrom0", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn for_m_from0(inst: Monad<Obj>, t: PArr, f: Obj) -> Obj {
    for_m(inst, t, f, &nat(0))
}

/// `forMFrom0`'s `_lam_0`: `fun x y => f y`, the element action in the form its `Array.forM`
/// takes.
#[lean_obj::lean_export("Lean.PersistentArray.forMFrom0._redArg._lam_0")]
pub fn for_m_from0_lam_0(f: Obj, _x: Obj, y: Obj) -> Obj {
    Closure::from_obj(f).into_apply1(y)
}

/// `forFromMAux f n i shift`.
#[lean_obj::lean_export("_private.Lean.Data.PersistentArray.0.Lean.PersistentArray.forFromMAux", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6), red_arg_boxed)]
pub fn for_from_m_aux(inst: Monad<Obj>, f: Obj, n: PNode, i: usize, shift: usize) -> Obj {
    let f = over_nothing(f);
    foldl_from(&inst, &f, n.as_obj(), i, shift, Obj::boxed(0))
}

/// `foldlMAux f n b`.
#[lean_obj::lean_export("_private.Lean.Data.PersistentArray.0.Lean.PersistentArray.foldlMAux", erased = [0, 1, 3], red_arg(x2, x4, x5, x6))]
pub fn foldl_m_aux(inst: Monad<Obj>, f: Obj, n: PNode, b: Obj) -> Obj {
    foldl_node(&inst, &f, n.as_obj(), &nat(0), b)
}

/// `foldlFromMAux f n i shift b`.
#[lean_obj::lean_export("_private.Lean.Data.PersistentArray.0.Lean.PersistentArray.foldlFromMAux", erased = [0, 1, 3], boxed, red_arg(x2, x4, x5, x6, x7, x8), red_arg_boxed)]
pub fn foldl_from_m_aux(inst: Monad<Obj>, f: Obj, n: PNode, i: usize, shift: usize, b: Obj) -> Obj {
    foldl_from(&inst, &f, n.as_obj(), i, shift, b)
}

/// `mapMAux f n`.
#[lean_obj::lean_export("Lean.PersistentArray.mapMAux", erased = [0, 1, 3], red_arg(x2, x4, x5))]
pub fn map_m_aux(inst: Monad<Obj>, f: Obj, n: PNode) -> Obj {
    map_node_m(&inst, &f, n.as_obj())
}

lean_obj::import! {
    pap fn stats_to_string_pap() -> Closure = "l_Lean_PersistentArray_Stats_toString" / 1;
}

/// `instance : ToString Stats := ⟨Stats.toString⟩` (src/Lean/Data/PersistentArray.lean).
#[lean_obj::lean_export(
    "Lean.PersistentArray.instToStringStats",
    module = "Lean.Data.PersistentArray"
)]
pub fn inst_to_string_stats() -> Obj {
    stats_to_string_pap().into_obj()
}

// spec 016: the ports over any view of the elements (`<T0: Value>`),
// so callers holding typed arrays call them directly; the implementations above work on `Obj`, the
// same objects (`lean_obj::retype` is no runtime work), and the export glue instantiates `Obj`.
// `empty` keeps `PersistentArray<Obj>`: generic in its result only, the glue could not infer it.

/// `PersistentArray.get!` ([`get_bang_obj`]).
#[lean_obj::lean_export("Lean.PersistentArray.get!", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed, types(x1 = "&lean_types::init::prelude::Inhabited<lean_obj::Obj>", x2 = "&lean_types::lean::data::persistent_array::PersistentArray<lean_obj::Obj>"))]
pub fn get_bang<T: Value>(inst: &Inhabited<T>, t: &PersistentArray<T>, i: &Nat) -> T {
    lean_obj::retype(get_bang_obj(
        lean_obj::retype_ref(inst),
        lean_obj::retype_ref(t),
        i,
    ))
}

/// `t[i]!` in Lean code: [`get_bang`] within the bound, `outOfBounds` past it.
pub fn get_elem_bang<T: Value>(inst: &Inhabited<T>, t: &PersistentArray<T>, i: &Nat) -> T {
    use lean_types::init::prelude::InhabitedApi as _;
    use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
    if i < t.size() {
        get_bang(inst, t, i)
    } else {
        crate::data::panic::out_of_bounds(inst.default().clone())
    }
}

/// `PersistentArray.set` ([`set_obj`]).
#[lean_obj::lean_export("Lean.PersistentArray.set", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed, types(x1 = "lean_types::lean::data::persistent_array::PersistentArray<lean_obj::Obj>", x3 = "lean_obj::Obj"))]
pub fn set<T: Value>(t: PersistentArray<T>, i: &Nat, a: T) -> PersistentArray<T> {
    lean_obj::retype(set_obj(lean_obj::retype(t), i, a.into_obj()))
}

/// `PersistentArray.modify`: the element where `i` is changed by `f`, taken out first; nothing where it has no place. By `tailOff` and `shift` alone, as
/// Lean's: `size` isn't asked.
pub fn modify<T: Value>(
    t: PersistentArray<T>,
    i: &Nat,
    f: impl FnOnce(T) -> T,
) -> PersistentArray<T> {
    fn at(n: Obj, i: usize, shift: usize, f: impl FnOnce(Obj) -> Obj) -> Obj {
        // (from the root to the leaf in a loop's stead: `f` is called once, so each step hands it on)
        if node_of(&n).0 {
            let (j, i) = (shr(i, shift), mod2_shift(i, shift));
            let below: Box<dyn FnOnce(Obj) -> Obj + '_> =
                Box::new(|c| at(c, i, shift.wrapping_sub(INIT_SHIFT), f));
            mk_node(with_element(take_array(n), j, below))
        } else {
            mk_leaf(with_element(take_array(n), i, f))
        }
    }
    let f = |x: Obj| f(T::from_obj(x)).into_obj();
    let mut p = parts(lean_obj::retype(t));
    if i >= &p.tail_off {
        let j = i.sub(&p.tail_off).cut();
        p.tail = with_element(p.tail, j, f);
    } else {
        p.root = at(p.root, i.low_u64() as usize, p.shift, f);
    }
    lean_obj::retype(build(p))
}

/// `t[i]?`: `none` from `size` on, whatever is there; below it what [`get_bang`] gives.
pub fn get_elem_q<T: Value>(
    t: &PersistentArray<T>,
    i: &Nat,
    default: impl FnOnce() -> T,
) -> Option<T> {
    use lean_types::lean::data::persistent_array::PersistentArrayApi as _;
    (i < t.size()).then(|| crate::data::panic::persistent_elem(t, i, default))
}

/// `PersistentArray.push` ([`push_obj`]).
#[lean_obj::lean_export("Lean.PersistentArray.push", erased = [0], red_arg(x1, x2), types(x1 = "lean_types::lean::data::persistent_array::PersistentArray<lean_obj::Obj>", x2 = "lean_obj::Obj"))]
pub fn push<T: Value>(t: PersistentArray<T>, a: T) -> PersistentArray<T> {
    lean_obj::retype(push_obj(lean_obj::retype(t), a.into_obj()))
}

/// `PersistentArray.rightpad n a t` (new in Lean v4.37): `t` with copies of `a` pushed until it
/// has at least `n` elements (`t` itself when it has).
pub fn rightpad<T: Value>(n: &Nat, a: T, t: PersistentArray<T>) -> PersistentArray<T> {
    let mut k = n.sub(t.size());
    let mut t = t;
    while !k.is_zero() {
        t = push(t, a.clone());
        k = k.sub(&nat(1));
    }
    t
}

/// `PersistentArray.toArray` ([`to_array_obj`]).
#[lean_obj::lean_export("Lean.PersistentArray.toArray", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed, types(x1 = "&lean_types::lean::data::persistent_array::PersistentArray<lean_obj::Obj>"))]
pub fn to_array<T: Value>(t: &PersistentArray<T>) -> LArray<T> {
    lean_obj::retype(to_array_obj(lean_obj::retype_ref(t)))
}

/// `PersistentArray.append` ([`append_obj`]).
#[lean_obj::lean_export("Lean.PersistentArray.append", erased = [0], boxed, red_arg(x1, x2 borrowed), red_arg_boxed, types(x1 = "lean_types::lean::data::persistent_array::PersistentArray<lean_obj::Obj>", x2 = "&lean_types::lean::data::persistent_array::PersistentArray<lean_obj::Obj>"))]
pub fn append<T: Value>(t1: PersistentArray<T>, t2: &PersistentArray<T>) -> PersistentArray<T> {
    lean_obj::retype(append_obj(lean_obj::retype(t1), lean_obj::retype_ref(t2)))
}

/// `PersistentArray.toList` ([`to_list_obj`]).
#[lean_obj::lean_export("Lean.PersistentArray.toList", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed, types(x1 = "&lean_types::lean::data::persistent_array::PersistentArray<lean_obj::Obj>"))]
pub fn to_list<T: Value>(t: &PersistentArray<T>) -> List<T> {
    lean_obj::retype(to_list_obj(lean_obj::retype_ref(t)))
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "persistent_array/derived.rs"]
pub mod derived;
