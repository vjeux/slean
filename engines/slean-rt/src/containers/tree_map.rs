//! `Std.TreeMap`/`Std.DTreeMap` (Std/Data/DTreeMap/Internal/{Def,Balancing,Operations}.lean):
//! weight-balanced trees. `TreeMap`, `DTreeMap` and their well-formedness wrappers have one field
//! each, so a map is its `Impl` tree: `inner size k v l r` is constructor 0 with five object
//! fields (the size a `Nat`), `leaf` is the scalar 1. The order is a parameter of the type, not
//! data: every operation takes the map's comparison (`Name.quickCmp` for `NameMap`, see
//! [`crate::containers::name`]).
//!
//! The operations are Lean's `!` ones (`insert!`, `erase!`, `balanceL!`, ...), equal to the others
//! on balanced trees and defined on every tree. They assume nothing a tree does not promise: a
//! `Std.DTreeMap.Raw` made by hand may be in any order and unbalanced, its sizes any numbers, and
//! `native_decide` runs these functions on it (spec 002 FR36).

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use std::cmp::Ordering;

/// `delta` and `ratio` of the balancing invariant (Def.lean).
const DELTA: usize = 3;
const RATIO: usize = 2;

fn times(k: usize, n: &Nat) -> Nat {
    n.mul(&Nat::small(k))
}

/// `1 + n` and `1 + n + m`.
fn succ(n: &Nat) -> Nat {
    n.add(&Nat::small(1))
}
fn succ_sum(n: &Nat, m: &Nat) -> Nat {
    succ(&n.add(m))
}

fn leaf() -> Obj {
    Obj::boxed(1)
}

/// `isEmpty`: whether `t` is `leaf`, the scalar 1. Any other scalar is not a tree: compiled code reads its tag as an
/// `inner` node's, so a map built by hand as `box(0)` must fail here too, not pass as empty
/// (spec 002 FR21).
pub(crate) fn is_leaf(t: &Obj) -> bool {
    match t.unbox() {
        Some(1) => true,
        Some(n) => panic!("Std.TreeMap: box({n}) is not a tree (the empty tree is box(1))"),
        None => false,
    }
}

/// An inner node's fields, borrowed.
fn node(t: &Obj) -> (&Nat, &Obj, &Obj, &Obj, &Obj) {
    let c = t
        .ctor_of(0, 5, 0)
        .unwrap_or_else(|| panic!("Std.TreeMap: not a tree node: {t:?}"));
    let size = Nat::cast_ref(c.field(0));
    (size, c.field(1), c.field(2), c.field(3), c.field(4))
}

/// `Impl.size`: the root's size field.
fn size(t: &Obj) -> Nat {
    if is_leaf(t) {
        Nat::small(0)
    } else {
        node(t).0.clone()
    }
}

/// `Impl.inner sz k v l r`, reusing `cell` (an exclusive node whose fields were taken) when
/// there is one: Lean's reset/reuse of the node it destructured.
fn mk(cell: &mut Option<Obj>, sz: Nat, k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    let fields = [sz.into_obj(), k, v, l, r];
    match cell.take() {
        Some(mut c) => {
            {
                let mut m = c.make_mut().expect("a tree node");
                for (i, f) in fields.into_iter().enumerate() {
                    m.set(i, f);
                }
            }
            c
        }
        None => Obj::new_ctor(0, fields, 0).finish(),
    }
}

fn inner(sz: Nat, k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    mk(&mut None, sz, k, v, l, r)
}

fn singleton(k: Obj, v: Obj) -> Obj {
    inner(Nat::small(1), k, v, leaf(), leaf())
}

/// `panic! "<f> input was not balanced"` at `line:col` of Balancing.lean: the message and `leaf`,
/// the default tree.
#[cold]
fn not_balanced(f: &str, line: u32, col: u32) -> Obj {
    let at = "Std.Data.DTreeMap.Internal.Balancing";
    let msg = format!(
        "PANIC at Std.DTreeMap.Internal.Impl.{f} {at}:{line}:{col}: {f} input was not balanced"
    );
    lean_obj::lean_h::panic_fn_borrowed(&leaf(), LString::new(&msg))
}

/// An inner node taken apart: its cell (exclusive, for reuse) and its fields.
struct Taken {
    cell: Option<Obj>,
    size: Nat,
    k: Obj,
    v: Obj,
    l: Obj,
    r: Obj,
}

fn take(mut t: Obj) -> Taken {
    let size = size(&t);
    let (k, v, l, r) = {
        let mut c = t.make_mut().expect("a tree node");
        (c.take(1), c.take(2), c.take(3), c.take(4))
    };
    Taken {
        cell: Some(t),
        size,
        k,
        v,
        l,
        r,
    }
}

/// `balanceL! k v l r`: rebalances after the left subtree grew by one or the right one shrank by one.
fn balance_l(cell: &mut Option<Obj>, k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    if is_leaf(&r) {
        if is_leaf(&l) {
            return mk(cell, Nat::small(1), k, v, leaf(), leaf());
        }
        let (_, _, _, ll, lr) = node(&l);
        return match (is_leaf(ll), is_leaf(lr)) {
            (true, true) => mk(cell, Nat::small(2), k, v, l, leaf()),
            (true, false) => {
                let l = take(l);
                let lr = take(l.r);
                let (left, right) = (singleton(l.k, l.v), singleton(k, v));
                mk(cell, Nat::small(3), lr.k, lr.v, left, right)
            }
            (false, true) => {
                let l = take(l);
                mk(cell, Nat::small(3), l.k, l.v, l.l, singleton(k, v))
            }
            (false, false) => {
                let l = take(l);
                let right = inner(succ(&size(&l.r)), k, v, l.r, leaf());
                mk(cell, succ(&l.size), l.k, l.v, l.l, right)
            }
        };
    }
    let rs = size(&r);
    if is_leaf(&l) {
        return mk(cell, succ(&rs), k, v, l, r);
    }
    let (ls, _, _, ll, lr) = node(&l);
    let sz = succ_sum(ls, &rs);
    if *ls <= times(DELTA, &rs) {
        return mk(cell, sz, k, v, l, r);
    }
    if is_leaf(ll) {
        return not_balanced("balanceL!", 183, 21);
    }
    if is_leaf(lr) {
        return not_balanced("balanceL!", 182, 35);
    }
    let l = take(l);
    let (lls, lrs) = (size(&l.l), size(&l.r));
    if lrs < times(RATIO, &lls) {
        let right = inner(succ_sum(&rs, &lrs), k, v, l.r, r);
        mk(cell, sz, l.k, l.v, l.l, right)
    } else {
        let lr = take(l.r);
        let left = inner(succ_sum(&lls, &size(&lr.l)), l.k, l.v, l.l, lr.l);
        let right = inner(succ_sum(&rs, &size(&lr.r)), k, v, lr.r, r);
        mk(cell, sz, lr.k, lr.v, left, right)
    }
}

/// `balanceR! k v l r`: rebalances after the right subtree grew by one or the left one shrank by one.
fn balance_r(cell: &mut Option<Obj>, k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    if is_leaf(&l) {
        if is_leaf(&r) {
            return mk(cell, Nat::small(1), k, v, leaf(), leaf());
        }
        let (_, _, _, rl, rr) = node(&r);
        return match (is_leaf(rl), is_leaf(rr)) {
            (true, true) => mk(cell, Nat::small(2), k, v, leaf(), r),
            (true, false) => {
                let r = take(r);
                mk(cell, Nat::small(3), r.k, r.v, singleton(k, v), r.r)
            }
            (false, true) => {
                let r = take(r);
                let rl = take(r.l);
                let (left, right) = (singleton(k, v), singleton(r.k, r.v));
                mk(cell, Nat::small(3), rl.k, rl.v, left, right)
            }
            (false, false) => {
                let r = take(r);
                let left = inner(succ(&size(&r.l)), k, v, leaf(), r.l);
                mk(cell, succ(&r.size), r.k, r.v, left, r.r)
            }
        };
    }
    let ls = size(&l);
    if is_leaf(&r) {
        return mk(cell, succ(&ls), k, v, l, r);
    }
    let (rs, _, _, rl, rr) = node(&r);
    let sz = succ_sum(&ls, rs);
    if *rs <= times(DELTA, &ls) {
        return mk(cell, sz, k, v, l, r);
    }
    if is_leaf(rl) {
        return not_balanced("balanceR!", 277, 21);
    }
    if is_leaf(rr) {
        return not_balanced("balanceR!", 276, 35);
    }
    let r = take(r);
    let (rls, rrs) = (size(&r.l), size(&r.r));
    if rls < times(RATIO, &rrs) {
        let left = inner(succ_sum(&ls, &rls), k, v, l, r.l);
        mk(cell, sz, r.k, r.v, left, r.r)
    } else {
        let rl = take(r.l);
        let left = inner(succ_sum(&ls, &size(&rl.l)), k, v, l, rl.l);
        let right = inner(succ_sum(&rrs, &size(&rl.r)), r.k, r.v, rl.r, r.r);
        mk(cell, sz, rl.k, rl.v, left, right)
    }
}

/// `alter! k f t` where `f` always gives a value: `v` is asked for it once, with the one that an equal key has, taken out
/// of the tree. The key becomes `k`.
fn insert_aux<K: Value>(
    cmp: &impl Fn(&K, &K) -> Ordering,
    k: Obj,
    v: impl FnOnce(Option<Obj>) -> Obj,
    t: Obj,
) -> Obj {
    if is_leaf(&t) {
        return singleton(k, v(None));
    }
    let ord = cmp(K::cast_ref(&k), K::cast_ref(node(&t).1));
    let mut t = take(t);
    match ord {
        Ordering::Less => {
            let l = insert_aux(cmp, k, v, t.l);
            balance_l(&mut t.cell, t.k, t.v, l, t.r)
        }
        Ordering::Greater => {
            let r = insert_aux(cmp, k, v, t.r);
            balance_r(&mut t.cell, t.k, t.v, t.l, r)
        }
        Ordering::Equal => mk(&mut t.cell, t.size, k, v(Some(t.v)), t.l, t.r),
    }
}

/// `minView!`: the smallest binding of `l ++ ⟨k, v⟩ ++ r` and the tree without it.
fn min_view(cell: &mut Option<Obj>, k: Obj, v: Obj, l: Obj, r: Obj) -> (Obj, Obj, Obj) {
    if is_leaf(&l) {
        return (k, v, r);
    }
    let mut l = take(l);
    let (dk, dv, dt) = min_view(&mut l.cell, l.k, l.v, l.l, l.r);
    (dk, dv, balance_r(cell, k, v, dt, r))
}

/// `maxView!`: the largest binding of `l ++ ⟨k, v⟩ ++ r` and the tree without it.
fn max_view(cell: &mut Option<Obj>, k: Obj, v: Obj, l: Obj, r: Obj) -> (Obj, Obj, Obj) {
    if is_leaf(&r) {
        return (k, v, l);
    }
    let mut r = take(r);
    let (dk, dv, dt) = max_view(&mut r.cell, r.k, r.v, r.l, r.r);
    (dk, dv, balance_l(cell, k, v, l, dt))
}

/// `glue!`: the tree `l ++ r`.
fn glue(l: Obj, r: Obj) -> Obj {
    if is_leaf(&l) {
        return r;
    }
    if is_leaf(&r) {
        return l;
    }
    if size(&l) < size(&r) {
        let mut r = take(r);
        let (dk, dv, dt) = min_view(&mut r.cell, r.k, r.v, r.l, r.r);
        balance_l(&mut None, dk, dv, l, dt)
    } else {
        let mut l = take(l);
        let (dk, dv, dt) = max_view(&mut l.cell, l.k, l.v, l.l, l.r);
        balance_r(&mut None, dk, dv, dt, r)
    }
}

/// `insertMin! k v t`: the tree `⟨k, v⟩ ++ t` (`k` below every key of `t`).
fn insert_min(k: Obj, v: Obj, t: Obj) -> Obj {
    if is_leaf(&t) {
        return singleton(k, v);
    }
    let mut t = take(t);
    let l = insert_min(k, v, t.l);
    balance_l(&mut t.cell, t.k, t.v, l, t.r)
}

/// `insertMax! k v t`: the tree `t ++ ⟨k, v⟩` (`k` above every key of `t`).
fn insert_max(k: Obj, v: Obj, t: Obj) -> Obj {
    if is_leaf(&t) {
        return singleton(k, v);
    }
    let mut t = take(t);
    let r = insert_max(k, v, t.r);
    balance_r(&mut t.cell, t.k, t.v, t.l, r)
}

/// `link! k v l r` (Operations.lean): the tree `l ++ ⟨k, v⟩ ++ r` (the keys of `l` below `k`,
/// those of `r` above it), linked into the larger side's spine when the sizes are too far apart.
fn link(k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    if is_leaf(&l) {
        return insert_min(k, v, r);
    }
    if is_leaf(&r) {
        return insert_max(k, v, l);
    }
    let (szl, szr) = (size(&l), size(&r));
    if times(DELTA, &szl) < szr {
        let mut r = take(r);
        let rl = link(k, v, l, r.l);
        balance_l(&mut r.cell, r.k, r.v, rl, r.r)
    } else if times(DELTA, &szr) < szl {
        let mut l = take(l);
        let lr = link(k, v, l.r, r);
        balance_r(&mut l.cell, l.k, l.v, l.l, lr)
    } else {
        inner(succ_sum(&szl, &szr), k, v, l, r)
    }
}

/// `link2! l r` (Operations.lean): the tree `l ++ r` (the keys of `l` below those of `r`).
fn link2(l: Obj, r: Obj) -> Obj {
    if is_leaf(&l) {
        return r;
    }
    if is_leaf(&r) {
        return l;
    }
    let (szl, szr) = (size(&l), size(&r));
    if times(DELTA, &szl) < szr {
        let mut r = take(r);
        let rl = link2(l, r.l);
        balance_l(&mut r.cell, r.k, r.v, rl, r.r)
    } else if times(DELTA, &szr) < szl {
        let mut l = take(l);
        let lr = link2(l.r, r);
        balance_r(&mut l.cell, l.k, l.v, l.l, lr)
    } else {
        glue(l, r)
    }
}

/// `Impl.filter f t` (Operations.lean): the bindings `keep` holds for, `keep` asked of a node
/// before its subtrees are filtered, the node then linked between them (`link`) or dropped
/// (`link2`).
fn filter_aux(keep: &mut impl FnMut(&Obj, &Obj) -> bool, t: Obj) -> Obj {
    if is_leaf(&t) {
        return t;
    }
    let (_, k, v, _, _) = node(&t);
    let keep_node = keep(k, v);
    let t = take(t);
    let l = filter_aux(keep, t.l);
    let r = filter_aux(keep, t.r);
    if keep_node {
        link(t.k, t.v, l, r)
    } else {
        link2(l, r)
    }
}

/// `erase! k t`.
fn erase_aux<K: Value>(cmp: &impl Fn(&K, &K) -> Ordering, k: &K, t: Obj) -> Obj {
    if is_leaf(&t) {
        return t;
    }
    let ord = cmp(k, K::cast_ref(node(&t).1));
    let mut t = take(t);
    match ord {
        Ordering::Less => {
            let l = erase_aux(cmp, k, t.l);
            balance_r(&mut t.cell, t.k, t.v, l, t.r)
        }
        Ordering::Greater => {
            let r = erase_aux(cmp, k, t.r);
            balance_l(&mut t.cell, t.k, t.v, t.l, r)
        }
        Ordering::Equal => glue(t.l, t.r),
    }
}

/// `Impl.get? t k` with its stored key.
pub(crate) fn get_entry_obj<'a, K: Value>(
    cmp: &impl Fn(&K, &K) -> Ordering,
    mut t: &'a Obj,
    k: &K,
) -> Option<(&'a Obj, &'a Obj)> {
    while let Some((k2, v, l, r)) = node_kvlr(t) {
        t = match cmp(k, K::cast_ref(k2)) {
            Ordering::Less => l,
            Ordering::Greater => r,
            Ordering::Equal => return Some((k2, v)),
        };
    }
    None
}

/// An inner node's key, value and subtrees, borrowed, `None` for `leaf`: [`node`] without
/// decoding the size, which a lookup never reads.
#[inline]
fn node_kvlr(t: &Obj) -> Option<(&Obj, &Obj, &Obj, &Obj)> {
    let c = t.ctor()?;
    if c.tag() != 0 || c.num_objs() != 5 {
        panic!("Std.TreeMap: not a tree node: {t:?}");
    }
    Some((c.field(1), c.field(2), c.field(3), c.field(4)))
}

/// `NameMap.find?` with its stored key (`Std.TreeMap Name α Name.quickCmp`): [`get_entry_obj`]
/// with `Name.quickCmp`, the key's hash read once ([`crate::containers::name::quick_cmp_hashed`], the same
/// order, so the same node). The environment's asynchronous-constant lookups go through it:
/// callgrind on lean-bench core/simp's bubble sort counted the generic lookup at 584 instructions
/// against compiled Lean's 325, for the same number of lookups.
pub fn get_entry_name<'a>(
    mut t: &'a Obj,
    k: &lean_types::init::prelude::Name,
) -> Option<(&'a Obj, &'a Obj)> {
    let hk = crate::containers::name::hash_of(k.obj());
    while let Some((k2, v, l, r)) = node_kvlr(t) {
        t = match crate::containers::name::quick_cmp_hashed(k, hk, k2) {
            Ordering::Less => l,
            Ordering::Greater => r,
            Ordering::Equal => return Some((k2, v)),
        };
    }
    None
}

/// In-order traversal (`foldl`).
pub(crate) fn foldl_obj<K: Value, V: Value, A>(
    t: &Obj,
    mut acc: A,
    f: &mut impl FnMut(A, &K, &V) -> A,
) -> A {
    if is_leaf(t) {
        return acc;
    }
    let (_, k, v, l, r) = node(t);
    acc = foldl_obj(l, acc, f);
    acc = f(acc, K::cast_ref(k), V::cast_ref(v));
    foldl_obj(r, acc, f)
}

pub(crate) fn empty_obj() -> Obj {
    leaf()
}

/// The number of a well-formed map's entries.
pub(crate) fn size_obj(t: &Obj) -> usize {
    size(t).to_small().expect("a map's size fits a scalar")
}

pub(crate) fn insert_obj<K: Value>(cmp: &impl Fn(&K, &K) -> Ordering, t: Obj, k: K, v: Obj) -> Obj {
    insert_aux(cmp, k.into_obj(), |_| v, t)
}

pub(crate) fn erase_obj<K: Value>(cmp: &impl Fn(&K, &K) -> Ordering, t: Obj, k: &K) -> Obj {
    erase_aux(cmp, k, t)
}

/// `Std.TreeMap K V cmp` operations; `cmp` is the map's order (`Name.quickCmp` for `NameMap`:
/// [`crate::containers::name::quick_cmp`]).
pub trait TreeMapExt<K: Value, V: Value>: Sized {
    /// `∅`.
    fn empty() -> Self;
    /// `m.size`.
    fn size(&self) -> usize;
    /// `m.isEmpty`.
    fn is_empty(&self) -> bool;
    /// `m.get? k`.
    fn get(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<&V>;
    /// `m.getKey? k` with its value.
    fn get_entry(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<(&K, &V)>;
    /// `m.contains k`.
    fn contains(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> bool;
    /// `m.insert k v`: an equal key gets the new key and value.
    fn insert(self, cmp: impl Fn(&K, &K) -> Ordering, k: K, v: V) -> Self;
    /// `m.alter k f` where `f` always gives a value: `v` gets the one that `k` has, which the map no longer holds.
    fn insert_with(
        self,
        cmp: impl Fn(&K, &K) -> Ordering,
        k: K,
        v: impl FnOnce(Option<V>) -> V,
    ) -> Self;
    /// `m.erase k`.
    fn erase(self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Self;
    /// `m.foldl f init`, in key order.
    fn foldl<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A;
}

impl<K: Value, V: Value> TreeMapExt<K, V> for TreeMap<K, V> {
    fn empty() -> Self {
        Self::from_obj(empty_obj())
    }
    fn size(&self) -> usize {
        size_obj(self.obj())
    }
    fn is_empty(&self) -> bool {
        is_leaf(self.obj())
    }
    fn get(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<&V> {
        get_entry_obj(&cmp, self.obj(), k).map(|(_, v)| V::cast_ref(v))
    }
    fn get_entry(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<(&K, &V)> {
        get_entry_obj(&cmp, self.obj(), k).map(|(k, v)| (K::cast_ref(k), V::cast_ref(v)))
    }
    fn contains(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> bool {
        get_entry_obj(&cmp, self.obj(), k).is_some()
    }
    fn insert(self, cmp: impl Fn(&K, &K) -> Ordering, k: K, v: V) -> Self {
        Self::from_obj(insert_obj(&cmp, self.into_obj(), k, v.into_obj()))
    }
    fn insert_with(
        self,
        cmp: impl Fn(&K, &K) -> Ordering,
        k: K,
        v: impl FnOnce(Option<V>) -> V,
    ) -> Self {
        let v = |old: Option<Obj>| v(old.map(V::from_obj)).into_obj();
        Self::from_obj(insert_aux(&cmp, k.into_obj(), v, self.into_obj()))
    }
    fn erase(self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Self {
        Self::from_obj(erase_obj(&cmp, self.into_obj(), k))
    }
    fn foldl<A>(&self, init: A, mut f: impl FnMut(A, &K, &V) -> A) -> A {
        foldl_obj(self.obj(), init, &mut f)
    }
}

/// The algorithms on raw trees (`Std.DTreeMap.Internal.Impl`, which `Std.TreeMap` and
/// `Std.TreeMap.Raw` both are), for ports of generic declarations ordered by the comparison
/// closure they receive.
pub mod raw {
    use super::*;

    /// `Impl.get? t k` with its stored key.
    pub fn get_entry<'a>(
        cmp: &impl Fn(&Obj, &Obj) -> Ordering,
        t: &'a Obj,
        k: &Obj,
    ) -> Option<(&'a Obj, &'a Obj)> {
        get_entry_obj(cmp, t, k)
    }
    /// `foldl`, in key order.
    pub fn foldl<A>(t: &Obj, init: A, mut f: impl FnMut(A, &Obj, &Obj) -> A) -> A {
        foldl_obj::<Obj, Obj, A>(t, init, &mut f)
    }
    /// A node's key, value and subtrees, left and right; `None` for the leaf.
    pub fn node_ref(t: &Obj) -> Option<(&Obj, &Obj, &Obj, &Obj)> {
        (!is_leaf(t)).then(|| {
            let (_, k, v, l, r) = super::node(t);
            (k, v, l, r)
        })
    }
    /// `∅`.
    pub fn empty() -> Obj {
        empty_obj()
    }
    /// `isEmpty`: whether it is `leaf`.
    pub fn is_empty(t: &Obj) -> bool {
        is_leaf(t)
    }
    /// `size` of a well-formed map.
    pub fn size(t: &Obj) -> usize {
        size_obj(t)
    }
    /// `insert t k v`.
    pub fn insert(cmp: &impl Fn(&Obj, &Obj) -> Ordering, t: Obj, k: Obj, v: Obj) -> Obj {
        insert_obj(cmp, t, k, v)
    }
    /// `erase t k`.
    pub fn erase(cmp: &impl Fn(&Obj, &Obj) -> Ordering, t: Obj, k: &Obj) -> Obj {
        erase_obj(cmp, t, k)
    }
    /// `Impl.filter f t`: the bindings `keep` holds for, in the tree Lean's `filter` builds.
    pub fn filter(t: Obj, mut keep: impl FnMut(&Obj, &Obj) -> bool) -> Obj {
        filter_aux(&mut keep, t)
    }
    /// `min?`'s key: the leftmost node's, in O(log n) (a fold for the first key visits every
    /// node).
    pub fn min_key(t: &Obj) -> Option<&Obj> {
        min_key_obj(t)
    }
}

/// `Impl.min?`'s key (Std/Data/DTreeMap/Internal/Queries.lean): the leftmost node's key.
pub(crate) fn min_key_obj(t: &Obj) -> Option<&Obj> {
    if is_leaf(t) {
        return None;
    }
    let mut cur = t;
    loop {
        let (_, k, _, l, _) = node(cur);
        if is_leaf(l) {
            return Some(k);
        }
        cur = l;
    }
}
