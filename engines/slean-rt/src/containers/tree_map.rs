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
//!
//! A tree is changed in place, node by node, a node that someone else holds copied first ([`own`]): where Lean makes a node anew
//! with the key, the value and the subtrees that it had, only its size is written. That the functions here give Lean's trees is
//! proved, for every tree: `proofs/TreeMaps.lean` has each of them by its name.

use crate::containers::walked::{self, Walk};
use lean_obj::{CtorMut, LString, Nat, Obj, Value};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use std::cmp::Ordering;

/// `delta` and `ratio` of the balancing invariant (Def.lean).
const DELTA: usize = 3;
const RATIO: usize = 2;

/// How `n` compares with `k * m`.
#[inline(always)]
fn against(n: &Nat, k: usize, m: &Nat) -> Ordering {
    match (n.to_small(), m.to_small()) {
        // (a product past a machine word is more than any small number)
        (Some(n), Some(m)) => m.checked_mul(k).map_or(Ordering::Less, |km| n.cmp(&km)),
        _ => n.cmp(&m.mul(&Nat::small(k))),
    }
}

/// `1 + n + m`.
#[inline(always)]
fn succ_sum(n: &Nat, m: &Nat) -> Nat {
    match (n.to_small(), m.to_small()) {
        // (two numbers below 2^63 and 1 fit into a machine word)
        (Some(n), Some(m)) => Nat::small(n + m + 1),
        _ => n.add(m).add(&Nat::small(1)),
    }
}

/// `1 + n`.
#[inline]
fn succ(n: &Nat) -> Nat {
    n.add(&Nat::small(1))
}

#[inline(always)]
fn leaf() -> Obj {
    Obj::boxed(1)
}

/// `isEmpty`: whether `t` is `leaf`, the scalar 1. Any other scalar is not a tree: compiled code reads its tag as an
/// `inner` node's, so a map built by hand as `box(0)` must fail here too, not pass as empty
/// (spec 002 FR21).
#[inline(always)]
pub(crate) fn is_leaf(t: &Obj) -> bool {
    match t.unbox() {
        Some(1) => true,
        Some(_) => no_tree(t),
        None => false,
    }
}

/// An inner node's fields, borrowed.
#[inline(always)]
fn node(t: &Obj) -> (&Nat, &Obj, &Obj, &Obj, &Obj) {
    let Some(c) = t.ctor_of(0, 5, 0) else {
        no_tree(t)
    };
    let size = Nat::cast_ref(c.field(0));
    (size, c.field(1), c.field(2), c.field(3), c.field(4))
}

#[cold]
fn no_tree(t: &Obj) -> ! {
    match t.unbox() {
        Some(n) => panic!("Std.TreeMap: box({n}) is not a tree (the empty tree is box(1))"),
        None => panic!("Std.TreeMap: not a tree node: {t:?}"),
    }
}

/// `Impl.size`: the root's size field.
#[inline]
pub(crate) fn size(t: &Obj) -> Nat {
    if is_leaf(t) {
        Nat::small(0)
    } else {
        node(t).0.clone()
    }
}

/// Where an inner node has its size, its key, its value and its subtrees.
const SIZE: usize = 0;
const KEY: usize = 1;
const VALUE: usize = 2;
const LEFT: usize = 3;
const RIGHT: usize = 4;

/// `inner 1 k v leaf leaf`.
#[inline]
fn singleton(k: Obj, v: Obj) -> Obj {
    let size = Nat::small(1).into_obj();
    Obj::new_ctor(0, [size, k, v, leaf(), leaf()], 0).finish()
}

/// The inner node `t`, to be changed in place: a copy of it, where someone else holds it too.
#[inline]
fn own(t: &mut Obj) -> CtorMut<'_> {
    t.make_mut().expect("a tree node")
}

/// The subtrees of the inner node `t`, which are to be given to it again, or `t` to be dropped.
#[inline]
fn take(t: &mut Obj) -> (Obj, Obj) {
    let mut n = own(t);
    (n.take(LEFT), n.take(RIGHT))
}

/// The subtrees that the inner node `t` has now, whose size is another one then.
#[inline]
fn hang(t: &mut Obj, l: Obj, r: Obj) {
    let mut n = own(t);
    n.set(LEFT, l);
    n.set(RIGHT, r);
}

/// `inner size k v l r` of the key and the value that the node `t` has, in the same node.
#[inline]
fn give(t: &mut Obj, size: Nat, l: Obj, r: Obj) {
    own(t).set(SIZE, size.into_obj());
    hang(t, l, r);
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

/// The size of `balanceL! k v l r` where that is `inner size k v l r`, the same node over the same subtrees; with the sides
/// turned, `balanceR!`'s.
#[inline(always)]
fn stays(l: &Obj, r: &Obj) -> Option<Nat> {
    match (is_leaf(l), is_leaf(r)) {
        (false, false) => {
            let (ls, rs) = (node(l).0, node(r).0);
            against(ls, DELTA, rs).is_le().then(|| succ_sum(ls, rs))
        }
        (false, true) => {
            let (_, _, _, ll, lr) = node(l);
            (is_leaf(ll) && is_leaf(lr)).then(|| Nat::small(2))
        }
        (true, false) => Some(succ(node(r).0)),
        (true, true) => Some(Nat::small(1)),
    }
}

/// `t`, a node that nobody else holds, becomes `balanceL! k v l r` of its key, value and subtrees: the left one grew by one,
/// or the right one shrank by one. Its size isn't asked.
#[inline]
fn balance_l(t: &mut Obj) {
    let (_, _, _, l, r) = node(t);
    match stays(l, r) {
        Some(size) => own(t).set(SIZE, size.into_obj()),
        None => turn_l(t),
    }
}

/// `balanceR! k v l r`: the right subtree grew by one, or the left one shrank by one.
#[inline]
fn balance_r(t: &mut Obj) {
    let (_, _, _, l, r) = node(t);
    match stays(r, l) {
        Some(size) => own(t).set(SIZE, size.into_obj()),
        None => turn_r(t),
    }
}

/// [`balance_l`] where another node becomes the root: the left subtree's, or that one's right child.
#[inline(never)]
fn turn_l(t: &mut Obj) {
    let (mut l, r) = take(t);
    let ls = size(&l);
    let (ll, mut lr) = take(&mut l);
    match (is_leaf(&r), is_leaf(&ll), is_leaf(&lr)) {
        (true, true, _) => {
            give(&mut l, Nat::small(1), leaf(), leaf());
            give(t, Nat::small(1), leaf(), leaf());
            let right = std::mem::replace(t, lr);
            give(t, Nat::small(3), l, right);
        }
        (true, false, true) => {
            give(t, Nat::small(1), leaf(), leaf());
            let right = std::mem::replace(t, l);
            give(t, Nat::small(3), ll, right);
        }
        (true, false, false) => {
            give(t, succ(&size(&lr)), lr, r);
            let right = std::mem::replace(t, l);
            give(t, succ(&ls), ll, right);
        }
        (false, true, _) => *t = not_balanced("balanceL!", 183, 21),
        (false, false, true) => *t = not_balanced("balanceL!", 182, 35),
        (false, false, false) => {
            let (lls, lrs, rs) = (size(&ll), size(&lr), size(&r));
            let root = succ_sum(&ls, &rs);
            if against(&lrs, RATIO, &lls).is_lt() {
                give(t, succ_sum(&rs, &lrs), lr, r);
                let right = std::mem::replace(t, l);
                give(t, root, ll, right);
            } else {
                let (lrl, lrr) = take(&mut lr);
                give(&mut l, succ_sum(&lls, &size(&lrl)), ll, lrl);
                give(t, succ_sum(&rs, &size(&lrr)), lrr, r);
                let right = std::mem::replace(t, lr);
                give(t, root, l, right);
            }
        }
    }
}

/// [`balance_r`] where another node becomes the root: the right subtree's, or that one's left child.
#[inline(never)]
fn turn_r(t: &mut Obj) {
    let (l, mut r) = take(t);
    let rs = size(&r);
    let (mut rl, rr) = take(&mut r);
    match (is_leaf(&l), is_leaf(&rl), is_leaf(&rr)) {
        (true, true, _) => {
            give(t, Nat::small(1), leaf(), leaf());
            let left = std::mem::replace(t, r);
            give(t, Nat::small(3), left, rr);
        }
        (true, false, true) => {
            give(&mut r, Nat::small(1), leaf(), leaf());
            give(t, Nat::small(1), leaf(), leaf());
            let left = std::mem::replace(t, rl);
            give(t, Nat::small(3), left, r);
        }
        (true, false, false) => {
            give(t, succ(&size(&rl)), l, rl);
            let left = std::mem::replace(t, r);
            give(t, succ(&rs), left, rr);
        }
        (false, true, _) => *t = not_balanced("balanceR!", 277, 21),
        (false, false, true) => *t = not_balanced("balanceR!", 276, 35),
        (false, false, false) => {
            let (rls, rrs, ls) = (size(&rl), size(&rr), size(&l));
            let root = succ_sum(&ls, &rs);
            if against(&rls, RATIO, &rrs).is_lt() {
                give(t, succ_sum(&ls, &rls), l, rl);
                let left = std::mem::replace(t, r);
                give(t, root, left, rr);
            } else {
                let (rll, rlr) = take(&mut rl);
                give(&mut r, succ_sum(&rrs, &size(&rlr)), rlr, rr);
                give(t, succ_sum(&ls, &size(&rll)), l, rll);
                let left = std::mem::replace(t, rl);
                give(t, root, left, r);
            }
        }
    }
}

/// `insert! k v t`: `v` is asked for the value once, with the one that an equal key has, taken out of the tree. The key
/// becomes `k`.
fn insert_aux<K: Value>(
    cmp: &impl Fn(&K, &K) -> Ordering,
    k: Obj,
    v: impl FnOnce(Option<Obj>) -> Obj,
    t: &mut Obj,
) {
    if is_leaf(t) {
        *t = singleton(k, v(None));
        return;
    }
    match cmp(K::cast_ref(&k), K::cast_ref(node(t).1)) {
        Ordering::Less => {
            insert_aux(cmp, k, v, own(t).field_mut(LEFT));
            balance_l(t);
        }
        Ordering::Greater => {
            insert_aux(cmp, k, v, own(t).field_mut(RIGHT));
            balance_r(t);
        }
        Ordering::Equal => {
            let mut n = own(t);
            let old = n.take(VALUE);
            n.set(VALUE, v(Some(old)));
            n.set(KEY, k);
        }
    }
}

/// `minView!`: the node with the smallest key of the inner node `t`, whose subtrees are to be given, and `t` without it.
fn take_min(t: &mut Obj) -> Obj {
    let l = own(t).field_mut(LEFT);
    if is_leaf(l) {
        let (_, r) = take(t);
        return std::mem::replace(t, r);
    }
    let min = take_min(l);
    balance_r(t);
    min
}

/// `maxView!`: the node with the largest key of the inner node `t`, whose subtrees are to be given, and `t` without it.
fn take_max(t: &mut Obj) -> Obj {
    let r = own(t).field_mut(RIGHT);
    if is_leaf(r) {
        let (l, _) = take(t);
        return std::mem::replace(t, l);
    }
    let max = take_max(r);
    balance_l(t);
    max
}

/// `glue!`: the tree `l ++ r`.
fn glue(mut l: Obj, mut r: Obj) -> Obj {
    if is_leaf(&l) {
        return r;
    }
    if is_leaf(&r) {
        return l;
    }
    if node(&l).0 < node(&r).0 {
        let mut root = take_min(&mut r);
        hang(&mut root, l, r);
        balance_l(&mut root);
        root
    } else {
        let mut root = take_max(&mut l);
        hang(&mut root, l, r);
        balance_r(&mut root);
        root
    }
}

/// `insertMin! k v t`: the tree `⟨k, v⟩ ++ t`, `n` a node with `k` (below every key of `t`) and `v`.
fn insert_min(mut n: Obj, t: &mut Obj) {
    if is_leaf(t) {
        give(&mut n, Nat::small(1), leaf(), leaf());
        *t = n;
        return;
    }
    insert_min(n, own(t).field_mut(LEFT));
    balance_l(t);
}

/// `insertMax! k v t`: the tree `t ++ ⟨k, v⟩`, `n` a node with `k` (above every key of `t`) and `v`.
fn insert_max(mut n: Obj, t: &mut Obj) {
    if is_leaf(t) {
        give(&mut n, Nat::small(1), leaf(), leaf());
        *t = n;
        return;
    }
    insert_max(n, own(t).field_mut(RIGHT));
    balance_r(t);
}

/// `link! k v l r` (Operations.lean): the tree `l ++ ⟨k, v⟩ ++ r`, `n` a node with `k` and `v` (the keys of `l` below `k`,
/// those of `r` above it), linked into the larger side's spine when the sizes are too far apart.
fn link(mut n: Obj, mut l: Obj, mut r: Obj) -> Obj {
    if is_leaf(&l) {
        insert_min(n, &mut r);
        return r;
    }
    if is_leaf(&r) {
        insert_max(n, &mut l);
        return l;
    }
    let (szl, szr) = (size(&l), size(&r));
    if against(&szr, DELTA, &szl).is_gt() {
        let rl = own(&mut r).take(LEFT);
        own(&mut r).set(LEFT, link(n, l, rl));
        balance_l(&mut r);
        r
    } else if against(&szl, DELTA, &szr).is_gt() {
        let lr = own(&mut l).take(RIGHT);
        own(&mut l).set(RIGHT, link(n, lr, r));
        balance_r(&mut l);
        l
    } else {
        give(&mut n, succ_sum(&szl, &szr), l, r);
        n
    }
}

/// `link2! l r` (Operations.lean): the tree `l ++ r` (the keys of `l` below those of `r`).
fn link2(mut l: Obj, mut r: Obj) -> Obj {
    if is_leaf(&l) {
        return r;
    }
    if is_leaf(&r) {
        return l;
    }
    let (szl, szr) = (size(&l), size(&r));
    if against(&szr, DELTA, &szl).is_gt() {
        let rl = own(&mut r).take(LEFT);
        own(&mut r).set(LEFT, link2(l, rl));
        balance_l(&mut r);
        r
    } else if against(&szl, DELTA, &szr).is_gt() {
        let lr = own(&mut l).take(RIGHT);
        own(&mut l).set(RIGHT, link2(lr, r));
        balance_r(&mut l);
        l
    } else {
        glue(l, r)
    }
}

/// `Impl.filter f t` (Operations.lean): the bindings `keep` holds for, `keep` asked of a node
/// before its subtrees are filtered, the node then linked between them (`link`) or dropped
/// (`link2`).
fn filter_aux(keep: &mut impl FnMut(&Obj, &Obj) -> bool, mut t: Obj) -> Obj {
    if is_leaf(&t) {
        return t;
    }
    let (_, k, v, _, _) = node(&t);
    let keep_node = keep(k, v);
    let (l, r) = take(&mut t);
    let l = filter_aux(keep, l);
    let r = filter_aux(keep, r);
    if keep_node {
        link(t, l, r)
    } else {
        link2(l, r)
    }
}

/// `erase! k t`.
fn erase_aux<K: Value>(cmp: &impl Fn(&K, &K) -> Ordering, k: &K, t: &mut Obj) {
    if is_leaf(t) {
        return;
    }
    match cmp(k, K::cast_ref(node(t).1)) {
        Ordering::Less => {
            erase_aux(cmp, k, own(t).field_mut(LEFT));
            balance_r(t);
        }
        Ordering::Greater => {
            erase_aux(cmp, k, own(t).field_mut(RIGHT));
            balance_l(t);
        }
        Ordering::Equal => {
            let (l, r) = take(t);
            *t = glue(l, r);
        }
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
    if c.tag() != 0 || !c.has_shape(5, 0) {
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
    init: A,
    f: &mut impl FnMut(A, &K, &V) -> A,
) -> A {
    let walk = Walk::begins();
    foldl_aux(t, init, &mut |acc, k: &K, v: &V| {
        walk.meets(k.as_obj());
        f(acc, k, v)
    })
}

fn foldl_aux<K: Value, V: Value, A>(t: &Obj, mut acc: A, f: &mut impl FnMut(A, &K, &V) -> A) -> A {
    if is_leaf(t) {
        return acc;
    }
    let (_, k, v, l, r) = node(t);
    acc = foldl_aux(l, acc, f);
    acc = f(acc, K::cast_ref(k), V::cast_ref(v));
    foldl_aux(r, acc, f)
}

pub(crate) fn empty_obj() -> Obj {
    leaf()
}

pub(crate) fn insert_obj<K: Value>(
    cmp: &impl Fn(&K, &K) -> Ordering,
    mut t: Obj,
    k: K,
    v: Obj,
) -> Obj {
    insert_aux(cmp, k.into_obj(), |_| v, &mut t);
    t
}

pub(crate) fn erase_obj<K: Value>(cmp: &impl Fn(&K, &K) -> Ordering, mut t: Obj, k: &K) -> Obj {
    erase_aux(cmp, k, &mut t);
    t
}

/// `Std.TreeMap K V cmp` operations; `cmp` is the map's order (`Name.quickCmp` for `NameMap`:
/// [`crate::containers::name::quick_cmp`]).
pub trait TreeMapExt<K: Value, V: Value>: Sized {
    /// `∅`.
    fn empty() -> Self;
    /// `m.size`, which is any number in a `Raw` made by hand.
    fn size(&self) -> Nat;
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
    fn size(&self) -> Nat {
        size(self.obj())
    }
    fn is_empty(&self) -> bool {
        is_leaf(self.obj())
    }
    #[inline]
    fn get(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<&V> {
        get_entry_obj(&cmp, self.obj(), k).map(|(_, v)| V::cast_ref(v))
    }
    #[inline]
    fn get_entry(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<(&K, &V)> {
        get_entry_obj(&cmp, self.obj(), k).map(|(k, v)| (K::cast_ref(k), V::cast_ref(v)))
    }
    #[inline]
    fn contains(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> bool {
        get_entry_obj(&cmp, self.obj(), k).is_some()
    }
    #[inline]
    fn insert(self, cmp: impl Fn(&K, &K) -> Ordering, k: K, v: V) -> Self {
        Self::from_obj(insert_obj(&cmp, self.into_obj(), k, v.into_obj()))
    }
    #[inline]
    fn insert_with(
        self,
        cmp: impl Fn(&K, &K) -> Ordering,
        k: K,
        v: impl FnOnce(Option<V>) -> V,
    ) -> Self {
        let v = |old: Option<Obj>| v(old.map(V::from_obj)).into_obj();
        let mut t = self.into_obj();
        insert_aux(&cmp, k.into_obj(), v, &mut t);
        Self::from_obj(t)
    }
    #[inline]
    fn erase(self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Self {
        Self::from_obj(erase_obj(&cmp, self.into_obj(), k))
    }
    #[inline]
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
            for part in [l, r].into_iter().filter(|part| !is_leaf(part)) {
                walked::compared(k, super::node(part).1);
            }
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
    /// `size`, which is any number in a `Raw` made by hand.
    pub fn size(t: &Obj) -> Nat {
        super::size(t)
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
        let (_, k, _, l, r) = node(cur);
        if is_leaf(l) {
            if !is_leaf(r) {
                walked::compared(k, node(r).1);
            }
            return Some(k);
        }
        walked::compared(k, node(l).1);
        cur = l;
    }
}
