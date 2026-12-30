//! `Lean.RBMap` (Lean/Data/RBMap.lean; deprecated in favor of `Std.TreeMap`, still held by some
//! data): Okasaki red-black trees. An `RBMap` is its `RBNode` (the well-formedness subtype is
//! erased): `leaf` is the scalar 0, `node color l k v r` constructor 1 with the object fields
//! `l`, `k`, `v`, `r` and the byte `color` (`red` 0, `black` 1). Like `Std.TreeMap`, the order is
//! a parameter of the type: every operation takes the map's comparison.

use crate::containers::walked::Walk;
use lean_obj::{Obj, Value};
use lean_types::lean::data::rb_map::RBNode;
use std::cmp::Ordering;

const RED: u8 = 0;
const BLACK: u8 = 1;

fn leaf() -> Obj {
    Obj::boxed(0)
}

/// `leaf`, the scalar 0. Any other scalar is not a tree (spec 002 FR21: compiled code reads only
/// box(0) as a leaf).
fn is_leaf(t: &Obj) -> bool {
    match t.unbox() {
        Some(0) => true,
        Some(n) => panic!("Lean.RBMap: box({n}) is not a tree (the empty tree is box(0))"),
        None => false,
    }
}

/// A node's color and fields, borrowed.
fn node_ref(t: &Obj) -> (u8, &Obj, &Obj, &Obj, &Obj) {
    let c = t
        .ctor_of(1, 4, 1)
        .unwrap_or_else(|| panic!("RBMap: not a node: {t:?}"));
    (c.u8(0), c.field(0), c.field(1), c.field(2), c.field(3))
}

fn is_red(t: &Obj) -> bool {
    !is_leaf(t) && node_ref(t).0 == RED
}

fn is_black(t: &Obj) -> bool {
    !is_leaf(t) && node_ref(t).0 == BLACK
}

fn node(c: u8, l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
    Obj::new_ctor(1, [l, k, v, r], 1).u8(0, c).finish()
}

/// A node's color and fields, taken out of the owned node.
fn take(t: Obj) -> (u8, Obj, Obj, Obj, Obj) {
    let c = node_ref(&t).0;
    let mut t = t;
    let mut m = t.make_mut().expect("a node");
    (c, m.take(0), m.take(1), m.take(2), m.take(3))
}

/// `balance1 l k v r`: the left child may be red with a red child.
fn balance1(l: Obj, kz: Obj, vz: Obj, d: Obj) -> Obj {
    if is_red(&l) {
        let (_, ll, _, _, lr) = node_ref(&l);
        if is_red(ll) {
            let (_, ll, ky, vy, c) = take(l);
            let (_, a, kx, vx, b) = take(ll);
            return node(
                RED,
                node(BLACK, a, kx, vx, b),
                ky,
                vy,
                node(BLACK, c, kz, vz, d),
            );
        }
        if is_red(lr) {
            let (_, a, kx, vx, lr) = take(l);
            let (_, b, ky, vy, c) = take(lr);
            return node(
                RED,
                node(BLACK, a, kx, vx, b),
                ky,
                vy,
                node(BLACK, c, kz, vz, d),
            );
        }
    }
    node(BLACK, l, kz, vz, d)
}

/// `balance2 l k v r`: the right child may be red with a red child.
fn balance2(a: Obj, kx: Obj, vx: Obj, r: Obj) -> Obj {
    if is_red(&r) {
        let (_, rl, _, _, rr) = node_ref(&r);
        if is_red(rl) {
            let (_, rl, kz, vz, d) = take(r);
            let (_, b, ky, vy, c) = take(rl);
            return node(
                RED,
                node(BLACK, a, kx, vx, b),
                ky,
                vy,
                node(BLACK, c, kz, vz, d),
            );
        }
        if is_red(rr) {
            let (_, b, ky, vy, rr) = take(r);
            let (_, c, kz, vz, d) = take(rr);
            return node(
                RED,
                node(BLACK, a, kx, vx, b),
                ky,
                vy,
                node(BLACK, c, kz, vz, d),
            );
        }
    }
    node(BLACK, a, kx, vx, r)
}

/// `ins t k v`.
fn ins<K: Value>(cmp: &impl Fn(&K, &K) -> Ordering, t: Obj, kx: Obj, vx: Obj) -> Obj {
    if is_leaf(&t) {
        return node(RED, leaf(), kx, vx, leaf());
    }
    let ord = cmp(K::cast_ref(&kx), K::cast_ref(node_ref(&t).2));
    let (c, a, ky, vy, b) = take(t);
    match (c == RED, ord) {
        (true, Ordering::Less) => node(RED, ins(cmp, a, kx, vx), ky, vy, b),
        (true, Ordering::Greater) => node(RED, a, ky, vy, ins(cmp, b, kx, vx)),
        (false, Ordering::Less) => balance1(ins(cmp, a, kx, vx), ky, vy, b),
        (false, Ordering::Greater) => balance2(a, ky, vy, ins(cmp, b, kx, vx)),
        (_, Ordering::Equal) => node(c, a, kx, vx, b),
    }
}

fn set_color(t: Obj, c: u8) -> Obj {
    if is_leaf(&t) {
        return t;
    }
    let (_, l, k, v, r) = take(t);
    node(c, l, k, v, r)
}

/// `balLeft l k v r`.
fn bal_left(l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
    if is_red(&l) {
        let (_, a, kx, vx, b) = take(l);
        return node(RED, node(BLACK, a, kx, vx, b), k, v, r);
    }
    if is_black(&r) {
        let (_, a, ky, vy, b) = take(r);
        return balance2(l, k, v, node(RED, a, ky, vy, b));
    }
    if is_red(&r) && is_black(node_ref(&r).1) {
        let (_, rl, kz, vz, c) = take(r);
        let (_, a, ky, vy, b) = take(rl);
        return node(
            RED,
            node(BLACK, l, k, v, a),
            ky,
            vy,
            balance2(b, kz, vz, set_color(c, RED)),
        );
    }
    node(RED, l, k, v, r)
}

/// `balRight l k v r`.
fn bal_right(l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
    if is_red(&r) {
        let (_, b, ky, vy, c) = take(r);
        return node(RED, l, k, v, node(BLACK, b, ky, vy, c));
    }
    if is_black(&l) {
        let (_, a, kx, vx, b) = take(l);
        return balance1(node(RED, a, kx, vx, b), k, v, r);
    }
    if is_red(&l) && is_black(node_ref(&l).4) {
        let (_, a, kx, vx, lr) = take(l);
        let (_, b, ky, vy, c) = take(lr);
        return node(
            RED,
            balance1(set_color(a, RED), kx, vx, b),
            ky,
            vy,
            node(BLACK, c, k, v, r),
        );
    }
    node(RED, l, k, v, r)
}

/// `appendTrees l r`.
fn append_trees(l: Obj, r: Obj) -> Obj {
    if is_leaf(&l) {
        return r;
    }
    if is_leaf(&r) {
        return l;
    }
    match (node_ref(&l).0, node_ref(&r).0) {
        (RED, RED) => {
            let (_, a, kx, vx, b) = take(l);
            let (_, c, ky, vy, d) = take(r);
            let bc = append_trees(b, c);
            if is_red(&bc) {
                let (_, b2, kz, vz, c2) = take(bc);
                node(
                    RED,
                    node(RED, a, kx, vx, b2),
                    kz,
                    vz,
                    node(RED, c2, ky, vy, d),
                )
            } else {
                node(RED, a, kx, vx, node(RED, bc, ky, vy, d))
            }
        }
        (BLACK, BLACK) => {
            let (_, a, kx, vx, b) = take(l);
            let (_, c, ky, vy, d) = take(r);
            let bc = append_trees(b, c);
            if is_red(&bc) {
                let (_, b2, kz, vz, c2) = take(bc);
                node(
                    RED,
                    node(BLACK, a, kx, vx, b2),
                    kz,
                    vz,
                    node(BLACK, c2, ky, vy, d),
                )
            } else {
                bal_left(a, kx, vx, node(BLACK, bc, ky, vy, d))
            }
        }
        (_, RED) => {
            let (_, b, kx, vx, c) = take(r);
            node(RED, append_trees(l, b), kx, vx, c)
        }
        _ => {
            let (_, a, kx, vx, b) = take(l);
            node(RED, a, kx, vx, append_trees(b, r))
        }
    }
}

/// `del x t`.
fn del<K: Value>(cmp: &impl Fn(&K, &K) -> Ordering, x: &K, t: Obj) -> Obj {
    if is_leaf(&t) {
        return t;
    }
    let ord = cmp(x, K::cast_ref(node_ref(&t).2));
    let (_, a, y, v, b) = take(t);
    match ord {
        Ordering::Less => {
            if is_black(&a) {
                bal_left(del(cmp, x, a), y, v, b)
            } else {
                node(RED, del(cmp, x, a), y, v, b)
            }
        }
        Ordering::Greater => {
            if is_black(&b) {
                bal_right(a, y, v, del(cmp, x, b))
            } else {
                node(RED, a, y, v, del(cmp, x, b))
            }
        }
        Ordering::Equal => append_trees(a, b),
    }
}

/// `Lean.RBMap K V cmp` operations, on its `RBNode`.
pub trait RBMapExt<K: Value, V: Value>: Sized {
    /// `{}`: a leaf.
    fn empty() -> Self;
    /// `m.find? k`.
    fn find(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<&V>;
    /// `m.contains k`.
    #[inline]
    fn contains(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> bool {
        self.find(cmp, k).is_some()
    }
    /// `m.insert k v`: an equal key gets the new key and value.
    fn insert(self, cmp: impl Fn(&K, &K) -> Ordering, k: K, v: V) -> Self;
    /// `m.erase k`.
    fn erase(self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Self;
    /// `m.fold f init`, in key order.
    fn fold<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A;
    /// The same, where what comes of it is the same in any order: a `// order: …` comment says why (spec 043 FR38).
    fn fold_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A;
}

fn fold_node<K: Value, V: Value, A>(t: &Obj, mut acc: A, f: &mut impl FnMut(A, &K, &V) -> A) -> A {
    if is_leaf(t) {
        return acc;
    }
    let (_, l, k, v, r) = node_ref(t);
    acc = fold_node(l, acc, f);
    acc = f(acc, K::cast_ref(k), V::cast_ref(v));
    fold_node(r, acc, f)
}

impl<K: Value, V: Value> RBMapExt<K, V> for RBNode<K, V> {
    fn empty() -> Self {
        Self::from_obj(leaf())
    }
    #[inline]
    fn find(&self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Option<&V> {
        let mut t = self.obj();
        while !is_leaf(t) {
            let (_, l, k2, v, r) = node_ref(t);
            t = match cmp(k, K::cast_ref(k2)) {
                Ordering::Less => l,
                Ordering::Greater => r,
                Ordering::Equal => return Some(V::cast_ref(v)),
            };
        }
        None
    }
    #[inline]
    fn insert(self, cmp: impl Fn(&K, &K) -> Ordering, k: K, v: V) -> Self {
        let t = self.into_obj();
        let red = is_red(&t);
        let t = ins(&cmp, t, k.into_obj(), v.into_obj());
        Self::from_obj(if red { set_color(t, BLACK) } else { t })
    }
    #[inline]
    fn erase(self, cmp: impl Fn(&K, &K) -> Ordering, k: &K) -> Self {
        Self::from_obj(set_color(del(&cmp, k, self.into_obj()), BLACK))
    }
    #[inline]
    fn fold<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A {
        fold_node(self.obj(), init, &mut Walk::begins().of(f))
    }
    #[inline]
    fn fold_in_any_order<A>(&self, init: A, f: impl FnMut(A, &K, &V) -> A) -> A {
        fold_node(self.obj(), init, &mut Walk::begins_in_any_order().of(f))
    }
}

/// The algorithms on raw nodes, for ports of `Lean.RBNode`'s generic declarations, whose order
/// is the comparison closure they receive.
pub mod raw {
    use super::*;

    pub const RED: u8 = super::RED;
    pub const BLACK: u8 = super::BLACK;

    /// `leaf`.
    pub fn leaf() -> Obj {
        super::leaf()
    }
    /// Whether `t` is `leaf`.
    pub fn is_leaf(t: &Obj) -> bool {
        super::is_leaf(t)
    }
    /// A node's color and fields `l k v r`, borrowed.
    pub fn node_ref(t: &Obj) -> (u8, &Obj, &Obj, &Obj, &Obj) {
        crate::containers::walked::looked_into(t);
        super::node_ref(t)
    }
    /// `node c l k v r`.
    pub fn node(c: u8, l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
        super::node(c, l, k, v, r)
    }
    /// `isRed t`.
    pub fn is_red(t: &Obj) -> bool {
        super::is_red(t)
    }
    /// `isBlack t`.
    pub fn is_black(t: &Obj) -> bool {
        super::is_black(t)
    }
    /// `balance1 l k v r`.
    pub fn balance1(l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
        super::balance1(l, k, v, r)
    }
    /// `balance2 l k v r`.
    pub fn balance2(l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
        super::balance2(l, k, v, r)
    }
    /// `ins t k v`.
    pub fn ins(cmp: &impl Fn(&Obj, &Obj) -> Ordering, t: Obj, k: Obj, v: Obj) -> Obj {
        super::ins(cmp, t, k, v)
    }
    /// `setBlack t`.
    pub fn set_black(t: Obj) -> Obj {
        set_color(t, BLACK)
    }
    /// `setRed t`.
    pub fn set_red(t: Obj) -> Obj {
        set_color(t, RED)
    }
    /// `balLeft l k v r`.
    pub fn bal_left(l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
        super::bal_left(l, k, v, r)
    }
    /// `balRight l k v r`.
    pub fn bal_right(l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
        super::bal_right(l, k, v, r)
    }
    /// `appendTrees l r`.
    pub fn append_trees(l: Obj, r: Obj) -> Obj {
        super::append_trees(l, r)
    }
    /// `del x t`.
    pub fn del(cmp: &impl Fn(&Obj, &Obj) -> Ordering, x: &Obj, t: Obj) -> Obj {
        super::del(cmp, x, t)
    }
}
