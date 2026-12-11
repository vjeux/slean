//! `Lean.RBMap` (Lean/Data/RBMap.lean, deprecated in favor of `Std.TreeMap` but still held by
//! some data): Okasaki red-black trees. An `RBMap` is its `RBNode` (the subtype is erased):
//! `leaf` = box(0), `node color l k v r` = constructor 1 with object fields l, k, v, r and the
//! byte color (`red` 0, `black` 1).

use crate::Obj;
use slean_rt::lean::*;
use std::cmp::Ordering;

pub type Cmp = unsafe fn(Obj, Obj) -> Ordering;

const RED: u8 = 0;
const BLACK: u8 = 1;

fn leaf() -> Obj {
    lean_box(0)
}

unsafe fn is_leaf(t: Obj) -> bool {
    lean_is_scalar(t)
}

unsafe fn color(t: Obj) -> u8 {
    unsafe { *lean_ctor_scalar_cptr(t) }
}

unsafe fn is_red(t: Obj) -> bool {
    unsafe { !is_leaf(t) && color(t) == RED }
}

unsafe fn is_black(t: Obj) -> bool {
    unsafe { !is_leaf(t) && color(t) == BLACK }
}

unsafe fn node(c: u8, l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
    unsafe {
        let n = lean_alloc_ctor(1, 4, 1);
        lean_ctor_set(n, 0, l);
        lean_ctor_set(n, 1, k);
        lean_ctor_set(n, 2, v);
        lean_ctor_set(n, 3, r);
        *lean_ctor_scalar_cptr(n) = c;
        n
    }
}

/// The fields of a node (owned), with new references; the node is released.
unsafe fn take(t: Obj) -> (u8, Obj, Obj, Obj, Obj) {
    unsafe {
        let f = (
            color(t),
            lean_ctor_get(t, 0),
            lean_ctor_get(t, 1),
            lean_ctor_get(t, 2),
            lean_ctor_get(t, 3),
        );
        lean_inc(f.1);
        lean_inc(f.2);
        lean_inc(f.3);
        lean_inc(f.4);
        lean_dec(t);
        f
    }
}

/// `balance1 l k v r`: the left child may be red with a red child (all owned).
unsafe fn balance1(l: Obj, kz: Obj, vz: Obj, d: Obj) -> Obj {
    unsafe {
        if is_red(l) {
            let (ll, lr) = (lean_ctor_get(l, 0), lean_ctor_get(l, 3));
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
}

/// `balance2 l k v r`: the right child may be red with a red child (all owned).
unsafe fn balance2(a: Obj, kx: Obj, vx: Obj, r: Obj) -> Obj {
    unsafe {
        if is_red(r) {
            let (rl, rr) = (lean_ctor_get(r, 0), lean_ctor_get(r, 3));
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
}

/// `ins t k v` (all owned).
unsafe fn ins(cmp: Cmp, t: Obj, kx: Obj, vx: Obj) -> Obj {
    unsafe {
        if is_leaf(t) {
            return node(RED, leaf(), kx, vx, leaf());
        }
        let ord = cmp(kx, lean_ctor_get(t, 1));
        let (c, a, ky, vy, b) = take(t);
        match (c == RED, ord) {
            (true, Ordering::Less) => node(RED, ins(cmp, a, kx, vx), ky, vy, b),
            (true, Ordering::Greater) => node(RED, a, ky, vy, ins(cmp, b, kx, vx)),
            (false, Ordering::Less) => balance1(ins(cmp, a, kx, vx), ky, vy, b),
            (false, Ordering::Greater) => balance2(a, ky, vy, ins(cmp, b, kx, vx)),
            (_, Ordering::Equal) => {
                lean_dec(ky);
                lean_dec(vy);
                node(c, a, kx, vx, b)
            }
        }
    }
}

/// `setBlack t` (owned).
unsafe fn set_black(t: Obj) -> Obj {
    unsafe {
        if is_leaf(t) {
            return t;
        }
        let (_, l, k, v, r) = take(t);
        node(BLACK, l, k, v, r)
    }
}

/// `setRed t` (owned).
unsafe fn set_red(t: Obj) -> Obj {
    unsafe {
        if is_leaf(t) {
            return t;
        }
        let (_, l, k, v, r) = take(t);
        node(RED, l, k, v, r)
    }
}

/// `RBNode.insert cmp t k v` (`RBMap.insert`), all owned.
pub unsafe fn insert(cmp: Cmp, t: Obj, k: Obj, v: Obj) -> Obj {
    unsafe {
        if is_red(t) {
            set_black(ins(cmp, t, k, v))
        } else {
            ins(cmp, t, k, v)
        }
    }
}

/// `RBNode.find cmp t k` (borrowed).
pub unsafe fn find(cmp: Cmp, mut t: Obj, k: Obj) -> Option<Obj> {
    unsafe {
        while !is_leaf(t) {
            t = match cmp(k, lean_ctor_get(t, 1)) {
                Ordering::Less => lean_ctor_get(t, 0),
                Ordering::Greater => lean_ctor_get(t, 3),
                Ordering::Equal => return Some(lean_ctor_get(t, 2)),
            };
        }
        None
    }
}

/// `balLeft l k v r` (all owned).
unsafe fn bal_left(l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
    unsafe {
        if is_red(l) {
            let (_, a, kx, vx, b) = take(l);
            return node(RED, node(BLACK, a, kx, vx, b), k, v, r);
        }
        if is_black(r) {
            let (_, a, ky, vy, b) = take(r);
            return balance2(l, k, v, node(RED, a, ky, vy, b));
        }
        if is_red(r) && is_black(lean_ctor_get(r, 0)) {
            let (_, rl, kz, vz, c) = take(r);
            let (_, a, ky, vy, b) = take(rl);
            return node(
                RED,
                node(BLACK, l, k, v, a),
                ky,
                vy,
                balance2(b, kz, vz, set_red(c)),
            );
        }
        node(RED, l, k, v, r)
    }
}

/// `balRight l k v r` (all owned).
unsafe fn bal_right(l: Obj, k: Obj, v: Obj, r: Obj) -> Obj {
    unsafe {
        if is_red(r) {
            let (_, b, ky, vy, c) = take(r);
            return node(RED, l, k, v, node(BLACK, b, ky, vy, c));
        }
        if is_black(l) {
            let (_, a, kx, vx, b) = take(l);
            return balance1(node(RED, a, kx, vx, b), k, v, r);
        }
        if is_red(l) && is_black(lean_ctor_get(l, 3)) {
            let (_, a, kx, vx, lr) = take(l);
            let (_, b, ky, vy, c) = take(lr);
            return node(
                RED,
                balance1(set_red(a), kx, vx, b),
                ky,
                vy,
                node(BLACK, c, k, v, r),
            );
        }
        node(RED, l, k, v, r)
    }
}

/// `appendTrees l r` (owned).
unsafe fn append_trees(l: Obj, r: Obj) -> Obj {
    unsafe {
        if is_leaf(l) {
            return r;
        }
        if is_leaf(r) {
            return l;
        }
        match (color(l), color(r)) {
            (RED, RED) => {
                let (_, a, kx, vx, b) = take(l);
                let (_, c, ky, vy, d) = take(r);
                let bc = append_trees(b, c);
                if is_red(bc) {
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
                if is_red(bc) {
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
}

/// `del x t` (`x` borrowed, `t` owned).
unsafe fn del(cmp: Cmp, x: Obj, t: Obj) -> Obj {
    unsafe {
        if is_leaf(t) {
            return t;
        }
        let ord = cmp(x, lean_ctor_get(t, 1));
        let (_, a, y, v, b) = take(t);
        match ord {
            Ordering::Less => {
                if is_black(a) {
                    bal_left(del(cmp, x, a), y, v, b)
                } else {
                    node(RED, del(cmp, x, a), y, v, b)
                }
            }
            Ordering::Greater => {
                if is_black(b) {
                    bal_right(a, y, v, del(cmp, x, b))
                } else {
                    node(RED, a, y, v, del(cmp, x, b))
                }
            }
            Ordering::Equal => {
                lean_dec(y);
                lean_dec(v);
                append_trees(a, b)
            }
        }
    }
}

/// `RBNode.erase cmp x t` (`RBMap.erase`): `x` borrowed, `t` owned.
pub unsafe fn erase(cmp: Cmp, x: Obj, t: Obj) -> Obj {
    unsafe { set_black(del(cmp, x, t)) }
}
