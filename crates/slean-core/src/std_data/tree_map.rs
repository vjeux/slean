//! `Std.TreeMap`/`Std.DTreeMap` (Std/Data/DTreeMap/Internal/{Def,Balancing,Operations}.lean):
//! weight-balanced trees, as Lean lays them out. `TreeMap`, `DTreeMap` and their well-formedness
//! wrappers are erased, so a map is its `Impl` tree: `inner size k v l r` is constructor 0 with
//! five object fields, `leaf` is `box(1)`. `NameMap α` is `TreeMap Name α Name.quickCmp`.

use crate::Obj;
use slean_rt::lean::*;
use std::cmp::Ordering;

/// `delta` and `ratio` of the balancing invariant (Def.lean).
const DELTA: usize = 3;
const RATIO: usize = 2;

/// The comparison a map is ordered by (its `Ord` instance).
pub type Cmp = unsafe fn(Obj, Obj) -> Ordering;

/// `Impl.leaf`.
pub fn leaf() -> Obj {
    lean_box(1)
}

unsafe fn is_leaf(t: Obj) -> bool {
    lean_is_scalar(t)
}

/// `Impl.size` (`leaf` has size 0); sizes stay small enough to be scalars.
pub unsafe fn size(t: Obj) -> usize {
    unsafe {
        if is_leaf(t) {
            0
        } else {
            lean_unbox(lean_ctor_get(t, 0))
        }
    }
}

/// `Impl.inner sz k v l r`, all owned.
unsafe fn inner(sz: usize, k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    unsafe {
        let n = lean_alloc_ctor(0, 5, 0);
        lean_ctor_set(n, 0, lean_box(sz));
        lean_ctor_set(n, 1, k);
        lean_ctor_set(n, 2, v);
        lean_ctor_set(n, 3, l);
        lean_ctor_set(n, 4, r);
        n
    }
}

/// The fields of an inner node `t` (owned), with new references to them; `t` is released.
unsafe fn take(t: Obj) -> (usize, Obj, Obj, Obj, Obj) {
    unsafe {
        let f = (
            size(t),
            lean_ctor_get(t, 1),
            lean_ctor_get(t, 2),
            lean_ctor_get(t, 3),
            lean_ctor_get(t, 4),
        );
        lean_inc(f.1);
        lean_inc(f.2);
        lean_inc(f.3);
        lean_inc(f.4);
        lean_dec(t);
        f
    }
}

/// `inner 1 k v leaf leaf`.
unsafe fn singleton(k: Obj, v: Obj) -> Obj {
    unsafe { inner(1, k, v, leaf(), leaf()) }
}

/// `balanceL!`: rebalances after the left subtree grew by at most one (all owned).
unsafe fn balance_l(k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    unsafe {
        if is_leaf(r) {
            if is_leaf(l) {
                return singleton(k, v);
            }
            let (ls, lk, lv, ll, lr) = take(l);
            return match (is_leaf(ll), is_leaf(lr)) {
                (true, true) => inner(2, k, v, inner(1, lk, lv, ll, lr), leaf()),
                (true, false) => {
                    let (_, lrk, lrv, lrl, lrr) = take(lr);
                    lean_dec(lrl);
                    lean_dec(lrr);
                    inner(3, lrk, lrv, singleton(lk, lv), singleton(k, v))
                }
                (false, true) => inner(3, lk, lv, ll, singleton(k, v)),
                (false, false) => {
                    let lrs = size(lr);
                    let _ = ls;
                    inner(1 + ls, lk, lv, ll, inner(1 + lrs, k, v, lr, leaf()))
                }
            };
        }
        let rs = size(r);
        if is_leaf(l) {
            return inner(1 + rs, k, v, l, r);
        }
        let ls = size(l);
        if ls > DELTA * rs {
            let (_, lk, lv, ll, lr) = take(l);
            let (lls, lrs) = (size(ll), size(lr));
            if is_leaf(ll) || is_leaf(lr) {
                // `panic! "balanceL! input was not balanced"`: unreachable from balanced inputs.
                return inner(1 + ls + rs, k, v, inner(ls, lk, lv, ll, lr), r);
            }
            if lrs < RATIO * lls {
                inner(1 + ls + rs, lk, lv, ll, inner(1 + rs + lrs, k, v, lr, r))
            } else {
                let (_, lrk, lrv, lrl, lrr) = take(lr);
                let (lrls, lrrs) = (size(lrl), size(lrr));
                inner(
                    1 + ls + rs,
                    lrk,
                    lrv,
                    inner(1 + lls + lrls, lk, lv, ll, lrl),
                    inner(1 + rs + lrrs, k, v, lrr, r),
                )
            }
        } else {
            inner(1 + ls + rs, k, v, l, r)
        }
    }
}

/// `balanceR!`: rebalances after the right subtree grew by at most one (all owned).
unsafe fn balance_r(k: Obj, v: Obj, l: Obj, r: Obj) -> Obj {
    unsafe {
        if is_leaf(l) {
            if is_leaf(r) {
                return singleton(k, v);
            }
            let (rs, rk, rv, rl, rr) = take(r);
            return match (is_leaf(rl), is_leaf(rr)) {
                (true, true) => inner(2, k, v, leaf(), inner(1, rk, rv, rl, rr)),
                (true, false) => inner(3, rk, rv, singleton(k, v), rr),
                (false, true) => {
                    let (_, rlk, rlv, rll, rlr) = take(rl);
                    lean_dec(rll);
                    lean_dec(rlr);
                    inner(3, rlk, rlv, singleton(k, v), singleton(rk, rv))
                }
                (false, false) => {
                    let rls = size(rl);
                    inner(1 + rs, rk, rv, inner(1 + rls, k, v, leaf(), rl), rr)
                }
            };
        }
        let ls = size(l);
        if is_leaf(r) {
            return inner(1 + ls, k, v, l, r);
        }
        let rs = size(r);
        if rs > DELTA * ls {
            let (_, rk, rv, rl, rr) = take(r);
            let (rls, rrs) = (size(rl), size(rr));
            if is_leaf(rl) || is_leaf(rr) {
                return inner(1 + ls + rs, k, v, l, inner(rs, rk, rv, rl, rr));
            }
            if rls < RATIO * rrs {
                inner(1 + ls + rs, rk, rv, inner(1 + ls + rls, k, v, l, rl), rr)
            } else {
                let (_, rlk, rlv, rll, rlr) = take(rl);
                let (rlls, rlrs) = (size(rll), size(rlr));
                inner(
                    1 + ls + rs,
                    rlk,
                    rlv,
                    inner(1 + ls + rlls, k, v, l, rll),
                    inner(1 + rrs + rlrs, rk, rv, rlr, rr),
                )
            }
        } else {
            inner(1 + ls + rs, k, v, l, r)
        }
    }
}

/// `Impl.insert k v t` (`TreeMap.insert t k v`): replaces the value and key of an equal key
/// (all owned).
pub unsafe fn insert(cmp: Cmp, k: Obj, v: Obj, t: Obj) -> Obj {
    unsafe {
        if is_leaf(t) {
            return singleton(k, v);
        }
        match cmp(k, lean_ctor_get(t, 1)) {
            Ordering::Less => {
                let (_, k2, v2, l, r) = take(t);
                balance_l(k2, v2, insert(cmp, k, v, l), r)
            }
            Ordering::Greater => {
                let (_, k2, v2, l, r) = take(t);
                balance_r(k2, v2, l, insert(cmp, k, v, r))
            }
            Ordering::Equal => {
                let (sz, k2, v2, l, r) = take(t);
                lean_dec(k2);
                lean_dec(v2);
                inner(sz, k, v, l, r)
            }
        }
    }
}

/// `minView!`: the smallest binding of `l ++ ⟨k, v⟩ ++ r` and the tree without it (all owned).
unsafe fn min_view(k: Obj, v: Obj, l: Obj, r: Obj) -> (Obj, Obj, Obj) {
    unsafe {
        if is_leaf(l) {
            return (k, v, r);
        }
        let (_, k2, v2, l2, r2) = take(l);
        let (dk, dv, dt) = min_view(k2, v2, l2, r2);
        (dk, dv, balance_r(k, v, dt, r))
    }
}

/// `maxView!`: the largest binding of `l ++ ⟨k, v⟩ ++ r` and the tree without it (all owned).
unsafe fn max_view(k: Obj, v: Obj, l: Obj, r: Obj) -> (Obj, Obj, Obj) {
    unsafe {
        if is_leaf(r) {
            return (k, v, l);
        }
        let (_, k2, v2, l2, r2) = take(r);
        let (dk, dv, dt) = max_view(k2, v2, l2, r2);
        (dk, dv, balance_l(k, v, l, dt))
    }
}

/// `glue!`: the tree `l ++ r` (owned).
unsafe fn glue(l: Obj, r: Obj) -> Obj {
    unsafe {
        if is_leaf(l) {
            return r;
        }
        if is_leaf(r) {
            return l;
        }
        if size(l) < size(r) {
            let (_, k, v, rl, rr) = take(r);
            let (dk, dv, dt) = min_view(k, v, rl, rr);
            balance_l(dk, dv, l, dt)
        } else {
            let (_, k, v, ll, lr) = take(l);
            let (dk, dv, dt) = max_view(k, v, ll, lr);
            balance_r(dk, dv, dt, r)
        }
    }
}

/// `Impl.erase k t` (`TreeMap.erase t k`): `k` borrowed, `t` owned.
pub unsafe fn erase(cmp: Cmp, k: Obj, t: Obj) -> Obj {
    unsafe {
        if is_leaf(t) {
            return t;
        }
        match cmp(k, lean_ctor_get(t, 1)) {
            Ordering::Less => {
                let (_, k2, v2, l, r) = take(t);
                balance_r(k2, v2, erase(cmp, k, l), r)
            }
            Ordering::Greater => {
                let (_, k2, v2, l, r) = take(t);
                balance_l(k2, v2, l, erase(cmp, k, r))
            }
            Ordering::Equal => {
                let (_, k2, v2, l, r) = take(t);
                lean_dec(k2);
                lean_dec(v2);
                glue(l, r)
            }
        }
    }
}

/// `Impl.get? t k` (`TreeMap.get?`): the value of a key equal to `k` (all borrowed).
pub unsafe fn get(cmp: Cmp, mut t: Obj, k: Obj) -> Option<Obj> {
    unsafe {
        while !is_leaf(t) {
            t = match cmp(k, lean_ctor_get(t, 1)) {
                Ordering::Less => lean_ctor_get(t, 3),
                Ordering::Greater => lean_ctor_get(t, 4),
                Ordering::Equal => return Some(lean_ctor_get(t, 2)),
            };
        }
        None
    }
}

/// `TreeMap.contains` (borrowed).
pub unsafe fn contains(cmp: Cmp, t: Obj, k: Obj) -> bool {
    unsafe { get(cmp, t, k).is_some() }
}

/// In-order traversal (`foldl`), borrowed.
pub unsafe fn for_each(t: Obj, f: &mut impl FnMut(Obj, Obj)) {
    unsafe {
        if is_leaf(t) {
            return;
        }
        for_each(lean_ctor_get(t, 3), f);
        f(lean_ctor_get(t, 1), lean_ctor_get(t, 2));
        for_each(lean_ctor_get(t, 4), f);
    }
}
