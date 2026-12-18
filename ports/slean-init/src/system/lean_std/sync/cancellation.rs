//! `Std.CancellationToken.cancel` and `Std.CancellationContext.cancel` of Lean v4.37.0
//! (src/Std/Sync/CancellationToken.lean, CancellationContext.lean).
//!
//! A token is its `Mutex` of state (a structure of one field): `reason` (an
//! `Option CancellationReason`) and `consumers` (a `Std.Queue` of `normal promise` or
//! `select waiter`). A context holds its `state` (a `Mutex` of `tokens`, a
//! `TreeMap UInt64 (CancellationToken × TreeSet UInt64)`, and the next `id`), its `token`, its
//! `parent?`, and its `id` (a scalar). The tree map, and each token's set of children, is its
//! balanced tree (src/Std/Data/DTreeMap/Internal/Def.lean: `inner size k v l r` or `leaf`; a set's
//! values are `()`), whose lookups, traversal and erasure are ported here as Lean writes them
//! (Queries.lean `Const.get?`, Operations.lean `Const.modify` and `erase`, Balancing.lean
//! `balanceLErase` and `balanceRErase`), so the trees stay the ones compiled Lean code reads and
//! changes.

use super::channel::{
    atomically, dequeue, get, ok, option, promise_resolve, queue_empty, race, set, some,
};
use lean_obj::ffi::FromBoxed as _;
use lean_obj::{Obj, Value as _};

// ----- `CancellationToken`

/// `CancellationToken.Consumer.resolve c`: a normal consumer's promise resolved; a selecting
/// consumer's waiter raced, its promise resolved to `.ok ()` if this call wins.
fn consumer_resolve(c: &Obj) {
    let ctor = c.ctor().expect("a Consumer");
    if ctor.tag() == 0 {
        promise_resolve(ctor.field(0), Obj::boxed(0));
    } else if let Some(promise) = race(ctor.field(0)) {
        promise_resolve(&promise, ok(Obj::boxed(0)));
    }
}

/// `CancellationToken.cancel x reason`: the reason recorded and every waiting consumer resolved,
/// unless the token is cancelled already.
fn token_cancel(token: &Obj, reason: &Obj) {
    atomically(token, |r| {
        let st = get(r);
        let c = st.ctor().expect("a CancellationToken.State");
        if option(c.field(0)).is_some() {
            return;
        }
        let mut remaining = c.field(1).clone();
        let next = Obj::new_ctor(0, [some(reason.clone()), queue_empty()], 0).finish();
        while let Some((consumer, rest)) = dequeue(&remaining) {
            remaining = rest;
            consumer_resolve(&consumer);
        }
        set(r, next);
    });
}

/// `CancellationToken.isCancelled x`.
fn token_is_cancelled(token: &Obj) -> bool {
    atomically(token, |r| {
        option(get(r).ctor().expect("a CancellationToken.State").field(0)).is_some()
    })
}

// ----- the tree map of `UInt64` keys

/// `Impl.leaf`.
fn leaf() -> Obj {
    Obj::boxed(1)
}

/// `Impl.inner size k v l r`.
fn inner(size: usize, k: &Obj, v: &Obj, l: Obj, r: Obj) -> Obj {
    Obj::new_ctor(0, [Obj::boxed(size), k.clone(), v.clone(), l, r], 0).finish()
}

/// An inner node's fields.
struct Node {
    size: usize,
    k: Obj,
    v: Obj,
    l: Obj,
    r: Obj,
}

fn node(t: &Obj) -> Option<Node> {
    let c = t.ctor()?;
    Some(Node {
        size: c.field(0).unbox().expect("a small size"),
        k: c.field(1).clone(),
        v: c.field(2).clone(),
        l: c.field(3).clone(),
        r: c.field(4).clone(),
    })
}

fn size(t: &Obj) -> usize {
    node(t).map_or(0, |n| n.size)
}

/// A boxed `UInt64` key.
fn key(k: &Obj) -> u64 {
    u64::from_boxed(k.clone())
}

const DELTA: usize = 3;
const RATIO: usize = 2;

/// `Impl.Const.get? t k`.
fn tree_get(t: &Obj, k: u64) -> Option<Obj> {
    let n = node(t)?;
    match k.cmp(&key(&n.k)) {
        std::cmp::Ordering::Less => tree_get(&n.l, k),
        std::cmp::Ordering::Greater => tree_get(&n.r, k),
        std::cmp::Ordering::Equal => Some(n.v),
    }
}

/// `Impl.Const.modify k f t`: the value of `k` replaced by `f`'s (the node keeping its size and
/// taking the key looked up).
fn tree_modify(t: &Obj, k: &Obj, f: &dyn Fn(&Obj) -> Obj) -> Obj {
    let Some(n) = node(t) else {
        return leaf();
    };
    match key(k).cmp(&key(&n.k)) {
        std::cmp::Ordering::Less => inner(n.size, &n.k, &n.v, tree_modify(&n.l, k, f), n.r),
        std::cmp::Ordering::Greater => inner(n.size, &n.k, &n.v, n.l, tree_modify(&n.r, k, f)),
        std::cmp::Ordering::Equal => inner(n.size, k, &f(&n.v), n.l, n.r),
    }
}

/// `balanceLErase k v l r`: the node rebalanced after an erasure from its right side.
fn balance_l_erase(k: &Obj, v: &Obj, l: Obj, r: Obj) -> Obj {
    let Some(rn) = node(&r) else {
        let Some(ln) = node(&l) else {
            return inner(1, k, v, leaf(), leaf());
        };
        return match (node(&ln.l), node(&ln.r)) {
            (None, None) => inner(2, k, v, l.clone(), leaf()),
            (None, Some(lr)) => inner(
                3,
                &lr.k,
                &lr.v,
                inner(1, &ln.k, &ln.v, leaf(), leaf()),
                inner(1, k, v, leaf(), leaf()),
            ),
            (Some(_), None) => inner(3, &ln.k, &ln.v, ln.l, inner(1, k, v, leaf(), leaf())),
            (Some(_), Some(lr)) => inner(
                1 + ln.size,
                &ln.k,
                &ln.v,
                ln.l,
                inner(1 + lr.size, k, v, ln.r, leaf()),
            ),
        };
    };
    let rs = rn.size;
    let Some(ln) = node(&l) else {
        return inner(1 + rs, k, v, leaf(), r);
    };
    let ls = ln.size;
    if DELTA * rs < ls {
        let (Some(ll), Some(lr)) = (node(&ln.l), node(&ln.r)) else {
            unreachable!("a balanced tree")
        };
        if lr.size < RATIO * ll.size {
            inner(
                1 + ls + rs,
                &ln.k,
                &ln.v,
                ln.l,
                inner(1 + rs + lr.size, k, v, ln.r, r),
            )
        } else {
            inner(
                1 + ls + rs,
                &lr.k,
                &lr.v,
                inner(1 + ll.size + size(&lr.l), &ln.k, &ln.v, ln.l, lr.l.clone()),
                inner(1 + rs + size(&lr.r), k, v, lr.r.clone(), r),
            )
        }
    } else {
        inner(1 + ls + rs, k, v, l, r)
    }
}

/// `balanceRErase k v l r`: the node rebalanced after an erasure from its left side.
fn balance_r_erase(k: &Obj, v: &Obj, l: Obj, r: Obj) -> Obj {
    let Some(ln) = node(&l) else {
        let Some(rn) = node(&r) else {
            return inner(1, k, v, leaf(), leaf());
        };
        return match (node(&rn.l), node(&rn.r)) {
            (None, None) => inner(2, k, v, leaf(), r.clone()),
            (None, Some(_)) => inner(3, &rn.k, &rn.v, inner(1, k, v, leaf(), leaf()), rn.r),
            (Some(rl), None) => inner(
                3,
                &rl.k,
                &rl.v,
                inner(1, k, v, leaf(), leaf()),
                inner(1, &rn.k, &rn.v, leaf(), leaf()),
            ),
            (Some(rl), Some(_)) => inner(
                1 + rn.size,
                &rn.k,
                &rn.v,
                inner(1 + rl.size, k, v, leaf(), rn.l),
                rn.r,
            ),
        };
    };
    let ls = ln.size;
    let Some(rn) = node(&r) else {
        return inner(1 + ls, k, v, l, leaf());
    };
    let rs = rn.size;
    if rs > DELTA * ls {
        let (Some(rl), Some(rr)) = (node(&rn.l), node(&rn.r)) else {
            unreachable!("a balanced tree")
        };
        if rl.size < RATIO * rr.size {
            inner(
                1 + ls + rs,
                &rn.k,
                &rn.v,
                inner(1 + ls + rl.size, k, v, l, rn.l),
                rn.r,
            )
        } else {
            inner(
                1 + ls + rs,
                &rl.k,
                &rl.v,
                inner(1 + ls + size(&rl.l), k, v, l, rl.l.clone()),
                inner(1 + rr.size + size(&rl.r), &rn.k, &rn.v, rl.r.clone(), rn.r),
            )
        }
    } else {
        inner(1 + ls + rs, k, v, l, r)
    }
}

/// `minView k v l r`: the smallest key and value of `l ++ ⟨k, v⟩ ++ r`, and the tree without them.
fn min_view(k: &Obj, v: &Obj, l: &Obj, r: Obj) -> (Obj, Obj, Obj) {
    let Some(ln) = node(l) else {
        return (k.clone(), v.clone(), r);
    };
    let (dk, dv, dt) = min_view(&ln.k, &ln.v, &ln.l, ln.r);
    (dk, dv, balance_r_erase(k, v, dt, r))
}

/// `maxView k v l r`: the largest key and value of `l ++ ⟨k, v⟩ ++ r`, and the tree without them.
fn max_view(k: &Obj, v: &Obj, l: Obj, r: &Obj) -> (Obj, Obj, Obj) {
    let Some(rn) = node(r) else {
        return (k.clone(), v.clone(), l);
    };
    let (dk, dv, dt) = max_view(&rn.k, &rn.v, rn.l, &rn.r);
    (dk, dv, balance_l_erase(k, v, l, dt))
}

/// `glue l r`: `l ++ r`, from the larger side's extreme.
fn glue(l: Obj, r: Obj) -> Obj {
    let Some(ln) = node(&l) else {
        return r;
    };
    let Some(rn) = node(&r) else {
        return l;
    };
    if ln.size < rn.size {
        let (dk, dv, dt) = min_view(&rn.k, &rn.v, &rn.l, rn.r);
        balance_l_erase(&dk, &dv, l, dt)
    } else {
        let (dk, dv, dt) = max_view(&ln.k, &ln.v, ln.l, &ln.r);
        balance_r_erase(&dk, &dv, dt, r)
    }
}

/// `Impl.erase k t`.
fn tree_erase(t: &Obj, k: u64) -> Obj {
    let Some(n) = node(t) else {
        return leaf();
    };
    match k.cmp(&key(&n.k)) {
        std::cmp::Ordering::Less => balance_r_erase(&n.k, &n.v, tree_erase(&n.l, k), n.r),
        std::cmp::Ordering::Greater => balance_l_erase(&n.k, &n.v, n.l, tree_erase(&n.r, k)),
        std::cmp::Ordering::Equal => glue(n.l, n.r),
    }
}

// ----- `CancellationContext`

/// A context's state with its `tokens` replaced (its `id`, a scalar, kept).
fn with_tokens(state: &Obj, tokens: Obj) -> Obj {
    let id = state.ctor().expect("a CancellationContext.State").u64(0);
    Obj::new_ctor(0, [tokens], 8).u64(0, id).finish()
}

fn tokens(state: &Obj) -> Obj {
    state
        .ctor()
        .expect("a CancellationContext.State")
        .field(0)
        .clone()
}

/// `cancelChildren state id reason` (private): the children of `id`'s token cancelled first,
/// depth first in ascending order (`for tokenId in children`, the set's in-order traversal), then
/// its token, then its entry erased.
fn cancel_children(state: Obj, id: u64, reason: &Obj) -> Obj {
    let Some(entry) = tree_get(&tokens(&state), id) else {
        return state;
    };
    let pair = entry.ctor().expect("a pair");
    let (token, children) = (pair.field(0).clone(), pair.field(1).clone());
    let mut ids = Vec::with_capacity(size(&children));
    tree_keys(&children, &mut ids);
    let mut state = state;
    for child in ids {
        state = cancel_children(state, child, reason);
    }
    token_cancel(&token, reason);
    let erased = tree_erase(&tokens(&state), id);
    with_tokens(&state, erased)
}

/// The keys of the tree `t` in ascending order (`Impl.forIn`'s traversal).
fn tree_keys(t: &Obj, out: &mut Vec<u64>) {
    if let Some(n) = node(t) {
        tree_keys(&n.l, out);
        out.push(key(&n.k));
        tree_keys(&n.r, out);
    }
}

/// `Std.CancellationContext.cancel x reason` (BaseIO): this context's tree of tokens cancelled
/// with `reason` and erased, and the context removed from its parent's children; nothing when its
/// token is cancelled already.
#[lean_obj::lean_export("Std.CancellationContext.cancel", world, boxed)]
pub fn cancel(
    x: lean_types::lean_std::sync::cancellation_context::CancellationContext,
    reason: lean_types::lean_std::sync::cancellation_token::CancellationReason,
) {
    let (x, reason) = (x.as_obj(), reason.as_obj());
    let c = x.ctor().expect("a CancellationContext");
    let (state_mutex, token, parent) = (c.field(0), c.field(1), c.field(2));
    let id = c.u64(0);
    if token_is_cancelled(token) {
        return;
    }
    atomically(state_mutex, |r| {
        let st = cancel_children(get(r), id, reason);
        // A cancelled context no longer counts as its parent's child:
        // `tokens.modify parent (.map (·) (·.erase x.id))`.
        let st = match option(parent) {
            Some(p) => {
                let erase_child = |v: &Obj| {
                    let pair = v.ctor().expect("a pair");
                    let children = tree_erase(pair.field(1), id);
                    Obj::new_ctor(0, [pair.field(0).clone(), children], 0).finish()
                };
                let modified = tree_modify(&tokens(&st), &p, &erase_child);
                with_tokens(&st, modified)
            }
            None => st,
        };
        set(r, st);
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_obj::ffi::IntoBoxed as _;

    fn k(n: u64) -> Obj {
        n.into_boxed()
    }

    /// A perfectly balanced tree of the keys `lo..hi`, each valued by itself.
    fn balanced(lo: u64, hi: u64) -> Obj {
        if lo >= hi {
            return leaf();
        }
        let mid = lo + (hi - lo) / 2;
        let (l, r) = (balanced(lo, mid), balanced(mid + 1, hi));
        inner((hi - lo) as usize, &k(mid), &k(mid), l, r)
    }

    /// The keys in order, checking each node's size and the weight balance (`delta`).
    fn keys(t: &Obj, out: &mut Vec<u64>) -> usize {
        let Some(n) = node(t) else {
            return 0;
        };
        let ls = keys(&n.l, out);
        out.push(key(&n.k));
        let rs = keys(&n.r, out);
        assert_eq!(n.size, ls + rs + 1, "a node's size");
        assert!(
            ls + rs <= 1 || (ls <= DELTA * rs && rs <= DELTA * ls),
            "balanced: {ls} and {rs}"
        );
        ls + rs + 1
    }

    /// spec 002 FR29: `Impl.erase` (Operations.lean, with Balancing.lean's `balanceLErase`,
    /// `balanceRErase` and `glue`): every key erased in turn, from either end and the middle, leaves
    /// a tree with the remaining keys in order, each node's size right and every node balanced.
    #[test]
    fn tree_erasure_keeps_the_tree_balanced() {
        for order in [
            (0..64).collect::<Vec<u64>>(),
            (0..64).rev().collect(),
            (0..64).map(|i| (i * 37) % 64).collect(),
        ] {
            let mut t = balanced(0, 64);
            let mut left: Vec<u64> = (0..64).collect();
            for x in order {
                t = tree_erase(&t, x);
                left.retain(|&y| y != x);
                let mut got = Vec::new();
                keys(&t, &mut got);
                assert_eq!(got, left);
                assert!(tree_get(&t, x).is_none());
            }
            assert!(node(&t).is_none());
        }
        // erasing a key that is absent changes nothing
        let t = balanced(0, 10);
        let mut got = Vec::new();
        keys(&tree_erase(&t, 99), &mut got);
        assert_eq!(got, (0..10).collect::<Vec<_>>());
    }

    fn token() -> Obj {
        let st = Obj::new_ctor(0, [none(), queue_empty()], 0).finish();
        crate::system::lean_std::sync::mutex::mutex_new(st).into_obj()
    }

    fn none() -> Obj {
        Obj::boxed(0)
    }

    /// A `TreeSet UInt64` of `children` (ascending): a balanced tree whose values are `()`.
    fn set_of(children: &[u64]) -> Obj {
        if children.is_empty() {
            return leaf();
        }
        let mid = children.len() / 2;
        let (l, r) = (set_of(&children[..mid]), set_of(&children[mid + 1..]));
        inner(children.len(), &k(children[mid]), &Obj::boxed(0), l, r)
    }

    fn entry(token: &Obj, children: &[u64]) -> Obj {
        Obj::new_ctor(0, [token.clone(), set_of(children)], 0).finish()
    }

    /// spec 002 FR29: `CancellationContext.cancel` (Lean v4.37.0's CancellationContext.lean, whose
    /// children are a `TreeSet`): the context's token and its descendants' are cancelled with the
    /// reason and erased, the context leaves its parent's set of children, and its siblings and
    /// parent stay; a second cancel does nothing.
    #[test]
    fn cancelling_a_context_cancels_its_subtree() {
        // root 0 with children 1, 2, 4, 5 and 6; 1 with child 3
        let toks: Vec<Obj> = (0..7).map(|_| token()).collect();
        let leaf_entry = |i: usize| inner(1, &k(i as u64), &entry(&toks[i], &[]), leaf(), leaf());
        let tree = inner(
            7,
            &k(3),
            &entry(&toks[3], &[]),
            inner(
                3,
                &k(1),
                &entry(&toks[1], &[3]),
                inner(1, &k(0), &entry(&toks[0], &[1, 2, 4, 5, 6]), leaf(), leaf()),
                leaf_entry(2),
            ),
            inner(
                3,
                &k(5),
                &entry(&toks[5], &[]),
                leaf_entry(4),
                leaf_entry(6),
            ),
        );
        let state = Obj::new_ctor(0, [tree], 8).u64(0, 7).finish();
        let state = crate::system::lean_std::sync::mutex::mutex_new(state).into_obj();
        // the context of id 1, forked from 0
        let ctx = Obj::new_ctor(0, [state.clone(), toks[1].clone(), some(k(0))], 8)
            .u64(0, 1)
            .finish();
        // `CancellationReason.shutdown`
        cancel(
            lean_obj::Value::from_obj(ctx.clone()),
            lean_obj::Value::from_obj(Obj::boxed(1)),
        );
        let cancelled: Vec<bool> = toks.iter().map(token_is_cancelled).collect();
        assert_eq!(cancelled, [false, true, false, true, false, false, false]);
        let reason = |t: &Obj| atomically(t, |r| option(get(r).ctor().unwrap().field(0)));
        assert_eq!(reason(&toks[3]).and_then(|r| r.unbox()), Some(1));
        let after = atomically(&state, |r| get(r));
        let mut left = Vec::new();
        keys(&tokens(&after), &mut left);
        assert_eq!(left, [0, 2, 4, 5, 6]);
        // the parent's set of children lost 1, and stays a balanced tree of `()` values
        let root = tree_get(&tokens(&after), 0).unwrap();
        let children = root.ctor().unwrap().field(1).clone();
        let mut ids = Vec::new();
        keys(&children, &mut ids);
        assert_eq!(ids, [2, 4, 5, 6]);
        // the state's next id is kept
        assert_eq!(after.ctor().unwrap().u64(0), 7);
        cancel(
            lean_obj::Value::from_obj(ctx.clone()),
            lean_obj::Value::from_obj(Obj::boxed(2)),
        );
        assert_eq!(reason(&toks[1]).and_then(|r| r.unbox()), Some(1));
        // cancelling the root cancels every remaining descendant, in ascending order
        let root_ctx = Obj::new_ctor(0, [state.clone(), toks[0].clone(), none()], 8)
            .u64(0, 0)
            .finish();
        cancel(
            lean_obj::Value::from_obj(root_ctx),
            lean_obj::Value::from_obj(Obj::boxed(0)),
        );
        assert!(toks.iter().all(token_is_cancelled));
        assert!(node(&tokens(&atomically(&state, |r| get(r)))).is_none());
    }
}

/// `instance : ToString CancellationReason` (Std/Sync/CancellationToken.lean): `deadline`,
/// `shutdown`, `cancel`, or `custom("<msg>")` (the nullary constructors are the scalars 0 to 2,
/// `custom` constructor 3).
#[lean_obj::lean_export("Std.instToStringCancellationReason._lam_0", boxed)]
pub fn inst_to_string_cancellation_reason_lam_0(r: &Obj) -> Obj {
    let s = match r.unbox() {
        Some(0) => "deadline".to_owned(),
        Some(1) => "shutdown".to_owned(),
        Some(2) => "cancel".to_owned(),
        _ => {
            let msg = lean_obj::LString::cast_ref(r.ctor().expect("custom").field(0));
            format!("custom(\"{}\")", msg.as_str())
        }
    };
    lean_obj::LString::new(&s).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_std_insttostringcancellationreason_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_instToStringCancellationReason___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.instToStringCancellationReason", module = "Std.Sync.CancellationToken")] pub c_l_std_insttostringcancellationreason "Std.instToStringCancellationReason" = { obj(p_l_std_insttostringcancellationreason_lam_0_boxed_0()) } }
}
