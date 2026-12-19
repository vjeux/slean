//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Types.lean`, the congruence table's key
//! functions: `hashRoot`, `hasSameRoot`, `useFunCC'`, `congrHash` and `isCongruent` (the
//! `Hashable`/`BEq` instances of `CongrKey` call them).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::name;
use crate::sym::expr_match::safe::app_args;
use lean_obj::{Obj, Value};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::types::ENode;
use lean_types::prelude::*;
use slean_rt::containers::PersistentHashMapExt;

/// `match_expr e with | c a₁ … aₙ`: the arguments when `e` matches (slean-sym's `match_expr` spine:
/// `cleanupAnnotations` on the discriminant and on each function prefix).
fn match_app(e: &Expr, c: &lean_types::init::prelude::Name, n: usize) -> Option<Vec<Expr>> {
    app_args(e, c, n)
}

name! {
    NESTED_PROOF = "Lean.Grind.nestedProof",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    EQ = "Eq",
}

type ENodeMap = PersistentHashMap<ExprPtr, ENode>;

fn map(enodes: &Obj) -> &ENodeMap {
    PersistentHashMap::cast_ref(enodes)
}

/// `hashPtrExpr e` (`Sym/ExprPtr.lean`): the address, shifted right by 3.
fn hash_ptr(e: &Expr) -> u64 {
    (e.obj().addr() >> 3) as u64
}

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash;

fn find<'a>(enodes: &'a ENodeMap, e: &Expr) -> Option<&'a ENode> {
    enodes.find(&ExprPtr::mk(e.clone()))
}

/// `hashRoot enodes e` (private): the address hash of `e`'s root (of `e` when not internalized).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hashRoot",
    boxed
)]
pub fn hash_root(enodes: &Obj, e: &Expr) -> u64 {
    match find(map(enodes), e) {
        Some(n) => hash_ptr(n.root()),
        None => hash_ptr(e),
    }
}

/// `hasSameRoot enodes a b` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.hasSameRoot",
    boxed
)]
pub fn has_same_root(enodes: &Obj, a: &Expr, b: &Expr) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    let m = map(enodes);
    let (Some(n1), Some(n2)) = (find(m, a), find(m, b)) else {
        return false;
    };
    n1.root().ptr_eq(n2.root())
}

/// `useFunCC' enodes e` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.useFunCC'",
    boxed
)]
pub fn use_fun_cc_prime(enodes: &Obj, e: &Expr) -> bool {
    find(map(enodes), e).is_some_and(|n| n.fun_cc())
}

/// `congrHash.goEq lhs rhs`: symmetric in the two sides.
fn hash_eq(enodes: &Obj, lhs: &Expr, rhs: &Expr) -> u64 {
    let h1 = hash_root(enodes, lhs);
    let h2 = hash_root(enodes, rhs);
    if h1 > h2 {
        mix_hash(h2, h1)
    } else {
        mix_hash(h1, h2)
    }
}

/// `congrHash enodes e` (private): the hash of `e` up to the roots of its arguments.
pub fn congr_hash(enodes: &Obj, e: &Expr) -> u64 {
    if let ExprView::ForallE {
        binder_type, body, ..
    } = e.view()
    {
        return mix_hash(hash_root(enodes, binder_type), hash_root(enodes, body));
    }
    if let Some(a) = match_app(e, NESTED_PROOF.get(), 2) {
        return hash_root(enodes, &a[0]);
    }
    if let Some(a) = match_app(e, NESTED_DECIDABLE.get(), 2) {
        return mix_hash(13, hash_root(enodes, &a[0]));
    }
    if let Some(a) = match_app(e, EQ.get(), 3) {
        return hash_eq(enodes, &a[1], &a[2]);
    }
    match e.view() {
        ExprView::App { r#fn, arg } => {
            if use_fun_cc_prime(enodes, e) {
                return mix_hash(hash_root(enodes, r#fn), hash_root(enodes, arg));
            }
            // `congrHash.go f r`: the arguments' root hashes folded right to left, then the head's.
            let mut r = hash_root(enodes, arg);
            let mut f = r#fn;
            loop {
                match f.view() {
                    ExprView::App { r#fn, arg } => {
                        r = mix_hash(r, hash_root(enodes, arg));
                        f = r#fn;
                    }
                    _ => return mix_hash(r, hash_root(enodes, f)),
                }
            }
        }
        _ => hash_root(enodes, e),
    }
}

/// `congrHash`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.congrHash",
    boxed
)]
pub fn entry_congr_hash(enodes: &Obj, e: Expr) -> u64 {
    congr_hash(enodes, &e)
}

/// `isCongruent enodes e₁ e₂` (private): `e₁` and `e₂` are congruent under the current roots.
pub fn is_congruent(enodes: &Obj, e1: &Expr, e2: &Expr) -> bool {
    if let ExprView::ForallE {
        binder_type: d1,
        body: b1,
        ..
    } = e1.view()
    {
        return match e2.view() {
            ExprView::ForallE {
                binder_type: d2,
                body: b2,
                ..
            } => has_same_root(enodes, d1, d2) && has_same_root(enodes, b1, b2),
            _ => false,
        };
    }
    if let Some(a1) = match_app(e1, NESTED_PROOF.get(), 2) {
        return match match_app(e2, NESTED_PROOF.get(), 2) {
            Some(a2) => has_same_root(enodes, &a1[0], &a2[0]),
            None => false,
        };
    }
    if let Some(a1) = match_app(e1, NESTED_DECIDABLE.get(), 2) {
        return match match_app(e2, NESTED_DECIDABLE.get(), 2) {
            Some(a2) => has_same_root(enodes, &a1[0], &a2[0]),
            None => false,
        };
    }
    if let Some(a1) = match_app(e1, EQ.get(), 3) {
        let Some(a2) = match_app(e2, EQ.get(), 3) else {
            return false;
        };
        let (l1, r1, l2, r2) = (&a1[1], &a1[2], &a2[1], &a2[2]);
        return (has_same_root(enodes, l1, l2) && has_same_root(enodes, r1, r2))
            || (has_same_root(enodes, l1, r2) && has_same_root(enodes, r1, l2));
    }
    let ExprView::App { r#fn: f, arg: a } = e1.view() else {
        return false;
    };
    let ExprView::App { r#fn: g, arg: b } = e2.view() else {
        return false;
    };
    if use_fun_cc_prime(enodes, e1) {
        return use_fun_cc_prime(enodes, e2)
            && has_same_root(enodes, a, b)
            && has_same_root(enodes, f, g);
    }
    if use_fun_cc_prime(enodes, e2) {
        return false;
    }
    if !has_same_root(enodes, a, b) {
        return false;
    }
    // `isCongruent.go f g`: argument by argument, then the heads.
    let (mut x, mut y) = (f, g);
    loop {
        match (x.view(), y.view()) {
            (ExprView::App { r#fn: xf, arg: xa }, ExprView::App { r#fn: yf, arg: ya }) => {
                if !has_same_root(enodes, xa, ya) {
                    return false;
                }
                x = xf;
                y = yf;
            }
            (ExprView::App { .. }, _) | (_, ExprView::App { .. }) => return false,
            _ => return has_same_root(enodes, x, y),
        }
    }
}

/// `isCongruent`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.isCongruent",
    boxed
)]
pub fn entry_is_congruent(enodes: &Obj, e1: Expr, e2: Expr) -> bool {
    is_congruent(enodes, &e1, &e2)
}
