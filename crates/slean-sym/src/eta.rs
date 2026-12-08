//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Eta.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): eta-reduction of `Sym` terms. `etaReduceWithCache` and
//! `etaReduceAll` (`CoreM`, with `withIncRecDepth`) still forward to Lean's compiled code.
//!
//! On lean-types' handles (SAFETY.md), calling compiled Lean through lean-calls; the entry points
//! below still take raw pointers until IR's `export!`.

use lean_obj::Nat;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;

use lean_calls::lean::expr::{
    has_loose_b_var as has_loose_bvar, lower_loose_b_vars as lower_loose_bvars,
};

/// `hasLooseBVarsInRange e n`: a loose bound variable with index below `n`.
pub fn has_loose_bvars_in_range(e: &Expr, n: usize) -> bool {
    e.loose_bvar_range() > 0 && (0..n).rev().any(|i| has_loose_bvar(e, &Nat::small(i)))
}

/// `etaReduceAux body n i default`: `f` when `body` is `f (.bvar (n-1)) ... (.bvar 0)` (after
/// `i` of them) and `f` has no loose bound variable below `n`, lowered by `n`; else `default`.
fn eta_reduce_aux(mut body: &Expr, n: usize, mut i: usize, default: &Expr) -> Expr {
    let mut m = n;
    loop {
        if m == 0 {
            return if has_loose_bvars_in_range(body, n) {
                default.clone()
            } else {
                lower_loose_bvars(body, &Nat::small(n), &Nat::small(n))
            };
        }
        // `.app f (.bvar j)` with `j == i`.
        let ExprView::App { r#fn: f, arg } = body.view() else {
            return default.clone();
        };
        let ExprView::Bvar { de_bruijn_index: j } = arg.view() else {
            return default.clone();
        };
        if j.to_small() != Some(i) {
            return default.clone();
        }
        body = f;
        m -= 1;
        i += 1;
    }
}

/// `etaReduce e`: `f` for `fun x₁ ... xₙ => f x₁ ... xₙ` with `f` free of the `xᵢ`, else `e`
/// itself (so pointer equality tells whether it reduced).
pub fn eta_reduce(e: &Expr) -> Expr {
    if !matches!(e.view(), ExprView::Lam { .. }) {
        return e.clone();
    }
    let mut body = e;
    let mut n = 0;
    while let ExprView::Lam { body: b, .. } = body.view() {
        body = b;
        n += 1;
    }
    eta_reduce_aux(body, n, 0, e)
}

/// `isEtaReducible e`.
pub fn is_eta_reducible(e: &Expr) -> bool {
    !eta_reduce(e).ptr_eq(e)
}
