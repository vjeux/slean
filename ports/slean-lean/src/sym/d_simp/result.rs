//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/Result.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): operations on `dsimp` results.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultView};
use lean_types::prelude::*;

/// `r.markAsDone`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Result.markAsDone")]
pub fn result_mark_as_done(r: DResult) -> DResult {
    match r.view() {
        ResultView::Rfl { .. } => DResult::rfl(true),
        ResultView::Step { e_prime, .. } => DResult::step(e_prime.clone(), true),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `Result.getResultExpr e r`: the simplified term, `e` when unchanged.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.Result.getResultExpr", boxed)]
pub fn result_get_result_expr(e: &Expr, r: &DResult) -> Expr {
    match r.view() {
        ResultView::Rfl { .. } => e.clone(),
        ResultView::Step { e_prime, .. } => e_prime.clone(),
        ResultView::_Phantom(..) => unreachable!(),
    }
}
