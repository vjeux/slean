//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Result.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): operations on `simp` results, and chaining two steps by
//! `Eq.trans`.
//!
//! Safe code over lean-types handles; its C entries are generated (by its
//! `#[lean_export]` attributes).

use crate::name;
use crate::sym::infer_type::{get_level, infer_type};
use crate::sym::simp::simp_m::{Res, mk_app_n, mk_const, mk_rfl_result_cd};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::SymM;
use lean_types::prelude::*;

name! {
    EQ_TRANS = "Eq.trans",
}

/// `r.isRfl`: `rfl` and not final.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Result.isRfl", boxed)]
pub fn result_is_rfl(r: &SResult) -> bool {
    matches!(r.view(), ResultView::Rfl { done: false, .. })
}

/// `mkEqTrans e₁ e₂ h₁ e₃ h₂`: `Eq.trans h₁ h₂ : e₁ = e₃`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.mkEqTrans", boxed)]
pub fn mk_eq_trans(
    s: &mut SymM<'_>,
    e1: Expr,
    e2: Expr,
    h1: Expr,
    e3: Expr,
    h2: Expr,
) -> Res<Expr> {
    let alpha = infer_type(s, e1.clone())?;
    let u = get_level(s, alpha.clone())?;
    let c = mk_const(EQ_TRANS.get(), vec![u]);
    Ok(mk_app_n(c, vec![alpha, e1, e2, e3, h1, h2]))
}

/// `mkEqTransResult e₁ e₂ h₁ r₂ cd₁`: the step `e₁ = e₂` by `h₁` followed by `r₂` (on `e₂`);
/// context-dependent if either is.
pub fn mk_eq_trans_result(
    s: &mut SymM<'_>,
    e1: &Expr,
    e2: Expr,
    h1: Expr,
    r2: &SResult,
    cd1: bool,
) -> Res<SResult> {
    match r2.view() {
        ResultView::Rfl {
            done,
            context_dependent: cd2,
        } => Ok(SResult::step(e2, h1, done, cd1 || cd2)),
        ResultView::Step {
            e_prime: e3,
            proof: h2,
            done,
            context_dependent: cd2,
        } => {
            let h = mk_eq_trans(s, e1.clone(), e2, h1, e3.clone(), h2.clone())?;
            Ok(SResult::step(e3.clone(), h, done, cd1 || cd2))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `r.markAsDone`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Result.markAsDone")]
pub fn result_mark_as_done(r: SResult) -> SResult {
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => SResult::rfl(true, context_dependent),
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => SResult::step(e_prime.clone(), proof.clone(), true, context_dependent),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `r.markAsNotDone`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Result.markAsNotDone")]
pub fn result_mark_as_not_done(r: SResult) -> SResult {
    match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => mk_rfl_result_cd(context_dependent),
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => SResult::step(e_prime.clone(), proof.clone(), false, context_dependent),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `Result.getResultExpr e r`: the simplified term, `e` when unchanged.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Result.getResultExpr", boxed)]
pub fn result_get_result_expr(e: &Expr, r: &SResult) -> Expr {
    match r.view() {
        ResultView::Rfl { .. } => e.clone(),
        ResultView::Step { e_prime, .. } => e_prime.clone(),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `mkEqTransResult e₁ e₂ h₁ r₂ cd₁` (the compiled signature's argument forms).
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.mkEqTransResult", boxed)]
pub fn entry_mk_eq_trans_result(
    s: &mut SymM<'_>,
    e1: Expr,
    e2: Expr,
    h1: Expr,
    r2: SResult,
    cd1: bool,
) -> Res<SResult> {
    mk_eq_trans_result(s, &e1, e2, h1, &r2, cd1)
}
