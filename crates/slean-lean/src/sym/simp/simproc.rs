//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Simproc.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the `Simproc` combinators `andThen`, `orElse` and
//! `tryCatch`, over simprocs given as `SimpM` closures.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

use crate::sym::simp::result::mk_eq_trans_result;
use crate::sym::simp::simp_m::{
    Res, call_simproc, result_is_context_dependent, result_with_context_dependent, sym,
};
use lean_obj::except::LeanException;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::SimpM;
use lean_types::prelude::*;

/// `r₂`, context dependent when the first simproc's `.rfl` was (`cd₁`): elsewhere it might
/// have applied.
fn after_rfl(cd1: bool, r2: SResult) -> SResult {
    if cd1 && !result_is_context_dependent(&r2) {
        result_with_context_dependent(r2)
    } else {
        r2
    }
}

/// `Simproc.andThen f g e₁`: `f`, then `g` on its result unless `f` is done.
pub fn and_then(d: &mut SimpM<'_>, f: &Obj, g: &Obj, e1: Expr) -> Res<SResult> {
    let r = call_simproc(d, f, e1.clone())?;
    match r.view() {
        ResultView::Step { done: true, .. } | ResultView::Rfl { done: true, .. } => Ok(r),
        ResultView::Rfl {
            done: false,
            context_dependent: cd1,
        } => {
            let r2 = call_simproc(d, g, e1)?;
            Ok(after_rfl(cd1, r2))
        }
        ResultView::Step {
            e_prime: e2,
            proof: h1,
            done: false,
            context_dependent: cd1,
        } => {
            let (e2, h1) = (e2.clone(), h1.clone());
            let r2 = call_simproc(d, g, e2.clone())?;
            mk_eq_trans_result(sym(d), &e1, e2, h1, &r2, cd1)
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `Simproc.orElse f g e₁`: `f`, or `g` when `f` did not rewrite and is not done.
pub fn or_else(d: &mut SimpM<'_>, f: &Obj, g: &Obj, e1: Expr) -> Res<SResult> {
    let r = call_simproc(d, f, e1.clone())?;
    match r.view() {
        ResultView::Step { .. } | ResultView::Rfl { done: true, .. } => Ok(r),
        ResultView::Rfl {
            done: false,
            context_dependent: cd1,
        } => {
            let r2 = call_simproc(d, g, e1)?;
            Ok(after_rfl(cd1, r2))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `Simproc.tryCatch f e`: `f e`, or `.rfl` when it throws (interrupts and runtime
/// exceptions, which `tryCatch` does not catch, propagate).
pub fn try_catch(d: &mut SimpM<'_>, f: &Obj, e: Expr) -> Res<SResult> {
    match call_simproc(d, f, e) {
        Ok(r) => Ok(r),
        Err(ex) => {
            if ex.is_interrupt() || ex.is_runtime() {
                Err(ex)
            } else {
                Ok(SResult::rfl(false, false))
            }
        }
    }
}

// ----- entries (the compiled signatures' argument forms)

/// `Simproc.andThen f g e₁`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Simproc.andThen", boxed)]
pub fn entry_and_then(d: &mut SimpM<'_>, f: Obj, g: Obj, e1: Expr) -> Res<SResult> {
    and_then(d, &f, &g, e1)
}

/// `Simproc.orElse f g e₁`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Simproc.orElse", boxed)]
pub fn entry_or_else(d: &mut SimpM<'_>, f: Obj, g: Obj, e1: Expr) -> Res<SResult> {
    or_else(d, &f, &g, e1)
}

/// `Simproc.tryCatch f e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Simproc.tryCatch", boxed)]
pub fn entry_try_catch(d: &mut SimpM<'_>, f: Obj, e: Expr) -> Res<SResult> {
    try_catch(d, &f, e)
}

// ----- `instAndThenSimproc`, `instOrElseSimproc`: `⟨fun f g => f.andThen (g ())⟩` and its
// `orElse` twin, closures of their (exported) lambdas.

/// `g ()`: the second simproc of `f >> g` / `f <|> g`, a thunk.
fn force(g: &Obj) -> Obj {
    lean_obj::closure::Closure::from_obj(g.clone()).apply1(Obj::boxed(0))
}

/// `instAndThenSimproc._lam_0 f g e`: `Simproc.andThen f (g ()) e`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp.instAndThenSimproc._lam_0",
    via = "Lean.Meta.Sym.Simp.SimpM",
    boxed
)]
pub fn entry_inst_and_then_lam_0(d: &mut SimpM<'_>, f: Obj, g: Obj, e: Obj) -> Res<Obj> {
    Ok(and_then(d, &f, &force(&g), Expr::from_obj(e))?.into_obj())
}

/// `instOrElseSimproc._lam_0 f g e`: `Simproc.orElse f (g ()) e`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp.instOrElseSimproc._lam_0",
    via = "Lean.Meta.Sym.Simp.SimpM",
    boxed
)]
pub fn entry_inst_or_else_lam_0(d: &mut SimpM<'_>, f: Obj, g: Obj, e: Obj) -> Res<Obj> {
    Ok(or_else(d, &f, &force(&g), Expr::from_obj(e))?.into_obj())
}

lean_obj::import! {
    pap fn inst_and_then_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_instAndThenSimproc___lam__0___boxed" / 13;
    pap fn inst_or_else_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_instOrElseSimproc___lam__0___boxed" / 13;
}

/// `instAndThenSimproc`: `AndThen.mk` of its lambda (a one-field structure, the closure itself).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp.instAndThenSimproc",
    module = "Lean.Meta.Sym.Simp.Simproc"
)]
pub fn inst_and_then_simproc() -> Obj {
    inst_and_then_pap().into_obj()
}

/// `instOrElseSimproc`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.Simp.instOrElseSimproc",
    module = "Lean.Meta.Sym.Simp.Simproc"
)]
pub fn inst_or_else_simproc() -> Obj {
    inst_or_else_pap().into_obj()
}
