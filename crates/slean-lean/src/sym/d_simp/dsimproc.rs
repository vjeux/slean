//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/DSimp/DSimproc.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): the `DSimproc` combinators `andThen`, `orElse` and
//! `tryCatch`, over dsimprocs given as `DSimpM` closures.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

use crate::sym::d_simp::d_simp_m::{Res, call_dsimproc};
use lean_obj::except::LeanException;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::d_simp::d_simp_m::{Result as DResult, ResultView};
use lean_types::monad::DSimpM;
use lean_types::prelude::*;

/// `DSimproc.andThen f g e₁`: `f`, then `g` on its result unless `f` is done.
pub fn and_then(d: &mut DSimpM<'_>, f: &Obj, g: &Obj, e1: Expr) -> Res<DResult> {
    and_then_with(
        d,
        |d, e| call_dsimproc(d, f, e),
        |d, e| call_dsimproc(d, g, e),
        e1,
    )
}

/// `DSimproc.andThen f g e₁` over Rust dsimprocs.
pub fn and_then_with(
    d: &mut DSimpM<'_>,
    f: impl FnOnce(&mut DSimpM<'_>, Expr) -> Res<DResult>,
    g: impl FnOnce(&mut DSimpM<'_>, Expr) -> Res<DResult>,
    e1: Expr,
) -> Res<DResult> {
    let r = f(d, e1.clone())?;
    match r.view() {
        ResultView::Rfl { done: true } | ResultView::Step { done: true, .. } => Ok(r),
        ResultView::Rfl { done: false } => g(d, e1),
        ResultView::Step {
            e_prime: e2,
            done: false,
        } => {
            let e2 = e2.clone();
            match g(d, e2.clone())?.view() {
                ResultView::Rfl { done } => Ok(DResult::step(e2, done)),
                ResultView::Step { e_prime: e3, done } => Ok(DResult::step(e3.clone(), done)),
                ResultView::_Phantom(..) => unreachable!(),
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `DSimproc.orElse f g e₁`: `f`, or `g` when `f` did not rewrite and is not done.
pub fn or_else(d: &mut DSimpM<'_>, f: &Obj, g: &Obj, e1: Expr) -> Res<DResult> {
    let r = call_dsimproc(d, f, e1.clone())?;
    match r.view() {
        ResultView::Step { .. } | ResultView::Rfl { done: true } => Ok(r),
        ResultView::Rfl { done: false } => call_dsimproc(d, g, e1),
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `DSimproc.tryCatch f e`: `f e`, or `.rfl` when it throws (interrupts and runtime
/// exceptions, which `tryCatch` does not catch, propagate).
pub fn try_catch(d: &mut DSimpM<'_>, f: &Obj, e: Expr) -> Res<DResult> {
    match call_dsimproc(d, f, e) {
        Ok(r) => Ok(r),
        Err(ex) => {
            if ex.is_interrupt() || ex.is_runtime() {
                Err(ex)
            } else {
                Ok(DResult::rfl(false))
            }
        }
    }
}

// ----- entries (the compiled signatures' argument forms)

/// `DSimproc.andThen f g e₁`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.DSimproc.andThen", boxed)]
pub fn entry_and_then(d: &mut DSimpM<'_>, f: Obj, g: Obj, e1: Expr) -> Res<DResult> {
    and_then(d, &f, &g, e1)
}

/// `DSimproc.orElse f g e₁`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.DSimproc.orElse", boxed)]
pub fn entry_or_else(d: &mut DSimpM<'_>, f: Obj, g: Obj, e1: Expr) -> Res<DResult> {
    or_else(d, &f, &g, e1)
}

/// `DSimproc.tryCatch f e`.
#[lean_obj::lean_export("Lean.Meta.Sym.DSimp.DSimproc.tryCatch", boxed)]
pub fn entry_try_catch(d: &mut DSimpM<'_>, f: Obj, e: Expr) -> Res<DResult> {
    try_catch(d, &f, e)
}

// ----- `instAndThenDSimproc`, `instOrElseDSimproc`: `⟨fun f g => f.andThen (g ())⟩` and its
// `orElse` twin, closures of their (exported) lambdas.

/// `g ()`: the second dsimproc of `f >> g` / `f <|> g`, a thunk.
fn force(g: &Obj) -> Obj {
    lean_obj::closure::Closure::from_obj(g.clone()).apply1(Obj::boxed(0))
}

/// `instAndThenDSimproc._lam_0 f g e`: `DSimproc.andThen f (g ()) e`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.DSimp.instAndThenDSimproc._lam_0",
    via = "Lean.Meta.Sym.DSimp.DSimpM",
    boxed
)]
pub fn entry_inst_and_then_lam_0(d: &mut DSimpM<'_>, f: Obj, g: Obj, e: Obj) -> Res<Obj> {
    Ok(and_then(d, &f, &force(&g), Expr::from_obj(e))?.into_obj())
}

/// `instOrElseDSimproc._lam_0 f g e`: `DSimproc.orElse f (g ()) e`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.DSimp.instOrElseDSimproc._lam_0",
    via = "Lean.Meta.Sym.DSimp.DSimpM",
    boxed
)]
pub fn entry_inst_or_else_lam_0(d: &mut DSimpM<'_>, f: Obj, g: Obj, e: Obj) -> Res<Obj> {
    Ok(or_else(d, &f, &force(&g), Expr::from_obj(e))?.into_obj())
}

lean_obj::import! {
    pap fn inst_and_then_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_instAndThenDSimproc___lam__0___boxed" / 13;
    pap fn inst_or_else_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_DSimp_instOrElseDSimproc___lam__0___boxed" / 13;
}

/// `instAndThenDSimproc`: `AndThen.mk` of its lambda (a one-field structure, the closure itself).
#[lean_obj::lean_export(
    "Lean.Meta.Sym.DSimp.instAndThenDSimproc",
    module = "Lean.Meta.Sym.DSimp.DSimproc"
)]
pub fn inst_and_then_dsimproc() -> Obj {
    inst_and_then_pap().into_obj()
}

/// `instOrElseDSimproc`.
#[lean_obj::lean_export(
    "Lean.Meta.Sym.DSimp.instOrElseDSimproc",
    module = "Lean.Meta.Sym.DSimp.DSimproc"
)]
pub fn inst_or_else_dsimproc() -> Obj {
    inst_or_else_pap().into_obj()
}
