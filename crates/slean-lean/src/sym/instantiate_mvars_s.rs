//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/InstantiateMVarsS.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): metavariable instantiation with a maximally shared result.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::{MetaM, SymM};
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// `instantiateMVars e` in `MetaM` (Lean/MetavarContext.lean): the metavariable context updated.
fn instantiate_mvars(m: &mut MetaM<'_>, e: Expr) -> Expr {
    if !(e.has_expr_mvar() || e.has_level_mvar()) {
        return e;
    }
    let mctx = m.with_state(|st| st.mctx().clone());
    let r = crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(mctx, e);
    let (e, mctx) = (r.fst().clone(), r.snd().clone());
    m.state().update(|st| st.with_mctx(mctx));
    e
}

/// `instantiateMVarsS e`: `e` with its metavariables instantiated, maximally shared.
#[lean_obj::lean_export("Lean.Meta.Sym.instantiateMVarsS", boxed)]
pub fn instantiate_mvars_s(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    if !(e.has_expr_mvar() || e.has_level_mvar()) {
        return Ok(e);
    }
    let e = instantiate_mvars(s.inner_mut(), e);
    crate::sym::sym_m::share_common(s, e)
}

/// `instantiateMVarsIfMVarAppS e`: only when the head of `e` is a metavariable.
#[lean_obj::lean_export("Lean.Meta.Sym.instantiateMVarsIfMVarAppS", boxed)]
pub fn instantiate_mvars_if_mvar_app_s(s: &mut SymM<'_>, e: Expr) -> Res<Expr> {
    let mut f = &e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    if matches!(f.view(), ExprView::Mvar { .. }) {
        instantiate_mvars_s(s, e)
    } else {
        Ok(e)
    }
}
