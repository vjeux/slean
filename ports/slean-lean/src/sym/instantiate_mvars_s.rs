//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/InstantiateMVarsS.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): metavariable instantiation with a maximally shared result.
//!
//! Safe code over lean-types handles; its C entries are
//! generated (by its `#[lean_export]` attributes).

use lean_obj::LArray;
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

/// `instantiateAssignedMVarHeadS? e` (new in v4.37): `e` with its assigned (or delayed assigned,
/// fully applied and fully instantiated) metavariable head replaced by its value, beta reduced and
/// maximally shared; `none` when the head is not such a metavariable.
pub fn instantiate_assigned_mvar_head_s_q(s: &mut SymM<'_>, e: &Expr) -> Res<Option<Expr>> {
    let f = crate::data::vocab::expr::get_app_fn(e);
    let ExprView::Mvar { mvar_id } = f.view() else {
        return Ok(None);
    };
    let mvar_id = mvar_id.clone();
    let (assigned, delayed) = s.inner().with_state(|st| {
        (
            crate::meta::meta_basic::mctx_expr_assignment(st.mctx(), &mvar_id).cloned(),
            crate::meta::meta_basic::mctx_delayed_assignment(st.mctx(), &mvar_id).cloned(),
        )
    });
    let args = crate::data::vocab::expr::get_app_args(e.clone());
    if let Some(val) = assigned {
        // `val` may not be maximally shared, e.g., when assigned by `isDefEq`.
        let val = instantiate_mvars_s(s, val)?;
        return Ok(Some(crate::sym::instantiate_s::beta_s(s, &val, &args)?));
    }
    let Some(d) = delayed else {
        return Ok(None);
    };
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi;
    let fvars = d.fvars().clone();
    if args.len() < fvars.len() {
        return Ok(None);
    }
    let val = instantiate_mvars(s.inner_mut(), Expr::mvar(d.mvar_id_pending().clone()));
    if val.has_expr_mvar() {
        return Ok(None);
    }
    let val = crate::sym::sym_m::share_common(
        s,
        crate::meta::meta_tactic::calls::abstract_(&val, fvars.as_slice()),
    )?;
    let val = crate::sym::instantiate_s::instantiate_rev_range_s(s, &val, 0, fvars.len(), &args)?;
    let rest = LArray::from_vec(args.iter().skip(fvars.len()).cloned().collect());
    Ok(Some(crate::sym::instantiate_s::beta_s(s, &val, &rest)?))
}

/// `instantiateAssignedMVarHeadS? e`.
#[lean_obj::lean_export("Lean.Meta.Sym.instantiateAssignedMVarHeadS?", boxed)]
pub fn entry_instantiate_assigned_mvar_head_s_q(
    s: &mut SymM<'_>,
    e: &Expr,
) -> Res<lean_types::Option<Expr>> {
    Ok(lean_types::Option::from_option(
        instantiate_assigned_mvar_head_s_q(s, e)?,
    ))
}
