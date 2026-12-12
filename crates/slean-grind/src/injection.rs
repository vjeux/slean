//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Injection.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): grind's internal `injection?` on the latest hypothesis `c a = c b`.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::handles::Res;
use crate::meta_calls::infer_type;
use lean_calls::lean::expr::head_beta;
use lean_calls::lean::local_context::r_type as local_decl_type;
use lean_calls::lean::meta::app_builder::mk_no_confusion;
use lean_calls::lean::meta::basic::whnf_d;
use lean_calls::lean::meta::ctor_recognizer::is_constructor_app_core_q;
use lean_calls::lean::meta::tactic::clear::try_clear;
use lean_calls::lean::meta::tactic::util::{
    get_tag, get_type, mk_fresh_expr_synthetic_opaque_m_var,
};
use lean_calls::lean::metavar_context::assign_exp;
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_meta::basic::MetaOps;
use slean_sym::expr_match::safe::{app_of, spine};
use slean_sym::name;

name! {
    EQ = "Eq",
}

/// `injection? mvarId fvarId`: the new goal after `noConfusion` on the hypothesis `fvarId : c a =
/// c b`, `none` when it is not an equality of applications of one constructor.
pub fn injection_q(m: &mut MetaM<'_>, mvar_id: MVarId, fvar_id: FVarId) -> Res<LOption<MVarId>> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let decl = m.get_fvar_decl(&fvar_id)?;
        let ty = local_decl_type(&decl);
        let (head, args) = spine(&ty);
        let Some([_, a, b]) = app_of(&head, &args, EQ.get(), 3) else {
            return Ok(LOption::none());
        };
        let ac = is_constructor_app_core_q(m, a)?;
        let bc = is_constructor_app_core_q(m, b)?;
        let (Some(ac), Some(bc)) = (ac.get(), bc.get()) else {
            return Ok(LOption::none());
        };
        if ac.to_constant_val().name() != bc.to_constant_val().name() {
            return Ok(LOption::none());
        }
        let target = get_type(m, mvar_id.clone())?;
        let val = mk_no_confusion(m, target, Expr::fvar(fvar_id.clone()))?;
        let val_ty = infer_type(m, val.clone())?;
        let w = whnf_d(m, val_ty)?;
        let ExprView::ForallE {
            binder_type: target_new,
            ..
        } = w.view()
        else {
            return Ok(LOption::none());
        };
        let target_new = head_beta(target_new.clone());
        let tag = get_tag(m, mvar_id.clone())?;
        let mvar_new = mk_fresh_expr_synthetic_opaque_m_var(m, target_new, tag)?;
        let assigned = Expr::app(val, mvar_new.clone());
        let id = mvar_id.clone();
        m.modify_mctx(|mctx| assign_exp(mctx, id, assigned));
        let ExprView::Mvar { mvar_id: new_id } = mvar_new.view() else {
            unreachable!("mkFreshExprSyntheticOpaqueMVar returns a metavariable");
        };
        Ok(LOption::some(try_clear(
            m,
            new_id.clone(),
            fvar_id.clone(),
        )?))
    })
}
