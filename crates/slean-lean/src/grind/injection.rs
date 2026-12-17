//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Injection.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): grind's internal `injection?` on the latest hypothesis `c a = c b`.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`, calling compiled Lean through
//! lean-calls; entries from export!.

use crate::grind::handles::Res;
use crate::grind::meta_calls::infer_type;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

name! {
    EQ = "Eq",
}

/// `injection? mvarId fvarId`: the new goal after `noConfusion` on the hypothesis `fvarId : c a =
/// c b`, `none` when it is not an equality of applications of one constructor.
#[lean_obj::lean_export("Lean.Meta.Grind.injection?", boxed)]
pub fn injection_q(m: &mut MetaM<'_>, mvar_id: MVarId, fvar_id: FVarId) -> Res<LOption<MVarId>> {
    let id = mvar_id.clone();
    m.with_mvar_context(&id, |m| {
        let decl = m.get_fvar_decl(&fvar_id)?;
        let ty = crate::data::vocab::local_context::ty(&decl);
        let (head, args) = spine(&ty);
        let Some([_, a, b]) = app_of(&head, &args, EQ.get(), 3) else {
            return Ok(LOption::none());
        };
        let ac = crate::meta::dec_level::exports::is_constructor_app_core_q(m, a)?;
        let bc = crate::meta::dec_level::exports::is_constructor_app_core_q(m, b)?;
        let (Some(ac), Some(bc)) = (ac.get(), bc.get()) else {
            return Ok(LOption::none());
        };
        if ac.to_constant_val().name() != bc.to_constant_val().name() {
            return Ok(LOption::none());
        }
        let target = crate::meta::tactic_util::exports::get_type(m, mvar_id.clone())?;
        let val = crate::meta::app_builder::exports::mk_no_confusion(
            m,
            target,
            Expr::fvar(fvar_id.clone()),
        )?;
        let val_ty = infer_type(m, val.clone())?;
        let w = crate::meta::meta_basic::exports::whnf_d(m, val_ty)?;
        let ExprView::ForallE {
            binder_type: target_new,
            ..
        } = w.view()
        else {
            return Ok(LOption::none());
        };
        let target_new = crate::data::vocab::expr2::head_beta(target_new.clone());
        let tag = crate::meta::tactic_util::exports::get_tag(m, mvar_id.clone())?;
        let mvar_new = crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
            m, target_new, tag,
        )?;
        let assigned = Expr::app(val, mvar_new.clone());
        let id = mvar_id.clone();
        m.modify_mctx(|mctx| crate::data::vocab::metavar_context::assign_exp(mctx, id, assigned));
        let ExprView::Mvar { mvar_id: new_id } = mvar_new.view() else {
            unreachable!("mkFreshExprSyntheticOpaqueMVar returns a metavariable");
        };
        Ok(LOption::some(
            crate::meta::meta_tactic::clear::exports::try_clear(
                m,
                new_id.clone(),
                fvar_id.clone(),
            )?,
        ))
    })
}
