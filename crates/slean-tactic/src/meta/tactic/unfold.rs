//! `Lean.Meta.Tactic.Unfold` (`Lean/Meta/Tactic/Unfold.lean`): unfolding a definition or a `let`
//! variable at the target or a hypothesis.
//!
//! Not ported yet (the compiled original runs): `unfold`, a `Simp.main` run with the unfolding
//! equation as its `pre` method.

use crate::calls;
use crate::meta::tactic::replace::{replace_local_decl_def_eq, replace_target_def_eq};
use crate::meta::tactic::util::{get_type, throw_error};
use lean_obj::LArray;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{Expr, FVarId, MVarId};
use lean_types::lean::meta::tactic::simp::types::ResultApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::message::indent_expr;
use slean_meta::basic::{LocalDeclExt, MetaOps};
use slean_meta::imports::MetaResult;

/// `unfoldTarget mvarId declName`.
pub fn unfold_target(m: &mut MetaM<'_>, mvar_id: &MVarId, decl_name: &Name) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = get_type(m, mvar_id)?;
        let target = m.instantiate_mvars(ty);
        let r =
            lean_calls::lean::meta::tactic::unfold::unfold(m, target.clone(), decl_name.clone())?;
        if calls::expr_equal(r.expr(), &target) {
            let msg = m!(
                "Tactic `unfold` failed to unfold `",
                calls::message_data_of_const_name(decl_name),
                "` in",
                indent_expr(&target)
            );
            return throw_error(m, msg);
        }
        lean_calls::lean::meta::tactic::simp::types::apply_simp_result_to_target(
            m,
            mvar_id.clone(),
            &target,
            r,
        )
    })
}

/// `unfoldLocalDecl mvarId fvarId declName`.
pub fn unfold_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    decl_name: &Name,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = m.get_fvar_decl(fvar_id)?.type_().clone();
        let ity = m.instantiate_mvars(ty.clone());
        let r = lean_calls::lean::meta::tactic::unfold::unfold(m, ity, decl_name.clone())?;
        if calls::expr_equal(r.expr(), &ty) {
            let msg = m!(
                "Tactic `unfold` failed to unfold `",
                calls::message_data_of_const_name(decl_name),
                "` in",
                indent_expr(&ty)
            );
            return throw_error(m, msg);
        }
        let res = lean_calls::lean::meta::tactic::simp::main::apply_simp_result_to_local_decl(
            m,
            mvar_id.clone(),
            fvar_id.clone(),
            r,
            false,
        )?;
        match res.get() {
            Some(p) => Ok(p.snd().clone()),
            // Lean: `unreachable!`, whose default `MVarId` is anonymous.
            None => {
                calls::lean_panic("unreachable code has been reached");
                Ok(MVarId::mk(crate::names::anonymous()))
            }
        }
    })
}

/// `zetaDeltaTarget mvarId declFVarId`.
pub fn zeta_delta_target(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    decl_fvar_id: &FVarId,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = get_type(m, mvar_id)?;
        let target = m.instantiate_mvars(ty);
        let t2 = lean_calls::lean::meta::transform::zeta_delta_f_vars(
            m,
            target.clone(),
            LArray::from_vec(vec![decl_fvar_id.clone()]),
        )?;
        if calls::expr_equal(&t2, &target) {
            let msg = m!(
                "Tactic `unfold` failed to unfold `",
                Expr::fvar(decl_fvar_id.clone()),
                "` in",
                indent_expr(&target)
            );
            return throw_error(m, msg);
        }
        replace_target_def_eq(m, mvar_id, t2)
    })
}

/// `zetaDeltaLocalDecl mvarId fvarId declFVarId`.
pub fn zeta_delta_local_decl(
    m: &mut MetaM<'_>,
    mvar_id: &MVarId,
    fvar_id: &FVarId,
    decl_fvar_id: &FVarId,
) -> MetaResult<MVarId> {
    m.with_mvar_context(mvar_id, |m| {
        let ty = m.get_fvar_decl(fvar_id)?.type_().clone();
        let ity = m.instantiate_mvars(ty.clone());
        let t2 = lean_calls::lean::meta::transform::zeta_delta_f_vars(
            m,
            ity,
            LArray::from_vec(vec![decl_fvar_id.clone()]),
        )?;
        if calls::expr_equal(&t2, &ty) {
            let msg = m!(
                "Tactic `unfold` failed to unfold `",
                Expr::fvar(fvar_id.clone()),
                "` in",
                indent_expr(&ty)
            );
            return throw_error(m, msg);
        }
        replace_local_decl_def_eq(m, mvar_id, fvar_id, t2)
    })
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn unfold_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        decl_name: Name,
    ) -> MetaResult<MVarId> {
        crate::init_ports();
        super::unfold_target(m, &mvar_id, &decl_name)
    }

    pub fn unfold_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        decl_name: Name,
    ) -> MetaResult<MVarId> {
        crate::init_ports();
        super::unfold_local_decl(m, &mvar_id, &fvar_id, &decl_name)
    }

    pub fn zeta_delta_target(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        decl_fvar_id: FVarId,
    ) -> MetaResult<MVarId> {
        crate::init_ports();
        super::zeta_delta_target(m, &mvar_id, &decl_fvar_id)
    }

    pub fn zeta_delta_local_decl(
        m: &mut MetaM<'_>,
        mvar_id: MVarId,
        fvar_id: FVarId,
        decl_fvar_id: FVarId,
    ) -> MetaResult<MVarId> {
        crate::init_ports();
        super::zeta_delta_local_decl(m, &mvar_id, &fvar_id, &decl_fvar_id)
    }
}
