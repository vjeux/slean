//! `Lean.Meta.Tactic.Unfold` (`Lean/Meta/Tactic/Unfold.lean`): unfolding a definition or a `let`
//! variable at the target or a hypothesis.

use crate::calls;
use crate::meta::tactic::replace::{replace_local_decl_def_eq, replace_target_def_eq};
use crate::meta::tactic::util::{get_type, throw_error};
use lean_obj::{LArray, Value};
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
        let r = unfold(m, target.clone(), decl_name)?;
        if calls::expr_eqv(r.expr(), &target) {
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
        let r = unfold(m, ity, decl_name)?;
        if calls::expr_eqv(r.expr(), &ty) {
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
        if calls::expr_eqv(&t2, &target) {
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
        if calls::expr_eqv(&t2, &ty) {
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
/// `getSimpUnfoldContext`: `Simp.neutralConfig` with `letToHave`, no lemmas, the congruence
/// theorems.
pub fn get_simp_unfold_context(
    m: &mut MetaM<'_>,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
    use lean_types::init::meta_types::SimpConfigApi;
    let congr = lean_calls::lean::meta::tactic::simp::simp_congr_theorems::get_simp_congr_theorems(
        m.inner_mut(),
    )?;
    let config = lean_calls::init::meta_types::NEUTRAL_CONFIG
        .get()
        .clone()
        .with_let_to_have(true);
    lean_calls::lean::meta::tactic::simp::types::mk_context(
        m,
        config,
        LArray::new(),
        congr,
        lean_calls::lean::data::options::EMPTY.get().clone(),
    )
}

/// `unfold.pre unfoldThm e`: one rewrite with the unfolding equation `unfoldThm` (reducible
/// transparency), the result's matcher reduced when it reduces; `.continue` when it does not
/// apply.
pub fn unfold_pre(
    sm: &mut lean_types::monad::MetaSimpM<'_>,
    unfold_thm: &Name,
    e: &Expr,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        Origin, OriginApi, SimpTheorem, SimpTheoremApi,
    };
    use lean_types::lean::meta::tactic::simp::types::{Result as SimpResult, Step, StepApi};
    use lean_types::lean::meta::whnf::ReduceMatcherResultView;
    let rfl = lean_calls::lean::meta::tactic::simp::simp_theorems::is_rfl_theorem(
        sm.inner_mut().inner_mut().inner_mut(),
        unfold_thm.clone(),
    )?;
    let backward_rfl =
        lean_calls::lean::meta::tactic::simp::simp_theorems::is_backward_rfl_theorem(
            sm.inner_mut().inner_mut().inner_mut(),
            unfold_thm.clone(),
        )?;
    let thm = SimpTheorem::mk(
        LArray::new(),
        LArray::new(),
        lean_calls::lean::expr::mk_const(unfold_thm.clone(), lean_types::List::nil()),
        lean_obj::Nat::small(1000),
        true,
        false,
        Origin::decl(unfold_thm.clone(), true, false),
        rfl,
        backward_rfl,
    );
    let r = simp_with_reducible(sm, |sm| {
        lean_calls::lean::meta::tactic::simp::rewrite::try_theorem_q(sm, e.clone(), thm)
    })?;
    let Some(r) = r.get().cloned() else {
        return Ok(Step::r#continue(lean_types::Option::none()));
    };
    let meta = sm.inner_mut().inner_mut();
    match lean_calls::lean::meta::whnf::reduce_matcher_q(meta, r.expr())?.view() {
        ReduceMatcherResultView::Reduced { val } => Ok(Step::done(SimpResult::mk(
            val.clone(),
            r.proof_q().clone(),
            r.cache(),
        ))),
        _ => Ok(Step::done(r)),
    }
}

/// `withReducible x` seen from `Simp.SimpM`.
fn simp_with_reducible<T>(
    sm: &mut lean_types::monad::MetaSimpM<'_>,
    f: impl FnOnce(&mut lean_types::monad::MetaSimpM<'_>) -> T,
) -> T {
    use lean_types::lean::meta::basic::ContextApi as _;
    let reducible = slean_meta::basic::TRANSPARENCY_REDUCIBLE;
    if sm.inner().inner().transparency() == reducible {
        return f(sm);
    }
    let keyed = slean_meta::imports::config_with_key_set_transparency(
        reducible as u8,
        sm.inner().inner().ctx().keyed_config().clone(),
    );
    let ctx = slean_core::rt::core_m::copy_of(sm.inner().inner().ctx()).with_keyed_config(keyed);
    let mut sm2 = sm.map_inner(|l| l.map_inner(|meta| meta.rebind(&ctx)));
    f(&mut sm2)
}

mod unfold_imports {
    lean_obj::import! {
        /// `unfold.pre unfoldThm`, a `Simp.Methods.pre`.
        pub pap fn pre_pap(unfold_thm: lean_types::init::prelude::Name) -> lean_obj::closure::Closure =
            "l___private_Lean_Meta_Tactic_Unfold_0__Lean_Meta_unfold_pre___boxed" / 10;
    }
}

/// `unfold e declName`: `e` with `declName` unfolded by its unfolding equation (a `Simp.main` run
/// with it as `pre`), or delta-expanded when it has none.
pub fn unfold(
    m: &mut MetaM<'_>,
    e: Expr,
    decl_name: &Name,
) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Result> {
    use lean_types::lean::meta::tactic::simp::types::Result as SimpResult;
    match lean_calls::lean::meta::eqns::get_unfold_eqn_for_q(m, decl_name.clone(), false)?.get() {
        Some(unfold_thm) => {
            let ctx = get_simp_unfold_context(m)?;
            let methods = calls::simp_methods(
                Some(unfold_imports::pre_pap(unfold_thm.clone()).into_obj()),
                None,
            );
            let stats = lean_calls::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT
                .get()
                .clone();
            let r = lean_calls::lean::meta::tactic::simp::main::main(m, e, ctx, stats, methods)?;
            Ok(r.fst().clone())
        }
        None => {
            let p = lean_obj::closure::Closure::from_fn_with(
                vec![decl_name.clone().into_obj()],
                1,
                |caps, args| {
                    let k = Name::from_obj(args[0].clone());
                    let n = Name::cast_ref(&caps[0]);
                    lean_obj::Obj::boxed(lean_calls::init::prelude::name_beq(&k, n) as usize)
                },
            );
            let e2 = lean_calls::lean::meta::tactic::delta::delta_expand(
                m.inner_mut(),
                e,
                p.into_obj(),
                false,
            )?;
            Ok(SimpResult::mk(e2, lean_types::Option::none(), true))
        }
    }
}

pub mod exports {
    use super::*;

    pub fn get_simp_unfold_context(
        m: &mut MetaM<'_>,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Context> {
        crate::init_ports();
        super::get_simp_unfold_context(m)
    }

    pub fn unfold(
        m: &mut MetaM<'_>,
        e: Expr,
        decl_name: Name,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Result> {
        crate::init_ports();
        super::unfold(m, e, &decl_name)
    }

    pub fn unfold_pre(
        sm: &mut lean_types::monad::MetaSimpM<'_>,
        unfold_thm: Name,
        e: Expr,
    ) -> MetaResult<lean_types::lean::meta::tactic::simp::types::Step> {
        crate::init_ports();
        super::unfold_pre(sm, &unfold_thm, &e)
    }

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
