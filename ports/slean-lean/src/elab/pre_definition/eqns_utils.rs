//! Port of Lean v4.36.0's `src/Lean/Elab/PreDefinition/EqnsUtils.lean` (Copyright Lean FRO, LLC,
//! Apache 2.0): `simpMatch?`, `simpIf?` and `tryContradiction`, helpers for proving equational
//! theorems, `tryURefl`, `deltaLHS`, `whnfAux` and `whnfReducibleLHS?`.

use lean_obj::{HashEq, Nat, Value};
use lean_types::Option as LOption;
use lean_types::OptionApi;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::contradiction::{Config, ConfigApi};
use lean_types::monad::MetaM;

type MetaResult<T> = Result<T, Exception>;

/// `instBEqMVarId.beq`: the names' equality.
fn mvar_id_beq(a: &MVarId, b: &MVarId) -> bool {
    use lean_types::lean::expr::MVarIdApi;
    <lean_types::init::prelude::kinds::Name as HashEq>::lean_beq(
        a.name().as_obj(),
        b.name().as_obj(),
    )
}

/// `simpMatch? mvarId`: the goal after `Split.simpMatchTarget`, or none when it did nothing.
#[lean_obj::lean_export("Lean.Elab.Eqns.simpMatch?", boxed)]
pub fn simp_match_q(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<LOption<MVarId>> {
    let mvar_id2 =
        crate::tactic::meta::tactic::split::exports::simp_match_target(m, mvar_id.clone())?;
    Ok(if !mvar_id_beq(&mvar_id, &mvar_id2) {
        LOption::some(mvar_id2)
    } else {
        LOption::none()
    })
}

/// `simpIf? mvarId useNewSemantics`: the goal after `simpIfTarget` (with `decide`), or none when it
/// did nothing.
#[lean_obj::lean_export("Lean.Elab.Eqns.simpIf?", boxed)]
pub fn simp_if_q(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    use_new_semantics: bool,
) -> MetaResult<LOption<MVarId>> {
    let mvar_id2 = crate::tactic::meta::tactic::split_if::exports::simp_if_target(
        m,
        mvar_id.clone(),
        true,
        use_new_semantics,
    )?;
    Ok(if !mvar_id_beq(&mvar_id, &mvar_id2) {
        LOption::some(mvar_id2)
    } else {
        LOption::none()
    })
}

/// `tryContradiction mvarId`: `contradictionCore` with disequality generation.
#[lean_obj::lean_export("Lean.Elab.Eqns.tryContradiction", boxed)]
pub fn try_contradiction(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
    let config = Config::mk(true, true, Nat::from_u64(16), true);
    crate::tactic::meta::tactic::contradiction::exports::contradiction_core(m, mvar_id, config)
}

/// `withOptions f x` at `MetaM` (`CoreM`'s: the options, their flags and `maxRecDepth`, the
/// kernel's diagnostics switched to match; the violation report when the core context records its
/// dependencies).
fn with_options_meta<T>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options
    + 'static,
    x: impl FnOnce(&mut MetaM<'_>) -> T,
) -> T {
    use crate::core::rt::CoreOps;
    use lean_types::lean::core_m::ContextApi as _;
    let recording = lean_types::compat::core_ctx_is_recording_deps(m.inner().ctx());
    let f: Box<
        dyn FnOnce(
            lean_types::lean::data::options::Options,
        ) -> lean_types::lean::data::options::Options,
    > = if recording {
        Box::new(crate::core::rt::compat::report_violation)
    } else {
        Box::new(f)
    };
    let ctx = m
        .inner_mut()
        .with_options_unrestricted(f, |core| core.ctx().clone());
    m.with_inner(|core| core.rebind(&ctx), x)
}

/// `tryURefl mvarId`: `mvarId.refl` with `smartUnfolding` off; whether it closed the goal (an error
/// the monad catches means no).
#[lean_obj::lean_export("Lean.Elab.Eqns.tryURefl", boxed)]
pub fn try_u_refl(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
    // version-diff 4.36..4.37 (V4_37): v4.37 adds `declNames`, whose default (empty) gives `mvarId.refl`
    // as here; its one caller passing names (mkEqnProof) calls the compiled original there.
    let set = |opts| {
        crate::data::data::options::set_bool(
            opts,
            crate::elab::options::name_of(&["smartUnfolding"]),
            false,
        )
    };
    with_options_meta(
        m,
        set,
        |m| match crate::meta::meta_tactic::refl::exports::refl(m, mvar_id, true) {
            Ok(_) => Ok(true),
            Err(e) if !crate::core::rt::trace::is_uncatchable(&e) => Ok(false),
            Err(e) => Err(e),
        },
    )
}

/// `target.eq?`'s sides.
fn eq_sides(
    target: &lean_types::lean::expr::Expr,
) -> Option<(lean_types::lean::expr::Expr, lean_types::lean::expr::Expr)> {
    use lean_types::ProdApi as _;
    crate::data::util::recognizers::eq_q(target)
        .get()
        .map(|p| (p.snd().fst().clone(), p.snd().snd().clone()))
}

fn throw_tactic_ex<T: Value>(
    m: &mut MetaM<'_>,
    mvar_id: MVarId,
    tactic: &str,
    msg: &str,
) -> MetaResult<T> {
    crate::meta::tactic_util::exports::throw_tactic_ex(
        m,
        crate::elab::options::name_of(&[tactic]),
        mvar_id,
        LOption::some(
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new(msg),
            ),
        ),
    )
    .map(T::from_obj)
}

/// `deltaLHS mvarId`: in the goal's context, the equation's left-hand side delta-reduced (an error
/// when the target is not an equation or the head does not unfold).
#[lean_obj::lean_export("Lean.Elab.Eqns.deltaLHS", boxed)]
pub fn delta_lhs(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<MVarId> {
    use crate::meta::basic::MetaOps;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
        let Some((lhs, rhs)) = eq_sides(&target) else {
            return throw_tactic_ex(m, mvar_id, "deltaLHS", "equality expected");
        };
        let (any, _scope_any) = crate::elab::scoped::scoped_fn(1, |_| lean_obj::Obj::boxed(1));
        let lhs2 = crate::meta::meta_tactic::delta::exports::delta_q(
            m.inner_mut(),
            lhs,
            any.into_obj(),
            false,
        )?;
        let Some(lhs2) = lhs2.get().cloned() else {
            return throw_tactic_ex(m, mvar_id, "deltaLHS", "failed to delta reduce lhs");
        };
        let eq = crate::meta::app_builder::exports::mk_eq(m, lhs2, rhs)?;
        crate::meta::meta_tactic::replace::exports::replace_target_def_eq(m, mvar_id.clone(), eq)
    })
}

/// `whnfAux e`: `whnfR`, then again under a projection head's structure.
fn whnf_aux(
    m: &mut MetaM<'_>,
    e: lean_types::lean::expr::Expr,
) -> MetaResult<lean_types::lean::expr::Expr> {
    use lean_types::lean::expr::ExprView;
    let e = crate::meta::meta_basic::exports::whnf_r(m, e)?;
    let f = crate::data::vocab::expr::get_app_fn(&e);
    match f.view() {
        ExprView::Proj { r#struct: s, .. } => {
            let s = whnf_aux(m, s.clone())?;
            let f2 =
                crate::data::vocab::expr_odb::more_entries::update_proj_bang_impl(f.clone(), s);
            Ok(crate::data::vocab::expr::mk_app_n(
                f2,
                &crate::data::vocab::expr::get_app_args(e),
            ))
        }
        _ => Ok(e),
    }
}

/// `whnfReducibleLHS? mvarId`: the goal with `whnfR` applied to the equation's left-hand side,
/// none when the target is not an equation or the side does not change.
#[lean_obj::lean_export("Lean.Elab.Eqns.whnfReducibleLHS?", boxed)]
pub fn whnf_reducible_lhs_q(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<LOption<MVarId>> {
    use crate::meta::basic::MetaOps;
    m.with_mvar_context(&mvar_id.clone(), |m| {
        let target = crate::meta::tactic_util::exports::get_type_prime(m, mvar_id.clone())?;
        let Some((lhs, rhs)) = eq_sides(&target) else {
            return Ok(LOption::none());
        };
        let lhs2 = whnf_aux(m, lhs.clone())?;
        if slean_leanobj::expr_eq::expr_eqv(&lhs2, &lhs) {
            return Ok(LOption::none());
        }
        let eq = crate::meta::app_builder::exports::mk_eq(m, lhs2, rhs)?;
        Ok(LOption::some(
            crate::meta::meta_tactic::replace::exports::replace_target_def_eq(
                m,
                mvar_id.clone(),
                eq,
            )?,
        ))
    })
}
