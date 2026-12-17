//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Goal.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): applying a `simp` result to a goal (`toSimpGoalResult`), and the
//! goal results.
//!
//! `simpGoal` and `simpGoalIgnoringNoProgress` simplify a goal's target in a Rust `SimpM` run.
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use crate::core::rt::core_m::CoreOps;
use crate::name;
use crate::sym::infer_type::get_level;
use crate::sym::simp::simp_m::{Res, mk_app_n, mk_const};
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::sym::simp::goal::{SimpGoalResult, SimpGoalResultView};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::{CoreM, SymM};
use lean_types::prelude::*;

name! {
    EQ_MPR = "Eq.mpr",
    TRUE_INTRO = "True.intro",
    TRUE = "True",
}

/// `r.toOption`: the new goal, `none` when closed; an error when `simp` made no progress.
pub fn simp_goal_result_to_option(c: &mut CoreM<'_>, r: &SimpGoalResult) -> Res<LOption<MVarId>> {
    match r.view() {
        SimpGoalResultView::NoProgress => {
            let msg = crate::m!("`Sym.simp` made no progress ");
            let msg = crate::core::rt::trace::TraceM::add_message_context(c, msg)?;
            Err(lean_types::lean::exception::Exception::error(c.ref_(), msg))
        }
        SimpGoalResultView::Closed => Ok(LOption::none()),
        SimpGoalResultView::Goal { mvar_id } => Ok(LOption::some(mvar_id.clone())),
        SimpGoalResultView::_Phantom(..) => unreachable!(),
    }
}

/// `r.ignoreNoProgress mvarId`.
#[lean_obj::lean_export("Lean.Meta.Sym.SimpGoalResult.ignoreNoProgress", boxed)]
pub fn simp_goal_result_ignore_no_progress(r: &SimpGoalResult, mvar_id: MVarId) -> SimpGoalResult {
    match r.view() {
        SimpGoalResultView::NoProgress => SimpGoalResult::goal(mvar_id),
        _ => r.clone(),
    }
}

/// `e.isTrue` (after `cleanupAnnotations`).
fn is_true(e: &Expr) -> bool {
    let e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == TRUE.get())
}

/// `result.toSimpGoalResult mvarId`: the goal replaced by the simplified one (closed when it
/// is `True`).
pub fn result_to_simp_goal_result(
    s: &mut SymM<'_>,
    result: &SResult,
    mvar_id: &MVarId,
) -> Res<SimpGoalResult> {
    let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
    match result.view() {
        ResultView::Rfl { .. } => Ok(SimpGoalResult::no_progress()),
        ResultView::Step {
            e_prime: target2,
            proof: h,
            ..
        } => {
            let mvar_new = crate::meta::tactic_util::exports::mk_fresh_expr_synthetic_opaque_mvar(
                s.inner_mut(),
                target2.clone(),
                decl.user_name().clone(),
            )?;
            let ty = decl.r#type().clone();
            let u = get_level(s, ty.clone())?;
            let p = mk_app_n(
                mk_const(EQ_MPR.get(), vec![u]),
                vec![ty, target2.clone(), h.clone(), mvar_new.clone()],
            );
            crate::meta::imports::mvar_id_assign(s.inner_mut(), mvar_id.clone(), p)?;
            let ExprView::Mvar { mvar_id: new_id } = mvar_new.view() else {
                unreachable!()
            };
            let new_id = new_id.clone();
            if is_true(target2) {
                crate::meta::imports::mvar_id_assign(
                    s.inner_mut(),
                    new_id,
                    mk_const(TRUE_INTRO.get(), vec![]),
                )?;
                Ok(SimpGoalResult::closed())
            } else {
                Ok(SimpGoalResult::goal(new_id))
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `r.toOption`.
#[lean_obj::lean_export("Lean.Meta.Sym.SimpGoalResult.toOption", boxed)]
pub fn entry_simp_goal_result_to_option(
    c: &mut CoreM<'_>,
    r: SimpGoalResult,
) -> Res<LOption<MVarId>> {
    simp_goal_result_to_option(c, &r)
}

/// `result.toSimpGoalResult mvarId`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Result.toSimpGoalResult", boxed)]
pub fn entry_result_to_simp_goal_result(
    s: &mut SymM<'_>,
    result: SResult,
    mvar_id: MVarId,
) -> Res<SimpGoalResult> {
    result_to_simp_goal_result(s, &result, &mvar_id)
}

/// `mvarId.withContext x` in `SymM`: `x` with the goal's local context and local instances.
fn with_mvar_context_sym<R>(
    s: &mut SymM<'_>,
    mvar_id: &MVarId,
    f: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::meta::basic::ContextApi;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
    let ctx = crate::core::rt::core_m::copy_of(s.inner().ctx())
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    crate::sym::sym_m::with_meta_ctx_sym(s, &ctx, f)
}

/// `simpGoal mvarId methods config`: the goal's target simplified by `Sym.simp`: `.closed` when
/// it becomes `True`, `.goal mvarId'` when it changes, `.noProgress` otherwise.
pub fn simp_goal(
    s: &mut SymM<'_>,
    mvar_id: &MVarId,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: lean_types::lean::meta::sym::simp::simp_m::Config,
) -> Res<SimpGoalResult> {
    use lean_types::lean::metavar_context::MetavarDeclApi;
    with_mvar_context_sym(s, mvar_id, |s| {
        let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
        let r = crate::sym::simp::simp_m::sym_simp(s, decl.r#type().clone(), methods, config)?;
        result_to_simp_goal_result(s, &r, mvar_id)
    })
}

/// `simpGoalIgnoringNoProgress mvarId methods config`: `simpGoal`, with `.goal mvarId` when it
/// makes no progress.
pub fn simp_goal_ignoring_no_progress(
    s: &mut SymM<'_>,
    mvar_id: &MVarId,
    methods: &lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: lean_types::lean::meta::sym::simp::simp_m::Config,
) -> Res<SimpGoalResult> {
    let r = simp_goal(s, mvar_id, methods, config)?;
    Ok(match r.view() {
        SimpGoalResultView::NoProgress => SimpGoalResult::goal(mvar_id.clone()),
        _ => r,
    })
}

/// `simpGoal mvarId methods config`.
#[lean_obj::lean_export("Lean.Meta.Sym.simpGoal", boxed)]
pub fn entry_simp_goal(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: lean_types::lean::meta::sym::simp::simp_m::Config,
) -> Res<SimpGoalResult> {
    simp_goal(s, &mvar_id, &methods, config)
}

/// `simpGoalIgnoringNoProgress mvarId methods config`.
#[lean_obj::lean_export("Lean.Meta.Sym.simpGoalIgnoringNoProgress", boxed)]
pub fn entry_simp_goal_ignoring_no_progress(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    methods: lean_types::lean::meta::sym::simp::simp_m::Methods,
    config: lean_types::lean::meta::sym::simp::simp_m::Config,
) -> Res<SimpGoalResult> {
    simp_goal_ignoring_no_progress(s, &mvar_id, &methods, config)
}
