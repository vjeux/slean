//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Goal.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): applying a `simp` result to a goal (`toSimpGoalResult`), and the
//! goal results.
//!
//! `simpGoal` and `simpGoalIgnoringNoProgress` start a `SimpM` run and stay Lean's. Safe code
//! over lean-types handles, calling compiled Lean through lean-calls; its C entries are
//! generated (`ports.txt`, `gen/exports.rs`).

use crate::infer_type::get_level;
use crate::name;
use crate::simp::simp_m::{Res, mk_app_n, mk_const};
use lean_types::Option as LOption;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::sym::simp::goal::{SimpGoalResult, SimpGoalResultView};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::{CoreM, SymM};
use lean_types::prelude::*;
use slean_core::rt::core_m::CoreOps;

name! {
    EQ_MPR = "Eq.mpr",
    TRUE_INTRO = "True.intro",
    TRUE = "True",
}

/// `r.toOption`: the new goal, `none` when closed; an error when `simp` made no progress.
pub fn simp_goal_result_to_option(c: &mut CoreM<'_>, r: &SimpGoalResult) -> Res<LOption<MVarId>> {
    match r.view() {
        SimpGoalResultView::NoProgress => {
            let msg = slean_core::m!("`Sym.simp` made no progress ");
            let msg = slean_core::rt::trace::TraceM::add_message_context(c, msg)?;
            Err(lean_types::lean::exception::Exception::error(c.ref_(), msg))
        }
        SimpGoalResultView::Closed => Ok(LOption::none()),
        SimpGoalResultView::Goal { mvar_id } => Ok(LOption::some(mvar_id.clone())),
        SimpGoalResultView::_Phantom(..) => unreachable!(),
    }
}

/// `r.ignoreNoProgress mvarId`.
pub fn simp_goal_result_ignore_no_progress(r: &SimpGoalResult, mvar_id: MVarId) -> SimpGoalResult {
    match r.view() {
        SimpGoalResultView::NoProgress => SimpGoalResult::goal(mvar_id),
        _ => r.clone(),
    }
}

/// `e.isTrue` (after `cleanupAnnotations`).
fn is_true(e: &Expr) -> bool {
    let e = lean_calls::lean::expr::cleanup_annotations(e.clone());
    matches!(e.view(), ExprView::Const { decl_name, .. } if decl_name == TRUE.get())
}

/// `result.toSimpGoalResult mvarId`: the goal replaced by the simplified one (closed when it
/// is `True`).
pub fn result_to_simp_goal_result(
    s: &mut SymM<'_>,
    result: &SResult,
    mvar_id: &MVarId,
) -> Res<SimpGoalResult> {
    let decl = slean_meta::imports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
    match result.view() {
        ResultView::Rfl { .. } => Ok(SimpGoalResult::no_progress()),
        ResultView::Step {
            e_prime: target2,
            proof: h,
            ..
        } => {
            let mvar_new =
                lean_calls::lean::meta::tactic::util::mk_fresh_expr_synthetic_opaque_m_var(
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
            slean_meta::imports::mvar_id_assign(s.inner_mut(), mvar_id.clone(), p)?;
            let ExprView::Mvar { mvar_id: new_id } = mvar_new.view() else {
                unreachable!()
            };
            let new_id = new_id.clone();
            if is_true(target2) {
                slean_meta::imports::mvar_id_assign(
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
pub fn entry_simp_goal_result_to_option(
    c: &mut CoreM<'_>,
    r: SimpGoalResult,
) -> Res<LOption<MVarId>> {
    simp_goal_result_to_option(c, &r)
}

/// `result.toSimpGoalResult mvarId`.
pub fn entry_result_to_simp_goal_result(
    s: &mut SymM<'_>,
    result: SResult,
    mvar_id: MVarId,
) -> Res<SimpGoalResult> {
    result_to_simp_goal_result(s, &result, &mvar_id)
}
