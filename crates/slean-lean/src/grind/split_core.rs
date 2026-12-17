//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Split.lean`, `Action.splitCore`: one case
//! split (the cases of an implication's antecedent, a `match`, or a disjunction-like major
//! premise), the continuation run on every subgoal, non-chronological backtracking when a
//! subgoal's proof of `False` does not use its new hypotheses, and the script of the split.
//!
//! Safe code over the `GrindM` / `GoalM` handles and lean-types views; entries from export!.

// v4.37 builds leave out this module's functions that only held ports reach (spec 036 FR4).
#![cfg_attr(slean_non_default_abi, allow(unused_imports, dead_code))]
use crate::grind::handles::{Res, meta, trace_goal};
use crate::m;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::TSyntax;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::tactic::grind::split::SplitAnchorRefInfo;
use lean_types::lean::meta::tactic::grind::types::{
    ActionResult, ActionResultView, CaseTrace, CaseTraceApi, Goal, GoalApi, GoalStateApi,
    SplitInfo, SplitInfoView, SplitStateApi,
};
use lean_types::monad::{GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

crate::name! {
    CLS_SPLIT = "grind.split",
    GRIND_EM = "Lean.Grind.em",
    FALSE = "False",
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// `Action.splitCore c numCases isRec stopAtFirstFailure compress candidates? goal kna kp`.
#[allow(clippy::too_many_arguments)]
pub fn split_core(
    m: &mut GrindM<'_>,
    c: SplitInfo,
    num_cases: Nat,
    is_rec: bool,
    stop_at_first_failure: bool,
    compress: bool,
    candidates: Option<List<SplitInfo>>,
    goal: Goal,
    kp: &Obj,
) -> Res<ActionResult> {
    use lean_types::init::grind::config::ConfigApi;
    let trace_enabled = crate::grind::grind_m::get_config(m)?.trace();
    let mvar_id = crate::grind::types_misc::goal_mk_aux_mvar(grind_meta(m), &goal)?;
    let c_expr = crate::grind::split_info::split_info_get_expr(&c);
    let source = crate::grind::split_info::split_info_source(&c);
    let ((mvar_ids, anchor_info), goal) = crate::grind::action::goal_m_run(m, goal, |g| {
        let anchor_info: Option<SplitAnchorRefInfo> = if trace_enabled {
            Some(crate::grind::split_anchor::mk_split_anchor_ref_info(
                g,
                &c,
                candidates.clone(),
            )?)
        } else {
            None
        };
        let generation = crate::grind::goal_types::get_generation(g, &c_expr)?;
        let gen_new = if num_cases > Nat::small(1) || is_rec {
            generation.add(&Nat::small(1))
        } else {
            generation.clone()
        };
        crate::grind::types_misc2::save_split_diag_info(
            crate::grind::handles::grind(g),
            c_expr.clone(),
            gen_new,
            num_cases.clone(),
            source.clone(),
        )?;
        crate::grind::split_info::mark_case_split_as_resolved(g, c_expr.clone())?;
        let (ce, gn) = (c_expr.clone(), generation.clone());
        trace_goal(g, CLS_SPLIT.get(), move |_| {
            Ok(m!(ce.clone(), ", generation: ", gn.to_string()))
        })?;
        let mvar_ids: List<MVarId> = if let SplitInfoView::Imp { e, .. } = c.view() {
            let dom = match e.view() {
                ExprView::ForallE { binder_type, .. } => binder_type.clone(),
                _ => unreachable!("SplitInfo.imp holds a forall"),
            };
            let em = Expr::app(Expr::r#const(GRIND_EM.get().clone(), List::nil()), dom);
            crate::grind::split::cases_with_trace(g, mvar_id.clone(), em)?
        } else if {
            let env = crate::core::rt::core_m::CoreOps::env(crate::grind::handles::core(g));
            crate::meta_match::match_::matcher_info::exports::is_matcher_app_core(env, &c_expr)
        } {
            lean_types::List::from_vec(crate::grind::cases_match::cases_match(
                meta(g),
                mvar_id.clone(),
                c_expr.clone(),
            )?)
        } else {
            let major = crate::grind::split::mk_cases_major(g, c_expr.clone())?;
            crate::grind::split::cases_with_trace(g, mvar_id.clone(), major)?
        };
        Ok((mvar_ids, anchor_info))
    })?;
    let ids: Vec<MVarId> = mvar_ids.iter().cloned().collect();
    let num_subgoals = Nat::small(ids.len());
    let subgoals: Vec<Goal> = ids
        .into_iter()
        .enumerate()
        .map(|(i, id)| {
            let gs = goal.to_goal_state();
            let split = gs.split().clone();
            let num = if i > 0 || is_rec {
                split.num().add(&Nat::small(1))
            } else {
                split.num().clone()
            };
            let entry = CaseTrace::mk(
                c_expr.clone(),
                Nat::small(i),
                num_subgoals.clone(),
                source.clone(),
            );
            let trace = List::cons(entry, split.trace().clone());
            let split = split.with_num(num).with_trace(trace);
            let gs = gs.clone().with_split(split);
            goal.clone().with_mvar_id(id).with_to_goal_state(gs)
        })
        .collect();
    let mut seq_new: Vec<List<TSyntax>> = Vec::new();
    let mut stuck_new: Vec<Goal> = Vec::new();
    for subgoal in subgoals {
        let sub_id = subgoal.mvar_id().clone();
        let r = Closure::cast_ref(kp)
            .call(m, vec![subgoal.into_obj()])
            .map_err(Exception::from_obj)?;
        let r = ActionResult::from_obj(r);
        match r.view() {
            ActionResultView::Stuck { gs } => {
                if stop_at_first_failure {
                    return Ok(ActionResult::stuck(gs.clone()));
                }
                stuck_new.extend(gs.iter().cloned());
            }
            ActionResultView::Closed { seq } => {
                let seq = seq.clone();
                if let Some(fp) =
                    crate::grind::split_anchor::get_false_proof_q(grind_meta(m), &sub_id)?
                {
                    crate::grind::types_misc::mvar_id_assign_false_proof(
                        grind_meta(m),
                        goal.mvar_id().clone(),
                        fp,
                    )?;
                    return Ok(ActionResult::closed(seq));
                } else if !seq.is_nil() {
                    seq_new.push(seq);
                }
            }
        }
    }
    let gid = goal.mvar_id().clone();
    let ty = crate::meta::tactic_util::exports::get_type(grind_meta(m), gid.clone())?;
    let v = crate::meta::basic::MetaOps::instantiate_mvars(grind_meta(m), Expr::mvar(mvar_id));
    let v = if crate::data::vocab::expr2::is_false(ty) {
        crate::grind::meta_calls::mk_expected_prop_hint(
            v,
            Expr::r#const(FALSE.get().clone(), List::nil()),
        )
    } else {
        v
    };
    crate::meta::imports::mvar_id_assign(grind_meta(m), gid, v)?;
    if !stuck_new.is_empty() {
        return Ok(ActionResult::stuck(List::from_vec(stuck_new)));
    }
    match anchor_info {
        Some(info) => {
            let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
            let cases = crate::grind::split_anchor::split_anchor_ref_info_to_syntax(core, &info);
            let cases = TSyntax::from_obj(cases.into_obj());
            let alts = LArray::from_vec(seq_new);
            let core = m.inner_mut().inner_mut().inner_mut().inner_mut();
            Ok(ActionResult::closed(
                crate::grind::split_script::mk_cases_result_seq(core, cases, &alts, compress),
            ))
        }
        None => Ok(ActionResult::closed(List::nil())),
    }
}

/// `Action.splitCore`'s C entry signature (`kna` unused).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Grind.Action.splitCore", boxed, red_arg(x0, x1, x2, x3, x4, x5, x6, x8, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, x14 borrowed, x15 borrowed, x16 borrowed, x17 borrowed, void), red_arg_boxed)]
pub fn entry_split_core(
    m: &mut GrindM<'_>,
    c: SplitInfo,
    num_cases: Nat,
    is_rec: bool,
    stop_at_first_failure: bool,
    compress: bool,
    candidates: LOption<List<SplitInfo>>,
    goal: Goal,
    _kna: &Obj,
    kp: Obj,
) -> Res<ActionResult> {
    split_core(
        m,
        c,
        num_cases,
        is_rec,
        stop_at_first_failure,
        compress,
        candidates.get().cloned(),
        goal,
        &kp,
    )
}

/// `Action.splitNext stopAtFirstFailure compress goal kna kp`: the next case split selected and
/// performed, each subgoal's new hypotheses introduced and its queued facts asserted
/// (`splitCore … >> intros genNew >> assertAll`).
pub fn split_next(
    m: &mut GrindM<'_>,
    stop_at_first_failure: bool,
    compress: bool,
    goal: Goal,
    kna: &Obj,
    kp: &Obj,
) -> Res<ActionResult> {
    use lean_types::lean::meta::tactic::grind::split::SplitCandidateView;
    use lean_types::monad::GrindFamily;
    let candidates = goal.to_goal_state().split().candidates().clone();
    let (r, goal) =
        crate::grind::action::goal_m_run(m, goal, crate::grind::split::select_next_split_q)?;
    let SplitCandidateView::Some {
        c,
        num_cases,
        is_rec,
        ..
    } = r.view()
    else {
        let r = Closure::cast_ref(kna)
            .call(m, vec![goal.into_obj()])
            .map_err(Exception::from_obj)?;
        return Ok(ActionResult::from_obj(r));
    };
    let (c, num_cases) = (c.clone(), num_cases.clone());
    let c_expr = crate::grind::split_info::split_info_get_expr(&c);
    let generation = crate::grind::goal_types::goal_get_generation(&goal, &c_expr);
    let gen_new = if num_cases > Nat::small(1) || is_rec {
        generation.add(&Nat::small(1))
    } else {
        generation
    };
    // `(splitCore … >> intros genNew) >> assertAll`: `splitCore`'s continuation runs `intros genNew`
    // whose continuations both run `assertAll` with `kp`.
    let after_intros =
        Closure::from_monadic_fn_with::<GrindFamily>(vec![kp.clone()], 1, |m, caps, args| {
            let g = Goal::from_obj(args[0].clone());
            crate::grind::action::assert_all(m, g, &caps[0])
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        })
        .into_obj();
    let after_split = Closure::from_monadic_fn_with::<GrindFamily>(
        vec![gen_new.into_obj(), after_intros],
        1,
        |m, caps, args| {
            let g = Goal::from_obj(args[0].clone());
            crate::grind::action::intros(m, Nat::cast_ref(&caps[0]), g, &caps[1], &caps[1])
                .map(|r| r.into_obj())
                .map_err(|e| e.into_obj())
        },
    )
    .into_obj();
    split_core(
        m,
        c,
        num_cases,
        is_rec,
        stop_at_first_failure,
        compress,
        Some(candidates),
        goal,
        &after_split,
    )
}

/// `Action.splitNext`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Action.splitNext", boxed)]
pub fn entry_split_next(
    m: &mut GrindM<'_>,
    stop_at_first_failure: bool,
    compress: bool,
    goal: Goal,
    kna: Obj,
    kp: Obj,
) -> Res<ActionResult> {
    split_next(m, stop_at_first_failure, compress, goal, &kna, &kp)
}
