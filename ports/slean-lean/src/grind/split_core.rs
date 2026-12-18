//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Split.lean`, `Action.splitCore`: one case
//! split (the cases of an implication's antecedent, a `match`, or a disjunction-like major
//! premise) under `withHoistedDecls`, the branches it creates counted, the continuation run on
//! every subgoal, non-chronological backtracking when a subgoal's proof of `False` does not use its
//! new hypotheses (`getFalseProof?`, by proof summaries), and the script of the split.
//!
//! Safe code over the `GrindM` / `GoalM` handles and lean-types views; entries from export!.

use crate::grind::handles::{Res, meta, trace_goal};
use crate::m;
use crate::meta::basic::MetaOps;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::TSyntax;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::meta::tactic::grind::split::SplitAnchorRefInfo;
use lean_types::lean::meta::tactic::grind::types::{
    ActionResult, ActionResultView, CaseTrace, CaseTraceApi, Goal, GoalApi, GoalState,
    GoalStateApi, SavedState, SplitInfo, SplitInfoView, SplitStateApi,
};
use lean_types::monad::{GrindM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::PersistentHashMapExt;

crate::name! {
    CLS_SPLIT = "grind.split",
    GRIND_EM = "Lean.Grind.em",
    FALSE = "False",
    FALSE_ELIM = "False.elim",
    FALSE_CASES_ON = "False.casesOn",
    ID = "id",
}

fn grind_meta<'b, 'a>(m: &'b mut GrindM<'a>) -> &'b mut MetaM<'a> {
    m.inner_mut().inner_mut().inner_mut()
}

/// `goal.withContext x` in `GrindM`.
fn with_goal_context<R>(
    m: &mut GrindM<'_>,
    goal: &Goal,
    x: impl FnOnce(&mut GrindM<'_>) -> Res<R>,
) -> Res<R> {
    let id = goal.mvar_id().clone();
    let ctx = grind_meta(m).with_mvar_context(&id, |mm| Ok(mm.ctx().clone()))?;
    let mut m2 = m.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    x(&mut m2)
}

/// `modifyThe State fun s => { s with numBranches := f s.numBranches }`.
fn modify_num_branches(m: &mut GrindM<'_>, f: impl FnOnce(&Nat) -> Nat) {
    use lean_types::lean::meta::tactic::grind::types::GrindStateApi as _;
    crate::grind::hoist::modify_grind_state(m, |s| {
        let n = f(s.num_branches());
        s.with_num_branches(n)
    });
}

/// `Action.getFalseProof? mvarId` (private): the subgoal's proof of `False` when it does not
/// depend on the hypotheses its case introduced, found without instantiating the proof (which
/// would cost time proportional to its size at every enclosing case split): the proof of a subgoal
/// introducing `xs` is usually `fun xs => ?d xs` with `?d` delayed-assigned to `?p` abstracting
/// `xs`, and the body does not depend on `xs` if `?p`'s summary (`getProofInfo`) does not contain
/// them. None when the proof has a synthetic `sorry` or is incomplete; the result is not
/// instantiated.
fn get_false_proof_q(m: &mut GrindM<'_>, mvar_id: &MVarId) -> Res<Option<Expr>> {
    use lean_types::lean::meta::tactic::grind::types::ProofInfoApi as _;
    let goal_mvar = mvar_id.clone();
    let ctx = grind_meta(m).with_mvar_context(&goal_mvar, |mm| Ok(mm.ctx().clone()))?;
    let mut m2 = m.map_inner(|gctx| gctx.map_inner(|sym| sym.map_inner(|meta| meta.rebind(&ctx))));
    let m = &mut m2;
    let info = crate::grind::hoist::get_proof_info(m, &Expr::mvar(mvar_id.clone()))?;
    if info.has_sorry() || info.has_unassigned() {
        // No non-chronological backtracking when the proof contains a synthetic `sorry`, or when
        // it is not complete and may still depend on `xs`.
        return Ok(None);
    }
    get_false_proof_go(m, mvar_id, Expr::mvar(mvar_id.clone()))
}

/// `getFalseProof?.lambdaBody n e`: `e` under its first `n` lambdas.
fn lambda_body(n: usize, e: &Expr) -> &Expr {
    let mut c = e;
    for _ in 0..n {
        let ExprView::Lam { body, .. } = c.view() else {
            break;
        };
        c = body;
    }
    c
}

/// `getFalseProof?.go proof`.
fn get_false_proof_go(m: &mut GrindM<'_>, mvar_id: &MVarId, proof: Expr) -> Res<Option<Expr>> {
    use crate::meta::basic::MetaOps;
    use crate::meta::expr_match::safe::app_args;
    use lean_types::lean::meta::tactic::grind::types::ProofInfoApi as _;
    use lean_types::lean::metavar_context::DelayedMetavarAssignmentApi as _;
    let mut proof = proof;
    loop {
        proof = crate::data::vocab::expr2::head_beta(proof);
        let (f, args) = crate::meta::expr_match::safe::spine(&proof);
        if let ExprView::Mvar { mvar_id: mv } = f.view() {
            if let Some(val) = grind_meta(m).get_expr_mvar_assignment(mv) {
                proof = crate::data::vocab::expr2::beta(val, LArray::from_vec(args));
                continue;
            }
        }
        let d = crate::meta::offset::instantiate_mvars_if_mvar_app(grind_meta(m), &proof);
        let d = crate::data::vocab::expr2::cleanup_annotations(d);
        if let Some(a) = app_args(&d, FALSE_ELIM.get(), 2) {
            return Ok(Some(a[1].clone()));
        }
        if let Some(a) = app_args(&d, FALSE_CASES_ON.get(), 2) {
            return Ok(Some(a[1].clone()));
        }
        if let Some(a) = app_args(&d, ID.get(), 2) {
            return Ok(if crate::data::vocab::expr2::is_false(a[0].clone()) {
                Some(a[1].clone())
            } else {
                None
            });
        }
        if !matches!(proof.view(), ExprView::Lam { .. }) {
            return Ok(None);
        }
        let n = crate::data::vocab::expr2::get_num_head_lambdas(&proof)
            .to_small()
            .unwrap_or(usize::MAX);
        let b = lambda_body(n, &proof).clone();
        if b.loose_bvar_range() == 0 {
            proof = b;
            continue;
        }
        let (bf, bargs) = crate::meta::expr_match::safe::spine(&b);
        let ExprView::Mvar { mvar_id: d } = bf.view() else {
            return fallback(m, mvar_id);
        };
        let d = d.clone();
        let is_bvars = bargs.len() == n
            && bargs
                .iter()
                .enumerate()
                .all(|(i, a)| *a == Expr::bvar(Nat::small(n - 1 - i)));
        if !is_bvars {
            return fallback(m, mvar_id);
        }
        let Some(da) = grind_meta(m).mctx().d_assignment().find(&d).cloned() else {
            return fallback(m, mvar_id);
        };
        let fvars: Vec<Expr> = da.fvars().iter().cloned().collect();
        if fvars.len() != n {
            return fallback(m, mvar_id);
        }
        let pending = Expr::mvar(da.mvar_id_pending().clone());
        let info = crate::grind::hoist::get_proof_info(m, &pending)?;
        if fvars.iter().any(|x| {
            let ExprView::Fvar { fvar_id } = x.view() else {
                return false;
            };
            crate::grind::hoist::fvar_set_contains(info.fvars(), fvar_id)
        }) {
            return Ok(None);
        }
        proof = pending;
    }
}

/// `getFalseProof?.fallback`: `getFalseProofEager? mvarId`.
fn fallback(m: &mut GrindM<'_>, mvar_id: &MVarId) -> Res<Option<Expr>> {
    crate::grind::split_anchor::get_false_proof_eager_q(grind_meta(m), mvar_id)
}

/// `Action.splitCore c numCases isRec stopAtFirstFailure compress candidates? goal kna kp`, under
/// `withHoistedDecls goal`.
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
    let g = goal.clone();
    crate::grind::hoist::with_hoisted_decls(m, &g, move |m| {
        split_core_body(
            m,
            c,
            num_cases,
            is_rec,
            stop_at_first_failure,
            compress,
            candidates,
            goal,
            kp,
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn split_core_body(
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
    let saved = crate::grind::action::save_state_if_tracing(m)?;
    let goal0 = goal.clone();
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
    let num_subgoals = ids.len();
    // **Branch counter heuristic**: the first case of a non-recursive split does not create a new
    // branch (if non-chronological backtracking closes the goal with its proof, the split was
    // free). The branches are created when the case-split is performed, so that `numBranches`
    // bounds the size of the search tree; the cases skipped by NCB are removed again
    // (`closeByNCB`).
    let created = if is_rec {
        num_subgoals
    } else {
        num_subgoals.saturating_sub(1)
    };
    modify_num_branches(m, |n| n.add(&Nat::small(created)));
    let gs0 = goal.to_goal_state();
    let goal_stack = {
        let mut v: Vec<lean_types::Prod<MVarId, GoalState>> =
            gs0.goal_stack().iter().cloned().collect();
        v.push(lean_types::Prod::new(goal.mvar_id().clone(), gs0.clone()));
        LArray::from_vec(v)
    };
    let anchor = with_goal_context(m, &goal, |m| {
        crate::grind::anchor::split_info_get_anchor(m, &c)
    })?;
    let subgoals: Vec<Goal> = ids
        .into_iter()
        .enumerate()
        .map(|(i, id)| {
            let gs = goal.to_goal_state();
            let split = gs.split().clone();
            let entry = CaseTrace::mk(
                c_expr.clone(),
                Nat::small(i),
                Nat::small(num_subgoals),
                source.clone(),
            );
            let trace = List::cons(entry, split.trace().clone());
            let split = split.with_trace(trace);
            let gs = gs
                .clone()
                .with_goal_stack(goal_stack.clone())
                .with_split(split);
            let g = goal.clone().with_mvar_id(id).with_to_goal_state(gs);
            crate::grind::hoist::goal_set_intro_base(
                g,
                crate::grind::anchor::mix_hash(anchor, i as u64),
            )
        })
        .collect();
    // Stuck goals may be processed after this split completes, when the declarations hoisted to
    // `goal` have been declared in its proof and erased (see `withHoistedDecls`): their goal
    // stacks are truncated to `goal`'s.
    let depth = gs0.goal_stack().len();
    let exit_split = |gs: &List<Goal>| -> Vec<Goal> {
        gs.iter()
            .map(|g| {
                let st = g.to_goal_state();
                let stack: Vec<lean_types::Prod<MVarId, GoalState>> =
                    st.goal_stack().iter().take(depth).cloned().collect();
                let st = st.clone().with_goal_stack(LArray::from_vec(stack));
                g.clone().with_to_goal_state(st)
            })
            .collect()
    };
    let mut seq_new: Vec<List<TSyntax>> = Vec::new();
    let mut stuck_new: Vec<Goal> = Vec::new();
    // The state for non-chronological backtracking with the given proof and tactic sequence, if
    // the case-split was kept even though NCB applies.
    let mut ncb: Option<(SavedState, usize, Expr, List<TSyntax>)> = None;
    // `closeByNCB i falseProof seq`: `goal` closed with the proof of the `i`-th case, the cases
    // after it skipped.
    let close_by_ncb = |m: &mut GrindM<'_>,
                        i: usize,
                        false_proof: Expr,
                        seq: List<TSyntax>|
     -> Res<ActionResult> {
        let skipped = num_subgoals.saturating_sub(1).saturating_sub(i);
        modify_num_branches(m, |n| n.sub(&Nat::small(skipped)));
        let decls = crate::grind::hoist::get_hoisted_decls(m, &goal)?;
        let proof = with_goal_context(m, &goal, |m| {
            crate::grind::hoist::mk_hoisted_decls(
                m,
                &decls,
                false_proof,
                Expr::r#const(FALSE.get().clone(), List::nil()),
            )
        })?;
        crate::grind::types_misc::mvar_id_assign_false_proof(
            grind_meta(m),
            goal.mvar_id().clone(),
            proof,
        )?;
        Ok(ActionResult::closed(seq))
    };
    for (i, subgoal) in subgoals.into_iter().enumerate() {
        let sub_id = subgoal.mvar_id().clone();
        let r = Closure::cast_ref(kp)
            .call(m, vec![subgoal.into_obj()])
            .map_err(Exception::from_obj)?;
        let r = ActionResult::from_obj(r);
        match r.view() {
            ActionResultView::Stuck { gs } => {
                if let Some((s, j, false_proof, seq)) = ncb.take() {
                    // Keeping the case-split failed: backtrack with the proof that does not need
                    // it.
                    crate::grind::action::saved_state_restore(m, &s)?;
                    return close_by_ncb(m, j, false_proof, seq);
                }
                if stop_at_first_failure {
                    // The caller does not process the other failed or stuck goals: `goal.mvarId`
                    // need not be assigned.
                    return Ok(ActionResult::stuck(List::from_vec(exit_split(gs))));
                }
                stuck_new.extend(exit_split(gs));
            }
            ActionResultView::Closed { seq } => {
                let seq = seq.clone();
                if let Some(fp) = get_false_proof_q(m, &sub_id)? {
                    // When tracing, NCB drops the case-split from the script only if `seq` still
                    // closes the original goal (the split may have introduced terms E-matching
                    // used, or changed the candidates `seq` references by anchor); otherwise the
                    // case-split is kept.
                    if crate::grind::action::check_seq_at(m, &saved, goal0.clone(), seq.clone())? {
                        return close_by_ncb(m, i, fp, seq);
                    }
                    if ncb.is_none() {
                        let s = crate::grind::action::save_state(m)?;
                        ncb = Some((s, i, fp, seq.clone()));
                    }
                    if !seq.is_nil() {
                        seq_new.push(seq);
                    }
                } else if !seq.is_nil() {
                    // An empty sequence means the user never sees this goal.
                    seq_new.push(seq);
                }
            }
        }
    }
    let decls = crate::grind::hoist::get_hoisted_decls(m, &goal)?;
    let aux_ty = crate::meta::tactic_util::exports::get_type(grind_meta(m), mvar_id.clone())?;
    let proof = with_goal_context(m, &goal, |m| {
        crate::grind::hoist::mk_hoisted_decls(m, &decls, Expr::mvar(mvar_id.clone()), aux_ty)
    })?;
    let gid = goal.mvar_id().clone();
    let ty = crate::meta::tactic_util::exports::get_type(grind_meta(m), gid.clone())?;
    let v = if crate::data::vocab::expr2::is_false(ty) {
        // The marker assists `getFalseExpr?`.
        crate::grind::meta_calls::mk_expected_prop_hint(
            proof,
            Expr::r#const(FALSE.get().clone(), List::nil()),
        )
    } else {
        proof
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
