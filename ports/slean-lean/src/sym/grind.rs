//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Grind.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), its `SymM` goal operations on grind goals (`Goal.introN`,
//! `Goal.intros`, `Goal.apply`),
//!
//! and its `GrindM` ones (`mkGoal`, `Goal.internalize(All)`, `Goal.grind`, the `grind`
//! discharger of `Sym.simp`), `Goal.simp` and `Goal.assumption`. Safe code over lean-types
//! handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::sym::apply::backward_rule_apply;
use crate::sym::intro::{intro_n, intros};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::sym::apply::{ApplyResultView, BackwardRule};
use lean_types::lean::meta::sym::grind::{ApplyResult, IntrosResult};
use lean_types::lean::meta::sym::intro::IntrosResultView;
use lean_types::lean::meta::tactic::grind::types::Goal;
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

/// A Sym intro result on `goal`'s goal as one on `goal`.
fn on_goal(goal: &Goal, r: &lean_types::lean::meta::sym::intro::IntrosResult) -> IntrosResult {
    match r.view() {
        IntrosResultView::Failed => IntrosResult::failed(),
        IntrosResultView::Goal { new_decls, mvar_id } => IntrosResult::goal(
            new_decls.clone(),
            goal.clone().with_mvar_id(mvar_id.clone()),
        ),
        IntrosResultView::_Phantom(..) => unreachable!(),
    }
}

/// `goal.introN num hygienic`.
pub fn goal_intro_n(
    s: &mut SymM<'_>,
    goal: &Goal,
    num: usize,
    hygienic: bool,
) -> Res<IntrosResult> {
    let r = intro_n(s, goal.mvar_id().clone(), num, hygienic)?;
    Ok(on_goal(goal, &r))
}

/// `goal.intros names hygienic`.
pub fn goal_intros(
    s: &mut SymM<'_>,
    goal: &Goal,
    names: &LArray<Name>,
    hygienic: bool,
) -> Res<IntrosResult> {
    let r = intros(s, goal.mvar_id().clone(), names, hygienic)?;
    Ok(on_goal(goal, &r))
}

/// `goal.apply rule`.
pub fn goal_apply(s: &mut SymM<'_>, goal: &Goal, rule: &BackwardRule) -> Res<ApplyResult> {
    let r = backward_rule_apply(s, goal.mvar_id(), rule)?;
    Ok(match r.view() {
        ApplyResultView::Goals { mvar_ids } => {
            let goals: Vec<Goal> = mvar_ids
                .iter()
                .map(|m| goal.clone().with_mvar_id(m.clone()))
                .collect();
            let mut l = lean_types::List::nil();
            for g in goals.into_iter().rev() {
                l = lean_types::List::cons(g, l);
            }
            ApplyResult::goals(l)
        }
        _ => ApplyResult::failed(),
    })
}

// ----- C entries (the compiled signatures' argument forms)

/// `goal.introN num hygienic`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.introN", boxed)]
pub fn entry_goal_intro_n(
    s: &mut SymM<'_>,
    goal: Goal,
    num: Nat,
    hygienic: bool,
) -> Res<IntrosResult> {
    goal_intro_n(
        s,
        &goal,
        num.to_u64().map_or(usize::MAX, |v| v as usize),
        hygienic,
    )
}

/// `goal.intros names hygienic`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.intros", boxed)]
pub fn entry_goal_intros(
    s: &mut SymM<'_>,
    goal: Goal,
    names: LArray<Name>,
    hygienic: bool,
) -> Res<IntrosResult> {
    goal_intros(s, &goal, &names, hygienic)
}

/// `goal.apply rule`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.apply", boxed)]
pub fn entry_goal_apply(s: &mut SymM<'_>, goal: Goal, rule: BackwardRule) -> Res<ApplyResult> {
    goal_apply(s, &goal, &rule)
}

// ----- GrindM, SimpM and MetaM goal operations

use lean_obj::monad::{Layer, MonadHandle as _, ReaderLayer};
use lean_obj::{Obj, Value as _};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::lean::meta::sym::grind::{GrindResult, SimpGoalResult};
use lean_types::lean::meta::sym::simp::discharger::DischargeResult;
use lean_types::lean::meta::sym::simp::simp_m::{Config as SimpConfig, Methods as SimpMethods};
use lean_types::lean::meta::tactic::grind::types::{Context as GrindContext, GrindState};
use lean_types::monad::{GrindM, MetaM, SimpM};

// spec 036 FR4: `Grind.mkSymSimpDischarger` is held on <= v4.35 (`slean-sym/ports-compat.txt`)
// and does not exist on v4.33.

mod grind_imports {
    lean_obj::import! {
        /// `Grind.mkSymSimpDischarger goal methods ctx s` (private): the discharger closure, as
        /// compiled `Goal.mkSymSimpDischarger` builds it.
        pub pap fn mk_sym_simp_discharger(
            goal: lean_types::lean::meta::tactic::grind::types::Goal,
            methods: lean_obj::Obj,
            ctx: lean_types::lean::meta::tactic::grind::types::Context,
            s: lean_types::lean::meta::tactic::grind::types::GrindState
        ) -> lean_obj::closure::Closure =
            "l___private_Lean_Meta_Sym_Grind_0__Lean_Meta_Grind_mkSymSimpDischarger___boxed" / 15;
    }
}

/// The `SymM` layer of a `GrindM` handle.
fn grind_sym<'b, 'a>(g: &'b mut GrindM<'a>) -> &'b mut SymM<'a> {
    g.inner_mut().inner_mut()
}

/// `instantiateMVars e` in `MetaM` (Lean/MetavarContext.lean), the metavariable context updated.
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

/// `mkGoal mvarId`: a grind goal for `mvarId` after `Sym`'s preprocessing.
pub fn mk_goal(g: &mut GrindM<'_>, mvar_id: MVarId) -> Res<Goal> {
    let mvar_id = crate::sym::util::preprocess_mvar(grind_sym(g), mvar_id)?;
    crate::grind::main_run::mk_goal_core(g, mvar_id)
}

/// `goal.simp methods config` (`ignoreNoProgress`: `goal.simpIgnoringNoProgress`, the goal
/// itself when `Sym.simpGoal` makes no progress).
fn goal_simp_core(
    s: &mut SymM<'_>,
    goal: &Goal,
    methods: SimpMethods,
    config: SimpConfig,
    ignore_no_progress: bool,
) -> Res<SimpGoalResult> {
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    let r = crate::sym::simp::goal::entry_simp_goal(s, goal.mvar_id().clone(), methods, config)?;
    Ok(match r.view() {
        SimpGoalResultView::Goal { mvar_id } => {
            SimpGoalResult::goal(goal.clone().with_mvar_id(mvar_id.clone()))
        }
        SimpGoalResultView::NoProgress if ignore_no_progress => SimpGoalResult::goal(goal.clone()),
        SimpGoalResultView::NoProgress => SimpGoalResult::no_progress(),
        SimpGoalResultView::Closed => SimpGoalResult::closed(),
        SimpGoalResultView::_Phantom(..) => unreachable!(),
    })
}

/// `goal.internalize num` / `goal.internalizeAll` (`num? = none`): the next `num` (all the
/// un-internalized) hypotheses of the local context processed into grind's state.
pub fn goal_internalize(g: &mut GrindM<'_>, goal: Goal, num: Option<Nat>) -> Res<Goal> {
    let num = match num {
        Some(n) => lean_types::Option::some(n),
        None => lean_types::Option::none(),
    };
    crate::grind::main_hyps::entry_process_hypotheses(g, goal, num)
}

/// `goal.grind`: `.failed` with the first subgoal `solve` could not close, else `.closed`.
pub fn goal_grind(g: &mut GrindM<'_>, goal: Goal) -> Res<GrindResult> {
    let r = crate::grind::finish::solve(g, goal)?;
    Ok(match r.get() {
        Some(failure) => GrindResult::failed(failure.clone()),
        None => GrindResult::closed(),
    })
}

/// `goal.dischargeSymSimp e` (private): `e` proved by `grind` from `goal`'s state, its remaining
/// hypotheses internalized first; context-dependent either way, and the issues it reported
/// dropped (`try ... finally` restoring `Sym.State.issues`).
pub fn goal_discharge_sym_simp(g: &mut GrindM<'_>, goal: Goal, e: Expr) -> Res<DischargeResult> {
    let e = crate::sym::instantiate_mvars_s::instantiate_mvars_s(grind_sym(g), e)?;
    let saved_issues = grind_sym(g).with_state(|st| st.issues().clone());
    let r = (|| {
        let mvar = crate::meta::meta_basic::mk_fresh_expr_mvar(
            grind_sym(g).inner_mut(),
            Some(e),
            2, // MetavarKind.syntheticOpaque
            Name::anonymous(),
        );
        let mvar_id = match mvar.view() {
            lean_types::lean::expr::ExprView::Mvar { mvar_id } => mvar_id.clone(),
            _ => unreachable!("mkFreshExprMVar returns a metavariable"),
        };
        let goal = goal.with_mvar_id(mvar_id);
        let goal = goal_internalize(g, goal, None)?;
        if crate::grind::finish::solve(g, goal)?.get().is_some() {
            Ok(DischargeResult::failed(true))
        } else {
            let proof = instantiate_mvars(grind_sym(g).inner_mut(), mvar);
            Ok(DischargeResult::solved(proof, true))
        }
    })();
    grind_sym(g)
        .state()
        .update(move |st| st.with_issues(saved_issues));
    r
}

/// `Grind.mkSymSimpDischarger goal methods ctx s e` (private): `goal.dischargeSymSimp e` run in
/// `GrindM` with `methods` and `ctx` over a copy of `s`, on the ambient `SymM` state; the grind
/// state it ends with is dropped.
pub fn mk_sym_simp_discharger(
    m: &mut SimpM<'_>,
    goal: Goal,
    methods: &lean_types::lean::meta::tactic::grind::types::Methods,
    ctx: &GrindContext,
    s: GrindState,
    e: Expr,
) -> Res<DischargeResult> {
    let sym = m.inner_mut().inner_mut();
    let (r, _) = Layer::run(ctx, s, sym.reborrow(), |gl| {
        let mut g = ReaderLayer::new(methods, gl.reborrow());
        goal_discharge_sym_simp(&mut g, goal, e)
    });
    r
}

/// `goal.mkSymSimpDischarger`: the `grind` discharger of `Sym.simp` over the current methods,
/// context and state.

pub fn goal_mk_sym_simp_discharger(g: &mut GrindM<'_>, goal: Goal) -> Res<Obj> {
    let methods = g.ctx().clone().into_obj();
    let ctx = g.inner().ctx().clone();
    let s = g.inner().with_state(|st| st.clone());
    Ok(grind_imports::mk_sym_simp_discharger(goal, methods, ctx, s).into_obj())
}

/// `goal.mkSymSimpDischarger`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.mkSymSimpDischarger", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn entry_goal_mk_sym_simp_discharger(g: &mut GrindM<'_>, goal: Goal) -> Res<Obj> {
    goal_mk_sym_simp_discharger(g, goal)
}

/// `Grind.mkSymSimpDischarger goal methods ctx s e` (private).
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Grind.0.Lean.Meta.Grind.mkSymSimpDischarger", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x3, x4, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn entry_mk_sym_simp_discharger(
    m: &mut SimpM<'_>,
    goal: Goal,
    methods: &Obj,
    ctx: &GrindContext,
    s: GrindState,
    e: Expr,
) -> Res<DischargeResult> {
    let methods = lean_types::lean::meta::tactic::grind::types::Methods::cast_ref(methods);
    mk_sym_simp_discharger(m, goal, methods, ctx, s, e)
}

/// `goal.dischargeSymSimp e` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Grind.0.Lean.Meta.Grind.Goal.dischargeSymSimp",
    boxed
)]
pub fn entry_goal_discharge_sym_simp(
    g: &mut GrindM<'_>,
    goal: Goal,
    e: Expr,
) -> Res<DischargeResult> {
    goal_discharge_sym_simp(g, goal, e)
}

/// `mkGoal mvarId`.
#[lean_obj::lean_export("Lean.Meta.Grind.mkGoal", boxed)]
pub fn entry_mk_goal(g: &mut GrindM<'_>, mvar_id: MVarId) -> Res<Goal> {
    mk_goal(g, mvar_id)
}

/// `goal.simp methods config`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.simp", boxed)]
pub fn entry_goal_simp(
    s: &mut SymM<'_>,
    goal: Goal,
    methods: SimpMethods,
    config: SimpConfig,
) -> Res<SimpGoalResult> {
    goal_simp_core(s, &goal, methods, config, false)
}

/// `goal.simpIgnoringNoProgress methods config`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.simpIgnoringNoProgress", boxed)]
pub fn entry_goal_simp_ignoring_no_progress(
    s: &mut SymM<'_>,
    goal: Goal,
    methods: SimpMethods,
    config: SimpConfig,
) -> Res<SimpGoalResult> {
    goal_simp_core(s, &goal, methods, config, true)
}

/// `goal.internalize num`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.internalize", boxed)]
pub fn entry_goal_internalize(g: &mut GrindM<'_>, goal: Goal, num: Nat) -> Res<Goal> {
    goal_internalize(g, goal, Some(num))
}

/// `goal.internalizeAll`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.internalizeAll", boxed)]
pub fn entry_goal_internalize_all(g: &mut GrindM<'_>, goal: Goal) -> Res<Goal> {
    goal_internalize(g, goal, None)
}

/// `goal.grind`.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.grind", boxed)]
pub fn entry_goal_grind(g: &mut GrindM<'_>, goal: Goal) -> Res<GrindResult> {
    goal_grind(g, goal)
}

/// `goal.assumption`: the goal closed by a hypothesis matching its target.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.assumption", boxed)]
pub fn entry_goal_assumption(m: &mut MetaM<'_>, goal: Goal) -> Res<bool> {
    crate::meta::meta_tactic::assumption::exports::assumption_core(m, goal.mvar_id().clone())
}
