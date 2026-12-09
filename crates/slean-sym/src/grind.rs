//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Grind.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0), its `SymM` goal operations on grind goals (`Goal.introN`,
//! `Goal.intros`, `Goal.apply`).
//!
//! The `GrindM` operations (`mkGoal`, `Goal.internalize`, `Goal.grind`, the discharger) and
//! `Goal.simp` (it starts a `SimpM` run) stay Lean's. Safe code over lean-types handles; its C
//! entries are generated (`ports.txt`, `gen/exports.rs`).

use crate::apply::backward_rule_apply;
use crate::intro::{intro_n, intros};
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
pub fn entry_goal_intros(
    s: &mut SymM<'_>,
    goal: Goal,
    names: LArray<Name>,
    hygienic: bool,
) -> Res<IntrosResult> {
    goal_intros(s, &goal, &names, hygienic)
}

/// `goal.apply rule`.
pub fn entry_goal_apply(s: &mut SymM<'_>, goal: Goal, rule: BackwardRule) -> Res<ApplyResult> {
    goal_apply(s, &goal, &rule)
}
