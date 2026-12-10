//! `Lean.Elab.Tactic.VCGen.Driver` (`Lean/Elab/Tactic/VCGen/Driver.lean`): the worklist driver of
//! `vcgen`: `solve` over a queue of pending goals, VCs emitted for the goals it cannot decompose.
//!
//! Stays compiled: `elabInvariant` (built from syntax quotations), `handleInvariantSubgoals` (over
//! the state's `Std.HashSet`) and `run` (sets up `VCGenM`'s state from `GrindM`).

use super::entails::elim_top_pre;
use super::handles::{grind_v, meta_v, sym_v};
use super::util::cleanup_vc;
use lean_obj::LArray;
use lean_types::lean::elab::tactic::vc_gen::context::{Scope, StateApi};
use lean_types::lean::elab::tactic::vc_gen::solve::SolveResultView;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::grind::types::{Goal, GoalApi, GoalStateApi};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::VCGenM;
use slean_meta::imports::MetaResult;
use slean_tactic::calls;

/// `processHypotheses goal` (`Lean.Elab.Tactic.VCGen.Util`, compiled).
fn process_hypotheses(v: &mut VCGenM<'_>, goal: Goal) -> MetaResult<Goal> {
    lean_calls::lean::elab::tactic::vc_gen::util::process_hypotheses(v, goal)
}

/// `emitVC goal`: the goal, once it cannot be decomposed further, recorded as a VC.
pub fn emit_vc(v: &mut VCGenM<'_>, goal: &Goal) -> MetaResult<()> {
    let mvar = elim_top_pre(v, goal.mvar_id())?;
    let goal = goal.clone().with_mvar_id(mvar);
    let goal = process_hypotheses(v, goal)?;
    if goal.to_goal_state().inconsistent() {
        return Ok(());
    }
    let Some(mvar_id) = cleanup_vc(v, goal.mvar_id())? else {
        return Ok(());
    };
    calls::set_kind(meta_v(v), &mvar_id, MetavarKind::SyntheticOpaque);
    let g = goal.with_mvar_id(mvar_id);
    v.state().update(|s| {
        let vcs = s.vcs().clone().push(g);
        s.with_vcs(vcs)
    });
    Ok(())
}

/// `work scope goal`: `solve` run over the worklist starting at `goal`.
pub fn work(v: &mut VCGenM<'_>, scope: &Scope, goal: &Goal) -> MetaResult<()> {
    let mvar_id = slean_sym::util::preprocess_mvar(sym_v(v), goal.mvar_id().clone())?;
    let mut worklist: Vec<(Goal, Scope)> =
        vec![(goal.clone().with_mvar_id(mvar_id), scope.clone())];
    while let Some((g, s)) = worklist.pop() {
        if slean_tactic::meta::tactic::util::is_assigned(meta_v(v), g.mvar_id()) {
            continue;
        }
        let g = process_hypotheses(v, g)?;
        if g.to_goal_state().inconsistent() {
            continue;
        }
        let r = lean_calls::lean::elab::tactic::vc_gen::solve::solve(v, s, g.mvar_id().clone())?;
        match r.view() {
            SolveResultView::Stop { .. } => emit_vc(v, &g)?,
            SolveResultView::Goals { scope, subgoals } => {
                // Handle invariant subgoals eagerly, so that VC subgoals popped from the worklist
                // later see the invariant metavariable already assigned.
                let others: LArray<MVarId> =
                    lean_calls::lean::elab::tactic::vc_gen::driver::handle_invariant_subgoals(
                        v, subgoals,
                    )?;
                let scope = scope.clone();
                let others: Vec<MVarId> = others.iter().cloned().collect();
                for mv in others.iter().rev() {
                    worklist.push((g.clone().with_mvar_id(mv.clone()), scope.clone()));
                }
            }
            _ => unreachable!(),
        }
    }
    let _ = grind_v;
    Ok(())
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;

    pub fn emit_vc(v: &mut VCGenM<'_>, goal: Goal) -> MetaResult<()> {
        crate::util::init();
        super::emit_vc(v, &goal)
    }

    pub fn work(v: &mut VCGenM<'_>, scope: Scope, goal: Goal) -> MetaResult<()> {
        crate::util::init();
        super::work(v, &scope, &goal)
    }
}
