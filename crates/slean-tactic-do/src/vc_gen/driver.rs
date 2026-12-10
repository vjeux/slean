//! `Lean.Elab.Tactic.VCGen.Driver` (`Lean/Elab/Tactic/VCGen/Driver.lean`): the worklist driver of
//! `vcgen`: `solve` over a queue of pending goals, VCs emitted for the goals it cannot decompose.
//!
//! Stays compiled: `elabInvariant` (it runs the alternative through `Lean.Elab.runTactic` with
//! default term contexts) and `run` (sets up `VCGenM`'s state from `GrindM`).

use super::entails::elim_top_pre;
use super::handles::{grind_v, meta_v, sym_v};
use super::util::cleanup_vc;
use lean_types::lean::elab::tactic::vc_gen::context::{Scope, StateApi};
use lean_types::lean::elab::tactic::vc_gen::solve::SolveResultView;
use lean_types::lean::expr::MVarId;
use lean_types::lean::meta::tactic::grind::types::{Goal, GoalApi, GoalStateApi};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;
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

/// `handleInvariantSubgoals subgoals`: the invariant subgoals registered in `State.invariants`
/// (1-based stable index) and elaborated from their matching user alternative when there is one;
/// the other subgoals are returned for `work` to enqueue.
pub fn handle_invariant_subgoals(
    v: &mut VCGenM<'_>,
    subgoals: &[MVarId],
) -> MetaResult<Vec<MVarId>> {
    use lean_containers::hash_set::HashSetExt;
    use lean_types::lean::elab::tactic::vc_gen::context::ContextApi;
    let env = slean_meta::basic::MetaOps::env(meta_v(v));
    let mut others = Vec::new();
    for sg in subgoals {
        let ty = slean_tactic::meta::tactic::util::get_type(meta_v(v), sg)?;
        if crate::do_::attr::is_spec_invariant_type(&env, &ty) {
            let n = v.state().invariants().len() + 1;
            v.state().update(|s| {
                let invs = s.invariants().clone().push(sg.clone());
                s.with_invariants(invs)
            });
            let alts = v.ctx().invariant_alts().clone();
            let handled = lean_calls::lean::elab::tactic::vc_gen::driver::elab_invariant(
                sym_v(v),
                &alts,
                &lean_obj::Nat::small(n),
                sg.clone(),
            )?;
            if handled {
                v.state().update(|s| {
                    let set = s
                        .inline_handled_invariants()
                        .clone()
                        .insert(lean_obj::Nat::small(n));
                    s.with_inline_handled_invariants(set)
                });
            } else {
                calls::set_kind(meta_v(v), sg, MetavarKind::SyntheticOpaque);
            }
        } else {
            others.push(sg.clone());
        }
    }
    Ok(others)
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
                let subgoals: Vec<MVarId> = subgoals.iter().cloned().collect();
                let others = handle_invariant_subgoals(v, &subgoals)?;
                let scope = scope.clone();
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

    pub fn handle_invariant_subgoals(
        v: &mut VCGenM<'_>,
        subgoals: &lean_types::List<MVarId>,
    ) -> MetaResult<lean_obj::LArray<MVarId>> {
        crate::util::init();
        let subgoals: Vec<MVarId> = subgoals.iter().cloned().collect();
        super::handle_invariant_subgoals(v, &subgoals).map(lean_obj::LArray::from_vec)
    }
}
