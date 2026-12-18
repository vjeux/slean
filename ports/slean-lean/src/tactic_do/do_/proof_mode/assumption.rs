//! `Lean.Elab.Tactic.Do.ProofMode.Assumption` (`Lean/Elab/Tactic/Do/ProofMode/Assumption.lean`):
//! `massumption`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::m_goal::{
    parse_and_q, parse_empty_hyp_q, parse_hyp_q, parse_mgoal_q, with_hyps,
};
use crate::tactic_do::util::{app_c1, meta, panic_at};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{HypApi, MGoal, MGoalApi};
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

tactic_do_name! {
    SPRED_ENTAILS_REFL = "Std.Do.SPred.entails.refl",
    ASSUMPTION_RIGHT = "Std.Do.SPred.Tactic.Assumption.right",
    ASSUMPTION_LEFT = "Std.Do.SPred.Tactic.Assumption.left",
    TAUTOLOGICAL = "Std.Do.SPred.Tactic.tautological",
    PROP_AS_SPRED_TAUTOLOGY = "Std.Do.SPred.Tactic.PropAsSPredTautology",
    EXACT_FROM_TAUTOLOGY = "Std.Do.SPred.Tactic.Exact.from_tautology",
}

/// `MGoal.assumption goal`: a hypothesis definitionally equal to the target, the most recent
/// first (`none` when there is none).
pub fn mgoal_assumption(m: &mut MetaM<'_>, goal: &MGoal) -> MetaResult<Option<Expr>> {
    if parse_empty_hyp_q(goal.hyps()).is_some() {
        return Ok(None);
    }
    if let Some(hyp) = parse_hyp_q(goal.hyps()) {
        if !m.is_def_eq(hyp.p().clone(), goal.target().clone())? {
            return Ok(None);
        }
        return Ok(Some(app_c1(
            SPRED_ENTAILS_REFL.get(),
            goal.u(),
            &[goal.u3c3s().clone(), hyp.p().clone()],
        )));
    }
    if let Some((u, σs, lhs, rhs)) = parse_and_q(goal.hyps()) {
        // NB: Need to prefer rhs over lhs, like the goal view (Lean.Elab.Tactic.Do.ProofMode.Display).
        let wrap = |c: &lean_types::init::prelude::Name, h: Expr| {
            app_c1(
                c,
                &u,
                &[
                    σs.clone(),
                    lhs.clone(),
                    rhs.clone(),
                    goal.target().clone(),
                    h,
                ],
            )
        };
        if let Some(h) = mgoal_assumption(m, &with_hyps(goal, rhs.clone()))? {
            return Ok(Some(wrap(ASSUMPTION_RIGHT.get(), h)));
        }
        return Ok(mgoal_assumption(m, &with_hyps(goal, lhs.clone()))?
            .map(|h| wrap(ASSUMPTION_LEFT.get(), h)));
    }
    panic_at(
        "Lean.Elab.Tactic.Do.ProofMode.Assumption",
        "Lean.Elab.Tactic.Do.ProofMode.MGoal.assumption",
        30,
        4,
        &format!(
            "assumption: hypothesis without proper metadata: {}",
            crate::tactic_do::util::expr_to_string(goal.hyps())
        ),
    );
    Ok(None)
}

/// `MGoal.assumptionPure goal`: a local hypothesis `h : ⊢ₛ target`.
pub fn mgoal_assumption_pure(m: &mut MetaM<'_>, goal: &MGoal) -> MetaResult<Option<Expr>> {
    let φ = app_c1(
        TAUTOLOGICAL.get(),
        goal.u(),
        &[goal.u3c3s().clone(), goal.target().clone()],
    );
    let Some(fvar_id) =
        crate::tactic::meta::tactic::assumption::exports::find_local_decl_with_type_q(
            m,
            φ.clone(),
        )?
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let Some(inst) = calls::synth_instance_q(
        m,
        app_c1(
            PROP_AS_SPRED_TAUTOLOGY.get(),
            goal.u(),
            &[φ.clone(), goal.u3c3s().clone(), goal.target().clone()],
        ),
    )?
    else {
        return Ok(None);
    };
    Ok(Some(app_c1(
        EXACT_FROM_TAUTOLOGY.get(),
        goal.u(),
        &[
            goal.u3c3s().clone(),
            φ,
            goal.hyps().clone(),
            goal.target().clone(),
            inst,
            Expr::fvar(fvar_id),
        ],
    )))
}

/// `elabMAssumption`: `massumption`.
pub fn elab_m_assumption(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    let mvar = get_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let ty = get_type(meta(t), &mvar)?;
        let g = meta(t).instantiate_mvars(ty);
        let Some(goal) = parse_mgoal_q(&g) else {
            return throw_error(meta(t), m!("not in proof mode"));
        };
        let proof = match mgoal_assumption(meta(t), &goal)? {
            Some(p) => Some(p),
            None => mgoal_assumption_pure(meta(t), &goal)?,
        };
        let Some(proof) = proof else {
            return throw_error(meta(t), m!("hypothesis not found"));
        };
        calls::assign(meta(t), &mvar, proof);
        replace_main_goal(t, &List::nil())
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.assumption", boxed)]
    pub fn mgoal_assumption(m: &mut MetaM<'_>, goal: MGoal) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::mgoal_assumption(m, &goal)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.assumptionPure", boxed)]
    pub fn mgoal_assumption_pure(m: &mut MetaM<'_>, goal: MGoal) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::mgoal_assumption_pure(
            m, &goal,
        )?))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.massumption",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMAssumption",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Assumption.lean:39"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMAssumption", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn elab_m_assumption(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        super::elab_m_assumption(t, stx)
    }
}
