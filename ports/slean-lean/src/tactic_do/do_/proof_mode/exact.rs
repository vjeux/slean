//! `Lean.Elab.Tactic.Do.ProofMode.Exact` (`Lean/Elab/Tactic/Do/ProofMode/Exact.lean`): `mexact`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::elab::tactic::elab_term::{elab_term_ensuring_type, throw_unsupported_syntax};
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax;
use crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar;
use crate::tactic_do::do_::proof_mode::focus::mgoal_focus_hyp_with_info;
use crate::tactic_do::do_::proof_mode::m_goal::{mgoal_find_hyp_q, parse_mgoal_q};
use crate::tactic_do::util::{app_c1, meta, mk_const1};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::r#do::proof_mode::focus::FocusResultApi;
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{MGoal, MGoalApi};
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

tactic_do_name! {
    KIND_MEXACT = "Lean.Parser.Tactic.mexact",
    SPRED = "Std.Do.SPred",
    EXACT_ASSUMPTION = "Std.Do.SPred.Tactic.Exact.assumption",
    EXACT_FROM_TAUTOLOGY = "Std.Do.SPred.Tactic.Exact.from_tautology",
    PROP_AS_SPRED_TAUTOLOGY = "Std.Do.SPred.Tactic.PropAsSPredTautology",
}

/// `MGoal.exact goal hyp`: the proof closing `goal` with the hypothesis `hyp` (`none` when there
/// is no such hypothesis).
pub fn mgoal_exact(m: &mut MetaM<'_>, goal: &MGoal, hyp: &Syntax) -> MetaResult<Option<Expr>> {
    if mgoal_find_hyp_q(goal, &syntax::get_id(hyp)).is_none() {
        return Ok(None);
    }
    let focus_res = mgoal_focus_hyp_with_info(m, goal, hyp)?;
    let proof = app_c1(
        EXACT_ASSUMPTION.get(),
        goal.u(),
        &[
            goal.u3c3s().clone(),
            goal.hyps().clone(),
            focus_res.rest_hyps().clone(),
            goal.target().clone(),
            focus_res.proof().clone(),
        ],
    );
    if !m.is_def_eq(focus_res.focus_hyp().clone(), goal.target().clone())? {
        return throw_error(
            m,
            m!(
                "mexact tactic failed, hypothesis ",
                hyp,
                " is not definitionally equal to ",
                goal.target()
            ),
        );
    }
    Ok(Some(proof))
}

/// `MGoal.exactPure goal hyp`: the proof closing `goal` with the pure tautology `hyp`.
pub fn mgoal_exact_pure(t: &mut TacticM<'_>, goal: &MGoal, hyp: &Syntax) -> TacticResult<Expr> {
    let φ = mk_fresh_expr_mvar(meta(t), Expr::sort(Level::zero()))?;
    let h = elab_term_ensuring_type(t, hyp, Some(φ.clone()), false)?;
    let p = mk_fresh_expr_mvar(
        meta(t),
        Expr::app(mk_const1(SPRED.get(), goal.u()), goal.u3c3s().clone()),
    )?;
    let Some(inst) = calls::synth_instance_q(
        meta(t),
        app_c1(
            PROP_AS_SPRED_TAUTOLOGY.get(),
            goal.u(),
            &[φ.clone(), goal.u3c3s().clone(), p],
        ),
    )?
    else {
        return throw_error(
            meta(t),
            m!("mexact tactic failed, ", hyp, " is not an SPred tautology"),
        );
    };
    Ok(app_c1(
        EXACT_FROM_TAUTOLOGY.get(),
        goal.u(),
        &[
            goal.u3c3s().clone(),
            φ,
            goal.hyps().clone(),
            goal.target().clone(),
            inst,
            h,
        ],
    ))
}

/// `elabMExact`: `mexact e`.
pub fn elab_m_exact(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| mexact $hyp:term)`
    if !syntax::is_of_kind(stx, KIND_MEXACT.get()) {
        return throw_unsupported_syntax();
    }
    let hyp = syntax::arg(stx, 1);
    let mvar = get_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let ty = get_type(meta(t), &mvar)?;
        let g = meta(t).instantiate_mvars(ty);
        let Some(goal) = parse_mgoal_q(&g) else {
            return throw_error(meta(t), m!("not in proof mode"));
        };
        if let Some(prf) = mgoal_exact(meta(t), &goal, &hyp)? {
            calls::assign(meta(t), &mvar, prf);
        } else {
            let prf = mgoal_exact_pure(t, &goal, &hyp)?;
            calls::assign(meta(t), &mvar, prf);
        }
        replace_main_goal(t, &List::nil())
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.exact", boxed)]
    pub fn mgoal_exact(m: &mut MetaM<'_>, goal: MGoal, hyp: Syntax) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::mgoal_exact(m, &goal, &hyp)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.exactPure", boxed)]
    pub fn mgoal_exact_pure(t: &mut TacticM<'_>, goal: MGoal, hyp: Syntax) -> TacticResult<Expr> {
        super::mgoal_exact_pure(t, &goal, &hyp)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mexact",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMExact",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Exact.lean:37"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMExact", boxed)]
    pub fn elab_m_exact(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        super::elab_m_exact(t, &stx)
    }
}
