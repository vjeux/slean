//! `Lean.Elab.Tactic.Do.ProofMode.Basic` (`Lean/Elab/Tactic/Do/ProofMode/Basic.lean`): entering
//! and leaving the `SPred` proof mode (`mStart`, `mstart`, `mstop`).

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::meta::tactic::util::{get_tag, get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::m_goal::{
    empty_hyp, mgoal_strip, mgoal_to_expr, parse_mgoal_q, type_list_mk_type,
};
use crate::tactic_do::util::{app_c1, meta, mk_const1};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::r#do::proof_mode::basic::{MStartResult, MStartResultApi};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{MGoal, MGoalApi};
use lean_types::lean::expr::{Expr, ExprApi, MVarId};
use lean_types::lean::metavar_context::MetavarKind;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

tactic_do_name! {
    SPRED = "Std.Do.SPred",
    PROP_AS_SPRED_TAUTOLOGY = "Std.Do.SPred.Tactic.PropAsSPredTautology",
    START_ENTAILS = "Std.Do.SPred.Tactic.ProofMode.start_entails",
}

/// `mkFreshExprMVar ty` (natural, anonymous).
pub fn mk_fresh_expr_mvar(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Expr> {
    calls::mk_fresh_expr_mvar(
        m,
        ty,
        MetavarKind::Natural,
        lean_types::init::prelude::Name::anonymous(),
    )
}

/// `mStart goal`: the proof-mode goal for `goal`, and the proof of `goal` from it when `goal` was
/// not in proof mode already.
pub fn m_start(m: &mut MetaM<'_>, goal: &Expr) -> MetaResult<MStartResult> {
    // check if already in proof mode
    if let Some(mgoal) = parse_mgoal_q(goal) {
        return Ok(MStartResult::mk(mgoal, lean_types::Option::none()));
    }
    let u = m.mk_fresh_level_mvar()?;
    let σs = mk_fresh_expr_mvar(m, type_list_mk_type(&u))?;
    let p = mk_fresh_expr_mvar(m, Expr::app(mk_const1(SPRED.get(), &u), σs.clone()))?;
    let inst = calls::synth_instance(
        m,
        app_c1(
            PROP_AS_SPRED_TAUTOLOGY.get(),
            &u,
            &[goal.clone(), σs.clone(), p.clone()],
        ),
    )?;
    let u = crate::meta::imports::instantiate_level_mvars(m, u);
    let prf = app_c1(
        START_ENTAILS.get(),
        &u,
        &[σs.clone(), p.clone(), goal.clone(), inst],
    );
    let hyps = empty_hyp(&u, &σs);
    let target = m.instantiate_mvars(p);
    let goal = MGoal::mk(u, σs, hyps, target);
    Ok(MStartResult::mk(goal, lean_types::Option::some(prf)))
}

/// `mStartMVar mvar`: `mvar` in proof mode (a new goal when it was not).
pub fn m_start_mvar(m: &mut MetaM<'_>, mvar: &MVarId) -> MetaResult<(MVarId, MGoal)> {
    m.with_mvar_context(mvar, |m| {
        let ty = get_type(m, mvar)?;
        let goal = m.instantiate_mvars(ty);
        if !calls::is_prop(m, goal.clone())? {
            let ty = m.infer_type(goal.clone())?;
            return throw_error(
                m,
                m!(
                    "The goal type of `",
                    Expr::mvar(mvar.clone()),
                    "` is not a proposition. It has type `",
                    ty,
                    "`."
                ),
            );
        }
        let result = m_start(m, &goal)?;
        match result.proof_q().get() {
            Some(proof) => {
                let tag = get_tag(m, mvar)?;
                let subgoal = calls::mk_fresh_expr_synthetic_opaque_mvar(
                    m,
                    mgoal_to_expr(result.goal()),
                    tag,
                )?;
                calls::assign(m, mvar, Expr::app(proof.clone(), subgoal.clone()));
                Ok((mvar_id_bang(&subgoal), result.goal().clone()))
            }
            None => Ok((mvar.clone(), result.goal().clone())),
        }
    })
}

pub use crate::tactic_do::util::mvar_id_bang;

/// `mStartMainGoal`: the main goal in proof mode.
pub fn m_start_main_goal(t: &mut TacticM<'_>) -> TacticResult<(MVarId, MGoal)> {
    let g = get_main_goal(t)?;
    let (mvar, goal) = m_start_mvar(meta(t), &g)?;
    replace_main_goal(t, &List::cons(mvar.clone(), List::nil()))?;
    Ok((mvar, goal))
}

/// `elabMStart`: `mstart`.
pub fn elab_m_start(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    m_start_main_goal(t).map(drop)
}

/// `elabMStop`: `mstop`.
pub fn elab_m_stop(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    // parse goal
    let mvar = get_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let ty = get_type(meta(t), &mvar)?;
        let goal = meta(t).instantiate_mvars(ty);
        // check if already in proof mode
        let Some(mgoal) = parse_mgoal_q(&goal) else {
            return throw_error(meta(t), m!("not in proof mode"));
        };
        calls::set_type(meta(t), &mvar, mgoal_strip(&mgoal));
        Ok(())
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mStart", boxed)]
    pub fn m_start(m: &mut MetaM<'_>, goal: Expr) -> MetaResult<MStartResult> {
        super::m_start(m, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mStartMVar", boxed)]
    pub fn m_start_mvar(
        m: &mut MetaM<'_>,
        mvar: MVarId,
    ) -> MetaResult<lean_types::Prod<MVarId, MGoal>> {
        let (a, b) = super::m_start_mvar(m, &mvar)?;
        Ok(lean_types::Prod::new(a, b))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mStartMainGoal", boxed, red_arg(x1 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn m_start_main_goal(t: &mut TacticM<'_>) -> TacticResult<lean_types::Prod<MVarId, MGoal>> {
        let (a, b) = super::m_start_main_goal(t)?;
        Ok(lean_types::Prod::new(a, b))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mstart",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMStart",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Basic.lean:56"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMStart", boxed, red_arg(x2 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn elab_m_start(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_start(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mstop",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMStop",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Basic.lean:59"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMStop", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn elab_m_stop(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_stop(t, stx)
    }
}
