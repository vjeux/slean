//! `Lean.Elab.Tactic.Do.ProofMode.LeftRight` (`Lean/Elab/Tactic/Do/ProofMode/LeftRight.lean`):
//! `mleft` and `mright`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::basic::mvar_id_bang;
use crate::tactic_do::do_::proof_mode::constructor::match_app3_const;
use crate::tactic_do::do_::proof_mode::m_goal::{mgoal_to_expr, parse_mgoal_q, with_target};
use crate::tactic_do::util::{app_c1, meta};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::MGoalApi;
use lean_types::lean::expr::MVarId;
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

tactic_do_name! {
    SPRED_OR = "Std.Do.SPred.or",
    SPRED_OR_INTRO_R = "Std.Do.SPred.or_intro_r'",
    SPRED_OR_INTRO_L = "Std.Do.SPred.or_intro_l'",
}

/// `mLeftRightCore right mvar`: the goal of the chosen side of a target `L ∨ R`.
pub fn m_left_right_core(m: &mut MetaM<'_>, right: bool, mvar: &MVarId) -> MetaResult<MVarId> {
    let ty = get_type(m, mvar)?;
    let g = m.instantiate_mvars(ty);
    let Some(goal) = parse_mgoal_q(&g) else {
        return throw_error(m, m!("not in proof mode"));
    };
    let Some((σs, l, r)) = match_app3_const(goal.target(), SPRED_OR.get()) else {
        return throw_error(m, m!("target is not SPred.or"));
    };
    let (thm, keep) = if right {
        (SPRED_OR_INTRO_R.get(), r.clone())
    } else {
        (SPRED_OR_INTRO_L.get(), l.clone())
    };
    let new_goal = calls::mk_fresh_expr_synthetic_opaque_mvar(
        m,
        mgoal_to_expr(&with_target(&goal, keep)),
        Name::anonymous(),
    )?;
    let prf = app_c1(
        thm,
        goal.u(),
        &[σs, goal.hyps().clone(), l, r, new_goal.clone()],
    );
    calls::assign(m, mvar, prf);
    Ok(mvar_id_bang(&new_goal))
}

fn elab_m_left_right(t: &mut TacticM<'_>, right: bool) -> TacticResult<()> {
    let mvar = get_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let new_goal = m_left_right_core(meta(t), right, &mvar)?;
        replace_main_goal(t, &List::cons(new_goal, List::nil()))
    })
}

/// `elabMLeft`: `mleft`.
pub fn elab_m_left(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    elab_m_left_right(t, false)
}

/// `elabMRight`: `mright`.
pub fn elab_m_right(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    elab_m_left_right(t, true)
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mLeftRightCore", boxed)]
    pub fn m_left_right_core(m: &mut MetaM<'_>, right: bool, mvar: MVarId) -> MetaResult<MVarId> {
        super::m_left_right_core(m, right, &mvar)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mleft",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMLeft",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/LeftRight.lean:31"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMLeft", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn elab_m_left(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        super::elab_m_left(t, stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mright",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMRight",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/LeftRight.lean:38"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMRight", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn elab_m_right(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        super::elab_m_right(t, stx)
    }
}
