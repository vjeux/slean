//! `Lean.Elab.Tactic.Do.ProofMode.Focus` (`Lean/Elab/Tactic/Do/ProofMode/Focus.lean`): focusing
//! a goal's context on one hypothesis, with a proof of `hyps ⊣⊢ₛ rest ∧ focus`.
//!
//! Stays compiled: the derived `Inhabited` instance.

use crate::m;
use crate::meta::imports::MetaResult;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::do_::proof_mode::m_goal::{
    add_hyp_info, empty_hyp, parse_and_q, parse_empty_hyp_q, parse_hyp_q, spred_mk_and,
    spred_mk_and_bang, with_hyps,
};
use crate::tactic_do::util::{app_c1, name_eq, panic_at};
use crate::tactic_do_name;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::r#do::proof_mode::focus::{FocusResult, FocusResultApi};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{MGoal, MGoalApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

tactic_do_name! {
    FOCUS_THIS = "Std.Do.SPred.Tactic.Focus.this",
    FOCUS_RIGHT = "Std.Do.SPred.Tactic.Focus.right",
    FOCUS_LEFT = "Std.Do.SPred.Tactic.Focus.left",
    FOCUS_REWRITE_HYPS = "Std.Do.SPred.Tactic.Focus.rewrite_hyps",
    SPRED_BIENTAILS_REFL = "Std.Do.SPred.bientails.refl",
}

/// `focusHyp u σs e name`: the hypothesis `name` of the conjunction `e` (the most recent first),
/// the rest, and the proof of `e ⊣⊢ₛ rest ∧ focus`.
pub fn focus_hyp(u: &Level, σs: &Expr, e: &Expr, name: &Name) -> Option<FocusResult> {
    if let Some(hyp) = parse_hyp_q(e) {
        if name_eq(hyp.name(), name) {
            let prf = app_c1(FOCUS_THIS.get(), u, &[σs.clone(), e.clone()]);
            Some(FocusResult::mk(e.clone(), empty_hyp(u, σs), prf))
        } else {
            None
        }
    } else if let Some((u, σs, lhs, rhs)) = parse_and_q(e) {
        // NB: Need to prefer rhs over lhs, like the goal view (Lean.Elab.Tactic.Do.ProofMode.Delab).
        if let Some(r) = focus_hyp(&u, &σs, &rhs, name) {
            let (focus, rhs_prime, h1) = (r.focus_hyp(), r.rest_hyps(), r.proof());
            let (c, h2) = spred_mk_and(&u, &σs, &lhs, rhs_prime);
            let prf = app_c1(
                FOCUS_RIGHT.get(),
                &u,
                &[
                    σs.clone(),
                    lhs.clone(),
                    rhs.clone(),
                    rhs_prime.clone(),
                    c.clone(),
                    focus.clone(),
                    h1.clone(),
                    h2,
                ],
            );
            return Some(FocusResult::mk(focus.clone(), c, prf));
        }
        let r = focus_hyp(&u, &σs, &lhs, name)?;
        let (focus, lhs_prime, h1) = (r.focus_hyp(), r.rest_hyps(), r.proof());
        let (c, h2) = spred_mk_and(&u, &σs, lhs_prime, &rhs);
        let prf = app_c1(
            FOCUS_LEFT.get(),
            &u,
            &[
                σs.clone(),
                lhs.clone(),
                lhs_prime.clone(),
                rhs.clone(),
                c.clone(),
                focus.clone(),
                h1.clone(),
                h2,
            ],
        );
        Some(FocusResult::mk(focus.clone(), c, prf))
    } else if parse_empty_hyp_q(e).is_some() {
        None
    } else {
        panic_at(
            "Lean.Elab.Tactic.Do.ProofMode.Focus",
            "Lean.Elab.Tactic.Do.ProofMode.focusHyp",
            44,
            4,
            &format!(
                "focusHyp: hypothesis without proper metadata: {}",
                crate::tactic_do::util::expr_to_string(e)
            ),
        );
        None
    }
}

/// `MGoal.focusHyp goal name`.
pub fn mgoal_focus_hyp(goal: &MGoal, name: &Name) -> Option<FocusResult> {
    focus_hyp(goal.u(), goal.u3c3s(), goal.hyps(), name)
}

/// `FocusResult.refl u σs restHyps focusHyp`.
pub fn focus_result_refl(u: &Level, σs: &Expr, rest_hyps: &Expr, focus_hyp: &Expr) -> FocusResult {
    let proof = app_c1(
        SPRED_BIENTAILS_REFL.get(),
        u,
        &[σs.clone(), spred_mk_and_bang(u, σs, rest_hyps, focus_hyp)],
    );
    FocusResult::mk(focus_hyp.clone(), rest_hyps.clone(), proof)
}

/// `FocusResult.restGoal res goal`.
pub fn focus_result_rest_goal(res: &FocusResult, goal: &MGoal) -> MGoal {
    with_hyps(goal, res.rest_hyps().clone())
}

/// `FocusResult.recombineGoal res goal`.
pub fn focus_result_recombine_goal(res: &FocusResult, goal: &MGoal) -> MGoal {
    with_hyps(
        goal,
        spred_mk_and_bang(goal.u(), goal.u3c3s(), res.rest_hyps(), res.focus_hyp()),
    )
}

/// `FocusResult.rewriteHyps res goal prf`: a proof of `(res.recombineGoal goal).toExpr` turned
/// into one of `goal.toExpr`.
pub fn focus_result_rewrite_hyps(res: &FocusResult, goal: &MGoal, prf: Expr) -> Expr {
    app_c1(
        FOCUS_REWRITE_HYPS.get(),
        goal.u(),
        &[
            goal.u3c3s().clone(),
            goal.hyps().clone(),
            spred_mk_and_bang(goal.u(), goal.u3c3s(), res.rest_hyps(), res.focus_hyp()),
            goal.target().clone(),
            res.proof().clone(),
            prf,
        ],
    )
}

/// `MGoal.focusHypWithInfo goal name`: `focusHyp` on the identifier `name`, with its hover
/// information.
pub fn mgoal_focus_hyp_with_info(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    name: &Syntax,
) -> MetaResult<FocusResult> {
    let Some(res) = mgoal_focus_hyp(goal, &crate::tactic::syntax::get_id(name)) else {
        return throw_error(m, m!("unknown hypothesis `", name, "`"));
    };
    let Some(hyp) = parse_hyp_q(res.focus_hyp()) else {
        return throw_error(m, m!("impossible; res.focusHyp not a hypothesis"));
    };
    add_hyp_info(m, name, goal.u3c3s(), &hyp, false)?;
    Ok(res)
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.focusHyp", boxed)]
    pub fn focus_hyp(u: Level, σs: Expr, e: Expr, name: &Name) -> LOption<FocusResult> {
        LOption::from_option(super::focus_hyp(&u, &σs, &e, name))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.focusHyp", boxed)]
    pub fn mgoal_focus_hyp(goal: MGoal, name: &Name) -> LOption<FocusResult> {
        LOption::from_option(super::mgoal_focus_hyp(&goal, name))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.FocusResult.refl")]
    pub fn focus_result_refl(u: Level, σs: Expr, rest_hyps: Expr, focus_hyp: Expr) -> FocusResult {
        super::focus_result_refl(&u, &σs, &rest_hyps, &focus_hyp)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.FocusResult.restGoal", boxed)]
    pub fn focus_result_rest_goal(res: &FocusResult, goal: MGoal) -> MGoal {
        super::focus_result_rest_goal(res, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.FocusResult.recombineGoal")]
    pub fn focus_result_recombine_goal(res: FocusResult, goal: MGoal) -> MGoal {
        super::focus_result_recombine_goal(&res, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.FocusResult.rewriteHyps")]
    pub fn focus_result_rewrite_hyps(res: FocusResult, goal: MGoal, prf: Expr) -> Expr {
        super::focus_result_rewrite_hyps(&res, &goal, prf)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.focusHypWithInfo", boxed)]
    pub fn mgoal_focus_hyp_with_info(
        m: &mut MetaM<'_>,
        goal: MGoal,
        name: lean_types::init::prelude::TSyntax,
    ) -> MetaResult<FocusResult> {
        use lean_types::init::prelude::TSyntaxApi;
        crate::tactic_do::util::init();
        super::mgoal_focus_hyp_with_info(m, &goal, name.raw())
    }
}
