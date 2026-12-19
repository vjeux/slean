//! `Lean.Elab.Tactic.Do.ProofMode.Frame` (`Lean/Elab/Tactic/Do/ProofMode/Frame.lean`): framing
//! pure facts out of the hypotheses (`mframe`, `transferHypNames`).
//!
//! Stays compiled: the monad-generic `mFrameCore` and `mTryFrame` (`mframe`'s `TacticM` use is
//! written below).

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar;
use crate::tactic_do::do_::proof_mode::m_goal::{
    hyp_to_expr, mgoal_to_expr, parse_and_q, parse_empty_hyp_q, parse_hyp_q, parse_mgoal_q,
    spred_mk_and_bang,
};
use crate::tactic_do::util::{
    TrySynth, app_c1, meta, mk_const0, mk_const1, mk_synthetic_opaque, mvar_id_bang,
};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{Hyp, HypApi, MGoal, MGoalApi};
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

tactic_do_name! {
    H = "h",
    TRUE = "True",
    SPRED = "Std.Do.SPred",
    HAS_FRAME = "Std.Do.SPred.Tactic.HasFrame",
    FRAME_FRAME = "Std.Do.SPred.Tactic.Frame.frame",
}

/// `transferHypNames P P'`: the hypotheses of `P'` named after the hypotheses of `P` they are
/// definitionally equal to (fresh names for the others).
pub fn transfer_hyp_names(m: &mut MetaM<'_>, p: &Expr, p_prime: &Expr) -> MetaResult<Expr> {
    let ps = collect_hyps(p, Vec::new());
    Ok(label(m, ps, p_prime)?.1)
}

/// `transferHypNames.collectHyps P acc`: the named hypotheses of `P`, left to right, before `acc`.
fn collect_hyps(p: &Expr, acc: Vec<Hyp>) -> Vec<Hyp> {
    if let Some(hyp) = parse_hyp_q(p) {
        let mut v = Vec::with_capacity(acc.len() + 1);
        v.push(hyp);
        v.extend(acc);
        v
    } else if let Some((_, _, l, r)) = parse_and_q(p) {
        collect_hyps(&l, collect_hyps(&r, acc))
    } else {
        acc
    }
}

/// `transferHypNames.label Ps P'`.
fn label(m: &mut MetaM<'_>, ps: Vec<Hyp>, p_prime: &Expr) -> MetaResult<(Vec<Hyp>, Expr)> {
    let p_prime = crate::meta::offset::instantiate_mvars_if_mvar_app(m, p_prime);
    if parse_empty_hyp_q(&p_prime).is_some() {
        return Ok((ps, p_prime));
    }
    if let Some((u, σs, l, r)) = parse_and_q(&p_prime) {
        let (ps, l_prime) = label(m, ps, &l)?;
        let (ps, r_prime) = label(m, ps, &r)?;
        return Ok((ps, spred_mk_and_bang(&u, &σs, &l_prime, &r_prime)));
    }
    let mut rest: &[Hyp] = &ps;
    loop {
        // If we cannot find the hyp, it might be in a nested conjunction.
        // Just pick a default name for it.
        let name = calls::mk_fresh_user_name(m, H.get().clone())?;
        let uniq = m.mk_fresh_id();
        let Some((p, tail)) = rest.split_first() else {
            let e = hyp_to_expr(&Hyp::mk(name, uniq, p_prime.clone()));
            return Ok((ps, e));
        };
        rest = tail;
        if m.is_def_eq(p.p().clone(), p_prime.clone())? {
            let e = hyp_to_expr(&p.clone().with_p(p_prime.clone()));
            return Ok((ps, e));
        }
    }
}

/// `mFrameCore goal kFail kSuccess` at `TacticM`: frames the pure part `φ` of the hypotheses
/// into a local `hφ : φ` for `kSuccess`, or runs `kFail` when there is none.
pub fn m_frame_core(
    t: &mut TacticM<'_>,
    goal: &MGoal,
    k_fail: impl FnOnce(&mut TacticM<'_>) -> TacticResult<Expr>,
    k_success: impl FnOnce(&mut TacticM<'_>, Expr, Expr, MGoal) -> TacticResult<Expr>,
) -> TacticResult<Expr> {
    let p = goal.hyps().clone();
    let φ = mk_fresh_expr_mvar(meta(t), Expr::sort(Level::zero()))?;
    let p_prime = mk_fresh_expr_mvar(
        meta(t),
        Expr::app(mk_const1(SPRED.get(), goal.u()), goal.u3c3s().clone()),
    )?;
    let r = crate::tactic_do::util::try_synth_instance(
        meta(t),
        app_c1(
            HAS_FRAME.get(),
            goal.u(),
            &[goal.u3c3s().clone(), p.clone(), p_prime.clone(), φ.clone()],
        ),
    )?;
    let TrySynth::Some(inst) = r else {
        return k_fail(t);
    };
    if meta(t).is_def_eq(mk_const0(TRUE.get()), φ.clone())? {
        return k_fail(t);
    }
    // copy the name of P to P' if it is a named hypothesis
    let p_prime = transfer_hyp_names(meta(t), &p, &p_prime)?;
    let goal = goal.clone().with_hyps(p_prime.clone());
    let n = calls::mk_fresh_user_name(meta(t), H.get().clone())?;
    crate::tactic_do::util::with_local_decl_d_tactic(t, n, φ.clone(), |t, hφ| {
        let prf = k_success(t, φ.clone(), hφ.clone(), goal.clone())?;
        let prf = calls::mk_lambda_fvars(meta(t), &[hφ], prf)?;
        Ok(app_c1(
            FRAME_FRAME.get(),
            goal.u(),
            &[
                goal.u3c3s().clone(),
                p.clone(),
                p_prime.clone(),
                goal.target().clone(),
                φ.clone(),
                inst,
                prf,
            ],
        ))
    })
}

/// `elabMFrame`: `mframe`.
pub fn elab_m_frame(t: &mut TacticM<'_>, _stx: &Syntax) -> TacticResult<()> {
    let mvar = get_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let ty = get_type(meta(t), &mvar)?;
        let g = meta(t).instantiate_mvars(ty);
        let Some(goal) = parse_mgoal_q(&g) else {
            return throw_error(meta(t), m!("not in proof mode"));
        };
        let prf = m_frame_core(
            t,
            &goal,
            |t| throw_error(meta(t), m!("Could not infer frame")),
            |t, _, _, goal| {
                let mm = mk_synthetic_opaque(meta(t), mgoal_to_expr(&goal))?;
                replace_main_goal(t, &List::cons(mvar_id_bang(&mm), List::nil()))?;
                Ok(mm)
            },
        )?;
        calls::assign(meta(t), &mvar, prf);
        Ok(())
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.transferHypNames", boxed)]
    pub fn transfer_hyp_names(m: &mut MetaM<'_>, p: Expr, p_prime: Expr) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::transfer_hyp_names(m, &p, &p_prime)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mframe",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMFrame",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Frame.lean:76"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMFrame", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed)]
    pub fn elab_m_frame(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_frame(t, stx)
    }
}
