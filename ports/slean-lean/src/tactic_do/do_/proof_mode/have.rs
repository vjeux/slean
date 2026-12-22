//! `Lean.Elab.Tactic.Do.ProofMode.Have` (`Lean/Elab/Tactic/Do/ProofMode/Have.lean`): `mdup`,
//! `mhave` and `mreplace`.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::replace_main_goal;
use crate::tactic::elab::tactic::elab_term::{
    elab_term, elab_term_ensuring_type, throw_unsupported_syntax,
};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax::{get_id, match_optional};
use crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar;
use crate::tactic_do::do_::proof_mode::focus::mgoal_focus_hyp;
use crate::tactic_do::do_::proof_mode::m_goal::{
    add_hyp_info, ensure_mgoal, hyp_to_expr, mgoal_to_expr, spred_mk_and, spred_mk_and_bang,
};
use crate::tactic_do::util::{
    app_c1, arg, consume_mdata, is_of_kind, meta, mk_const1, mk_synthetic_opaque, mvar_id_bang,
};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::r#do::proof_mode::focus::FocusResultApi;
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{Hyp, HypApi, MGoalApi};
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

tactic_do_name! {
    SPRED = "Std.Do.SPred",
    HAVE_DUP = "Std.Do.SPred.Tactic.Have.dup",
    HAVE_HAVE = "Std.Do.SPred.Tactic.Have.have",
    HAVE_REPLACE = "Std.Do.SPred.Tactic.Have.replace",
    KIND_MDUP = "Lean.Parser.Tactic.mdup",
    KIND_MHAVE = "Lean.Parser.Tactic.mhave",
    KIND_MREPLACE = "Lean.Parser.Tactic.mreplace",
}

/// `elabMDup`: `mdup h => h₂`.
pub fn elab_m_dup(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| mdup $h:ident => $h₂:ident)`
    let (h, h2) = (arg(stx, 1), arg(stx, 3));
    if !is_of_kind(stx, KIND_MDUP.get())
        || !crate::tactic::syntax::is_ident(&h)
        || !crate::tactic::syntax::is_ident(&h2)
    {
        return throw_unsupported_syntax();
    }
    let (mvar, goal) = ensure_mgoal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let m = meta(t);
        let Some(res) = mgoal_focus_hyp(&goal, &get_id(&h)) else {
            return throw_error(m, m!("Hypothesis ", &h, " not found"));
        };
        let p = goal.hyps().clone();
        let q = res.rest_hyps().clone();
        let hh = res.focus_hyp().clone();
        let uniq = m.mk_fresh_id();
        let hyp = Hyp::mk(get_id(&h2), uniq, consume_mdata(&hh));
        add_hyp_info(m, &h, goal.u3c3s(), &hyp, true)?;
        let h_prime = hyp_to_expr(&hyp);
        let tt = goal.target().clone();
        let new_goal =
            goal.clone()
                .with_hyps(spred_mk_and_bang(goal.u(), goal.u3c3s(), &p, &h_prime));
        let mm = mk_synthetic_opaque(m, mgoal_to_expr(&new_goal))?;
        let prf = app_c1(
            HAVE_DUP.get(),
            goal.u(),
            &[
                goal.u3c3s().clone(),
                p,
                q,
                hh,
                tt,
                res.proof().clone(),
                mm.clone(),
            ],
        );
        calls::assign(m, &mvar, prf);
        replace_main_goal(t, &List::cons(mvar_id_bang(&mm), List::nil()))
    })
}

/// The type `ty?` elaborates to, or a fresh `SPred σs` metavariable.
fn elab_hyp_type(t: &mut TacticM<'_>, ty: Option<Syntax>, spred: Expr) -> TacticResult<Expr> {
    match ty {
        Some(ty) => elab_term(t, &ty, Some(spred), false),
        None => mk_fresh_expr_mvar(meta(t), spred),
    }
}

/// `elabMHave`: `mhave h : φ := e`.
pub fn elab_m_have(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| mhave $h $[: $ty?]? := $rhs)`
    let (true, Some(ty)) = (
        is_of_kind(stx, KIND_MHAVE.get()),
        match_optional(&arg(stx, 2), 2),
    ) else {
        return throw_unsupported_syntax();
    };
    let h = arg(stx, 1);
    let ty = ty.map(|g| arg(&g, 1));
    let rhs = arg(stx, 4);
    let (mvar, goal) = ensure_mgoal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        // build goal `P ⊢ₛ T` from `P ⊢ₛ H` and residual goal `P ∧ H ⊢ₛ T`
        let p = goal.hyps().clone();
        let spred = Expr::app(mk_const1(SPRED.get(), goal.u()), goal.u3c3s().clone());
        let hh = elab_hyp_type(t, ty, spred)?;
        let uniq = meta(t).mk_fresh_id();
        let hyp = Hyp::mk(get_id(&h), uniq, hh);
        add_hyp_info(meta(t), &h, goal.u3c3s(), &hyp, true)?;
        let hh = hyp_to_expr(&hyp);
        let tt = goal.target().clone();
        let (ph, hand) = spred_mk_and(goal.u(), goal.u3c3s(), &p, &hh);
        let have_goal = goal.clone().with_target(hyp.p().clone());
        let hhave = elab_term_ensuring_type(t, &rhs, Some(mgoal_to_expr(&have_goal)), false)?;
        let new_goal = goal.clone().with_hyps(ph.clone());
        let m = meta(t);
        let mm = mk_synthetic_opaque(m, mgoal_to_expr(&new_goal))?;
        let prf = app_c1(
            HAVE_HAVE.get(),
            goal.u(),
            &[goal.u3c3s().clone(), p, hh, ph, tt, hand, hhave, mm.clone()],
        );
        calls::assign(m, &mvar, prf);
        replace_main_goal(t, &List::cons(mvar_id_bang(&mm), List::nil()))
    })
}

/// `elabMReplace`: `mreplace h : φ := e`.
pub fn elab_m_replace(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| mreplace $h $[: $ty?]? := $rhs)`
    let (true, Some(ty)) = (
        is_of_kind(stx, KIND_MREPLACE.get()),
        match_optional(&arg(stx, 2), 2),
    ) else {
        return throw_unsupported_syntax();
    };
    let h = arg(stx, 1);
    let ty = ty.map(|g| arg(&g, 1));
    let rhs = arg(stx, 4);
    let (mvar, goal) = ensure_mgoal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        // build goal `P ⊢ₛ T` from `P ⊢ₛ H` and residual goal `P ∧ H ⊢ₛ T`
        let ph = goal.hyps().clone();
        let Some(res) = mgoal_focus_hyp(&goal, &get_id(&h)) else {
            return throw_error(meta(t), m!("Hypothesis ", &h, " not found"));
        };
        let p = res.rest_hyps().clone();
        let hh = res.focus_hyp().clone();
        let spred = Expr::app(mk_const1(SPRED.get(), goal.u()), goal.u3c3s().clone());
        let h_prime = elab_hyp_type(t, ty, spred)?;
        let uniq = meta(t).mk_fresh_id();
        let hyp = Hyp::mk(get_id(&h), uniq, h_prime);
        add_hyp_info(meta(t), &h, goal.u3c3s(), &hyp, true)?;
        let h_prime = hyp_to_expr(&hyp);
        let have_goal = goal.clone().with_target(hyp.p().clone());
        let hhave = elab_term_ensuring_type(t, &rhs, Some(mgoal_to_expr(&have_goal)), false)?;
        let tt = goal.target().clone();
        let (ph_prime, hand) = spred_mk_and(goal.u(), goal.u3c3s(), &p, &h_prime);
        let new_goal = goal.clone().with_hyps(ph_prime.clone());
        let m = meta(t);
        let mm = mk_synthetic_opaque(m, mgoal_to_expr(&new_goal))?;
        let prf = app_c1(
            HAVE_REPLACE.get(),
            goal.u(),
            &[
                goal.u3c3s().clone(),
                p,
                hh,
                h_prime,
                ph,
                ph_prime,
                tt,
                res.proof().clone(),
                hand,
                hhave,
                mm.clone(),
            ],
        );
        calls::assign(m, &mvar, prf);
        replace_main_goal(t, &List::cons(mvar_id_bang(&mm), List::nil()))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mdup",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMDup",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Have.lean:21"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMDup", boxed)]
    pub fn elab_m_dup(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_dup(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mhave",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMHave",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Have.lean:41"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMHave", boxed)]
    pub fn elab_m_have(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_have(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mreplace",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMReplace",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Have.lean:66"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMReplace", boxed)]
    pub fn elab_m_replace(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_replace(t, &stx)
    }
}
