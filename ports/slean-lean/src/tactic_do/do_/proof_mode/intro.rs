//! `Lean.Elab.Tactic.Do.ProofMode.Intro` (`Lean/Elab/Tactic/Do/ProofMode/Intro.lean`): `mintro`.
//!
//! Stays compiled: the monad-generic `mIntro`, `mIntroForall` and `mIntroForallN` (their `MetaM`
//! instances, which `mintro` uses, are written below), and the `mintro` macro rules (syntax
//! quotations).

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::replace_main_goal;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::basic::m_start_main_goal;
use crate::tactic_do::do_::proof_mode::m_goal::{
    add_hyp_info, add_local_var_info, get_fresh_hyp_name, hyp_to_expr, mgoal_to_expr,
    push_forall_context_into_hyps, spred_mk_and,
};
use crate::tactic_do::util::{
    app_c1, app3_q, arg, beta_rev, binder_ident_ident, consume_mdata, instantiate1, is_of_kind,
    matches_null, meta, mk_synthetic_opaque, mvar_id_bang, with_local_decl_d,
};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{Hyp, HypApi, MGoal, MGoalApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

tactic_do_name! {
    SPRED_IMP = "Std.Do.SPred.imp",
    INTRO_INTRO = "Std.Do.SPred.Tactic.Intro.intro",
    LIST_CONS = "List.cons",
    SPRED_ENTAILS_CONS_INTRO = "Std.Do.SPred.entails_cons_intro",
    S = "s",
    KIND_MINTRO = "Lean.Parser.Tactic.mintro",
    KIND_MINTRO_PAT = "Lean.Parser.Tactic.mintroPat_",
    KIND_MCASES_PAT = "Lean.Parser.Tactic.mcasesPat_",
    KIND_MINTRO_PAT_FORALL = "Lean.Parser.Tactic.mintroPat∀_",
    KIND_BINDER_IDENT = "Lean.binderIdent",
}

/// The continuation the proof-mode tactics pass: the proof of the new goal.
pub type GoalK<'k> = dyn FnMut(&mut MetaM<'_>, MGoal) -> MetaResult<Expr> + 'k;

/// `mIntro goal ident k` at `MetaM`: introduces the hypothesis of a target `H → T` (or the
/// variable of a `let`).
pub fn m_intro(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    ident: &Syntax,
    k: &mut GoalK<'_>,
) -> MetaResult<Expr> {
    if let Some((σs, h, tt)) = app3_q(goal.target(), SPRED_IMP.get()) {
        let (name, r) = get_fresh_hyp_name(m.inner_mut(), ident)?;
        let uniq = m.mk_fresh_id();
        let hyp = Hyp::mk(name, uniq, h);
        add_hyp_info(m, &r, &σs, &hyp, true)?;
        let q = goal.hyps().clone();
        let h = hyp_to_expr(&hyp);
        let (p, hand) = spred_mk_and(goal.u(), goal.u3c3s(), goal.hyps(), &h);
        let prf = k(m, goal.clone().with_hyps(p.clone()).with_target(tt.clone()))?;
        Ok(app_c1(
            INTRO_INTRO.get(),
            goal.u(),
            &[σs, p, q, h, tt, hand, prf],
        ))
    } else if let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        ..
    } = goal.target().view()
    {
        let name = match binder_ident_ident(ident) {
            Some(name) => crate::tactic::syntax::get_id(&name),
            None => calls::mk_fresh_user_name(m, decl_name.clone())?,
        };
        // Even if `_nondep = true` we want to retain the value of the let binding for the proof.
        let body = body.clone();
        m.with_let_decl(name, r#type.clone(), value.clone(), false, 0, |m, val| {
            let prf = k(m, goal.clone().with_target(instantiate1(&body, &val)))?;
            calls::mk_let_fvars(
                m,
                &[val],
                prf,
                true,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        })
    } else {
        throw_error(
            m,
            m!("Target not an implication or let-binding ", goal.target()),
        )
    }
}

/// `mIntroForall goal ident k` at `MetaM`: introduces the next state variable, keeping the goal
/// in proof mode.
pub fn m_intro_forall(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    ident: &Syntax,
    k: &mut GoalK<'_>,
) -> MetaResult<Expr> {
    let w = m.whnf(goal.u3c3s().clone())?;
    let Some((_, σ, σs_prime)) = app3_q(&w, LIST_CONS.get()) else {
        return throw_error(m, m!("Ambient state list not a cons ", goal.u3c3s()));
    };
    let name = match binder_ident_ident(ident) {
        Some(name) => crate::tactic::syntax::get_id(&name),
        None => calls::mk_fresh_user_name(m, S.get().clone())?,
    };
    with_local_decl_d(m, name, σ.clone(), |m, s| {
        let lctx = m.lctx().clone();
        add_local_var_info(m, ident, &lctx, &s, Some(&σ), true)?;
        let h =
            push_forall_context_into_hyps(&σs_prime, &Expr::app(goal.hyps().clone(), s.clone()));
        let tt = beta_rev(goal.target().clone(), std::slice::from_ref(&s));
        let prf = k(m, MGoal::mk(goal.u().clone(), σs_prime.clone(), h, tt))?;
        let prf = calls::mk_lambda_fvars(m, &[s], prf)?;
        Ok(app_c1(
            SPRED_ENTAILS_CONS_INTRO.get(),
            goal.u(),
            &[
                σs_prime.clone(),
                σ.clone(),
                goal.hyps().clone(),
                goal.target().clone(),
                prf,
            ],
        ))
    })
}

/// `mIntroForallN goal n k` at `MetaM`, with inaccessible names (`(binderIdent| _)`, built by
/// the caller as Lean's syntax quotation does).
pub fn m_intro_forall_n(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    n: usize,
    hole: &Syntax,
    k: &mut GoalK<'_>,
) -> MetaResult<Expr> {
    if n == 0 {
        return k(m, goal.clone());
    }
    m_intro_forall(m, goal, hole, &mut |m, g| {
        m_intro_forall_n(m, &g, n - 1, hole, k)
    })
}

/// `elabMIntro`: `mintro h` and `mintro ∀s`.
pub fn elab_m_intro(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !is_of_kind(stx, KIND_MINTRO.get()) {
        return throw_unsupported_syntax();
    }
    let pats = arg(stx, 1);
    if !matches_null(&pats, 1) {
        return throw_unsupported_syntax();
    }
    let pat = arg(&pats, 0);
    let (ident, forall) = if is_of_kind(&pat, KIND_MINTRO_PAT.get()) {
        // `(tactic| mintro $ident:binderIdent)`
        let p = arg(&pat, 0);
        if !is_of_kind(&p, KIND_MCASES_PAT.get()) {
            return throw_unsupported_syntax();
        }
        let ident = arg(&p, 0);
        if !is_of_kind(&ident, KIND_BINDER_IDENT.get()) {
            return throw_unsupported_syntax();
        }
        (ident, false)
    } else if is_of_kind(&pat, KIND_MINTRO_PAT_FORALL.get()) {
        // `(tactic| mintro ∀$ident:binderIdent)`
        let ident = arg(&pat, 1);
        if !is_of_kind(&ident, KIND_BINDER_IDENT.get()) {
            return throw_unsupported_syntax();
        }
        (ident, true)
    } else {
        return throw_unsupported_syntax();
    };
    let (mvar, goal) = m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let m = meta(t);
        let mut goals: Vec<lean_types::lean::expr::MVarId> = Vec::new();
        let mut k = |m: &mut MetaM<'_>, new_goal: MGoal| -> MetaResult<Expr> {
            let mv = mk_synthetic_opaque(m, mgoal_to_expr(&new_goal))?;
            goals.insert(0, mvar_id_bang(&mv));
            Ok(mv)
        };
        let prf = if forall {
            m_intro_forall(m, &goal, &ident, &mut k)?
        } else {
            m_intro(m, &goal, &ident, &mut k)?
        };
        calls::assign(m, &mvar, prf);
        replace_main_goal(t, &List::from_vec(goals))
    })
}

/// `e.consumeMData` (re-exported for the modules that walk targets).
pub fn target_core(goal: &MGoal) -> Expr {
    consume_mdata(goal.target())
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mintro",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMIntro",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Intro.lean:73"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMIntro", boxed)]
    pub fn elab_m_intro(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_intro(t, &stx)
    }

    #[allow(dead_code)]
    fn _names(_: Name) {}
}
