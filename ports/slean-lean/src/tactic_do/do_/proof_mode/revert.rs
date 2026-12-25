//! `Lean.Elab.Tactic.Do.ProofMode.Revert` (`Lean/Elab/Tactic/Do/ProofMode/Revert.lean`):
//! `mrevert`.
//!
//! Stays compiled: the monad-generic `mRevert` and `mRevertForallN` (their `MetaM` instances,
//! which `mrevert` uses, are written below).

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_goal, replace_main_goal};
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::basic::m_start_main_goal;
use crate::tactic_do::do_::proof_mode::focus::mgoal_focus_hyp_with_info;
use crate::tactic_do::do_::proof_mode::intro::GoalK;
use crate::tactic_do::do_::proof_mode::m_goal::{
    hyp_to_expr, mgoal_to_expr, parse_hyp_q, parse_mgoal_q, push_forall_context_into_hyps,
    spred_mk_and, spred_mk_pure, type_list_mk_cons,
};
use crate::tactic_do::util::{
    app_c1, arg, consume_mdata, get_app_fn, is_of_kind, matches_null, meta, mk_app_n,
    mk_synthetic_opaque, mvar_id_bang,
};
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::r#do::proof_mode::focus::FocusResultApi;
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{Hyp, HypApi, MGoal, MGoalApi};
use lean_types::lean::expr::{Expr, MVarId};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

names! {
    SPRED_IMP = "Std.Do.SPred.imp";
    REVERT_REVERT = "Std.Do.SPred.Tactic.Revert.revert";
    REVERT_AND_PURE_INTRO_R = "Std.Do.SPred.Tactic.Revert.and_pure_intro_r";
    S = "s";
    H = "h";
    KIND_MREVERT = "Lean.Parser.Tactic.mrevert";
    KIND_MREVERT_PAT = "Lean.Parser.Tactic.mrevertPat_";
    KIND_MREVERT_PAT_FORALL = "Lean.Parser.Tactic.«mrevertPat∀_»";
}

/// `mRevert goal ref k` at `MetaM`: reverts the hypothesis `ref` into the target.
pub fn m_revert(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    r: &Syntax,
    k: &mut GoalK<'_>,
) -> MetaResult<Expr> {
    let res = mgoal_focus_hyp_with_info(m, goal, r)?;
    let Some(hyp) = parse_hyp_q(res.focus_hyp()) else {
        return throw_error(m, m!("impossible; res.focusHyp not a hypothesis"));
    };
    let p = goal.hyps().clone();
    let q = res.rest_hyps().clone();
    let h = res.focus_hyp().clone();
    let tt = goal.target().clone();
    let target = app_c1(
        SPRED_IMP.get(),
        goal.u(),
        &[goal.u3c3s().clone(), hyp.p().clone(), tt.clone()],
    );
    let prf = k(m, goal.clone().with_hyps(q.clone()).with_target(target))?;
    Ok(app_c1(
        REVERT_REVERT.get(),
        goal.u(),
        &[goal.u3c3s().clone(), p, q, h, tt, res.proof().clone(), prf],
    ))
}

/// `withLocalDeclsDND declInfos k`.
pub fn with_local_decls_dnd<R>(
    m: &mut MetaM<'_>,
    decl_infos: &[(Name, Expr)],
    k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> MetaResult<R>,
) -> MetaResult<R> {
    fn go<R>(
        m: &mut MetaM<'_>,
        decl_infos: &[(Name, Expr)],
        acc: Vec<Expr>,
        k: impl FnOnce(&mut MetaM<'_>, Vec<Expr>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        match decl_infos.split_first() {
            None => k(m, acc),
            Some(((n, ty), rest)) => {
                crate::tactic_do::util::with_local_decl_d(m, n.clone(), ty.clone(), |m, x| {
                    let mut acc = acc;
                    acc.push(x);
                    go(m, rest, acc, k)
                })
            }
        }
    }
    go(m, decl_infos, Vec::new(), k)
}

/// `mRevertForallN goal n hypName k` at `MetaM`: reverts the last `n` excess arguments of the
/// target into the state and a pure hypothesis `hypName` recording their values.
pub fn m_revert_forall_n(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    n: &Nat,
    hyp_name: &Name,
    k: &mut GoalK<'_>,
) -> MetaResult<Expr> {
    if n.is_zero() {
        return k(m, goal.clone());
    }
    let h = goal.hyps().clone();
    let tt = consume_mdata(goal.target());
    let f = get_app_fn(&tt).clone();
    let mut args = crate::tactic_do::util::get_app_args(&tt);
    args.reverse(); // `T.getAppRevArgs`
    let (revert_args, others) = args.split_at(n.saturating_usize().min(args.len()));
    let revert_args: Vec<Expr> = revert_args.iter().rev().cloned().collect();
    if *n != Nat::small(revert_args.len()) {
        return throw_error(
            m,
            m!(
                "mrevert: expected ",
                n,
                " excess arguments in ",
                &tt,
                ", got ",
                revert_args.len()
            ),
        );
    }
    let n = revert_args.len();
    let mut revert_args_types = Vec::with_capacity(n);
    for e in &revert_args {
        revert_args_types.push(m.infer_type(e.clone())?);
    }
    let mut decl_infos = Vec::with_capacity(n);
    for (i, ty) in revert_args_types.iter().enumerate() {
        let s = calls::mk_fresh_user_name(m, S.get().clone())?;
        decl_infos.push((calls::name_append_index_after(&s, i + 1), ty.clone()));
    }
    // Build `fun s₁ ... sₙ => H ∧ ⌜s₁ = e₁ ∧ ... ∧ sₙ = eₙ⌝`
    let (h, φ) = with_local_decls_dnd(m, &decl_infos, |m, ss| {
        let mut eqs = Vec::with_capacity(n);
        for (e, s) in revert_args.iter().zip(ss.iter()) {
            eqs.push(calls::mk_eq(m, s.clone(), e.clone())?);
        }
        let φ = crate::data::vocab::expr3::mk_and_n(List::from_vec(eqs));
        let φ = spred_mk_pure(goal.u(), goal.u3c3s(), &φ);
        let uniq = calls::mk_fresh_user_name(m, hyp_name.clone())?;
        let p = calls::mk_lambda_fvars(m, &ss, φ)?;
        let φ = hyp_to_expr(&Hyp::mk(hyp_name.clone(), uniq, p));
        Ok((calls::mk_lambda_fvars(m, &ss, h.clone())?, φ))
    })?;
    // Build `⟨rfl, ..., rfl⟩ : e₁ = e₁ ∧ ... ∧ eₙ = eₙ`
    let mut prfs = Vec::with_capacity(n);
    for e in &revert_args {
        prfs.push(calls::mk_eq_refl(m, e.clone())?);
    }
    let hh = crate::meta::app_builder::exports::mk_and_intro_n(m, List::from_vec(prfs))?;
    // Push `fun s₁ ... sₙ =>` into the hyps in `H`
    let u = goal.u().clone();
    let σs_prime = revert_args_types
        .iter()
        .rev()
        .fold(goal.u3c3s().clone(), |acc, t| {
            type_list_mk_cons(&u, t, &acc)
        });
    let h = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &h);
    let h = push_forall_context_into_hyps(&σs_prime, &h);
    let (h, hand) = spred_mk_and(&u, &σs_prime, &h, &φ);
    // Prove `((fun s₁ ... sₙ => H) ∧ (fun s₁ ... sₙ => ⌜s₁ = e₁ ∧ ... ∧ sₙ = eₙ⌝)) ⊢ₛ T`
    let target = crate::data::vocab::expr::mk_app_rev(f, &LArray::from_slice(others));
    let goal_prime = MGoal::mk(u.clone(), σs_prime, h.clone(), target);
    let prf = k(m, goal_prime)?;
    // Build the proof for `H ⊢ₛ T e₁ ... eₙ`
    let hh_ty = m.infer_type(hh.clone())?;
    Ok(app_c1(
        REVERT_AND_PURE_INTRO_R.get(),
        goal.u(),
        &[
            goal.u3c3s().clone(),
            hh_ty,
            goal.hyps().clone(),
            mk_app_n(h, &revert_args),
            goal.target().clone(),
            hh,
            mk_app_n(hand, &revert_args),
            mk_app_n(prf, &revert_args),
        ],
    ))
}

/// The goal-collecting continuation the elaborators pass: a new synthetic opaque goal, pushed in
/// front of `goals` (`goals.modify (m.mvarId! :: ·)`).
pub fn push_new_goal(
    goals: &mut Vec<MVarId>,
) -> impl FnMut(&mut MetaM<'_>, MGoal) -> MetaResult<Expr> + '_ {
    move |m, new_goal| {
        let mv = mk_synthetic_opaque(m, mgoal_to_expr(&new_goal))?;
        goals.insert(0, mvar_id_bang(&mv));
        Ok(mv)
    }
}

/// `elabMRevert`: `mrevert h` and `mrevert ∀ n`.
pub fn elab_m_revert(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !is_of_kind(stx, KIND_MREVERT.get()) {
        return throw_unsupported_syntax();
    }
    let pats = arg(stx, 1);
    if !matches_null(&pats, 1) {
        return throw_unsupported_syntax();
    }
    let pat = arg(&pats, 0);
    if is_of_kind(&pat, KIND_MREVERT_PAT.get()) {
        // `(tactic| mrevert $h:ident)`
        let h = arg(&pat, 0);
        if !crate::tactic::syntax::is_ident(&h) {
            return throw_unsupported_syntax();
        }
        let mvar = get_main_goal(t)?;
        let ty = get_type(meta(t), &mvar)?;
        let Some(goal) = parse_mgoal_q(&ty) else {
            return throw_error(meta(t), m!("Not in proof mode"));
        };
        t.with_mvar_context_tactic(&mvar, |t| {
            let m = meta(t);
            let mut goals = Vec::new();
            let prf = m_revert(m, &goal, &h, &mut push_new_goal(&mut goals))?;
            calls::assign(m, &mvar, prf);
            replace_main_goal(t, &List::from_vec(goals))
        })
    } else if is_of_kind(&pat, KIND_MREVERT_PAT_FORALL.get()) {
        // `(tactic| mrevert ∀ $[$n]?)`
        let Some(n) = crate::tactic::syntax::match_optional(&arg(&pat, 1), 1) else {
            return throw_unsupported_syntax();
        };
        let (mvar, goal) = m_start_main_goal(t)?;
        t.with_mvar_context_tactic(&mvar, |t| {
            let n = n.map_or(Nat::small(1), |n| calls::syntax_to_nat(&arg(&n, 0)));
            let m = meta(t);
            let mut goals = Vec::new();
            let hyp_name = calls::mk_fresh_user_name(m, H.get().clone())?;
            let prf = m_revert_forall_n(m, &goal, &n, &hyp_name, &mut push_new_goal(&mut goals))?;
            calls::assign(m, &mvar, prf);
            replace_main_goal(t, &List::from_vec(goals))
        })
    } else {
        throw_unsupported_syntax()
    }
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mrevert",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMRevert",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Revert.lean:85"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMRevert", boxed)]
    pub fn elab_m_revert(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_revert(t, &stx)
    }
}
