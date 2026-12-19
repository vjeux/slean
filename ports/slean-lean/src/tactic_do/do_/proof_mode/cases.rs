//! `Lean.Elab.Tactic.Do.ProofMode.Cases` (`Lean/Elab/Tactic/Do/ProofMode/Cases.lean`): `mcases`'s
//! destruction of a hypothesis along an `MCasesPat` (`mCasesCore`).
//!
//! Stays compiled: `elabMCases` (it parses the pattern with `MCasesPat.parse` through
//! `liftMacroM`; it calls the ported `mCasesCore` and `mCasesAddGoal`). Its trace class is
//! registered by the module's initializer.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar;
use crate::tactic_do::do_::proof_mode::m_goal::{
    add_hyp_info, add_local_var_info, empty_hyp, get_fresh_hyp_name, hyp_to_expr, mgoal_to_expr,
    parse_and_q, spred_mk_and, spred_mk_and_bang,
};
use crate::tactic_do::do_::proof_mode::pure::m_pure_core;
use crate::tactic_do::util::{
    app_c1, app3_q, beta_rev, consume_mdata, mk_app_n, mk_const1, mk_const2, mk_synthetic_opaque,
    mvar_id_bang, with_local_decl_d,
};
use crate::tactic_do_name;
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{Hyp, MGoal, MGoalApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi, MVarId};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean_std::tactic::r#do::syntax::{MCasesPat, MCasesPatApi, MCasesPatView};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Prod};

tactic_do_name! {
    SPRED = "Std.Do.SPred",
    SPRED_BIENTAILS_REFL = "Std.Do.SPred.bientails.refl",
    SPRED_EXISTS = "Std.Do.SPred.exists",
    SPRED_OR = "Std.Do.SPred.or",
    SPRED_AND_OR_ELIM_R = "Std.Do.SPred.and_or_elim_r",
    IS_AND = "Std.Do.SPred.Tactic.IsAnd",
    IS_AND_TO_AND = "Std.Do.SPred.Tactic.IsAnd.to_and",
    IS_PURE = "Std.Do.SPred.Tactic.IsPure",
    CASES_ADD_GOAL = "Std.Do.SPred.Tactic.Cases.add_goal",
    CASES_EXISTS = "Std.Do.SPred.Tactic.Cases.exists",
    CASES_CLEAR = "Std.Do.SPred.Tactic.Cases.clear",
    CASES_PURE = "Std.Do.SPred.Tactic.Cases.pure",
    CASES_AND_1 = "Std.Do.SPred.Tactic.Cases.and_1",
    CASES_AND_2 = "Std.Do.SPred.Tactic.Cases.and_2",
    CASES_AND_3 = "Std.Do.SPred.Tactic.Cases.and_3",
}

/// What `mCasesCore`'s continuations return: the result (`α`, as an object), the goal and its
/// proof.
pub type CasesResult = (Obj, MGoal, Expr);

/// A continuation of `mCasesCore`: called with the destructed hypothesis, possibly more than once
/// (each alternative, and again after a failed attempt).
pub type CasesK<'k> = dyn FnMut(&mut MetaM<'_>, Expr) -> MetaResult<CasesResult> + 'k;

/// `synthIsAnd u σs H`: `H₁`, `H₂` and a proof of `H ⊣⊢ₛ H₁ ∧ H₂`.
pub fn synth_is_and(
    m: &mut MetaM<'_>,
    u: &Level,
    σs: &Expr,
    h: &Expr,
) -> MetaResult<Option<(Expr, Expr, Expr)>> {
    if let Some((_, _, h1, h2)) = parse_and_q(&consume_mdata(h)) {
        let prf = app_c1(SPRED_BIENTAILS_REFL.get(), u, &[σs.clone(), h.clone()]);
        return Ok(Some((h1, h2, prf)));
    }
    lean_obj::except::try_catch(
        m,
        |m| {
            let spred = Expr::app(mk_const1(SPRED.get(), u), σs.clone());
            let h1 = mk_fresh_expr_mvar(m, spred.clone())?;
            let h2 = mk_fresh_expr_mvar(m, spred)?;
            let inst = calls::synth_instance(
                m,
                app_c1(
                    IS_AND.get(),
                    u,
                    &[σs.clone(), h.clone(), h1.clone(), h2.clone()],
                ),
            )?;
            let prf = app_c1(
                IS_AND_TO_AND.get(),
                u,
                &[σs.clone(), h.clone(), h1.clone(), h2.clone(), inst],
            );
            Ok(Some((h1, h2, prf)))
        },
        |_, _| Ok(None),
    )
}

/// `mCasesAddGoal u goals σs T Q H`: a new goal `P ⊢ₛ T` (pushed onto `goals`) for
/// `P ⊣⊢ₛ Q ∧ H`, and the proof of `Q ∧ H ⊢ₛ T` from it.
fn m_cases_add_goal_ref(
    m: &mut MetaM<'_>,
    u: &Level,
    goals: &LeanRef<LArray<MVarId>>,
    σs: &Expr,
    tt: &Expr,
    q: &Expr,
    h: &Expr,
) -> MetaResult<CasesResult> {
    let (p, hand) = spred_mk_and(u, σs, q, h);
    let goal = MGoal::mk(u.clone(), σs.clone(), p.clone(), tt.clone());
    let mm = mk_synthetic_opaque(m, mgoal_to_expr(&goal))?;
    let id = mvar_id_bang(&mm);
    goals.modify(|a| a.push(id));
    let prf = app_c1(
        CASES_ADD_GOAL.get(),
        u,
        &[σs.clone(), p, q.clone(), h.clone(), tt.clone(), hand, mm],
    );
    let goal = goal.with_hyps(spred_mk_and_bang(u, σs, q, h));
    Ok((Obj::boxed(0), goal, prf))
}

/// `getQH goal`: the two conjuncts of the goal's hypotheses.
fn get_qh(m: &mut MetaM<'_>, goal: &MGoal) -> MetaResult<(Expr, Expr)> {
    let Some((_, _, q, h)) = parse_and_q(goal.hyps()) else {
        return throw_error(
            m,
            m!("Internal error: Hypotheses not a conjunction ", goal.hyps()),
        );
    };
    Ok((q, h))
}

/// `mCasesExists H name k`: destructs `H = ∃ x, ψ x` into a local `name : α` for `k`.
pub fn m_cases_exists(
    m: &mut MetaM<'_>,
    h: &Expr,
    name: &Syntax,
    k: &mut CasesK<'_>,
) -> MetaResult<CasesResult> {
    let Some((α, σs, ψ)) = app3_q(&consume_mdata(h), SPRED_EXISTS.get()) else {
        return throw_error(m, m!("Not an existential quantifier ", h));
    };
    let (name, r) = get_fresh_hyp_name(m.inner_mut(), name)?;
    with_local_decl_d(m, name, α.clone(), |m, x| {
        let lctx = m.lctx().clone();
        add_local_var_info(m, &r, &lctx, &x, Some(&α), false)?;
        let (res, goal, prf) = k(m, x.clone())?;
        let (q, _) = get_qh(m, &goal)?;
        let u = calls::get_level(m, α.clone())?;
        let lam = calls::mk_lambda_fvars(m, &[x], prf)?;
        let prf = mk_app_n(
            mk_const2(CASES_EXISTS.get(), goal.u(), &u),
            &[
                σs.clone(),
                α.clone(),
                q.clone(),
                ψ.clone(),
                goal.target().clone(),
                lam,
            ],
        );
        let hyps = spred_mk_and_bang(goal.u(), &σs, &q, h);
        Ok((res, goal.with_hyps(hyps), prf))
    })
}

fn tsyntax_raw(s: &TSyntax) -> Syntax {
    s.raw().clone()
}

/// `mCasesCore u σs H pat k`: destructs `H` along `pat`; `k` builds the goal `Q ∧ H' ⊢ₛ T` for
/// the destructed `H'`, and the result proves `Q ∧ H ⊢ₛ T`.
pub fn m_cases_core(
    m: &mut MetaM<'_>,
    u: &Level,
    σs: &Expr,
    h: &Expr,
    pat: &MCasesPat,
    k: &mut CasesK<'_>,
) -> MetaResult<CasesResult> {
    match pat.view() {
        MCasesPatView::Clear => {
            let h_prime = empty_hyp(u, σs); // H' = ⌜True⌝
            let (a, goal, prf) = k(m, h_prime)?;
            let (q, _) = get_qh(m, &goal)?;
            // prf : Q ∧ ⌜True⌝ ⊢ₛ T; then Q ∧ H ⊢ₛ Q ∧ ⌜True⌝ ⊢ₛ T
            let prf = app_c1(
                CASES_CLEAR.get(),
                u,
                &[σs.clone(), q.clone(), h.clone(), goal.target().clone(), prf],
            );
            let hyps = spred_mk_and_bang(u, σs, &q, h);
            Ok((a, goal.with_hyps(hyps), prf))
        }
        MCasesPatView::Stateful { h: name } => {
            let (name, r) = get_fresh_hyp_name(m.inner_mut(), &tsyntax_raw(name))?;
            let uniq = m.mk_fresh_id();
            let hyp = Hyp::mk(name, uniq, consume_mdata(h));
            add_hyp_info(m, &r, σs, &hyp, true)?;
            k(m, hyp_to_expr(&hyp))
        }
        MCasesPatView::Pure { h: name } => {
            m_pure_core(m, σs, h, &tsyntax_raw(name), |m, _, _| {
                // This case is very similar to the clear case, but we need to
                // return Q ⊢ₛ T, not Q ∧ H ⊢ₛ T.
                let h_prime = empty_hyp(u, σs);
                let (a, goal, prf) = k(m, h_prime)?;
                let (q, _) = get_qh(m, &goal)?;
                // prf : Q ∧ ⌜True⌝ ⊢ₛ T; then Q ⊢ₛ Q ∧ ⌜True⌝ ⊢ₛ T
                let prf = app_c1(
                    CASES_PURE.get(),
                    u,
                    &[σs.clone(), q.clone(), goal.target().clone(), prf],
                );
                Ok((a, goal.with_hyps(q), prf))
            })
        }
        MCasesPatView::One { name } => {
            let name = name.clone();
            let k = std::cell::RefCell::new(k);
            lean_obj::except::try_catch(
                m,
                |m| {
                    // First try to see if H can be introduced as a pure hypothesis
                    let φ = mk_fresh_expr_mvar(m, Expr::sort(Level::zero()))?;
                    calls::synth_instance(
                        m,
                        app_c1(IS_PURE.get(), u, &[σs.clone(), h.clone(), φ]),
                    )?;
                    let pat = MCasesPat::pure(name.clone());
                    m_cases_core(m, u, σs, h, &pat, &mut **k.borrow_mut())
                },
                |m, _| {
                    // Otherwise introduce it as a stateful hypothesis.
                    let pat = MCasesPat::stateful(name.clone());
                    m_cases_core(m, u, σs, h, &pat, &mut **k.borrow_mut())
                },
            )
        }
        MCasesPatView::Tuple { args } => {
            let ps: Vec<MCasesPat> = args.iter().cloned().collect();
            match ps.as_slice() {
                [] => m_cases_core(m, u, σs, h, &MCasesPat::clear(), k),
                [p] => m_cases_core(m, u, σs, h, p, k),
                [p, rest @ ..] => cases_tuple(m, u, σs, h, p, rest, k),
            }
        }
        MCasesPatView::Alts { args } => {
            let ps: Vec<MCasesPat> = args.iter().cloned().collect();
            match ps.as_slice() {
                [] => throw_unsupported_syntax(),
                [p] => m_cases_core(m, u, σs, h, p, k),
                [p, rest @ ..] => {
                    let Some((σs, h1, h2)) = app3_q(&consume_mdata(h), SPRED_OR.get()) else {
                        return throw_error(m, m!("Not a disjunction ", h));
                    };
                    // goal is Q ∧ (H₁ ∨ H₂) ⊢ₛ T
                    let (_, goal1, prf1) = m_cases_core(m, u, &σs, &h1, p, k)?;
                    let alts = MCasesPat::alts(List::from_vec(rest.to_vec()));
                    let (a, _, prf2) = m_cases_core(m, u, &σs, &h2, &alts, k)?;
                    let (q, _) = get_qh(m, &goal1)?;
                    let or = app_c1(SPRED_OR.get(), u, &[σs.clone(), h1.clone(), h2.clone()]);
                    let goal = goal1.clone().with_hyps(spred_mk_and_bang(u, &σs, &q, &or));
                    let prf = app_c1(
                        SPRED_AND_OR_ELIM_R.get(),
                        u,
                        &[σs.clone(), q, h1, h2, goal.target().clone(), prf1, prf2],
                    );
                    Ok((a, goal, prf))
                }
            }
        }
        _ => unreachable!(),
    }
}

/// The `.tuple (p :: ps)` case of `mCasesCore`.
fn cases_tuple(
    m: &mut MetaM<'_>,
    u: &Level,
    σs: &Expr,
    h: &Expr,
    p: &MCasesPat,
    ps: &[MCasesPat],
    k: &mut CasesK<'_>,
) -> MetaResult<CasesResult> {
    if let Some((h1, h2, hand)) = synth_is_and(m, u, σs, h)? {
        let tuple_ps = MCasesPat::tuple(List::from_vec(ps.to_vec()));
        let (aq, goal, prf) = m_cases_core(m, u, σs, &h1, p, &mut |m, h1_prime| {
            let (aq, goal, prf) = m_cases_core(m, u, σs, &h2, &tuple_ps, &mut |m, h2_prime| {
                let (h12_prime, hand_prime) = spred_mk_and(u, σs, &h1_prime, &h2_prime);
                let (a, goal, prf) = k(m, h12_prime.clone())?; // (2)
                // (3) prf : Q ∧ H₁₂' ⊢ₛ T; (4) refocus to (Q ∧ H₁') ∧ H₂'
                let (q, _) = get_qh(m, &goal)?;
                let tt = goal.target().clone();
                let prf = app_c1(
                    CASES_AND_1.get(),
                    u,
                    &[
                        σs.clone(),
                        q.clone(),
                        h1_prime.clone(),
                        h2_prime.clone(),
                        h12_prime,
                        tt,
                        hand_prime,
                        prf,
                    ],
                );
                let qh1_prime = spred_mk_and_bang(u, σs, &q, &h1_prime);
                let goal = goal.with_hyps(spred_mk_and_bang(u, σs, &qh1_prime, &h2_prime));
                Ok((Prod::new(a, q).into_obj(), goal, prf))
            })?;
            let (a, q) = unpack_aq(aq);
            // (5) prf : (Q ∧ H₁') ∧ H₂ ⊢ₛ T; (6) refocus to prf : (Q ∧ H₂) ∧ H₁' ⊢ₛ T
            let prf = app_c1(
                CASES_AND_2.get(),
                u,
                &[
                    σs.clone(),
                    q.clone(),
                    h1_prime.clone(),
                    h2.clone(),
                    goal.target().clone(),
                    prf,
                ],
            );
            let qh2 = spred_mk_and_bang(u, σs, &q, &h2);
            let goal = goal.with_hyps(spred_mk_and_bang(u, σs, &qh2, &h1_prime));
            Ok((Prod::new(a, q).into_obj(), goal, prf))
        })?;
        let (a, q) = unpack_aq(aq);
        // (7) prf : (Q ∧ H₂) ∧ H₁ ⊢ₛ T; (8) rearrange to Q ∧ H ⊢ₛ T
        let prf = app_c1(
            CASES_AND_3.get(),
            u,
            &[
                σs.clone(),
                q.clone(),
                h1,
                h2,
                h.clone(),
                goal.target().clone(),
                hand,
                prf,
            ],
        );
        let goal = goal.with_hyps(spred_mk_and_bang(u, σs, &q, h));
        Ok((a, goal, prf))
    } else if let Some((_, σs2, ψ)) = app3_q(&consume_mdata(h), SPRED_EXISTS.get()) {
        let MCasesPatView::One { name: n } = p.view() else {
            return throw_error(
                m,
                m!("cannot further destruct a term after moving it to the Lean context"),
            );
        };
        // goal is Q ∧ (∃ x, ψ x) ⊢ₛ T
        let alts = MCasesPat::alts(List::from_vec(ps.to_vec()));
        m_cases_exists(m, h, &tsyntax_raw(n), &mut |m, x| {
            let body = beta_rev(ψ.clone(), std::slice::from_ref(&x));
            m_cases_core(m, u, &σs2, &body, &alts, k)
        })
    } else {
        throw_error(
            m,
            m!("Neither a conjunction nor an existential quantifier ", h),
        )
    }
}

/// The `(a, Q)` pair the nested tuple continuations pass up.
fn unpack_aq(aq: Obj) -> (Obj, Expr) {
    let p = Prod::<Obj, Expr>::from_obj(aq);
    (p.fst().clone(), p.snd().clone())
}

/// A Lean continuation `Expr → MetaM (α × MGoal × Expr)` as a [`CasesK`].
fn lean_k(k: &Closure) -> impl FnMut(&mut MetaM<'_>, Expr) -> MetaResult<CasesResult> + '_ {
    move |m, e| {
        let r = k.call(m, vec![e.into_obj()]).map_err(Exception::from_obj)?;
        let r = Prod::<Obj, Prod<MGoal, Expr>>::from_obj(r);
        let (a, rest) = r.view();
        Ok((a.clone(), rest.fst().clone(), rest.snd().clone()))
    }
}

fn pack(r: CasesResult) -> Prod<Obj, Prod<MGoal, Expr>> {
    let (a, g, p) = r;
    Prod::new(a, Prod::new(g, p))
}

crate::tactic_do_name! {
    KIND_MCASES = "Lean.Parser.Tactic.mcases",
    KIND_IDENT_C = "ident",
}

/// `elabMCases`: `mcases h with pat` destructs the hypothesis `h` of the main proof-mode goal by
/// the pattern; the goals it leaves become the new goals.
pub fn elab_m_cases(
    t: &mut lean_types::monad::TacticM<'_>,
    stx: &Syntax,
) -> crate::tactic::runtime::TacticResult<()> {
    use crate::tactic::runtime::TacticOps;
    use lean_types::lean::elab::tactic::r#do::proof_mode::focus::FocusResultApi;
    if !crate::tactic_do::util::is_of_kind(stx, KIND_MCASES.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let hyp = crate::tactic_do::util::arg(stx, 1);
    if !crate::tactic_do::util::is_of_kind(&hyp, KIND_IDENT_C.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let pat_stx = crate::tactic_do::util::arg(stx, 3);
    // `liftMacroM <| MCasesPat.parse pat`: the `MacroM` action as the closure the compiled code
    // builds (`MCasesPat.parse pat`, awaiting the macro context and state).
    let parse = Closure::from_fn_with(vec![pat_stx.into_obj()], 2, |caps, args: Vec<Obj>| {
        let mut it = args.into_iter();
        let ctx = it.next().expect("a macro context");
        let st = it.next().expect("a macro state");
        // spec 002 FR29: slean-init's port of `MCasesPat.parse`, called directly.
        slean_init::tactics::lean_std::tactic::r#do::syntax::m_cases_pat_parse(
            Value::from_obj(caps[0].clone()),
            &Value::from_obj(ctx),
            Value::from_obj(st),
        )
        .into_obj()
    });
    let pat = <MCasesPat as Value>::from_obj(
        // `liftMacroM` (TacticM's instances are TermElabM's, lifted).
        crate::elab::term::term_elab_m::lift_macro_m_spec(t.inner_mut(), parse.into_obj())?,
    );
    let (mvar, goal) = crate::tactic_do::do_::proof_mode::basic::m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let m = t.inner_mut().inner_mut();
        let focus =
            crate::tactic_do::do_::proof_mode::focus::mgoal_focus_hyp_with_info(m, &goal, &hyp)?;
        let q = focus.rest_hyps().clone();
        let h = focus.focus_hyp().clone();
        let goals: LeanRef<LArray<MVarId>> = LeanRef::alloc(LArray::new());
        let (u, σs, target) = (
            goal.u().clone(),
            goal.u3c3s().clone(),
            goal.target().clone(),
        );
        let (_, _new_goal, prf) = m_cases_core(m, &u, &σs, &h, &pat, &mut |m, h2| {
            m_cases_add_goal_ref(m, &u, &goals, &σs, &target, &q, &h2)
        })?;
        let prf =
            crate::tactic_do::do_::proof_mode::focus::focus_result_rewrite_hyps(&focus, &goal, prf);
        crate::tactic::calls::assign(m, &mvar, prf);
        let new_goals: Vec<MVarId> = goals.get().iter().cloned().collect();
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::from_vec(new_goals))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mcases",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMCases",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Cases.lean:191"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMCases", boxed)]
    pub fn elab_m_cases(
        t: &mut lean_types::monad::TacticM<'_>,
        stx: Syntax,
    ) -> crate::tactic::runtime::TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_cases(t, &stx)
    }
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.synthIsAnd", boxed)]
    pub fn synth_is_and(
        m: &mut MetaM<'_>,
        u: Level,
        σs: Expr,
        h: Expr,
    ) -> MetaResult<LOption<Prod<Expr, Prod<Expr, Expr>>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::synth_is_and(m, &u, &σs, &h)?.map(|(a, b, c)| Prod::new(a, Prod::new(b, c))),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mCasesAddGoal", boxed)]
    pub fn m_cases_add_goal(
        m: &mut MetaM<'_>,
        u: Level,
        goals: &Obj,
        σs: Expr,
        tt: Expr,
        q: Expr,
        h: Expr,
    ) -> MetaResult<Prod<Obj, Prod<MGoal, Expr>>> {
        crate::tactic_do::util::init();
        let goals =
            LeanRef::<LArray<MVarId>>::new(goals.clone()).expect("mCasesAddGoal: an IO.Ref");
        Ok(pack(m_cases_add_goal_ref(m, &u, &goals, &σs, &tt, &q, &h)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mCasesExists", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn m_cases_exists(
        m: &mut MetaM<'_>,
        h: Expr,
        name: TSyntax,
        k: Obj,
    ) -> MetaResult<Prod<Obj, Prod<MGoal, Expr>>> {
        crate::tactic_do::util::init();
        let k = Closure::from_obj(k);
        Ok(pack(super::m_cases_exists(
            m,
            &h,
            name.raw(),
            &mut lean_k(&k),
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mCasesCore", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn m_cases_core(
        m: &mut MetaM<'_>,
        u: Level,
        σs: Expr,
        h: Expr,
        pat: MCasesPat,
        k: Obj,
    ) -> MetaResult<Prod<Obj, Prod<MGoal, Expr>>> {
        crate::tactic_do::util::init();
        let k = Closure::from_obj(k);
        Ok(pack(super::m_cases_core(
            m,
            &u,
            &σs,
            &h,
            &pat,
            &mut lean_k(&k),
        )?))
    }
}
