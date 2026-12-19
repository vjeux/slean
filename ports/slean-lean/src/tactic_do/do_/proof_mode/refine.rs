//! `Lean.Elab.Tactic.Do.ProofMode.Refine` (`Lean/Elab/Tactic/Do/ProofMode/Refine.lean`): the
//! `mrefine` patterns (`mRefineCore`).
//!
//! Stays compiled: `elabMRefine` (it parses the pattern with `MRefinePat.parse` through
//! `liftMacroM`; it calls the ported `mRefineCore`).

use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::elab_term::{elab_term, throw_unsupported_syntax};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::assumption::mgoal_assumption;
use crate::tactic_do::do_::proof_mode::exact::{mgoal_exact, mgoal_exact_pure};
use crate::tactic_do::util::{
    app_c1, beta, binder_ident_ident, get_app_args, meta, mk_app_n, mk_const2,
};
use crate::tactic_do_name;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::List;
use lean_types::init::prelude::{Syntax, TSyntax, TSyntaxApi};
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{MGoal, MGoalApi};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean_std::tactic::r#do::syntax::{MRefinePat, MRefinePatApi, MRefinePatView};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

tactic_do_name! {
    SPRED_AND = "Std.Do.SPred.and",
    SPRED_EXISTS = "Std.Do.SPred.exists",
    SPRED_AND_INTRO = "Std.Do.SPred.and_intro",
    SPRED_EXISTS_INTRO = "Std.Do.SPred.exists_intro'",
    IDENT = "ident",
    TRACE_META_DEBUG = "Meta.debug",
}

/// The continuation of `mRefineCore`: the proof of a hole's goal.
pub type RefineK<'k> = dyn FnMut(&mut TacticM<'_>, MGoal, Syntax) -> TacticResult<Expr> + 'k;

fn raw(s: &TSyntax) -> Syntax {
    s.raw().clone()
}

/// `patAsTerm pat expected`: the term a pattern denotes (`⌜t⌝`, or an identifier), elaborated.
pub fn pat_as_term(
    t: &mut TacticM<'_>,
    pat: &MRefinePat,
    expected: Option<Expr>,
) -> TacticResult<Option<Expr>> {
    match pat.view() {
        MRefinePatView::Pure { h } => Ok(Some(elab_term(t, &raw(h), expected, false)?)),
        MRefinePatView::One { name } => match binder_ident_ident(&raw(name)) {
            // `elabTerm (← `($name)) expected`: the quotation is the identifier itself.
            Some(name) => Ok(Some(elab_term(t, &name, expected, false)?)),
            None => Ok(None),
        },
        _ => Ok(None),
    }
}

/// `mRefineCore goal pat k`: the proof of `goal` the pattern `pat` describes; `k` proves the holes.
pub fn m_refine_core(
    t: &mut TacticM<'_>,
    goal: &MGoal,
    pat: &MRefinePat,
    k: &mut RefineK<'_>,
) -> TacticResult<Expr> {
    match pat.view() {
        MRefinePatView::Stateful { h: name } => {
            let m = meta(t);
            match binder_ident_ident(&raw(name)) {
                Some(name) => {
                    let Some(prf) = mgoal_exact(m, goal, &name)? else {
                        let r = ::lean_types::init::prelude::lean_syntax_inst_repr_tsyntax_repr::<
                            crate::data::derive_rt::Rt,
                            _,
                        >(
                            &List::cons(IDENT.get().clone(), List::nil()),
                            TSyntax::mk(name.clone()),
                            &lean_obj::Nat::small(0),
                        );
                        return throw_error(
                            m,
                            m!(
                                "unknown hypothesis `",
                                crate::core::rt::message::of_format(r),
                                "`"
                            ),
                        );
                    };
                    Ok(prf)
                }
                None => {
                    let Some(prf) = mgoal_assumption(m, goal)? else {
                        return throw_error(
                            m,
                            m!("could not solve ", goal.target(), " by assumption"),
                        );
                    };
                    Ok(prf)
                }
            }
        }
        MRefinePatView::Pure { h } => mgoal_exact_pure(t, goal, &raw(h)),
        MRefinePatView::One { name } => {
            let name = name.clone();
            if binder_ident_ident(&raw(&name)).is_some() {
                let k = std::cell::RefCell::new(k);
                t.or_else(
                    |t| {
                        let pat = MRefinePat::pure(TSyntax::mk(raw(&name)));
                        m_refine_core(t, goal, &pat, &mut **k.borrow_mut())
                    },
                    |t| {
                        let pat = MRefinePat::stateful(name.clone());
                        m_refine_core(t, goal, &pat, &mut **k.borrow_mut())
                    },
                )
            } else {
                m_refine_core(t, goal, &MRefinePat::stateful(name), k)
            }
        }
        MRefinePatView::Hole { name } => k(t, goal.clone(), raw(name)),
        MRefinePatView::Tuple { args } => {
            let ps: Vec<MRefinePat> = args.iter().cloned().collect();
            match ps.as_slice() {
                [] => throw_unsupported_syntax(),
                [p] => m_refine_core(t, goal, p, k),
                [p, rest @ ..] => {
                    let tt = meta(t).whnf_r(goal.target().clone())?;
                    let f = get_app_fn_prime(&tt);
                    let args = get_app_args(&tt);
                    trace(meta(t), TRACE_META_DEBUG.get(), || {
                        m!(
                            "f: ",
                            &f,
                            ", args: ",
                            crate::core::rt::message::of_array_expr(&lean_obj::LArray::from_vec(
                                args.clone()
                            ))
                        )
                    })?;
                    let tuple_rest = MRefinePat::tuple(List::from_vec(rest.to_vec()));
                    if crate::tactic_do::util::is_const_of(&f, SPRED_AND.get()) && args.len() >= 3 {
                        let t1 = beta(args[1].clone(), &args[3..]);
                        let t2 = beta(args[2].clone(), &args[3..]);
                        let prf1 = m_refine_core(t, &goal.clone().with_target(t1.clone()), p, k)?;
                        let prf2 = m_refine_core(
                            t,
                            &goal.clone().with_target(t2.clone()),
                            &tuple_rest,
                            k,
                        )?;
                        Ok(app_c1(
                            SPRED_AND_INTRO.get(),
                            goal.u(),
                            &[
                                goal.u3c3s().clone(),
                                goal.hyps().clone(),
                                t1,
                                t2,
                                prf1,
                                prf2,
                            ],
                        ))
                    } else if crate::tactic_do::util::is_const_of(&f, SPRED_EXISTS.get())
                        && args.len() >= 3
                    {
                        let α = args[0].clone();
                        let ψ = args[2].clone();
                        let Some(witness) = pat_as_term(t, p, Some(α.clone()))? else {
                            return throw_error(
                                meta(t),
                                m!("pattern does not elaborate to a term to instantiate ψ"),
                            );
                        };
                        let mut bargs = vec![witness.clone()];
                        bargs.extend_from_slice(&args[3..]);
                        let target = beta(ψ.clone(), &bargs);
                        let prf =
                            m_refine_core(t, &goal.clone().with_target(target), &tuple_rest, k)?;
                        let u = calls::get_level(meta(t), α.clone())?;
                        Ok(mk_app_n(
                            mk_const2(SPRED_EXISTS_INTRO.get(), &u, goal.u()),
                            &[
                                α,
                                goal.u3c3s().clone(),
                                goal.hyps().clone(),
                                ψ,
                                witness,
                                prf,
                            ],
                        ))
                    } else {
                        throw_error(
                            meta(t),
                            m!("Neither a conjunction nor an existential quantifier ", &tt),
                        )
                    }
                }
            }
        }
        _ => unreachable!(),
    }
}

/// `e.getAppFn'`: the head, looking through `mdata`.
fn get_app_fn_prime(e: &Expr) -> Expr {
    let mut e = e;
    loop {
        match e.view() {
            ExprView::App { r#fn, .. } => e = r#fn,
            ExprView::Mdata { expr, .. } => e = expr,
            _ => return e.clone(),
        }
    }
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
/// `Lean.Parser.Tactic.«mrefinePat⟨_⟩»`, `«mrefinePat⌜_⌝»` and the other kinds `elabMExists`'s
/// quotations build.
fn kind(last: &str) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::{Name, NameApi};
    let mut n = Name::anonymous();
    for c in ["Lean", "Parser", "Tactic", last] {
        n = Name::str(n, lean_obj::LString::new(c));
    }
    n
}

/// `elabMExists`: `mexists t₁, …, tₙ` runs `(mrefine ⟨⌜t₁⌝, …, ⟨⌜tₙ⌝, ?_⟩⟩; try massumption)`.
pub fn elab_m_exists(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use lean_types::init::prelude::{Name, NameApi, SourceInfo, SyntaxApi};
    if !crate::tactic_do::util::is_of_kind(stx, &kind("mexists")) {
        return throw_unsupported_syntax();
    }
    // `$args,*`: the elements of the separated array.
    let args: Vec<Syntax> = crate::tactic_do::util::get_args(&crate::tactic_do::util::arg(stx, 1))
        .into_iter()
        .step_by(2)
        .collect();
    let info = crate::tactic_do::util::quot_info_tactic(t);
    let node = |info: &SourceInfo, k: Name, a: Vec<Syntax>| {
        Syntax::node(info.clone(), k, lean_obj::LArray::from_vec(a))
    };
    let atom = |info: &SourceInfo, v: &str| Syntax::atom(info.clone(), lean_obj::LString::new(v));
    let null = Name::str(Name::anonymous(), lean_obj::LString::new("null"));
    let pats: Vec<Syntax> = args
        .iter()
        .map(|a| {
            node(
                &info,
                kind("mrefinePat⌜_⌝"),
                vec![atom(&info, "⌜"), a.clone(), atom(&info, "⌝")],
            )
        })
        .collect();
    let hole = node(
        &info,
        Name::str(
            Name::str(
                Name::str(
                    Name::str(Name::anonymous(), lean_obj::LString::new("Lean")),
                    lean_obj::LString::new("Parser"),
                ),
                lean_obj::LString::new("Term"),
            ),
            lean_obj::LString::new("hole"),
        ),
        vec![atom(&info, "_")],
    );
    let binder_ident = node(
        &info,
        Name::str(
            Name::str(Name::anonymous(), lean_obj::LString::new("Lean")),
            lean_obj::LString::new("binderIdent"),
        ),
        vec![hole],
    );
    let mut acc = node(
        &info,
        kind("mrefinePat?_"),
        vec![atom(&info, "?"), binder_ident],
    );
    for pat in pats.into_iter().rev() {
        let pats_node = node(
            &info,
            kind("mrefinePats"),
            vec![node(&info, null.clone(), vec![pat, atom(&info, ","), acc])],
        );
        acc = node(
            &info,
            kind("mrefinePat⟨_⟩"),
            vec![atom(&info, "⟨"), pats_node, atom(&info, "⟩")],
        );
    }
    let seq = |info: &SourceInfo, tacs: Vec<Syntax>| {
        node(
            info,
            kind("tacticSeq"),
            vec![node(
                info,
                kind("tacticSeq1Indented"),
                vec![node(info, null.clone(), tacs)],
            )],
        )
    };
    let mrefine = node(&info, kind("mrefine"), vec![atom(&info, "mrefine"), acc]);
    let massumption = node(&info, kind("massumption"), vec![atom(&info, "massumption")]);
    let try_ = node(
        &info,
        kind("tacticTry_"),
        vec![atom(&info, "try"), seq(&info, vec![massumption])],
    );
    let tac = node(
        &info,
        kind("paren"),
        vec![
            atom(&info, "("),
            seq(&info, vec![mrefine, atom(&info, ";"), try_]),
            atom(&info, ")"),
        ],
    );
    crate::tactic::elab::tactic::basic::eval_tactic(t, tac)
}

/// `elabMRefine`: `mrefine pat` proves the main proof-mode goal by the pattern; its holes become
/// the new goals.
pub fn elab_m_refine(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !crate::tactic_do::util::is_of_kind(stx, &kind("mrefine")) {
        return throw_unsupported_syntax();
    }
    let pat_stx = crate::tactic_do::util::arg(stx, 1);
    // `liftMacroM <| MRefinePat.parse pat`.
    let parse = Closure::from_fn_with(vec![pat_stx.into_obj()], 2, |caps, args: Vec<Obj>| {
        let mut it = args.into_iter();
        let ctx = it.next().expect("a macro context");
        let st = it.next().expect("a macro state");
        // spec 002 FR29: slean-init's port of `MRefinePat.parse`, called directly.
        slean_init::tactics::lean_std::tactic::r#do::syntax::m_refine_pat_parse(
            Value::from_obj(caps[0].clone()),
            &Value::from_obj(ctx),
            Value::from_obj(st),
        )
        .into_obj()
    });
    let pat = <MRefinePat as Value>::from_obj(
        // `liftMacroM` (TacticM's instances are TermElabM's, lifted).
        crate::elab::term::term_elab_m::lift_macro_m_spec(t.inner_mut(), parse.into_obj())?,
    );
    let (mvar, goal) = crate::tactic_do::do_::proof_mode::basic::m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let goals = std::cell::RefCell::new(Vec::new());
        let prf = m_refine_core(t, &goal, &pat, &mut |t, goal, name| {
            let tag = crate::tactic::syntax::get_id(&name);
            let m = calls::mk_fresh_expr_mvar(
                meta(t),
                crate::tactic_do::do_::proof_mode::m_goal::mgoal_to_expr(&goal),
                lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
                tag,
            )?;
            goals
                .borrow_mut()
                .push(crate::data::vocab::expr::mvar_id_bang(&m));
            Ok(m)
        })?;
        calls::assign(meta(t), &mvar, prf);
        let new_goals = goals.into_inner();
        crate::tactic::elab::tactic::basic::replace_main_goal(t, &List::from_vec(new_goals))
    })
}

pub mod exports {
    use super::*;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mrefine",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMRefine",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Refine.lean:67"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMRefine", boxed)]
    pub fn elab_m_refine(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_refine(t, &stx)
    }
    use lean_types::Option as LOption;

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mexists",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMExists",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Refine.lean:83"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMExists", boxed)]
    pub fn elab_m_exists(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_exists(t, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.patAsTerm", boxed)]
    pub fn pat_as_term(
        t: &mut TacticM<'_>,
        pat: MRefinePat,
        expected: LOption<Expr>,
    ) -> TacticResult<LOption<Expr>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::pat_as_term(
            t,
            &pat,
            expected.get().cloned(),
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mRefineCore", boxed)]
    pub fn m_refine_core(
        t: &mut TacticM<'_>,
        goal: MGoal,
        pat: MRefinePat,
        k: Obj,
    ) -> TacticResult<Expr> {
        crate::tactic_do::util::init();
        let k = Closure::from_obj(k);
        super::m_refine_core(t, &goal, &pat, &mut |t, g, name| {
            k.call(t, vec![g.into_obj(), name.into_obj()])
                .map(Expr::from_obj)
                .map_err(Exception::from_obj)
        })
    }
}
