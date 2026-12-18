//! `Lean.Elab.Tactic.Do.ProofMode.Specialize` (`Lean/Elab/Tactic/Do/ProofMode/Specialize.lean`):
//! `mspecialize` and `mspecialize_pure`.
//!
//! Its trace class is registered by the module's initializer.

use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{push_goals, replace_main_goal};
use crate::tactic::elab::tactic::elab_term::{
    elab_term, elab_term_with_holes, throw_unsupported_syntax,
};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic::syntax::get_id;
use crate::tactic_do::do_::proof_mode::basic::{m_start_main_goal, mk_fresh_expr_mvar};
use crate::tactic_do::do_::proof_mode::constructor::match_app3_const;
use crate::tactic_do::do_::proof_mode::focus::{focus_hyp, mgoal_focus_hyp};
use crate::tactic_do::do_::proof_mode::m_goal::{
    add_hyp_info, hyp_to_expr, mgoal_to_expr, parse_hyp_q, spred_mk_and_bang,
};
use crate::tactic_do::util::{
    app_c1, arg, args, beta, get_app_fn, is_of_kind, matches_null, meta, mk_app_n, mk_const1,
    mk_const2, mk_synthetic_opaque, mvar_id_bang, panic_at,
};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::r#do::proof_mode::focus::FocusResultApi;
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{Hyp, HypApi, MGoalApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

tactic_do_name! {
    SPRED = "Std.Do.SPred",
    SPRED_IMP = "Std.Do.SPred.imp",
    SPRED_FORALL = "Std.Do.SPred.forall",
    SPRED_ENTAILS_TRANS = "Std.Do.SPred.entails.trans",
    IS_PURE = "Std.Do.SPred.Tactic.IsPure",
    TAUTOLOGICAL = "Std.Do.SPred.Tactic.tautological",
    PROP_AS_SPRED_TAUTOLOGY = "Std.Do.SPred.Tactic.PropAsSPredTautology",
    SPECIALIZE_IMP_STATEFUL = "Std.Do.SPred.Tactic.Specialize.imp_stateful",
    SPECIALIZE_IMP_PURE = "Std.Do.SPred.Tactic.Specialize.imp_pure",
    SPECIALIZE_PURE_TAUT = "Std.Do.SPred.Tactic.Specialize.pure_taut",
    SPECIALIZE_FORALL = "Std.Do.SPred.Tactic.Specialize.forall",
    SPECIALIZE_FOCUS = "Std.Do.SPred.Tactic.Specialize.focus",
    SPECIALIZE_PURE_START = "Std.Do.SPred.Tactic.Specialize.pure_start",
    SPECIALIZE = "specialize",
    TRACE_SPECIALIZE = "Meta.Tactic.Do.specialize",
    KIND_MSPECIALIZE = "Lean.Parser.Tactic.mspecialize",
    KIND_MSPECIALIZE_PURE = "Lean.Parser.Tactic.mspecializePure",
    KIND_APP = "Lean.Parser.Term.app",
}

const MODULE: &str = "Lean.Elab.Tactic.Do.ProofMode.Specialize";

/// `mkApp3 (.const c [u]) a b d`: the single universe and the three arguments.
fn match_app3_const_1(e: &Expr, c: &Name) -> Option<(Level, Expr, Expr, Expr)> {
    let (a, b, d) = match_app3_const(e, c)?;
    let ExprView::Const { us, .. } = get_app_fn(e).view() else {
        return None;
    };
    let mut it = us.iter();
    let u = it.next()?.clone();
    it.next().is_none().then_some((u, a, b, d))
}

/// `mSpecializeImpStateful P QR arg`: specializes `QR = Q → R` with the hypothesis `arg : Q`.
pub fn m_specialize_imp_stateful(
    t: &mut TacticM<'_>,
    p: &Expr,
    qr: &Expr,
    arg: &Syntax,
) -> TacticResult<Option<(Expr, Expr)>> {
    if !crate::tactic::syntax::is_ident(arg) {
        return Ok(None);
    }
    let Some(spec_hyp) = parse_hyp_q(qr) else {
        return Ok(None);
    };
    let Some((u, σs, q_prime, r)) = match_app3_const_1(spec_hyp.p(), SPRED_IMP.get()) else {
        return Ok(None);
    };
    let Some(arg_res) = focus_hyp(&u, &σs, &spred_mk_and_bang(&u, &σs, p, qr), &get_id(arg))
    else {
        return Ok(None);
    };
    let Some(hyp) = parse_hyp_q(arg_res.focus_hyp()) else {
        return Ok(None);
    };
    add_hyp_info(meta(t), arg, &σs, &hyp, false)?;
    // no OptionT failure after this point
    let p_prime = arg_res.rest_hyps().clone();
    let q = arg_res.focus_hyp().clone();
    let hrefocus = arg_res.proof().clone();
    let proof = app_c1(
        SPECIALIZE_IMP_STATEFUL.get(),
        &u,
        &[
            σs.clone(),
            p.clone(),
            p_prime,
            q.clone(),
            r.clone(),
            hrefocus,
        ],
    );
    trace(meta(t), TRACE_SPECIALIZE.get(), || {
        m!(
            "Statefully specialize ",
            spec_hyp.p(),
            " with ",
            &q,
            ". New Goal: ",
            spred_mk_and_bang(&u, &σs, p, &r)
        )
    })?;
    if !meta(t).is_def_eq(q.clone(), q_prime)? {
        return throw_error(
            meta(t),
            m!("failed to specialize ", spec_hyp.p(), " with ", &q),
        );
    }
    Ok(Some((hyp_to_expr(&spec_hyp.with_p(r)), proof)))
}

/// `try elabTermWithHoles arg ty `specialize (allowNaturalHoles := true) catch _ => failure`.
fn elab_arg(
    t: &mut TacticM<'_>,
    arg: &Syntax,
    ty: &Expr,
) -> TacticResult<Option<(Expr, List<lean_types::lean::expr::MVarId>)>> {
    lean_obj::except::try_catch(
        t,
        |t| elab_term_with_holes(t, arg, Some(ty.clone()), SPECIALIZE.get(), true, None).map(Some),
        |_, _| Ok(None),
    )
}

/// `mSpecializeImpPure P QR arg`: specializes `QR = Q → R` with the pure proof `arg`.
pub fn m_specialize_imp_pure(
    t: &mut TacticM<'_>,
    p: &Expr,
    qr: &Expr,
    arg: &Syntax,
) -> TacticResult<Option<(Expr, Expr)>> {
    let Some(spec_hyp) = parse_hyp_q(qr) else {
        panic_at(
            MODULE,
            "Lean.Elab.Tactic.Do.ProofMode.mSpecializeImpPure",
            45,
            37,
            "Precondition of specializeImpPure violated",
        );
        return Ok(None);
    };
    let Some((u, σs, q, r)) = match_app3_const_1(spec_hyp.p(), SPRED_IMP.get()) else {
        return Ok(None);
    };
    let mut φ = mk_fresh_expr_mvar(meta(t), Expr::sort(Level::zero()))?;
    let Some((mut hφ, mvar_ids)) = elab_arg(t, arg, &φ)? else {
        return Ok(None);
    };
    // We might have hφ : φ and Q = ⌜φ⌝. In this case, convert hφ to a proof of ⊢ₛ ⌜φ⌝,
    // so that we can infer an instance of `PropAsSPredTautology`.
    if let Some(inst) = calls::synth_instance_q(
        meta(t),
        app_c1(IS_PURE.get(), &u, &[σs.clone(), q.clone(), φ.clone()]),
    )? {
        hφ = app_c1(
            SPECIALIZE_PURE_TAUT.get(),
            &u,
            &[σs.clone(), φ.clone(), q.clone(), inst, hφ],
        );
        φ = app_c1(TAUTOLOGICAL.get(), &u, &[σs.clone(), q.clone()]);
    }
    let Some(inst) = calls::synth_instance_q(
        meta(t),
        app_c1(
            PROP_AS_SPRED_TAUTOLOGY.get(),
            &u,
            &[φ.clone(), σs.clone(), q.clone()],
        ),
    )?
    else {
        return Ok(None);
    };
    // no OptionT failure after this point
    push_goals(t, &mvar_ids);
    let proof = app_c1(
        SPECIALIZE_IMP_PURE.get(),
        &u,
        &[σs.clone(), φ, p.clone(), q.clone(), r.clone(), inst, hφ],
    );
    trace(meta(t), TRACE_SPECIALIZE.get(), || {
        m!(
            "Purely specialize ",
            spec_hyp.p(),
            " with ",
            &q,
            ". New Goal: ",
            spred_mk_and_bang(&u, &σs, p, &r)
        )
    })?;
    Ok(Some((hyp_to_expr(&spec_hyp.with_p(r)), proof)))
}

/// `mSpecializeForall P Ψ arg`: instantiates `Ψ = ∀ x, αR x` with the term `arg`.
pub fn m_specialize_forall(
    t: &mut TacticM<'_>,
    p: &Expr,
    ψ: &Expr,
    arg: &Syntax,
) -> TacticResult<Option<(Expr, Expr)>> {
    let Some(spec_hyp) = parse_hyp_q(ψ) else {
        panic_at(
            MODULE,
            "Lean.Elab.Tactic.Do.ProofMode.mSpecializeForall",
            73,
            36,
            "Precondition of specializeForall violated",
        );
        return Ok(None);
    };
    let Some((α, σs, α_r)) = match_app3_const(spec_hyp.p(), SPRED_FORALL.get()) else {
        return Ok(None);
    };
    let ExprView::Const { us, .. } = get_app_fn(spec_hyp.p()).view() else {
        return Ok(None);
    };
    let us: Vec<Level> = us.iter().cloned().collect();
    let [uα, u] = us.as_slice() else {
        return Ok(None);
    };
    let Some((a, mvar_ids)) = elab_arg(t, arg, &α)? else {
        return Ok(None);
    };
    // no OptionT failure after this point
    push_goals(t, &mvar_ids);
    let proof = mk_app_n(
        mk_const2(SPECIALIZE_FORALL.get(), uα, u),
        &[α.clone(), σs.clone(), α_r.clone(), p.clone(), a.clone()],
    );
    let r = beta(α_r, std::slice::from_ref(&a));
    trace(meta(t), TRACE_SPECIALIZE.get(), || {
        m!(
            "Instantiate ",
            spec_hyp.p(),
            " with ",
            &a,
            ". New Goal: ",
            spred_mk_and_bang(u, &σs, p, &r)
        )
    })?;
    Ok(Some((hyp_to_expr(&spec_hyp.with_p(r)), proof)))
}

/// One specialization step: the three ways of specializing `H` with `arg`, in order.
fn specialize_step(
    t: &mut TacticM<'_>,
    p: &Expr,
    h: &Expr,
    arg: &Syntax,
) -> TacticResult<Option<(Expr, Expr)>> {
    if let Some(r) = m_specialize_imp_stateful(t, p, h, arg)? {
        return Ok(Some(r));
    }
    if let Some(r) = m_specialize_imp_pure(t, p, h, arg)? {
        return Ok(Some(r));
    }
    m_specialize_forall(t, p, h, arg)
}

/// Specializes `H` with every argument: the final hypothesis, and the proof of the new goal
/// `P ∧ H' ⊢ₛ T` turned into one of `P ∧ H ⊢ₛ T`, as `entails.trans` steps.
fn specialize_args(
    t: &mut TacticM<'_>,
    u: &Level,
    σs: &Expr,
    p: &Expr,
    mut h: Expr,
    target: &Expr,
    args: &[Syntax],
) -> TacticResult<(Expr, Vec<(Expr, Expr, Expr)>)> {
    let mut steps = Vec::new();
    for arg in args {
        match specialize_step(t, p, &h, arg)? {
            Some((h_prime, h2h_prime)) => {
                steps.push((h.clone(), h_prime.clone(), h2h_prime));
                h = h_prime;
            }
            None => {
                return throw_error(meta(t), m!("Could not specialize ", &h, " with ", arg));
            }
        }
    }
    let _ = (u, σs, target);
    Ok((h, steps))
}

/// The proof of the goal the steps started from, given one of the final goal.
fn apply_steps(
    u: &Level,
    σs: &Expr,
    p: &Expr,
    target: &Expr,
    steps: &[(Expr, Expr, Expr)],
    hgoal: Expr,
) -> Expr {
    steps
        .iter()
        .rev()
        .fold(hgoal, |hgoal, (h, h_prime, h2h_prime)| {
            app_c1(
                SPRED_ENTAILS_TRANS.get(),
                u,
                &[
                    σs.clone(),
                    spred_mk_and_bang(u, σs, p, h),
                    spred_mk_and_bang(u, σs, p, h_prime),
                    target.clone(),
                    h2h_prime.clone(),
                    hgoal,
                ],
            )
        })
}

/// `elabMSpecialize`: `mspecialize h e₁ … eₙ`.
pub fn elab_m_specialize(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| mspecialize $hyp $args*)`
    if !is_of_kind(stx, KIND_MSPECIALIZE.get()) {
        return throw_unsupported_syntax();
    }
    let hyp = arg(stx, 1);
    let spec_args: Vec<Syntax> = args(&arg(stx, 2)).iter().cloned().collect();
    let (mvar, goal) = m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let Some(spec_focus) = mgoal_focus_hyp(&goal, &get_id(&hyp)) else {
            return throw_error(meta(t), m!("unknown identifier `", &hyp, "`"));
        };
        let u = goal.u().clone();
        let σs = goal.u3c3s().clone();
        let p = spec_focus.rest_hyps().clone();
        let h = spec_focus.focus_hyp().clone();
        let Some(hyp_prime) = parse_hyp_q(&h) else {
            panic_at(
                MODULE,
                "Lean.Elab.Tactic.Do.ProofMode.elabMSpecialize",
                105,
                33,
                "Invariant of specialize violated",
            );
            return Ok(());
        };
        add_hyp_info(meta(t), &hyp, &σs, &hyp_prime, false)?;
        let (h_final, steps) =
            specialize_args(t, &u, &σs, &p, h.clone(), goal.target(), &spec_args)?;
        let new_goal = goal
            .clone()
            .with_hyps(spred_mk_and_bang(&u, &σs, &p, &h_final));
        let new_mvar = mk_synthetic_opaque(meta(t), mgoal_to_expr(&new_goal))?;
        let inner = apply_steps(&u, &σs, &p, goal.target(), &steps, new_mvar.clone());
        let proof = app_c1(
            SPECIALIZE_FOCUS.get(),
            &u,
            &[
                σs.clone(),
                goal.hyps().clone(),
                p.clone(),
                h,
                goal.target().clone(),
                spec_focus.proof().clone(),
                inner,
            ],
        );
        calls::assign(meta(t), &mvar, proof);
        replace_main_goal(t, &List::cons(mvar_id_bang(&new_mvar), List::nil()))
    })
}

/// `elabMspecializePure`: `mspecialize_pure h e₁ … eₙ => h'`.
pub fn elab_mspecialize_pure(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `(tactic| mspecialize_pure $head $args* => $hyp)`: the pattern's `$head $args*` parses as
    // an application, so `head` and `args` come from the `app` node in the `term` position and
    // the trailing `(colGt term:max)*` must be empty (the compiled match).
    if !is_of_kind(stx, KIND_MSPECIALIZE_PURE.get()) {
        return throw_unsupported_syntax();
    }
    let app = arg(stx, 1);
    if !is_of_kind(&app, KIND_APP.get()) {
        return throw_unsupported_syntax();
    }
    if !matches_null(&arg(stx, 2), 0) {
        return throw_unsupported_syntax();
    }
    let head = arg(&app, 0);
    let spec_args: Vec<Syntax> = args(&arg(&app, 1)).iter().cloned().collect();
    let hyp = arg(stx, 4);
    let (mvar, goal) = m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let u = goal.u().clone();
        let σs = goal.u3c3s().clone();
        let p = goal.hyps().clone();
        let tt = goal.target().clone();
        let hφ = elab_term(t, &head, None, false)?;
        let φ = meta(t).infer_type(hφ.clone())?;
        let h = mk_fresh_expr_mvar(meta(t), Expr::app(mk_const1(SPRED.get(), &u), σs.clone()))?;
        let inst = calls::synth_instance(
            meta(t),
            app_c1(
                PROP_AS_SPRED_TAUTOLOGY.get(),
                &u,
                &[φ.clone(), σs.clone(), h.clone()],
            ),
        )?;
        let uniq = meta(t).mk_fresh_id();
        let h_inst = meta(t).instantiate_mvars(h);
        let h = hyp_to_expr(&Hyp::mk(get_id(&hyp), uniq, h_inst));
        let goal = goal.clone().with_hyps(spred_mk_and_bang(&u, &σs, &p, &h));
        let (h_final, steps) =
            specialize_args(t, &u, &σs, &p, h.clone(), goal.target(), &spec_args)?;
        let Some(hyp_prime) = parse_hyp_q(&h_final) else {
            panic_at(
                MODULE,
                "Lean.Elab.Tactic.Do.ProofMode.elabMspecializePure",
                175,
                33,
                "Invariant of specialize_pure violated",
            );
            return Ok(());
        };
        add_hyp_info(meta(t), &hyp, &σs, &hyp_prime, false)?;
        let new_goal = goal
            .clone()
            .with_hyps(spred_mk_and_bang(&u, &σs, &p, &h_final));
        let new_mvar = mk_synthetic_opaque(meta(t), mgoal_to_expr(&new_goal))?;
        let inner = apply_steps(&u, &σs, &p, goal.target(), &steps, new_mvar.clone());
        let proof = app_c1(
            SPECIALIZE_PURE_START.get(),
            &u,
            &[σs.clone(), φ, h, p.clone(), tt, inst, hφ, inner],
        );
        calls::assign(meta(t), &mvar, proof);
        replace_main_goal(t, &List::cons(mvar_id_bang(&new_mvar), List::nil()))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::{Option as LOption, Prod};

    fn opt(r: Option<(Expr, Expr)>) -> LOption<Prod<Expr, Expr>> {
        LOption::from_option(r.map(|(a, b)| Prod::new(a, b)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mSpecializeImpStateful", boxed)]
    pub fn m_specialize_imp_stateful(
        t: &mut TacticM<'_>,
        p: Expr,
        qr: Expr,
        arg: lean_types::init::prelude::TSyntax,
    ) -> TacticResult<LOption<Prod<Expr, Expr>>> {
        use lean_types::init::prelude::TSyntaxApi;
        let arg = arg.raw().clone();
        crate::tactic_do::util::init();
        Ok(opt(super::m_specialize_imp_stateful(t, &p, &qr, &arg)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mSpecializeImpPure", boxed)]
    pub fn m_specialize_imp_pure(
        t: &mut TacticM<'_>,
        p: Expr,
        qr: Expr,
        arg: lean_types::init::prelude::TSyntax,
    ) -> TacticResult<LOption<Prod<Expr, Expr>>> {
        use lean_types::init::prelude::TSyntaxApi;
        let arg = arg.raw().clone();
        crate::tactic_do::util::init();
        Ok(opt(super::m_specialize_imp_pure(t, &p, &qr, &arg)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.mSpecializeForall", boxed)]
    pub fn m_specialize_forall(
        t: &mut TacticM<'_>,
        p: Expr,
        ψ: Expr,
        arg: lean_types::init::prelude::TSyntax,
    ) -> TacticResult<LOption<Prod<Expr, Expr>>> {
        use lean_types::init::prelude::TSyntaxApi;
        let arg = arg.raw().clone();
        crate::tactic_do::util::init();
        Ok(opt(super::m_specialize_forall(t, &p, &ψ, &arg)?))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mspecialize",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMSpecialize",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Specialize.lean:87"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMSpecialize", boxed)]
    pub fn elab_m_specialize(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_specialize(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mspecializePure",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMspecializePure",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Specialize.lean:131"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMspecializePure", boxed)]
    pub fn elab_mspecialize_pure(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_mspecialize_pure(t, &stx)
    }
}
