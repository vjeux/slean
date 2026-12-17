//! `Lean.Elab.Tactic.Do.ProofMode.Pure` (`Lean/Elab/Tactic/Do/ProofMode/Pure.lean`): pure
//! hypotheses and targets (`mpure_intro`, `mPureCore`, `applyRflAndAndIntro`).
//!
//! Stays compiled: the monad-generic `mPureCore` and `mPureIntroCore` (their `MetaM` instances are written below).

use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::replace_main_goal;
use crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax;
use crate::tactic::meta::tactic::util::{get_tag, get_type};
use crate::tactic::runtime::{TacticOps, TacticResult};
use crate::tactic_do::do_::proof_mode::basic::{m_start_main_goal, mk_fresh_expr_mvar};
use crate::tactic_do::do_::proof_mode::m_goal::{
    add_local_var_info, get_fresh_hyp_name, spred_mk_and_bang, type_list_length,
};
use crate::tactic_do::util::{
    app_c1, app2_q, get_app_args, get_app_fn, is_app_of, is_const_of, is_of_kind, meta, mk_const0,
    mvar_id_bang, with_local_decl_d,
};
use crate::tactic_do_name;
use lean_types::List;
use lean_types::init::prelude::Syntax;
use lean_types::lean::elab::tactic::r#do::proof_mode::m_goal::{MGoal, MGoalApi};
use lean_types::lean::expr::{Expr, ExprApi, MVarId};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::monad::{MetaM, TacticM};
use lean_types::prelude::*;

tactic_do_name! {
    IS_PURE = "Std.Do.SPred.Tactic.IsPure",
    PURE_THM = "Std.Do.SPred.Tactic.Pure.thm",
    PURE_INTRO = "Std.Do.SPred.Tactic.Pure.intro",
    ULIFT_DOWN = "ULift.down",
    SPRED_PURE = "Std.Do.SPred.pure",
    TRUE = "True",
    TRUE_INTRO = "True.intro",
    AND = "And",
    AND_INTRO = "And.intro",
    TRACE_SPEC = "Elab.Tactic.Do.spec",
    KIND_MPURE_INTRO = "Lean.Parser.Tactic.mpureIntro",
}

/// `mPureCore σs hyp name k` at `MetaM`: destructs the pure hypothesis `hyp = ⌜φ⌝` into a local
/// `name : φ` for `k`, giving a proof of `Q ∧ hyp ⊢ₛ T` from `k`'s proof of `Q ⊢ₛ T`.
pub fn m_pure_core<A>(
    m: &mut MetaM<'_>,
    σs: &Expr,
    hyp: &Expr,
    name: &Syntax,
    k: impl FnOnce(&mut MetaM<'_>, Expr, Expr) -> MetaResult<(A, MGoal, Expr)>,
) -> MetaResult<(A, MGoal, Expr)> {
    let u = m.mk_fresh_level_mvar()?;
    let φ = mk_fresh_expr_mvar(m, Expr::sort(Level::zero()))?;
    let inst = calls::synth_instance(
        m,
        app_c1(IS_PURE.get(), &u, &[σs.clone(), hyp.clone(), φ.clone()]),
    )?;
    let (name, r) = get_fresh_hyp_name(m.inner_mut(), name)?;
    with_local_decl_d(m, name, φ.clone(), |m, h| {
        let lctx = m.lctx().clone();
        add_local_var_info(m, &r, &lctx, &h, Some(&φ), false)?;
        let (a, goal, prf) = k(m, φ.clone(), h.clone())?;
        let prf = calls::mk_lambda_fvars(m, &[h], prf)?;
        let prf = app_c1(
            PURE_THM.get(),
            &u,
            &[
                σs.clone(),
                goal.hyps().clone(),
                hyp.clone(),
                goal.target().clone(),
                φ.clone(),
                inst,
                prf,
            ],
        );
        let hyps = spred_mk_and_bang(&u, σs, goal.hyps(), hyp);
        Ok((a, goal.with_hyps(hyps), prf))
    })
}

/// `mPureIntroCore goal k` at `MetaM`: proves a pure target `⌜φ⌝` from `k`'s proof of `φ`.
pub fn m_pure_intro_core<A>(
    m: &mut MetaM<'_>,
    goal: &MGoal,
    k: impl FnOnce(&mut MetaM<'_>, Expr) -> MetaResult<(A, Expr)>,
) -> MetaResult<(A, Expr)> {
    let φ = mk_fresh_expr_mvar(m, Expr::sort(Level::zero()))?;
    let inst = calls::synth_instance(
        m,
        app_c1(
            IS_PURE.get(),
            goal.u(),
            &[goal.u3c3s().clone(), goal.target().clone(), φ.clone()],
        ),
    )?;
    let (a, hφ) = k(m, φ.clone())?;
    let prf = app_c1(
        PURE_INTRO.get(),
        goal.u(),
        &[
            goal.u3c3s().clone(),
            goal.hyps().clone(),
            goal.target().clone(),
            φ,
            inst,
            hφ,
        ],
    );
    Ok((a, prf))
}

/// `elabMPureIntro`: `mpure_intro`.
pub fn elab_m_pure_intro(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !is_of_kind(stx, KIND_MPURE_INTRO.get()) {
        return throw_unsupported_syntax();
    }
    let (mvar, goal) = m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let m = meta(t);
        let (mv, prf) = m_pure_intro_core(m, &goal, |m, φ| {
            let tag = get_tag(m, &mvar)?;
            let mm = calls::mk_fresh_expr_synthetic_opaque_mvar(m, φ, tag)?;
            Ok((mvar_id_bang(&mm), mm))
        })?;
        calls::assign(m, &mvar, prf);
        replace_main_goal(t, &List::cons(mv, List::nil()))
    })
}

/// `extractPureProp e`: `φ` of `(⌜φ⌝ s₁ … sₙ).down`.
pub fn extract_pure_prop(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Option<Expr>> {
    let e = crate::meta::offset::instantiate_mvars_if_mvar_app(m, e);
    let Some((_, e)) = app2_q(&e, ULIFT_DOWN.get()) else {
        return Ok(None);
    };
    let f = get_app_fn(&e);
    if !is_const_of(f, SPRED_PURE.get()) {
        return Ok(None);
    }
    let args = get_app_args(&e);
    if args.len() < 2 {
        return Ok(None);
    }
    let σs = args[0].clone();
    let n = type_list_length(m, &σs)?;
    if n != args.len() - 2 {
        return Ok(None);
    }
    Ok(Some(args[1].clone()))
}

/// `mvar.applyRflAndAndIntro`: closes `True`, splits `∧`, and closes the rest with `rfl`.
pub fn mvar_apply_rfl_and_and_intro(m: &mut MetaM<'_>, mvar: &MVarId) -> MetaResult<()> {
    // The target might look like `(⌜nₛ = ?n ∧ ?m = b⌝ s).down`, which we reduce to
    // `nₛ = ?n ∧ ?m = b` with `extractPureProp`.
    let ty = get_type(m, mvar)?;
    let ty = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &ty);
    let ty = extract_pure_prop(m, &ty)?.unwrap_or(ty);
    trace(m, TRACE_SPEC.get(), || m!("pure Prop: ", &ty))?;
    if is_app_of(&ty, TRUE.get()) {
        calls::assign(m, mvar, mk_const0(TRUE_INTRO.get()));
    } else if let Some((lhs, rhs)) = app2_q(&ty, AND.get()) {
        let hlhs = mk_fresh_expr_mvar(m, lhs.clone())?;
        let hrhs = mk_fresh_expr_mvar(m, rhs.clone())?;
        mvar_apply_rfl_and_and_intro(m, &mvar_id_bang(&hlhs))?;
        mvar_apply_rfl_and_and_intro(m, &mvar_id_bang(&hrhs))?;
        let prf =
            crate::tactic_do::util::mk_app_n(mk_const0(AND_INTRO.get()), &[lhs, rhs, hlhs, hrhs]);
        calls::assign(m, mvar, prf);
    } else {
        calls::set_type(m, mvar, ty);
        crate::tactic::meta::tactic::rfl::exports::apply_rfl(m, mvar.clone())?;
    }
    Ok(())
}

/// `MGoal.pureRflAndAndIntro goal`: `mpure_intro` closed by `applyRflAndAndIntro`, or `none`.
pub fn mgoal_pure_rfl_and_and_intro(m: &mut MetaM<'_>, goal: &MGoal) -> MetaResult<Option<Expr>> {
    trace(m, TRACE_SPEC.get(), || {
        m!("pureRflAndAndIntro: ", goal.target())
    })?;
    lean_obj::except::try_catch(
        m,
        |m| {
            let ((), prf) = m_pure_intro_core(m, goal, |m, φ| {
                trace(m, TRACE_SPEC.get(), || m!("discharge? ", &φ))?;
                let mm = mk_fresh_expr_mvar(m, φ.clone())?;
                mvar_apply_rfl_and_and_intro(m, &mvar_id_bang(&mm))?;
                trace(m, TRACE_SPEC.get(), || m!("discharged: ", &φ))?;
                Ok(((), mm))
            })?;
            Ok(Some(prf))
        },
        |_, _| Ok(None),
    )
}

crate::tactic_do_name! {
    KIND_TACTIC_TRIVIAL = "Lean.Parser.Tactic.tacticTrivial",
}

/// `MGoal.pureTrivial goal`: the goal's pure part closed by `rfl`/`And.intro`, or else by the
/// `trivial` tactic; `none` when neither closes it (or anything fails).
pub fn m_goal_pure_trivial(m: &mut MetaM<'_>, goal: &MGoal) -> MetaResult<Option<Expr>> {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let r = m_pure_intro_core(m, goal, |m, φ| {
        let mv = mk_fresh_expr_mvar(m, φ)?;
        let id = crate::data::vocab::expr::mvar_id_bang(&mv);
        let closed = match mvar_apply_rfl_and_and_intro(m, &id) {
            Ok(()) => true,
            Err(ex) => {
                if crate::env::exception::is_interrupt(&ex)
                    || crate::env::core_m::is_runtime(ex.clone())
                {
                    return Err(ex);
                }
                let core_ctx = m.inner().ctx().clone();
                let info = slean_init::core_data::init::prelude::source_info_from_ref(
                    core_ctx.r#ref(),
                    false,
                );
                let tac = slean_init::core_data::init::prelude::syntax_node1(
                    info.clone(),
                    KIND_TACTIC_TRIVIAL.get().clone(),
                    lean_types::init::prelude::Syntax::atom(
                        info,
                        lean_obj::LString::new("trivial"),
                    ),
                );
                let res = crate::tactic_meta::elab::tactic::meta::exports::run_tactic(
                    m,
                    id.clone(),
                    tac,
                    crate::tactic_do::vc_gen::solve::term_context_default(),
                    crate::tactic_do::vc_gen::solve::term_state_default(),
                )?;
                use lean_types::ProdApi;
                res.fst().iter().next().is_none()
            }
        };
        Ok((closed, mv))
    });
    match r {
        Ok((true, prf)) => Ok(Some(prf)),
        Ok((false, _)) => Ok(None),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                Ok(None)
            }
        }
    }
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;
    use lean_types::Option as LOption;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.pureTrivial", boxed)]
    pub fn m_goal_pure_trivial(m: &mut MetaM<'_>, goal: MGoal) -> MetaResult<LOption<Expr>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::m_goal_pure_trivial(m, &goal)?))
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mpure",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMPure",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Pure.lean:43"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMPure", boxed)]
    pub fn elab_m_pure(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_pure(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.mpureIntro",
        decl = "Lean.Elab.Tactic.Do.ProofMode.elabMPureIntro",
        lean_src = "Lean/Elab/Tactic/Do/ProofMode/Pure.lean:72"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.elabMPureIntro", boxed)]
    pub fn elab_m_pure_intro(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic_do::util::init();
        super::elab_m_pure_intro(t, &stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.ProofMode.Pure.0.Lean.Elab.Tactic.Do.ProofMode.extractPureProp",
        boxed
    )]
    pub fn extract_pure_prop(m: &mut MetaM<'_>, e: Expr) -> MetaResult<LOption<Expr>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::extract_pure_prop(m, &e)?))
    }

    #[lean_obj::lean_export("Lean.MVarId.applyRflAndAndIntro", boxed)]
    pub fn mvar_apply_rfl_and_and_intro(m: &mut MetaM<'_>, mvar: MVarId) -> MetaResult<()> {
        crate::tactic_do::util::init();
        super::mvar_apply_rfl_and_and_intro(m, &mvar)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.ProofMode.MGoal.pureRflAndAndIntro", boxed)]
    pub fn mgoal_pure_rfl_and_and_intro(
        m: &mut MetaM<'_>,
        goal: MGoal,
    ) -> MetaResult<LOption<Expr>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::mgoal_pure_rfl_and_and_intro(
            m, &goal,
        )?))
    }
}

/// `elabMPure`: `mpure h` turns the pure hypothesis `h : ⌜φ⌝` into a local `h : φ`.
pub fn elab_m_pure(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    use crate::tactic::runtime::TacticOps;
    use lean_types::init::prelude::SyntaxApi;
    if !is_of_kind(stx, KIND_MPURE.get()) {
        return throw_unsupported_syntax();
    }
    let hyp = crate::tactic_do::util::arg(stx, 1);
    let (mvar, goal) = m_start_main_goal(t)?;
    t.with_mvar_context_tactic(&mvar, |t| {
        let res = crate::tactic_do::do_::proof_mode::focus::mgoal_focus_hyp_with_info(
            meta(t),
            &goal,
            &hyp,
        )?;
        let info = crate::tactic_do::util::quot_info_tactic(t);
        let bi = Syntax::node(
            info,
            BINDER_IDENT_KIND_PURE.get().clone(),
            lean_obj::LArray::from_vec(vec![hyp.clone()]),
        );
        use lean_types::lean::elab::tactic::r#do::proof_mode::focus::FocusResultApi;
        let (mm, _new_goal, prf) =
            m_pure_core(meta(t), goal.u3c3s(), res.focus_hyp(), &bi, |m, _, _| {
                let g =
                    crate::tactic_do::do_::proof_mode::focus::focus_result_rest_goal(&res, &goal);
                let mm = calls::mk_fresh_expr_synthetic_opaque_mvar(
                    m,
                    crate::tactic_do::do_::proof_mode::m_goal::mgoal_to_expr(&g),
                    lean_types::init::prelude::Name::anonymous(),
                )?;
                Ok((mm.clone(), g, mm))
            })?;
        let prf =
            crate::tactic_do::do_::proof_mode::focus::focus_result_rewrite_hyps(&res, &goal, prf);
        calls::assign(meta(t), &mvar, prf);
        replace_main_goal(t, &List::cons(mvar_id_bang(&mm), List::nil()))
    })
}

tactic_do_name! {
    KIND_MPURE = "Lean.Parser.Tactic.mpure",
    BINDER_IDENT_KIND_PURE = "Lean.binderIdent",
}
