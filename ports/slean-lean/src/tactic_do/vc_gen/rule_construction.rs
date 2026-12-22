//! Port of Lean v4.34.1's `Lean.Elab.Tactic.Do.Internal.VCGen.RuleConstruction` (`Lean/Elab/Tactic/Do/Internal/VCGen/RuleConstruction.lean`):
//! backward rules built from spec theorems and frame operators, with no knowledge of `VCGenM`.
//!
//! Stays compiled: `mkBackwardRuleForSplit` (over the monad-generic `SplitInfo.withAbstract` and
//! `splitWith`).

use super::spec_db::spec_theorem_instantiate;
use super::wp_app::{e_pred as wp_e_pred, inst_wp, pred, prog_ty, value};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::util::match_expr;
use crate::tactic_do::util::{
    consume_mdata, get_app_args, get_app_fn, is_app_of_arity, mk_app_n, mvar_id_bang,
    with_local_decl_d,
};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorem;
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::wp_app::{WPApp, WPAppApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::meta::basic::{AbstractMVarsResult, AbstractMVarsResultApi};
use lean_types::lean::meta::sym::apply::{BackwardRule, BackwardRuleApi};
use lean_types::lean::meta::sym::pattern::PatternApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

tactic_do_name! {
    A = "a",
    S = "s",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    PARTIAL_ORDER_REL_TRANS = "Lean.Order.PartialOrder.rel_trans",
    EPOST_CONS = "Std.Internal.Do.EPost.Cons",
    EPOST_CONS_MK = "Std.Internal.Do.EPost.Cons.mk",
    EPOST_CONS_HEAD = "Std.Internal.Do.EPost.Cons.head",
    EPOST_CONS_TAIL = "Std.Internal.Do.EPost.Cons.tail",
    EPOST_CONS_MK_LE = "Std.Internal.Do.EPost.Cons.mk_le",
    EPOST_CONS_MK_LE_TAIL = "Std.Internal.Do.EPost.Cons.mk_le_tail",
    EPOST_NIL = "Std.Internal.Do.EPost.Nil",
    EPOST_NIL_MK = "Std.Internal.Do.EPost.Nil.mk",
    EPOST_NIL_LE = "Std.Internal.Do.EPost.Nil.le",
    EPOST_IMPL = "epostImpl",
    POST = "Post",
    POST_IMPL = "postImpl",
    EPOST = "EPost",
    PRE = "Pre",
    VC = "vc",
    BOT = "Lean.Order.bot",
    WP_CONSEQUENCE_LE = "Std.Internal.Do.WP.wp_consequence_le",
    WP_ECONS_BOT_LE = "Std.Internal.Do.WP.wp_econs_bot_le",
    WP_ECONS_LE = "Std.Internal.Do.WP.wp_econs_le",
    EQ = "Eq",
    Q = "Q",
    E = "E",
    WP_LE_WP_OF_EQ = "Std.Internal.Do.wp_le_wp_of_eq",
    STD_WP_WP = "Std.Internal.Do.WP.wp",
    FRAMES_OP_WP_UPPER_ADJOINT_LE_WP = "Std.Internal.Do.WP.Frames.op_wp_upperAdjoint_le_wp",
}

/// `mkFreshExprMVar ty (userName := n)` (natural).
fn fresh_mvar(m: &mut MetaM<'_>, ty: Expr, n: &Name) -> MetaResult<Expr> {
    crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m,
        LOption::some(ty),
        lean_types::lean::metavar_context::MetavarKind::Natural,
        n.clone(),
    )
}

/// `mkAppM ``PartialOrder.rel #[a, b]`.
fn mk_rel(m: &mut MetaM<'_>, a: Expr, b: Expr) -> MetaResult<Expr> {
    calls::mk_app_m(m, PARTIAL_ORDER_REL.get(), &[a, b])
}

/// `mkBackwardRuleFromExpr e levelParams`: the backward rule of `e`.
pub fn mk_backward_rule_from_expr(
    m: &mut MetaM<'_>,
    e: &Expr,
    level_params: &List<Name>,
) -> MetaResult<BackwardRule> {
    let pattern = crate::sym::pattern::mk_pattern_from_expr(m, e, level_params, None)?;
    let result_pos = crate::sym::apply::mk_result_pos(&pattern);
    let us: Vec<lean_types::lean::level::Level> = pattern
        .level_params()
        .iter()
        .map(|n| lean_types::lean::level::Level::param(n.clone()))
        .collect();
    let e2 = crate::meta::level_params::exports::instantiate_level_params(
        e,
        level_params.clone(),
        List::from_vec(us),
    );
    let mut rp = List::nil();
    for p in result_pos.into_iter().rev() {
        rp = List::cons(Nat::small(p), rp);
    }
    Ok(BackwardRule::mk(e2, pattern, rp))
}

/// `mkBackwardRuleFromDecl declName` (`Lean.Meta.Sym.Apply`): the backward rule of a declaration.
pub fn mk_backward_rule_from_decl(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<BackwardRule> {
    let pattern = crate::sym::pattern::mk_pattern_from_decl(m, decl_name, None)?;
    let result_pos = crate::sym::apply::mk_result_pos(&pattern);
    let mut rp = List::nil();
    for p in result_pos.into_iter().rev() {
        rp = List::cons(Nat::small(p), rp);
    }
    Ok(BackwardRule::mk(
        Expr::r#const(decl_name.clone(), List::nil()),
        pattern,
        rp,
    ))
}

/// `mkPostPointwisePremise postSpec postTarget postTy ssTypes stateArgNames`: the pointwise
/// implication premise weakening a concrete `post`.
pub fn mk_post_pointwise_premise(
    m: &mut MetaM<'_>,
    post_spec: &Expr,
    post_target: &Expr,
    post_ty: &Expr,
    ss_types: &[Expr],
    state_arg_names: &[Name],
) -> MetaResult<Expr> {
    let ExprView::ForallE {
        binder_type: alpha, ..
    } = post_ty.view()
    else {
        return throw_error(
            m,
            m!(
                "expected a postcondition function, got ",
                crate::core::rt::message::indent_expr(post_ty)
            ),
        );
    };
    let alpha = alpha.clone();
    with_local_decl_d(m, A.get().clone(), alpha, |m, a| {
        let names_types: Vec<(Name, Expr)> = ss_types
            .iter()
            .enumerate()
            .map(|(i, ty)| {
                (
                    state_arg_names
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| S.get().clone()),
                    ty.clone(),
                )
            })
            .collect();
        crate::tactic_do::do_::proof_mode::revert::with_local_decls_dnd(
            m,
            &names_types,
            |m, ss2| {
                let mut rev: Vec<Expr> = ss2.iter().rev().cloned().collect();
                rev.push(a.clone());
                let lhs = crate::tactic_do::util::beta_rev(post_spec.clone(), &rev);
                let rhs = mk_app_n(Expr::app(post_target.clone(), a.clone()), &ss2);
                let rel = mk_rel(m, lhs, rhs)?;
                let mut xs = vec![a.clone()];
                xs.extend(ss2.iter().cloned());
                calls::mk_forall_fvars(m, &xs, rel)
            },
        )
    })
}

/// `forallTelescope ehTy fun xs _ => xs.drop 1 |>.mapM inferType`.
fn state_types_of(m: &mut MetaM<'_>, eh_ty: &Expr) -> MetaResult<Vec<Expr>> {
    m.forall_telescope(eh_ty.clone(), false, |m, xs, _| {
        let mut out = Vec::new();
        for x in xs.iter().skip(1) {
            out.push(m.infer_type(x.clone())?);
        }
        Ok(out)
    })
}

/// `decomposeEPostRel EPred epostSpec epostAbstract stateArgNames`: `epostSpec ⊑ epostAbstract`
/// decomposed into per-component proofs (`EPost.Cons.mk_le`, `EPost.Nil.le`), a single
/// `?epostImpl` for any other exception postcondition type.
pub fn decompose_epost_rel(
    m: &mut MetaM<'_>,
    e_pred: &Expr,
    epost_spec: &Expr,
    epost_abstract: &Expr,
    state_arg_names: &[Name],
) -> MetaResult<Expr> {
    let es = crate::meta::offset::instantiate_mvars_if_mvar_app(m, epost_spec);
    if let Some(args) = match_expr(&es, EPOST_CONS_MK.get(), 4) {
        let (eh_ty, et_ty, head, tail) = (&args[0], &args[1], &args[2], &args[3]);
        let abs_head = calls::mk_app_m(m, EPOST_CONS_HEAD.get(), &[epost_abstract.clone()])?;
        let abs_tail = calls::mk_app_m(m, EPOST_CONS_TAIL.get(), &[epost_abstract.clone()])?;
        let h_tail = decompose_epost_rel(m, et_ty, tail, &abs_tail, state_arg_names)?;
        // A schematic component of a concrete `epost` (`⦃ pre ⦄ x ⦃ post; epost₁, ⊥, … ⦄`) gets
        // the matching component of `epostAbstract` rather than a new metavariable.
        if let ExprView::Mvar { mvar_id } = head.view() {
            calls::assign(m, mvar_id, abs_head);
            return calls::mk_app_m(
                m,
                EPOST_CONS_MK_LE_TAIL.get(),
                &[tail.clone(), epost_abstract.clone(), h_tail],
            );
        }
        let ss_types = state_types_of(m, eh_ty)?;
        let head_ty = m.infer_type(head.clone())?;
        let h_head_ty =
            mk_post_pointwise_premise(m, head, &abs_head, &head_ty, &ss_types, state_arg_names)?;
        let h_head = fresh_mvar(m, h_head_ty, EPOST_IMPL.get())?;
        return calls::mk_app_m(
            m,
            EPOST_CONS_MK_LE.get(),
            &[
                head.clone(),
                tail.clone(),
                epost_abstract.clone(),
                h_head,
                h_tail,
            ],
        );
    }
    if match_expr(&es, EPOST_NIL_MK.get(), 0).is_some() {
        return calls::mk_app_m(m, EPOST_NIL_LE.get(), &[epost_abstract.clone()]);
    }
    let et = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &consume_mdata(e_pred));
    if let Some(args) = match_expr(&et, EPOST_CONS.get(), 2) {
        let (eh_ty, et_ty) = (&args[0], &args[1]);
        let spec_head = calls::mk_app_m(m, EPOST_CONS_HEAD.get(), &[epost_spec.clone()])?;
        let spec_tail = calls::mk_app_m(m, EPOST_CONS_TAIL.get(), &[epost_spec.clone()])?;
        let abs_head = calls::mk_app_m(m, EPOST_CONS_HEAD.get(), &[epost_abstract.clone()])?;
        let abs_tail = calls::mk_app_m(m, EPOST_CONS_TAIL.get(), &[epost_abstract.clone()])?;
        let head_ty = m.infer_type(spec_head.clone())?;
        let ss_types = state_types_of(m, eh_ty)?;
        let h_head_ty = mk_post_pointwise_premise(
            m,
            &spec_head,
            &abs_head,
            &head_ty,
            &ss_types,
            state_arg_names,
        )?;
        let h_head = fresh_mvar(m, h_head_ty, EPOST_IMPL.get())?;
        let h_tail = decompose_epost_rel(m, et_ty, &spec_tail, &abs_tail, state_arg_names)?;
        return calls::mk_app_m(
            m,
            EPOST_CONS_MK_LE.get(),
            &[spec_head, spec_tail, epost_abstract.clone(), h_head, h_tail],
        );
    }
    if match_expr(&et, EPOST_NIL.get(), 0).is_some() {
        return calls::mk_app_m(m, EPOST_NIL_LE.get(), &[epost_abstract.clone()]);
    }
    let h_ty = mk_rel(m, epost_spec.clone(), epost_abstract.clone())?;
    fresh_mvar(m, h_ty, EPOST_IMPL.get())
}

/// `info.args.take 7`.
fn wp_args7(info: &WPApp) -> Vec<Expr> {
    info.args().iter().take(7).cloned().collect()
}

/// `mkSpecBackwardProof pre prog postSpec epostSpec specProof EPred ss ssTypes stateArgNames`
///: the abstracted proof of the backward rule an instantiated spec theorem gives (the
/// `WP.wp_consequence_le`/`wp_econs_le`/`wp_econs_bot_le` steps through `mkAppM`).
#[allow(clippy::too_many_arguments)]
pub fn mk_spec_backward_proof(
    m: &mut MetaM<'_>,
    pre: &Expr,
    prog: &Expr,
    post_spec: &Expr,
    epost_spec: &Expr,
    spec_proof: &Expr,
    e_pred: &Expr,
    ss: &[Expr],
    ss_types: &[Expr],
    state_arg_names: &[Name],
) -> MetaResult<AbstractMVarsResult> {
    let mut post_abstract = consume_mdata(post_spec);
    let mut epost_abstract = consume_mdata(epost_spec);
    let mut spec_applied = spec_proof.clone();

    // abstract concrete `post` if it is not already abstract
    if !matches!(post_abstract.view(), ExprView::Mvar { .. }) {
        let post_ty = m.infer_type(post_spec.clone())?;
        post_abstract = fresh_mvar(m, post_ty.clone(), POST.get())?;
        let hpost_ty = mk_post_pointwise_premise(
            m,
            post_spec,
            &post_abstract,
            &post_ty,
            ss_types,
            state_arg_names,
        )?;
        let hpost = fresh_mvar(m, hpost_ty, POST_IMPL.get())?;
        let rel_ty = mk_rel(m, post_spec.clone(), post_abstract.clone())?;
        let hpost_rel = calls::mk_expected_type_hint(m, hpost, rel_ty)?;
        spec_applied = calls::mk_app_m(
            m,
            WP_CONSEQUENCE_LE.get(),
            &[
                prog.clone(),
                post_spec.clone(),
                post_abstract.clone(),
                epost_spec.clone(),
                hpost_rel,
                spec_applied,
            ],
        )?;
    }

    // abstract concrete `epost` if it is not already abstract
    if !matches!(epost_abstract.view(), ExprView::Mvar { .. }) {
        let epost_ty = m.infer_type(epost_spec.clone())?;
        epost_abstract = fresh_mvar(m, epost_ty.clone(), EPOST.get())?;
        let is_bot = lean_obj::except::try_catch(
            m,
            |m| {
                let bot = crate::meta::app_builder::exports::mk_app_opt_m(
                    m,
                    BOT.get().clone(),
                    LArray::from_vec(vec![LOption::some(epost_ty.clone()), LOption::none()]),
                )?;
                calls::is_def_eq_guarded(m, epost_spec.clone(), bot)
            },
            |_, _| Ok(false),
        )?;
        if is_bot {
            spec_applied = calls::mk_app_m(
                m,
                WP_ECONS_BOT_LE.get(),
                &[
                    prog.clone(),
                    post_abstract.clone(),
                    epost_abstract.clone(),
                    spec_applied,
                ],
            )?;
        } else {
            let hepost =
                decompose_epost_rel(m, e_pred, epost_spec, &epost_abstract, state_arg_names)?;
            spec_applied = calls::mk_app_m(
                m,
                WP_ECONS_LE.get(),
                &[
                    prog.clone(),
                    post_abstract.clone(),
                    epost_spec.clone(),
                    epost_abstract.clone(),
                    hepost,
                    spec_applied,
                ],
            )?;
        }
    }

    let pre_applied = crate::tactic_do::util::beta(pre.clone(), ss);
    spec_applied = mk_app_n(spec_applied, ss);
    // `mkAppM ``Std.Internal.Do.wp <| #[prog, postAbstract, epostAbstract] ++ ss`
    let mut wp_ty_args = vec![prog.clone(), post_abstract, epost_abstract];
    wp_ty_args.extend(ss.iter().cloned());
    let wp_ty = calls::mk_app_m(m, STD_WP_WP.get(), &wp_ty_args)?;
    let spec_applied_ty = mk_rel(m, pre_applied.clone(), wp_ty)?;
    spec_applied = calls::mk_expected_type_hint(m, spec_applied, spec_applied_ty)?;
    let pre_applied_ty = m.infer_type(pre_applied.clone())?;
    let pre_abstract = fresh_mvar(m, pre_applied_ty, PRE.get())?;
    let spec_abstract_ty = mk_rel(m, pre_abstract, pre_applied)?;
    let spec_abstract = fresh_mvar(m, spec_abstract_ty, VC.get())?;
    spec_applied = calls::mk_app_m(
        m,
        PARTIAL_ORDER_REL_TRANS.get(),
        &[spec_abstract, spec_applied],
    )?;
    crate::meta::abstract_mvars::exports::abstract_mvars(m, spec_applied, true)
}

/// `eqSpecToWp? info xs eqPrf eqType`: an instantiated equality spec normalized to
/// `wp rhs Q E ⊑ wp lhs Q E`. The value type is recovered from the goal's monad, the equation's
/// left-hand side unified with the goal's program (kept only when it unifies), leftover dictionary
/// metavariables synthesized, and the dictionary projections of the right-hand side reduced so it
/// exposes the actual operation.
pub fn eq_spec_to_wp_q(
    m: &mut MetaM<'_>,
    info: &WPApp,
    xs: &[Expr],
    eq_prf: &Expr,
    eq_type: &Expr,
) -> MetaResult<Option<(Expr, Expr)>> {
    use crate::meta::transform::Step;
    let Some(args) = match_expr(eq_type, EQ.get(), 3) else {
        return throw_error(m, m!("simp spec is not an equation: ", eq_type.clone()));
    };
    let (eq_alpha, lhs, rhs) = (args[0].clone(), args[1].clone(), args[2].clone());
    // Recover the value type `α` and confirm the equation is in the goal's monad. `α` is typed at
    // the monad's domain sort so the equation's element type stays well-formed.
    let monad = super::wp_app::m(info);
    let monad_ty = m.infer_type(monad.clone())?;
    let alpha = crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar(
        m,
        crate::data::vocab::expr::binding_domain_bang(&monad_ty),
    )?;
    let m_alpha = crate::data::vocab::expr::mk_app(monad, alpha.clone());
    if !calls::is_def_eq_guarded(m, eq_alpha, m_alpha)? {
        return Ok(None);
    }
    // Pin the schematic instance and state metavariables by unifying the equation's left-hand side
    // with the goal's concrete program (`commitWhen`: kept only when it unifies).
    let saved = crate::meta::imports::save_state(m)?;
    match calls::is_def_eq_guarded(m, lhs.clone(), super::wp_app::prog(info)) {
        Ok(true) => {}
        Ok(false) => crate::meta::basic_state::saved_state_restore(m, &saved)?,
        Err(e) => {
            crate::meta::basic_state::saved_state_restore(m, &saved)?;
            return Err(e);
        }
    }
    // Synthesize leftover dictionary metavariables (e.g. for an abstract-monad lift equation,
    // whose left-hand side does not unify with a concrete program).
    for x in xs {
        let ExprView::Mvar { mvar_id } = x.view() else {
            continue;
        };
        let mvar_id = mvar_id.clone();
        if crate::meta::tactic_util::is_assigned(m, &mvar_id) {
            continue;
        }
        let saved = crate::meta::imports::save_state(m)?;
        let _ = lean_obj::except::try_catch(
            m,
            |m| {
                let ty = m.infer_type(x.clone())?;
                let inst = calls::synth_instance(m, ty)?;
                crate::meta::imports::mvar_id_assign(m, mvar_id.clone(), inst)
            },
            |m, _| {
                // `try … catch _ => pure ()`
                crate::meta::basic_state::saved_state_restore(m, &saved)
            },
        )?;
    }
    // Reduce dictionary projections to expose the actual operation `vcgen` continues on.
    let mut pre = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<Step> {
        if matches!(e.view(), ExprView::Proj { .. }) {
            let r = m.with_transparency(
                lean_types::init::meta_types::TransparencyMode::Default,
                |m| crate::meta::whnf::reduce_proj_q(m, e),
            )?;
            if let Some(r) = r {
                return Ok(Step::Done(r));
            }
        }
        Ok(Step::Continue(None))
    };
    let rhs = crate::meta::transform::transform(
        m,
        &rhs,
        &mut pre,
        &mut crate::meta::transform::meta_done,
        false,
        false,
    )?;
    // `post`/`epost` are schematic metavariables (their VCs collapse downstream).
    let arrow = crate::env::core_m_ops::mk_arrow(m.inner_mut(), alpha, pred(info))?;
    let post = fresh_mvar(m, arrow, Q.get())?;
    let epost = fresh_mvar(m, wp_e_pred(info), E.get())?;
    // Cast to the reduced right-hand side so the resulting `wp` rewrites onto the exposed operation.
    let eq_ty = calls::mk_eq(m, lhs, rhs)?;
    let eq_prf = calls::mk_expected_type_hint(m, eq_prf.clone(), eq_ty)?;
    let mut args: Vec<LOption<Expr>> = wp_args7(info).into_iter().map(LOption::some).collect();
    args.extend([
        LOption::none(),
        LOption::none(),
        LOption::some(eq_prf),
        LOption::some(post),
        LOption::some(epost),
    ]);
    let spec_proof = crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        WP_LE_WP_OF_EQ.get().clone(),
        LArray::from_vec(args),
    )?;
    let ty = m.infer_type(spec_proof.clone())?;
    let ty = m.instantiate_mvars(ty);
    Ok(Some((spec_proof, ty)))
}

/// `tryMkBackwardRuleFromSpec specThm info stateArgNames`: the backward rule of a spec theorem at
/// the goal's `wp` application, `none` when its lattice or `WP` instance does not fit.
pub fn try_mk_backward_rule_from_spec(
    m: &mut MetaM<'_>,
    spec_thm: &InternalSpecAttrSpecTheorem,
    info: &WPApp,
    state_arg_names: &[Name],
) -> MetaResult<Option<BackwardRule>> {
    let (xs, _bs, spec_proof, spec_type) = spec_theorem_instantiate(m, spec_thm)?;
    let (spec_proof, spec_type) = if is_app_of_arity(&spec_type, EQ.get(), 3) {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        match eq_spec_to_wp_q(m, info, &xs, &spec_proof, &spec_type)? {
            Some(r) => r,
            None => return Ok(None),
        }
    } else {
        (spec_proof, spec_type)
    };
    let Some(rel) = match_expr(&spec_type, PARTIAL_ORDER_REL.get(), 4) else {
        return throw_error(
            m,
            m!(
                "target not a partial order ⊑ application ",
                spec_type.clone()
            ),
        );
    };
    let (pred2, pre, rhs) = (rel[0].clone(), rel[2].clone(), rel[3].clone());
    if !calls::is_def_eq_guarded(m, pred(info), pred2)? {
        return Ok(None);
    }
    let Some(wp) = match_expr(&rhs, STD_WP_WP.get(), 10) else {
        return throw_error(m, m!("target not a wp application ", rhs.clone()));
    };
    let (inst_wp2, prog, post_spec, epost_spec) =
        (wp[6].clone(), wp[7].clone(), wp[8].clone(), wp[9].clone());
    if !calls::is_def_eq_guarded(m, inst_wp(info), inst_wp2)? {
        return Ok(None);
    }
    let mut ss = Vec::new();
    let mut ss_types = Vec::new();
    for (i, a) in info.excess_args().iter().enumerate() {
        let ty = m.infer_type(a.clone())?;
        ss_types.push(ty.clone());
        let n = state_arg_names
            .get(i)
            .cloned()
            .unwrap_or_else(|| S.get().clone());
        ss.push(fresh_mvar(m, ty, &n)?);
    }
    let res = mk_spec_backward_proof(
        m,
        &pre,
        &prog,
        &post_spec,
        &epost_spec,
        &spec_proof,
        &wp_e_pred(info),
        &ss,
        &ss_types,
        state_arg_names,
    )?;
    Ok(Some(mk_backward_rule_from_expr(
        m,
        res.expr(),
        &List::from_vec(res.param_names().iter().cloned().collect()),
    )?))
}

/// `hoistFrameVar rule`: the frame variable moved to the front of a frame rule's subgoals. The
/// frame is the sole subgoal another subgoal (the pre-VC and the `WP.Frames` condition) depends
/// on, so applying the rule surfaces it first, ready to be assigned the inferred frame.
pub fn hoist_frame_var(m: &mut MetaM<'_>, rule: &BackwardRule) -> MetaResult<BackwardRule> {
    use lean_types::lean::expr::FVarId;
    use lean_types::lean::meta::sym::pattern::PatternApi as _;
    let p = rule.pattern();
    let var_types: Vec<Expr> = p.var_types().iter().cloned().collect();
    let hoist = crate::tactic_do::util::make_name("_frame_hoist");
    let aux: Vec<Expr> = (0..var_types.len())
        .map(|i| Expr::fvar(FVarId::mk(Name::num(hoist.clone(), Nat::small(i)))))
        .collect();
    let result_pos: Vec<usize> = rule
        .result_pos()
        .iter()
        .map(|n| n.to_small().unwrap_or(usize::MAX))
        .collect();
    let depends_on = |i: usize| -> bool {
        result_pos.iter().any(|&j| {
            j != i
                && var_types.get(j).is_some_and(|t| {
                    let t = calls::instantiate_rev_range(t, 0, j, &aux);
                    match aux.get(i).map(|a| a.view()) {
                        Some(ExprView::Fvar { fvar_id }) => {
                            crate::data::vocab::expr2::contains_fvar(&t, fvar_id)
                        }
                        _ => false,
                    }
                })
        })
    };
    let Some(f_idx) = result_pos.iter().copied().find(|&i| depends_on(i)) else {
        return throw_error(
            m,
            m!("frame: could not locate the frame variable in the frame rule"),
        );
    };
    let mut new_pos = vec![Nat::small(f_idx)];
    new_pos.extend(
        result_pos
            .iter()
            .filter(|&&j| j != f_idx)
            .map(|&j| Nat::small(j)),
    );
    Ok(rule.clone().with_result_pos(List::from_vec(new_pos)))
}

/// `mkFrameBackwardRule op info`: the `F`-abstract upper-adjoint frame rule for the frame operator
/// `op`, from the frame spec `WP.Frames.op_wp_upperAdjoint_le_wp` with the monad and the operator
/// pinned (`tryMkBackwardRuleFromSpec` turns the frame, program and postconditions into rule
/// parameters), its subgoals led by the frame (`hoistFrameVar`).
pub fn mk_frame_backward_rule(
    m: &mut MetaM<'_>,
    op: &Expr,
    info: &WPApp,
) -> MetaResult<BackwardRule> {
    use lean_types::lean::core_m::ContextApi as _;
    let mut xs_opt: Vec<LOption<Expr>> = wp_args7(info).into_iter().map(LOption::some).collect();
    xs_opt.extend([LOption::none(), LOption::some(op.clone()), LOption::none()]);
    let spec_proof = crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        FRAMES_OP_WP_UPPER_ADJOINT_LE_WP.get().clone(),
        LArray::from_vec(xs_opt),
    )?;
    // `mkSpecTheoremFromStx (← getRef) specProof` (the default priority).
    let r = m.inner().ctx().r#ref().clone();
    let Some(spec_thm) = crate::tactic_do::do_::attr::mk_spec_theorem_from_stx(
        m,
        &r,
        &spec_proof,
        &Nat::small(1000),
    )?
    else {
        return throw_error(
            m,
            m!(
                "frame: could not build the upper-adjoint frame spec for operator",
                crate::core::rt::message::indent_expr(op)
            ),
        );
    };
    let Some(rule) = try_mk_backward_rule_from_spec(m, &spec_thm, info, &[])? else {
        return throw_error(
            m,
            m!(
                "frame: could not build the frame rule for operator",
                crate::core::rt::message::indent_expr(op)
            ),
        );
    };
    hoist_frame_var(m, &rule)
}

tactic_do_name! {
    S_SPLIT = "s",
    POST_SPLIT = "Post",
    EPOST_SPLIT = "EPost",
    PRE_SPLIT = "Pre",
    H_SPLIT = "h",
    X_SPLIT = "x",
    CONGR_ARG = "congrArg",
}

/// `mkBackwardRuleForSplit splitInfo info`: a reusable backward rule splitting an `ite`, `dite`
/// or matcher program. `SplitInfo.withAbstract` introduces abstract fvars for the split's
/// components, `SplitInfo.splitWith` builds the splitting proof, and each alternative's hypothesis
/// type is found by `rwIfOrMatcher` inside the splitter telescope.
pub fn mk_backward_rule_for_split(
    m: &mut MetaM<'_>,
    split_info: &lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
    info: &WPApp,
) -> MetaResult<BackwardRule> {
    // The split value type is the goal's, so reuse the goal's program type and `WP` instance.
    let a = value(info);
    let ma = prog_ty(info);
    let prf = crate::tactic_do::do_::vc_gen::split::with_abstract(
        m,
        split_info,
        &ma,
        |m, abstract_info, split_fvars| {
            split_rule_body(
                m,
                split_info,
                info,
                &a,
                &ma,
                &abstract_info,
                &LArray::from_vec(split_fvars),
            )
        },
    )?;
    let prf = m.instantiate_mvars(prf);
    let res = crate::meta::abstract_mvars::abstract_mvars(m, prf, true)?;
    let names: Vec<Name> = res.param_names().iter().cloned().collect();
    mk_backward_rule_from_expr(m, res.expr(), &List::from_vec(names))
}

/// `mkBackwardRuleForSplit`'s `withAbstract` continuation: the splitting proof over the abstract
/// split, abstracted over the split's fvars, the excess state arguments, `Post`, `EPosts`, `Pre`
/// and the alternatives' hypotheses.
fn split_rule_body(
    m: &mut MetaM<'_>,
    split_info: &lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
    info: &WPApp,
    a: &Expr,
    ma: &Expr,
    abstract_info: &lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
    split_fvars: &LArray<Expr>,
) -> MetaResult<Expr> {
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfoView;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
    // Eta-reduce matcher alts for the backward rule pattern to avoid expensive higher-order
    // unification (`withAbstract` eta-expands them for `splitWith`).
    let abstract_prog = match abstract_info.view() {
        SplitInfoView::Ite { e } | SplitInfoView::Dite { e } => e.clone(),
        SplitInfoView::Matcher { matcher_app } => {
            let alts: Vec<Expr> = matcher_app
                .alts()
                .iter()
                .map(|x| crate::data::vocab::expr3::eta(x.clone()))
                .collect();
            crate::meta_match::match_::matcher_app::basic::exports::to_expr(
                matcher_app.clone().with_alts(LArray::from_vec(alts)),
            )
        }
        _ => unreachable!(),
    };
    let mut excess: Vec<(Name, Expr)> = Vec::new();
    for arg in info.excess_args().iter() {
        let ty = m.infer_type(arg.clone())?;
        excess.push((S_SPLIT.get().clone(), ty));
    }
    crate::tactic_do::do_::proof_mode::revert::with_local_decls_dnd(m, &excess, |m, ss| {
        let post_ty = crate::env::core_m_ops::mk_arrow(m.inner_mut(), a.clone(), pred(info))?;
        with_local_decl_d(m, POST_SPLIT.get().clone(), post_ty, |m, post| {
            with_local_decl_d(
                m,
                EPOST_SPLIT.get().clone(),
                wp_e_pred(info),
                |m, eposts| {
                    let mk_wp = |prog: &Expr| -> Expr {
                        let mut args: Vec<Expr> = info.args().iter().take(7).cloned().collect();
                        args.push(prog.clone());
                        args.push(post.clone());
                        args.push(eposts.clone());
                        mk_app_n(mk_app_n(info.head().clone(), &args), &ss)
                    };
                    let pred2 = m.infer_type(mk_wp(&abstract_prog))?;
                    with_local_decl_d(m, PRE_SPLIT.get().clone(), pred2, |m, pre| {
                        let sample_goal = mk_rel(m, pre.clone(), mk_wp(&abstract_prog))?;
                        let rel_args = get_app_args(&sample_goal);
                        let rel_head = mk_app_n(get_app_fn(&sample_goal).clone(), &rel_args[0..3]);
                        let mk_goal = |prog: &Expr| Expr::app(rel_head.clone(), mk_wp(prog));
                        // Synthetic opaque mvars, so that `rwIfOrMatcher`'s `assumption` cannot assign
                        // the subgoal metavariables.
                        let alt_count =
                            crate::tactic_do::do_::vc_gen::split::alt_infos(split_info).len();
                        let mut subgoals: Vec<Expr> = Vec::with_capacity(alt_count);
                        for _ in 0..alt_count {
                            subgoals.push(calls::mk_fresh_expr_synthetic_opaque_mvar(
                                m,
                                Expr::sort(lean_types::lean::level::Level::zero()),
                                Name::anonymous(),
                            )?);
                        }
                        let named_subgoals: Vec<(Name, Expr)> = subgoals
                            .iter()
                            .enumerate()
                            .map(|(i, mv)| {
                                (
                                    calls::name_append_index_after(H_SPLIT.get(), i + 1),
                                    mv.clone(),
                                )
                            })
                            .collect();
                        crate::tactic_do::do_::proof_mode::revert::with_local_decls_dnd(
                            m,
                            &named_subgoals,
                            |m, subgoal_hyps| {
                                let (subgoals2, hyps2, rel_head2, ma2) = (
                                    subgoals.clone(),
                                    subgoal_hyps.clone(),
                                    rel_head.clone(),
                                    ma.clone(),
                                );
                                let (info2, post2, eposts2, ss2) =
                                    (info.clone(), post.clone(), eposts.clone(), ss.clone());
                                let on_alt = lean_obj::closure::Closure::from_monadic_fn_local::<
                                    lean_types::monad::MetaFamily,
                                >(
                                    4,
                                    move |m, args| {
                                        let mut it = args.into_iter();
                                        let _name = it.next();
                                        let body_type =
                                            Expr::from_obj(it.next().expect("bodyType"));
                                        let idx = Nat::from_obj(it.next().expect("idx"));
                                        let alt_fvars =
                                    lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars::from_obj(
                                        it.next().expect("altFVars"),
                                    );
                                        let mk_wp = |prog: &Expr| -> Expr {
                                            let mut args: Vec<Expr> =
                                                info2.args().iter().take(7).cloned().collect();
                                            args.push(prog.clone());
                                            args.push(post2.clone());
                                            args.push(eposts2.clone());
                                            mk_app_n(mk_app_n(info2.head().clone(), &args), &ss2)
                                        };
                                        let mk_goal =
                                            |prog: &Expr| Expr::app(rel_head2.clone(), mk_wp(prog));
                                        split_alt(
                                            m, &body_type, &idx, alt_fvars, &subgoals2, &hyps2,
                                            &ma2, &mk_goal,
                                        )
                                        .map(Value::into_obj)
                                        .map_err(Value::into_obj)
                                    },
                                );
                                let on_alt = on_alt.into_obj();
                                let prf = crate::tactic_do::do_::vc_gen::split::split_with(
                                    m,
                                    &abstract_info,
                                    &mk_goal(&abstract_prog),
                                    &|m, name, ty, idx, fvars| {
                                        lean_obj::closure::Closure::cast_ref(&on_alt)
                                            .call(
                                                m,
                                                vec![
                                                    name.into_obj(),
                                                    ty.into_obj(),
                                                    Nat::small(idx).into_obj(),
                                                    fvars.into_obj(),
                                                ],
                                            )
                                            .map(Expr::from_obj)
                                            .map_err(
                                                lean_types::lean::exception::Exception::from_obj,
                                            )
                                    },
                                    true,
                                )?;
                                let prf = m.instantiate_mvars(prf);
                                let mut xs: Vec<Expr> = split_fvars.iter().cloned().collect();
                                xs.extend(ss.iter().cloned());
                                xs.push(post.clone());
                                xs.push(eposts.clone());
                                xs.push(pre.clone());
                                xs.extend(subgoal_hyps.iter().cloned());
                                calls::mk_lambda_fvars(m, &xs, prf)
                            },
                        )
                    })
                },
            )
        })
    })
}

/// `mkBackwardRuleForSplit`'s `onAlt`: the alternative's goal rewritten by `rwIfOrMatcher`, its
/// subgoal assigned the rewritten goal over the alternative's fields, and the proof by `Eq.mpr`
/// from the alternative's hypothesis.
#[allow(clippy::too_many_arguments)]
fn split_alt(
    m: &mut MetaM<'_>,
    body_type: &Expr,
    idx: &Nat,
    alt_fvars: lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
    subgoals: &[Expr],
    subgoal_hyps: &[Expr],
    ma: &Expr,
    mk_goal: &dyn Fn(&Expr) -> Expr,
) -> MetaResult<Expr> {
    use lean_types::lean::meta::tactic::simp::types::ResultApi as SimpResultApi;
    // The program from `bodyType` (the substituted alt goal type): for matchers the discriminant is
    // replaced by the constructor pattern, which `rwMatcher` needs.
    let arg3 = crate::data::vocab::expr_odb::more_entries::get_arg_bang(
        body_type,
        &Nat::small(3),
        &crate::data::vocab::expr::get_app_num_args(body_type),
    );
    let prog = crate::data::vocab::expr_odb::more_entries::get_arg_bang(
        &arg3,
        &Nat::small(7),
        &crate::data::vocab::expr::get_app_num_args(&arg3),
    );
    let res = crate::tactic_do::do_::vc_gen::split::rw_if_or_matcher(m, idx, &prog)?;
    let Some(proof) = res.proof_q().get().cloned() else {
        // `{idx}`: `ToFormat Nat`, the decimal text.
        let idx_text = crate::core::rt::message::of_text(
            slean_init::core_data::init::data::repr::nat_repr_fast(idx.clone()).as_str(),
        );
        return throw_error(
            m,
            m!(
                "mkBackwardRuleForSplit: rwIfOrMatcher failed for alt ",
                idx_text
            ),
        );
    };
    let alt_params: Vec<Expr> =
        crate::meta_match::match_::matcher_app::transform::exports::all(alt_fvars)
            .iter()
            .cloned()
            .collect();
    let i = idx.to_small().unwrap_or(usize::MAX);
    let subgoal = subgoals
        .get(i)
        .cloned()
        .unwrap_or_else(|| lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)));
    let goal_ty = calls::mk_forall_fvars(m, &alt_params, mk_goal(res.expr()))?;
    calls::assign(m, &mvar_id_bang(&subgoal), goal_ty);
    let context = with_local_decl_d(m, X_SPLIT.get().clone(), ma.clone(), |m, x| {
        let g = mk_goal(&x);
        calls::mk_lambda_fvars(m, &[x], g)
    })?;
    let eq_proof = calls::mk_app_m(m, CONGR_ARG.get(), &[context, proof])?;
    let hyp = subgoal_hyps
        .get(i)
        .cloned()
        .unwrap_or_else(|| lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)));
    crate::meta::app_builder::mk_eq_mpr(m, eq_proof, mk_app_n(hyp, &alt_params))
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.mkBackwardRuleForSplit", boxed)]
    pub fn mk_backward_rule_for_split(
        m: &mut MetaM<'_>,
        split_info: lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
        info: WPApp,
    ) -> MetaResult<BackwardRule> {
        crate::tactic_do::util::init();
        super::mk_backward_rule_for_split(m, &split_info, &info)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.RuleConstruction.0.Lean.Elab.Tactic.Do.Internal.VCGen.mkPostPointwisePremise",
        boxed
    )]
    pub fn mk_post_pointwise_premise(
        m: &mut MetaM<'_>,
        post_spec: Expr,
        post_target: Expr,
        post_ty: Expr,
        ss_types: LArray<Expr>,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<Expr> {
        let ss_types: Vec<Expr> = ss_types.iter().cloned().collect();
        let names: Vec<Name> = state_arg_names.iter().cloned().collect();
        super::mk_post_pointwise_premise(m, &post_spec, &post_target, &post_ty, &ss_types, &names)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.RuleConstruction.0.Lean.Elab.Tactic.Do.Internal.VCGen.decomposeEPostRel",
        boxed
    )]
    pub fn decompose_epost_rel(
        m: &mut MetaM<'_>,
        e_pred: &Expr,
        epost_spec: Expr,
        epost_abstract: Expr,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<Expr> {
        let names: Vec<Name> = state_arg_names.iter().cloned().collect();
        super::decompose_epost_rel(m, e_pred, &epost_spec, &epost_abstract, &names)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.RuleConstruction.0.Lean.Elab.Tactic.Do.Internal.VCGen.mkSpecBackwardProof",
        boxed
    )]
    pub fn mk_spec_backward_proof(
        m: &mut MetaM<'_>,
        pre: Expr,
        prog: Expr,
        post_spec: Expr,
        epost_spec: Expr,
        spec_proof: Expr,
        e_pred: &Expr,
        ss: LArray<Expr>,
        ss_types: LArray<Expr>,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<AbstractMVarsResult> {
        let ss: Vec<Expr> = ss.iter().cloned().collect();
        let ss_types: Vec<Expr> = ss_types.iter().cloned().collect();
        let names: Vec<Name> = state_arg_names.iter().cloned().collect();
        super::mk_spec_backward_proof(
            m,
            &pre,
            &prog,
            &post_spec,
            &epost_spec,
            &spec_proof,
            e_pred,
            &ss,
            &ss_types,
            &names,
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.RuleConstruction.0.Lean.Elab.Tactic.Do.Internal.VCGen.eqSpecToWp?",
        boxed
    )]
    pub fn eq_spec_to_wp_q(
        m: &mut MetaM<'_>,
        info: &WPApp,
        xs: &LArray<Expr>,
        eq_prf: Expr,
        eq_type: Expr,
    ) -> MetaResult<LOption<lean_types::Prod<Expr, Expr>>> {
        let xs: Vec<Expr> = xs.iter().cloned().collect();
        Ok(LOption::from_option(
            super::eq_spec_to_wp_q(m, info, &xs, &eq_prf, &eq_type)?
                .map(|(a, b)| lean_types::Prod::new(a, b)),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.tryMkBackwardRuleFromSpec", boxed)]
    pub fn try_mk_backward_rule_from_spec(
        m: &mut MetaM<'_>,
        spec_thm: InternalSpecAttrSpecTheorem,
        info: &WPApp,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<LOption<BackwardRule>> {
        crate::tactic_do::util::init();
        let names: Vec<Name> = state_arg_names.iter().cloned().collect();
        Ok(LOption::from_option(super::try_mk_backward_rule_from_spec(
            m, &spec_thm, info, &names,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.RuleConstruction.0.Lean.Elab.Tactic.Do.Internal.VCGen.hoistFrameVar",
        boxed
    )]
    pub fn hoist_frame_var(m: &mut MetaM<'_>, rule: BackwardRule) -> MetaResult<BackwardRule> {
        super::hoist_frame_var(m, &rule)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.mkFrameBackwardRule", boxed)]
    pub fn mk_frame_backward_rule(
        m: &mut MetaM<'_>,
        op: Expr,
        info: &WPApp,
    ) -> MetaResult<BackwardRule> {
        super::mk_frame_backward_rule(m, &op, info)
    }
}
