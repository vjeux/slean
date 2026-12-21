//! `Lean.Elab.Tactic.VCGen.RuleConstruction` (`Lean/Elab/Tactic/VCGen/RuleConstruction.lean`):
//! backward rules built from spec theorems and frame operators, with no knowledge of `VCGenM`.
//!
//! Stays compiled: `mkBackwardRuleForSplit` (over the monad-generic `SplitInfo.withAbstract` and
//! `splitWith`).

use super::excess_args_frame as eaf;
use super::spec_db::spec_theorem_instantiate;
use super::util::synth_instance_opt_q;
use super::wp_app::{eposts as wp_eposts, inst_wp, pred, prog_ty, strip_args_n, value};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::util::{
    consume_mdata, get_app_args, get_app_fn, is_app_of, is_app_of_arity, mk_app_n, mvar_id_bang,
    with_local_decl_d,
};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem;
use lean_types::lean::elab::tactic::vc_gen::frame_proc::{
    FrameBackwardRule, FrameBackwardRuleApi, FrameProc, FrameProcApi,
};
use lean_types::lean::elab::tactic::vc_gen::wp_app::{WPApp, WPAppApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView};
use lean_types::lean::meta::basic::{AbstractMVarsResult, AbstractMVarsResultApi};
use lean_types::lean::meta::sym::apply::{BackwardRule, BackwardRuleApi};
use lean_types::lean::meta::sym::pattern::PatternApi;
use lean_types::lean::proj_fns::ProjectionFunctionInfoApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

tactic_do_name! {
    A = "a",
    S = "s",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    PARTIAL_ORDER_REL_TRANS = "Lean.Order.PartialOrder.rel_trans",
    PARTIAL_ORDER_REL_REFL = "Lean.Order.PartialOrder.rel_refl",
    PROD_MK = "Prod.mk",
    PROD = "Prod",
    PROD_FST = "Prod.fst",
    PROD_SND = "Prod.snd",
    PROD_MK_LE = "Lean.Order.Prod.mk_le",
    PROD_MK_LE_SND = "Lean.Order.Prod.mk_le_snd",
    PUNIT = "PUnit",
    UNIT_UNIT_LE = "Lean.Order.Unit.unit_le",
    TO_ESTACK = "Std.WP.ToEStack",
    TO_ESTACK_TO_ESTACK = "Std.WP.ToEStack.toEStack",
    TO_ESTACK_LE_OF_TO_ESTACK_LE = "Std.WP.ToEStack.le_of_toEStack_le",
    EPOSTS_IMPL = "epostsImpl",
    POST = "Post",
    POST_IMPL = "postImpl",
    EPOSTS = "EPosts",
    PRE = "Pre",
    VC = "vc",
    BOT = "Lean.Order.bot",
    WP_MONOTONE_POST_LE = "Std.WP.WP.wp_mono_post_le",
    WP_MONOTONE_BOT_LE = "Std.WP.WP.wp_mono_bot_le",
    WP_MONOTONE_EPOST_LE = "Std.WP.WP.wp_mono_epost_le",
    COMPLETE_LATTICE = "Lean.Order.CompleteLattice",
    EQ = "Eq",
    Q = "Q",
    E = "E",
    WP_LE_WP_OF_EQ = "Std.WP.wp_le_wp_of_eq",
    STD_WP_WP = "Std.WP.WP.wp",
    MEET = "Lean.Order.meet",
    LE_MEET = "Lean.Order.le_meet",
    MEET_OP_WP_UPPER_ADJOINT_LE_WP = "Std.WP.meet_op_wp_upperAdjoint_le_wp",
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
    mk_backward_rule_from_decl_num(m, decl_name, None)
}

/// `mkBackwardRuleFromDecl declName num?`: the backward rule of a declaration, its first `num?`
/// premises abstracted when given (all of them otherwise).
pub fn mk_backward_rule_from_decl_num(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    num: Option<usize>,
) -> MetaResult<BackwardRule> {
    let pattern = crate::sym::pattern::mk_pattern_from_decl(m, decl_name, num)?;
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

/// `reduceProjOfCtor e`: a projection of a constructor application reduced.
pub fn reduce_proj_of_ctor(m: &mut MetaM<'_>, e: &Expr) -> MetaResult<Expr> {
    let ExprView::Const { decl_name: fn_, .. } = get_app_fn(e).view() else {
        return Ok(e.clone());
    };
    let info = crate::core::proj_fns::get_projection_fn_info_q(m.env(), fn_.clone());
    let Some(info) = info.get() else {
        return Ok(e.clone());
    };
    let args = get_app_args(e);
    let np = info.num_params().to_small().unwrap_or(usize::MAX);
    let Some(s) = args.get(np) else {
        return Ok(e.clone());
    };
    let f = crate::meta::whnf::exports::project_core_q(m, consume_mdata(s), info.i())?;
    let Some(f) = f.get().cloned() else {
        return Ok(e.clone());
    };
    Ok(calls::head_beta(mk_app_n(f, &args[np + 1..])))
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

/// `decomposeProdRel EPosts epostsSpec epostsAbstract stateArgNames`: `epostsSpec ⊑
/// epostsAbstract` decomposed into per-component proofs.
pub fn decompose_prod_rel(
    m: &mut MetaM<'_>,
    eposts_ty: &Expr,
    eposts_spec: &Expr,
    eposts_abstract: &Expr,
    state_arg_names: &[Name],
) -> MetaResult<Expr> {
    let es = crate::meta::offset::instantiate_mvars_if_mvar_app(m, eposts_spec);
    if let Some(args) = match_expr(&es, PROD_MK.get(), 4) {
        let (eh_ty, et_ty, head, tail) = (&args[0], &args[1], &args[2], &args[3]);
        let abs_head = calls::mk_app_m(m, PROD_FST.get(), &[eposts_abstract.clone()])?;
        let abs_tail = calls::mk_app_m(m, PROD_SND.get(), &[eposts_abstract.clone()])?;
        let h_tail = decompose_prod_rel(m, et_ty, tail, &abs_tail, state_arg_names)?;
        let head = reduce_proj_of_ctor(m, head)?;
        if let ExprView::Mvar { mvar_id } = head.view() {
            calls::assign(m, mvar_id, abs_head);
            return calls::mk_app_m(
                m,
                PROD_MK_LE_SND.get(),
                &[tail.clone(), eposts_abstract.clone(), h_tail],
            );
        }
        let ss_types = state_types_of(m, eh_ty)?;
        let head_ty = m.infer_type(head.clone())?;
        let h_head_ty =
            mk_post_pointwise_premise(m, &head, &abs_head, &head_ty, &ss_types, state_arg_names)?;
        let h_head = fresh_mvar(m, h_head_ty, EPOSTS_IMPL.get())?;
        return calls::mk_app_m(
            m,
            PROD_MK_LE.get(),
            &[head, tail.clone(), eposts_abstract.clone(), h_head, h_tail],
        );
    }
    let eposts_ty = consume_mdata(eposts_ty);
    let et = crate::meta::offset::instantiate_mvars_if_mvar_app(m, &eposts_ty);
    if let Some(args) = match_expr(&et, PROD.get(), 2) {
        let (eh_ty, et_ty) = (&args[0], &args[1]);
        let spec_head = calls::mk_app_m(m, PROD_FST.get(), &[eposts_spec.clone()])?;
        let spec_tail = calls::mk_app_m(m, PROD_SND.get(), &[eposts_spec.clone()])?;
        let abs_head = calls::mk_app_m(m, PROD_FST.get(), &[eposts_abstract.clone()])?;
        let abs_tail = calls::mk_app_m(m, PROD_SND.get(), &[eposts_abstract.clone()])?;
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
        let h_head = fresh_mvar(m, h_head_ty, EPOSTS_IMPL.get())?;
        let h_tail = decompose_prod_rel(m, et_ty, &spec_tail, &abs_tail, state_arg_names)?;
        return calls::mk_app_m(
            m,
            PROD_MK_LE.get(),
            &[
                spec_head,
                spec_tail,
                eposts_abstract.clone(),
                h_head,
                h_tail,
            ],
        );
    }
    let eposts_r = m.whnf_r(eposts_ty.clone())?;
    if crate::tactic_do::util::is_const_of(&eposts_r, PUNIT.get()) {
        return calls::mk_app_m(m, UNIT_UNIT_LE.get(), &[eposts_abstract.clone()]);
    }
    if matches!(eposts_r.view(), ExprView::ForallE { .. }) {
        let ss_types = state_types_of(m, &eposts_r)?;
        let h_ty = mk_post_pointwise_premise(
            m,
            eposts_spec,
            eposts_abstract,
            &eposts_r,
            &ss_types,
            state_arg_names,
        )?;
        let h = fresh_mvar(m, h_ty, EPOSTS_IMPL.get())?;
        let rel = mk_rel(m, eposts_spec.clone(), eposts_abstract.clone())?;
        return calls::mk_expected_type_hint(m, h, rel);
    }
    if let Some((args, inst)) =
        synth_instance_opt_q(m, TO_ESTACK.get(), &[Some(eposts_ty.clone())])?
    {
        let mut args = args;
        args.push(inst);
        let some_args: Vec<LOption<Expr>> = args.iter().cloned().map(LOption::some).collect();
        let to_estack = crate::meta::app_builder::exports::mk_app_opt_m(
            m,
            TO_ESTACK_TO_ESTACK.get().clone(),
            LArray::from_vec(some_args.clone()),
        )?;
        let stack_spec = Expr::app(to_estack.clone(), eposts_spec.clone());
        let stack_abstract = Expr::app(to_estack, eposts_abstract.clone());
        let unfolded = crate::meta::whnf::exports::unfold_proj_inst_q(m, stack_spec.clone())?
            .get()
            .cloned()
            .unwrap_or(stack_spec);
        let h = decompose_prod_rel(
            m,
            &args.get(1).cloned().unwrap_or_else(calls::default_expr),
            &unfolded,
            &stack_abstract,
            state_arg_names,
        )?;
        let mut all = some_args;
        all.push(LOption::some(eposts_spec.clone()));
        all.push(LOption::some(eposts_abstract.clone()));
        all.push(LOption::some(h));
        return m.with_transparency(
            lean_types::init::meta_types::TransparencyMode::Default,
            |m| {
                crate::meta::app_builder::exports::mk_app_opt_m(
                    m,
                    TO_ESTACK_LE_OF_TO_ESTACK_LE.get().clone(),
                    LArray::from_vec(all),
                )
            },
        );
    }
    let h_ty = mk_rel(m, eposts_spec.clone(), eposts_abstract.clone())?;
    fresh_mvar(m, h_ty, EPOSTS_IMPL.get())
}

/// `info.args.take 7`.
fn wp_args7(info: &WPApp) -> Vec<Expr> {
    info.args().iter().take(7).cloned().collect()
}

/// `mkSpecBackwardProof info pre prog postSpec epostsSpec specProof ss ssTypes stateArgNames`:
/// the abstracted proof of the backward rule an instantiated spec theorem gives.
#[allow(clippy::too_many_arguments)]
pub fn mk_spec_backward_proof(
    m: &mut MetaM<'_>,
    info: &WPApp,
    pre: &Expr,
    prog: &Expr,
    post_spec: &Expr,
    eposts_spec: &Expr,
    spec_proof: &Expr,
    ss: &[Expr],
    ss_types: &[Expr],
    state_arg_names: &[Name],
) -> MetaResult<AbstractMVarsResult> {
    let wp_args = wp_args7(info);
    let levels = crate::tactic_do::util::const_levels(info.head());
    let wp_lemma = |n: &Name| mk_app_n(Expr::r#const(n.clone(), levels.clone()), &wp_args);
    let mut post_abstract = consume_mdata(post_spec);
    let mut eposts_abstract = consume_mdata(eposts_spec);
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
        spec_applied = mk_app_n(
            wp_lemma(WP_MONOTONE_POST_LE.get()),
            &[
                prog.clone(),
                post_spec.clone(),
                post_abstract.clone(),
                eposts_spec.clone(),
                hpost_rel,
                pre.clone(),
                spec_applied,
            ],
        );
    }

    // abstract concrete `eposts` if it is not already abstract
    if !matches!(eposts_abstract.view(), ExprView::Mvar { .. }) {
        let eposts_ty = m.infer_type(eposts_spec.clone())?;
        eposts_abstract = fresh_mvar(m, eposts_ty.clone(), EPOSTS.get())?;
        let is_bot = m.with_new_mctx_depth(false, |m| {
            lean_obj::except::try_catch(
                m,
                |m| {
                    let bot = crate::meta::app_builder::exports::mk_app_opt_m(
                        m,
                        BOT.get().clone(),
                        LArray::from_vec(vec![LOption::some(eposts_ty.clone()), LOption::none()]),
                    )?;
                    calls::is_def_eq_guarded(m, eposts_spec.clone(), bot)
                },
                |_, _| Ok(false),
            )
        })?;
        if is_bot {
            // Lean v4.38: `wp_mono_bot_le` takes a `CompleteLattice EPosts` in place of its `PartialOrder`.
            let eposts_lvl = crate::meta::infer_type::exports::get_level(m, eposts_ty.clone())?;
            let lattice_ty = Expr::app(
                Expr::r#const(
                    COMPLETE_LATTICE.get().clone(),
                    List::cons(eposts_lvl, List::nil()),
                ),
                eposts_ty.clone(),
            );
            let lattice_eposts = crate::meta::synth_instance::exports::synth_instance(
                m,
                lattice_ty,
                LOption::none(),
            )?;
            let mut bot_args: Vec<Expr> = wp_args.iter().take(5).cloned().collect();
            bot_args.push(lattice_eposts);
            bot_args.push(wp_args[6].clone());
            let bot_lemma = mk_app_n(
                Expr::r#const(WP_MONOTONE_BOT_LE.get().clone(), levels.clone()),
                &bot_args,
            );
            spec_applied = mk_app_n(
                bot_lemma,
                &[
                    prog.clone(),
                    post_abstract.clone(),
                    eposts_abstract.clone(),
                    pre.clone(),
                    spec_applied,
                ],
            );
        } else {
            let heposts = decompose_prod_rel(
                m,
                &wp_eposts(info),
                eposts_spec,
                &eposts_abstract,
                state_arg_names,
            )?;
            spec_applied = mk_app_n(
                wp_lemma(WP_MONOTONE_EPOST_LE.get()),
                &[
                    prog.clone(),
                    post_abstract.clone(),
                    eposts_spec.clone(),
                    eposts_abstract.clone(),
                    heposts,
                    pre.clone(),
                    spec_applied,
                ],
            );
        }
    }

    let pre_applied = crate::tactic_do::util::beta(pre.clone(), ss);
    spec_applied = mk_app_n(spec_applied, ss);
    let mut wp_ty_args = wp_args.clone();
    wp_ty_args.extend([prog.clone(), post_abstract, eposts_abstract]);
    wp_ty_args.extend(ss.iter().cloned());
    let wp_ty = mk_app_n(info.head().clone(), &wp_ty_args);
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

/// `eqSpecToWp? info eqPrf eqType`: an instantiated equality spec normalized to
/// `wp rhs Q E ⊑ wp lhs Q E`.
pub fn eq_spec_to_wp_q(
    m: &mut MetaM<'_>,
    info: &WPApp,
    eq_prf: &Expr,
    eq_type: &Expr,
) -> MetaResult<Option<(Expr, Expr)>> {
    let Some(args) = match_expr(eq_type, EQ.get(), 3) else {
        return throw_error(m, m!("simp spec is not an equation: ", eq_type.clone()));
    };
    let eq_alpha = args[0].clone();
    let p = prog_ty(info);
    let ok = m.with_reducible(|m| {
        crate::tactic_do::util::approx_def_eq(m, |m| {
            calls::is_def_eq_guarded(m, eq_alpha.clone(), p.clone())
        })
    })?;
    if !ok {
        return Ok(None);
    }
    let arrow = crate::env::core_m_ops::mk_arrow(m.inner_mut(), value(info), pred(info))?;
    let post = fresh_mvar(m, arrow, Q.get())?;
    let eposts = fresh_mvar(m, wp_eposts(info), E.get())?;
    let mut xs: Vec<LOption<Expr>> = wp_args7(info).into_iter().map(LOption::some).collect();
    xs.extend([
        LOption::none(),
        LOption::none(),
        LOption::some(eq_prf.clone()),
        LOption::some(post),
        LOption::some(eposts),
    ]);
    let spec_proof = crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        WP_LE_WP_OF_EQ.get().clone(),
        LArray::from_vec(xs),
    )?;
    let ty = m.infer_type(spec_proof.clone())?;
    let ty = m.instantiate_mvars(ty);
    Ok(Some((spec_proof, ty)))
}

/// `tryMkBackwardRuleFromSpec specThm info stateArgNames`: the backward rule of a spec theorem at
/// the goal's `wp` application, `none` when its lattice or `WP` instance does not fit.
pub fn try_mk_backward_rule_from_spec(
    m: &mut MetaM<'_>,
    spec_thm: &VCGenSpecAttrSpecTheorem,
    info: &WPApp,
    state_arg_names: &[Name],
) -> MetaResult<Option<BackwardRule>> {
    let (_xs, _bs, spec_proof, spec_type) = spec_theorem_instantiate(m, spec_thm)?;
    let (spec_proof, spec_type) = if is_app_of_arity(&spec_type, EQ.get(), 3) {
        match eq_spec_to_wp_q(m, info, &spec_proof, &spec_type)? {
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
    let (inst_wp2, prog, post_spec, eposts_spec) =
        (wp[6].clone(), wp[7].clone(), wp[8].clone(), wp[9].clone());
    let iw = inst_wp(info);
    let ok = m.with_transparency(
        lean_types::init::meta_types::TransparencyMode::Default,
        |m| calls::is_def_eq_guarded(m, iw.clone(), inst_wp2.clone()),
    )?;
    if !ok {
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
        info,
        &pre,
        &prog,
        &post_spec,
        &eposts_spec,
        &spec_proof,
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

/// `analyzeFrameRule rule opHead numExcess`: the positions of the split VC and the schematic frame
/// in a frame rule's goals.
pub fn analyze_frame_rule(
    m: &mut MetaM<'_>,
    rule: &BackwardRule,
    op_head: &Name,
    num_excess: usize,
) -> MetaResult<FrameBackwardRule> {
    let result_pos: Vec<usize> = rule
        .result_pos()
        .iter()
        .map(|n| n.to_small().unwrap_or(usize::MAX))
        .collect();
    let ty = m.infer_type(rule.expr().clone())?;
    m.forall_telescope(ty, false, |m, xs, _| {
        let mut found: Option<(usize, Expr)> = None;
        for i in 0..result_pos.len() {
            let x = xs
                .get(result_pos[i])
                .cloned()
                .unwrap_or_else(calls::default_expr);
            let pt = m.infer_type(x)?;
            let Some(args) = match_expr(&pt, PARTIAL_ORDER_REL.get(), 4) else {
                continue;
            };
            let op_app = strip_args_n(&args[3], num_excess);
            if is_app_of(&op_app, op_head) {
                found = Some((i, op_app));
                break;
            }
        }
        let Some((split_vc_idx, op_app)) = found else {
            return throw_error(
                m,
                m!(
                    "frame: could not locate the split VC in the frame rule for `",
                    op_head.clone(),
                    "`"
                ),
            );
        };
        // `xs.idxOf opApp.appFn!.appArg!`, then `resultPos.idxOf` of it.
        let frame = match op_app.view() {
            ExprView::App { r#fn, .. } => match r#fn.view() {
                ExprView::App { arg, .. } => arg.clone(),
                _ => calls::default_expr(),
            },
            _ => calls::default_expr(),
        };
        let xi = xs
            .iter()
            .position(|x| calls::expr_eqv(x, &frame))
            .unwrap_or(xs.len());
        let frame_idx = result_pos
            .iter()
            .position(|p| *p == xi)
            .unwrap_or(result_pos.len());
        Ok(FrameBackwardRule::mk(
            rule.clone(),
            Nat::small(split_vc_idx),
            Nat::small(frame_idx),
        ))
    })
}

/// `mkFrameBackwardRule fp info`: the frame backward rule for `fp`'s operator, built from
/// `meet_op_wp_upperAdjoint_le_wp`.
pub fn mk_frame_backward_rule(
    m: &mut MetaM<'_>,
    fp: &FrameProc,
    info: &WPApp,
) -> MetaResult<FrameBackwardRule> {
    // `fp.mkOpAppM info`
    let mk_op = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(
        lean_obj::Value::into_obj(fp.mk_op_app_m().clone()),
    );
    let op = mk_op
        .call(m, vec![lean_obj::Value::into_obj(info.clone())])
        .map(Expr::from_obj)
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    // Lean v4.38 (`RuleConstruction.lean`): the frame rule takes lattices of assertions in place
    // of their partial orders.
    let synth_lattice = |m: &mut MetaM<'_>, ty: &Expr| -> MetaResult<Expr> {
        let lvl = crate::meta::infer_type::exports::get_level(m, ty.clone())?;
        let cl_ty = Expr::app(
            Expr::r#const(COMPLETE_LATTICE.get().clone(), List::cons(lvl, List::nil())),
            ty.clone(),
        );
        crate::meta::synth_instance::exports::synth_instance(m, cl_ty, LOption::none())
    };
    let lat_pred = synth_lattice(m, &super::wp_app::pred(info))?;
    let lat_eposts = synth_lattice(m, &super::wp_app::eposts(info))?;
    let mut xs_opt: Vec<LOption<Expr>> = wp_args7(info)
        .into_iter()
        .take(4)
        .map(LOption::some)
        .collect();
    xs_opt.extend([
        LOption::some(lat_pred),
        LOption::some(lat_eposts),
        LOption::some(super::wp_app::inst_wp(info)),
        LOption::none(),
        LOption::some(op),
        LOption::none(),
        LOption::none(),
    ]);
    let thm = crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        MEET_OP_WP_UPPER_ADJOINT_LE_WP.get().clone(),
        LArray::from_vec(xs_opt),
    )?;
    let thm_ty = m.infer_type(thm.clone())?;
    let thm_ty = m.instantiate_mvars(thm_ty);
    let (xs, _, concl) = calls::forall_meta_telescope(m, thm_ty)?;
    let Some(rel) = match_expr(&concl, PARTIAL_ORDER_REL.get(), 4) else {
        return throw_error(
            m,
            m!(
                "frame: unexpected frame rule conclusion",
                crate::core::rt::message::indent_expr(&concl)
            ),
        );
    };
    let (lhs, wp) = (rel[2].clone(), rel[3].clone());
    let Some(meet) = match_expr(&lhs, MEET.get(), 4) else {
        return throw_error(
            m,
            m!(
                "frame: unexpected frame rule precondition",
                crate::core::rt::message::indent_expr(&lhs)
            ),
        );
    };
    let (guard, op_app) = (meet[2].clone(), meet[3].clone());
    let mut ss = Vec::new();
    for s in info.excess_args().iter() {
        let ty = m.infer_type(s.clone())?;
        ss.push(fresh_mvar(m, ty, S.get())?);
    }
    let info_ty = m.infer_type(info.expr().clone())?;
    let pre = fresh_mvar(m, info_ty, PRE.get())?;
    let hsplit_ty = mk_rel(m, pre.clone(), mk_app_n(op_app.clone(), &ss))?;
    let hsplit = fresh_mvar(m, hsplit_ty, VC.get())?;
    let ss_frame = eaf::new(m, &pre, &ss)?;
    calls::assign(m, &mvar_id_bang(&guard), eaf::frame(&ss_frame));
    // A `WP.Frames` theorem of the procedure proves the frame condition, the last premise.
    if let (Some(decl_name), Some(hframes)) = (fp.frames_thm_q().get(), xs.last()) {
        let hframes = mvar_id_bang(hframes);
        crate::meta_match::match_::simp_h::commit_when(m, |m| {
            lean_obj::except::try_catch(
                m,
                |m| {
                    let c = crate::meta::meta_basic::mk_const_with_fresh_mvar_levels(m, decl_name)?;
                    let cfg = crate::meta::meta_tactic::apply::default_config();
                    let gs = crate::meta::meta_tactic::apply::apply(m, &hframes, c, &cfg, None)?;
                    Ok(gs.iter().next().is_none())
                },
                |_, _| Ok(false),
            )
        })?;
    }
    let hop = eaf::abstract_(m, &ss_frame, &op_app, &ss, &hsplit)?;
    let g = eaf::frame(&ss_frame);
    let refl = crate::meta::app_builder::exports::mk_app_opt_m(
        m,
        PARTIAL_ORDER_REL_REFL.get().clone(),
        LArray::from_vec(vec![
            LOption::none(),
            LOption::none(),
            LOption::some(g.clone()),
        ]),
    )?;
    let hmeet = calls::mk_app_m(m, LE_MEET.get(), &[g.clone(), g, op_app, refl, hop])?;
    let trans = calls::mk_app_m(
        m,
        PARTIAL_ORDER_REL_TRANS.get(),
        &[hmeet, mk_app_n(thm, &xs)],
    )?;
    let prf = eaf::instantiate(m, &ss_frame, &wp, &ss, &trans)?;
    let prf = m.instantiate_mvars(prf);
    let res = crate::meta::abstract_mvars::exports::abstract_mvars(m, prf, true)?;
    let rule = mk_backward_rule_from_expr(
        m,
        res.expr(),
        &List::from_vec(res.param_names().iter().cloned().collect()),
    )?;
    analyze_frame_rule(m, &rule, fp.op_head(), info.excess_args().len())
}

tactic_do_name! {
    S_SPLIT = "s",
    POST_SPLIT = "Post",
    EPOSTS_SPLIT = "EPosts",
    PRE_SPLIT = "Pre",
    H_SPLIT = "h",
    X_SPLIT = "x",
    CONGR_ARG = "congrArg",
}

/// `mkBackwardRuleForAssertionSplit splitInfo rel numStates inPre` (Lean v4.38
/// `VCGen/RuleConstruction.lean`): a reusable backward rule splitting `ite`/`dite`/`cond`/match in
/// `e s₁ … sₙ ⊑ rhs` (`in_pre = true`) or `pre ⊑ e s₁ … sₙ` (`in_pre = false`), where `rel` is
/// `PartialOrder.rel α inst`.
pub fn mk_backward_rule_for_assertion_split(
    m: &mut MetaM<'_>,
    split_info: &lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
    rel: &Expr,
    num_states: usize,
    in_pre: bool,
) -> MetaResult<BackwardRule> {
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfoView;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi;
    let mut state_types: Vec<Expr> = Vec::with_capacity(num_states);
    for _ in 0..num_states {
        let u = crate::meta::meta_basic::mk_fresh_level_mvar(m);
        let ty = fresh_mvar(
            m,
            Expr::sort(lean_types::lean::level::Level::succ(u)),
            S_SPLIT.get(),
        )?;
        state_types.push(ty);
    }
    let rel_args = get_app_args(rel);
    let alpha = rel_args[0].clone();
    let mut res_ty = alpha.clone();
    for sigma in state_types.iter().rev() {
        res_ty = crate::env::core_m_ops::mk_arrow(m.inner_mut(), sigma.clone(), res_ty)?;
    }
    let prf = crate::tactic_do::do_::vc_gen::split::with_abstract(
        m,
        split_info,
        &res_ty,
        |m, abstract_info, split_fvars| {
            let abstract_term = match abstract_info.view() {
                SplitInfoView::Ite { e }
                | SplitInfoView::Dite { e }
                | SplitInfoView::Cond { e } => e.clone(),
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
            let named_states: Vec<(Name, Expr)> = state_types
                .iter()
                .map(|ty| (S_SPLIT.get().clone(), ty.clone()))
                .collect();
            crate::tactic_do::do_::proof_mode::revert::with_local_decls_dnd(
                m,
                &named_states,
                |m, ss| {
                    let other_name = if in_pre {
                        crate::core::rt::names::name(&["rhs"])
                    } else {
                        crate::core::rt::names::name(&["pre"])
                    };
                    with_local_decl_d(m, other_name, alpha.clone(), |m, other| {
                        let arg_idx = if in_pre { 2 } else { 3 };
                        let mk_goal = |e: &Expr| -> Expr {
                            let applied = mk_app_n(e.clone(), &ss);
                            if in_pre {
                                Expr::app(Expr::app(rel.clone(), applied), other.clone())
                            } else {
                                Expr::app(Expr::app(rel.clone(), other.clone()), applied)
                            }
                        };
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
                                let (subgoals2, hyps2, rel2, other2, ss2, res_ty2) = (
                                    subgoals.clone(),
                                    subgoal_hyps.clone(),
                                    rel.clone(),
                                    other.clone(),
                                    ss.clone(),
                                    res_ty.clone(),
                                );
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
                                        let alt_fvars = lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars::from_obj(
                                            it.next().expect("altFVars"),
                                        );
                                        let mk_goal_inner = |e: &Expr| -> Expr {
                                            let applied = mk_app_n(e.clone(), &ss2);
                                            if in_pre {
                                                Expr::app(
                                                    Expr::app(rel2.clone(), applied),
                                                    other2.clone(),
                                                )
                                            } else {
                                                Expr::app(
                                                    Expr::app(rel2.clone(), other2.clone()),
                                                    applied,
                                                )
                                            }
                                        };
                                        let mut term =
                                            crate::data::vocab::expr_odb::more_entries::get_arg_bang(
                                                &body_type,
                                                &Nat::small(arg_idx),
                                                &crate::data::vocab::expr::get_app_num_args(
                                                    &body_type,
                                                ),
                                            );
                                        for _ in 0..ss2.len() {
                                            if let ExprView::App { r#fn, .. } = term.view() {
                                                term = r#fn.clone();
                                            }
                                        }
                                        split_alt_with_term(
                                            m,
                                            &term,
                                            &idx,
                                            alt_fvars,
                                            &subgoals2,
                                            &hyps2,
                                            &res_ty2,
                                            &mk_goal_inner,
                                        )
                                        .map(Value::into_obj)
                                        .map_err(Value::into_obj)
                                    },
                                );
                                let on_alt = on_alt.into_obj();
                                let prf = crate::tactic_do::do_::vc_gen::split::split_with(
                                    m,
                                    &abstract_info,
                                    &mk_goal(&abstract_term),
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
                                xs.push(other.clone());
                                xs.extend(subgoal_hyps.iter().cloned());
                                calls::mk_lambda_fvars(m, &xs, prf)
                            },
                        )
                    })
                },
            )
        },
    )?;
    let prf = m.instantiate_mvars(prf);
    let res = crate::meta::abstract_mvars::abstract_mvars(m, prf, true)?;
    let names: Vec<Name> = res.param_names().iter().cloned().collect();
    mk_backward_rule_from_expr(m, res.expr(), &List::from_vec(names))
}

#[allow(clippy::too_many_arguments)]
fn split_alt_with_term(
    m: &mut MetaM<'_>,
    term: &Expr,
    idx: &Nat,
    alt_fvars: lean_types::lean::meta::r#match::matcher_app::transform::TransformAltFVars,
    subgoals: &[Expr],
    subgoal_hyps: &[Expr],
    res_ty: &Expr,
    mk_goal: &dyn Fn(&Expr) -> Expr,
) -> MetaResult<Expr> {
    use lean_types::lean::meta::tactic::simp::types::ResultApi as SimpResultApi;
    let res = crate::tactic_do::do_::vc_gen::split::rw_if_or_matcher(m, idx, term)?;
    let Some(proof) = res.proof_q().get().cloned() else {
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
    let idx_u = idx.to_small().unwrap_or(usize::MAX);
    let sg_ty = calls::mk_forall_fvars(m, &alt_params, mk_goal(res.expr()))?;
    calls::assign(m, &mvar_id_bang(&subgoals[idx_u]), sg_ty);
    let context = with_local_decl_d(m, X_SPLIT.get().clone(), res_ty.clone(), |m, x| {
        calls::mk_lambda_fvars(m, &[x.clone()], mk_goal(&x))
    })?;
    let eq_proof = calls::mk_app_m(m, CONGR_ARG.get(), &[context, proof])?;
    crate::meta::app_builder::mk_eq_mpr(
        m,
        eq_proof,
        mk_app_n(subgoal_hyps[idx_u].clone(), &alt_params),
    )
}

/// `mkBackwardRuleForSplit splitInfo info`: a reusable backward rule splitting an `ite`, `dite`,
/// `cond` or matcher program. `SplitInfo.withAbstract` introduces abstract fvars for the split's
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
        SplitInfoView::Ite { e } | SplitInfoView::Dite { e } | SplitInfoView::Cond { e } => {
            e.clone()
        }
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
                EPOSTS_SPLIT.get().clone(),
                wp_eposts(info),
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

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkBackwardRuleForSplit", boxed)]
    pub fn mk_backward_rule_for_split(
        m: &mut MetaM<'_>,
        split_info: lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
        info: WPApp,
    ) -> MetaResult<BackwardRule> {
        crate::tactic_do::util::init();
        super::mk_backward_rule_for_split(m, &split_info, &info)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.RuleConstruction.0.Lean.Elab.Tactic.VCGen.mkPostPointwisePremise",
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
        "_private.Lean.Elab.Tactic.VCGen.RuleConstruction.0.Lean.Elab.Tactic.VCGen.reduceProjOfCtor",
        boxed
    )]
    pub fn reduce_proj_of_ctor(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::reduce_proj_of_ctor(m, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.RuleConstruction.0.Lean.Elab.Tactic.VCGen.decomposeProdRel",
        boxed
    )]
    pub fn decompose_prod_rel(
        m: &mut MetaM<'_>,
        eposts_ty: &Expr,
        eposts_spec: Expr,
        eposts_abstract: Expr,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<Expr> {
        let names: Vec<Name> = state_arg_names.iter().cloned().collect();
        super::decompose_prod_rel(m, eposts_ty, &eposts_spec, &eposts_abstract, &names)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.RuleConstruction.0.Lean.Elab.Tactic.VCGen.mkSpecBackwardProof",
        boxed
    )]
    pub fn mk_spec_backward_proof(
        m: &mut MetaM<'_>,
        info: WPApp,
        pre: Expr,
        prog: Expr,
        post_spec: Expr,
        eposts_spec: Expr,
        spec_proof: Expr,
        ss: LArray<Expr>,
        ss_types: LArray<Expr>,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<AbstractMVarsResult> {
        let ss: Vec<Expr> = ss.iter().cloned().collect();
        let ss_types: Vec<Expr> = ss_types.iter().cloned().collect();
        let names: Vec<Name> = state_arg_names.iter().cloned().collect();
        super::mk_spec_backward_proof(
            m,
            &info,
            &pre,
            &prog,
            &post_spec,
            &eposts_spec,
            &spec_proof,
            &ss,
            &ss_types,
            &names,
        )
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.RuleConstruction.0.Lean.Elab.Tactic.VCGen.eqSpecToWp?",
        boxed
    )]
    pub fn eq_spec_to_wp_q(
        m: &mut MetaM<'_>,
        info: &WPApp,
        eq_prf: Expr,
        eq_type: Expr,
    ) -> MetaResult<LOption<lean_types::Prod<Expr, Expr>>> {
        Ok(LOption::from_option(
            super::eq_spec_to_wp_q(m, info, &eq_prf, &eq_type)?
                .map(|(a, b)| lean_types::Prod::new(a, b)),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.tryMkBackwardRuleFromSpec", boxed)]
    pub fn try_mk_backward_rule_from_spec(
        m: &mut MetaM<'_>,
        spec_thm: VCGenSpecAttrSpecTheorem,
        info: WPApp,
        state_arg_names: LArray<Name>,
    ) -> MetaResult<LOption<BackwardRule>> {
        crate::tactic_do::util::init();
        let names: Vec<Name> = state_arg_names.iter().cloned().collect();
        Ok(LOption::from_option(super::try_mk_backward_rule_from_spec(
            m, &spec_thm, &info, &names,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.RuleConstruction.0.Lean.Elab.Tactic.VCGen.analyzeFrameRule",
        boxed
    )]
    pub fn analyze_frame_rule(
        m: &mut MetaM<'_>,
        rule: BackwardRule,
        op_head: Name,
        num_excess: Nat,
    ) -> MetaResult<FrameBackwardRule> {
        super::analyze_frame_rule(
            m,
            &rule,
            &op_head,
            num_excess.to_small().unwrap_or(usize::MAX),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkFrameBackwardRule", boxed)]
    pub fn mk_frame_backward_rule(
        m: &mut MetaM<'_>,
        fp: FrameProc,
        info: WPApp,
    ) -> MetaResult<FrameBackwardRule> {
        super::mk_frame_backward_rule(m, &fp, &info)
    }
}
