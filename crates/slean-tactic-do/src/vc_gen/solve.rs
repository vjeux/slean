//! `Lean.Elab.Tactic.VCGen.Solve` (`Lean/Elab/Tactic/VCGen/Solve.lean`): the strategies of
//! `vcgen`'s main `solve` step.
//!
//! Stays compiled: `solve` itself, `forallIntro?` and `wpMatch?` (they run `simpGoalTelescope`),
//! `wpSimpStateArgs?` (a `Sym.Simp.SimpM` computation), the frame machinery (`withLetDeclsDND`,
//! `elabFrame`, `matchFrame?`, `applySpecToFootprint`, `commitFrameRule`,
//! `splitLatticeOpCallback`, `applySpec`, `applySpecs`).

use super::entails::{intro_pre, reduce_top_applied_pre_q, unfold_triple};
use super::handles::{meta_v, sym_v, with_mvar_context_v};
use super::reduce::{get_app_rev_args, reduce_head};
use super::util::{
    backward_rule_apply, backward_rule_apply_checked, intros_excess_args, is_program_name,
    replace_target_def_eq_fast,
};
use super::wp_app::is_wp_app_q;
use crate::do_::conjunctive_pre::match_expr;
use crate::name;
use crate::util::{
    consume_mdata, get_app_args, get_app_fn, is_app_of, is_app_of_arity, mk_app_n, mk_const0,
    mvar_id_bang,
};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::attr::{
    VCGenSpecAttrSpecTheorem, VCGenSpecAttrSpecTheoremApi,
};
use lean_types::lean::elab::tactic::vc_gen::context::{
    BackwardRulesApi, ContextApi, Scope, ScopeApi,
};
use lean_types::lean::elab::tactic::vc_gen::solve::{
    SolveResult, SolveResultApi, StopReason, StopReasonApi,
};
use lean_types::lean::elab::tactic::vc_gen::wp_app::{WPApp, WPAppApi};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::meta::sym::apply::ApplyResultView;
use lean_types::lean::meta::sym::intro::IntrosResultView;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_core::m;
use slean_core::rt::trace::trace;
use slean_meta::basic::MetaOps;
use slean_meta::imports::MetaResult;
use slean_sym::alpha_share_builder::{mk_app_n_s, mk_app_rev_s, mk_const_s};
use slean_sym::expr_ptr::is_same_expr;
use slean_sym::instantiate_mvars_s::instantiate_mvars_if_mvar_app_s;
use slean_sym::instantiate_s::{beta_rev_s, instantiate_rev_beta_s};
use slean_sym::sym_m::{share_common, share_common_inc};
use slean_tactic::calls;
use slean_tactic::meta::tactic::util::{get_type, throw_error};

name! {
    OF_NAT_OF_NAT = "OfNat.ofNat",
    PROD = "Prod",
    PROD_MK = "Prod.mk",
    PROD_FORALL = "Prod.forall",
    IFF_MPR = "Iff.mpr",
    TRIPLE = "Std.WP.Triple",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    TOP = "Lean.Order.top",
    OF_TOP_LE_PROP = "Lean.Order.of_top_le_prop",
    LE_PROP_OF_RIGHT = "Lean.Order.le_prop_of_right",
    STD_WP_WP = "Std.WP.WP.wp",
    MEET = "Lean.Order.meet",
    OF_PROP = "Lean.Order.CompleteLattice.ofProp",
    I_SUP = "Lean.Order.iSup",
    TRUE = "True",
    TRUE_LE_OF_TOP_LE = "Lean.Order.true_le_of_top_le",
    A = "a",
    B = "b",
    P = "p",
    TRACE_VCGEN = "Elab.Tactic.Do.vcgen",
}

/// `isDuplicable e` (`Solve`'s copy).
pub fn is_duplicable(e: &Expr) -> bool {
    match e.view() {
        ExprView::Bvar { .. }
        | ExprView::Mvar { .. }
        | ExprView::Fvar { .. }
        | ExprView::Const { .. }
        | ExprView::Lit { .. }
        | ExprView::Sort { .. } => true,
        ExprView::Mdata { expr, .. } => is_duplicable(expr),
        ExprView::Proj { r#struct, .. } => is_duplicable(r#struct),
        ExprView::Lam { .. } | ExprView::ForallE { .. } | ExprView::LetE { .. } => false,
        ExprView::App { .. } => is_app_of(e, OF_NAT_OF_NAT.get()),
        _ => unreachable!(),
    }
}

/// `consumeMData? goal target`: an annotation on the target stripped.
pub fn consume_mdata_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<MVarId>> {
    if !matches!(target.view(), ExprView::Mdata { .. }) {
        return Ok(None);
    }
    Ok(Some(replace_target_def_eq_fast(
        meta_v(v),
        goal,
        &consume_mdata(target),
    )?))
}

/// `splitProdBinder goal target`: `∀ p : α × β, P p` split into `∀ a b, P (a, b)`.
pub fn split_prod_binder(v: &mut VCGenM<'_>, goal: &MVarId, target: &Expr) -> MetaResult<MVarId> {
    with_mvar_context_v(v, goal, |v| {
        let ExprView::ForallE {
            binder_type: dom,
            body,
            ..
        } = target.view()
        else {
            return Ok(goal.clone());
        };
        let body = body.clone();
        let dom = instantiate_mvars_if_mvar_app_s(sym_v(v), dom.clone())?;
        // `let_expr c@Prod α β := dom`
        let Some(args) = match_expr(&dom, PROD.get(), 2) else {
            return Ok(goal.clone());
        };
        let (alpha, beta) = (args[0].clone(), args[1].clone());
        let c = calls::cleanup_annotations(
            get_app_fn(&calls::cleanup_annotations(dom.clone())).clone(),
        );
        let us = crate::util::const_levels(&c);
        let mk_c = mk_const_s(sym_v(v), PROD_MK.get().clone(), us.clone())?;
        let mk = mk_app_n_s(
            sym_v(v),
            mk_c,
            &LArray::from_vec(vec![
                alpha.clone(),
                beta.clone(),
                Expr::bvar(Nat::small(1)),
                Expr::bvar(Nat::small(0)),
            ]),
        )?;
        let new_target = Expr::forall_e(
            A.get().clone(),
            alpha.clone(),
            Expr::forall_e(
                B.get().clone(),
                beta.clone(),
                crate::util::instantiate1(&body, &mk),
                BinderInfo::Default,
            ),
            BinderInfo::Default,
        );
        let shared = share_common(sym_v(v), new_target.clone())?;
        let g = calls::mk_fresh_expr_synthetic_opaque_mvar(meta_v(v), shared, Name::anonymous())?;
        let motive = Expr::lam(P.get().clone(), dom.clone(), body, BinderInfo::Default);
        let pf_c = mk_const_s(sym_v(v), PROD_FORALL.get().clone(), us)?;
        let prod_forall = mk_app_n_s(sym_v(v), pf_c, &LArray::from_vec(vec![alpha, beta, motive]))?;
        calls::assign(
            meta_v(v),
            goal,
            mk_app_n(
                mk_const0(IFF_MPR.get()),
                &[target.clone(), new_target, prod_forall, g.clone()],
            ),
        );
        Ok(mvar_id_bang(&g))
    })
}

/// `throwIfUnsupportedJP name val`.
pub fn throw_if_unsupported_jp(v: &mut VCGenM<'_>, name: &Name, val: &Expr) -> MetaResult<()> {
    if v.ctx().use_jp()
        && crate::do_::vc_gen::basic::is_jp(name)
        && matches!(val.view(), ExprView::Lam { .. })
    {
        return throw_error(
            meta_v(v),
            m!(
                "vcgen: shared-continuation handling for `__do_jp` is not yet implemented. Detection point reached at ",
                name.clone(),
                "; the upstream `Lean.Elab.Tactic.Do.onJoinPoint` (`src/Lean/Elab/Tactic/Do/VCGen.lean:215`) needs to be ported to the worklist style. Drop `(jp := true)` to fall back to the default zeta-unfold behaviour."
            ),
        );
    }
    Ok(())
}

/// `targetLetIntro? goal target`: a duplicable top-level `let` zeta-substituted, any other
/// introduced.
pub fn target_let_intro_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<MVarId>> {
    let ExprView::LetE {
        decl_name,
        value,
        body,
        ..
    } = target.view()
    else {
        return Ok(None);
    };
    throw_if_unsupported_jp(v, decl_name, value)?;
    if is_duplicable(value) {
        trace(meta_v(v), TRACE_VCGEN.get(), || {
            m!("let-zeta-dup: ", decl_name.clone())
        })?;
        let t = instantiate_rev_beta_s(sym_v(v), body, &LArray::from_vec(vec![value.clone()]))?;
        Ok(Some(replace_target_def_eq_fast(meta_v(v), goal, &t)?))
    } else {
        trace(meta_v(v), TRACE_VCGEN.get(), || {
            m!("let-intro: ", decl_name.clone())
        })?;
        Ok(Some(super::util::intros_hygienic(v, goal)?))
    }
}

/// `tripleUnfold? goal target`.
pub fn triple_unfold_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<MVarId>> {
    if !is_app_of(target, TRIPLE.get()) {
        return Ok(None);
    }
    Ok(Some(unfold_triple(v, goal)?))
}

/// `bareWPToLe? goal target`: a bare `wp` application target turned into `⊤ ⊑ wp …`.
pub fn bare_wp_to_le_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<MVarId>> {
    if is_wp_app_q(target).is_none() {
        return Ok(None);
    }
    let m = meta_v(v);
    let top = lean_calls::lean::meta::app_builder::mk_app_opt_m(
        m,
        TOP.get().clone(),
        LArray::from_vec(vec![
            LOption::some(Expr::sort(lean_types::lean::level::Level::zero())),
            LOption::none(),
        ]),
    )?;
    let new_target = calls::mk_app_m(m, PARTIAL_ORDER_REL.get(), &[top, target.clone()])?;
    let new_target = share_common(sym_v(v), new_target)?;
    let g = calls::mk_fresh_expr_synthetic_opaque_mvar(meta_v(v), new_target, Name::anonymous())?;
    calls::assign(
        meta_v(v),
        goal,
        mk_app_n(
            mk_const0(OF_TOP_LE_PROP.get()),
            &[target.clone(), g.clone()],
        ),
    );
    Ok(Some(mvar_id_bang(&g)))
}

/// `rfl? goal`: a reflexive entailment closed by `PartialOrder.rel_refl`.
pub fn rfl_q(v: &mut VCGenM<'_>, goal: &MVarId) -> MetaResult<Option<List<MVarId>>> {
    let rule = v.ctx().backward_rules().refl().clone();
    let r = backward_rule_apply(sym_v(v), &rule, goal)?;
    let ApplyResultView::Goals { mvar_ids } = r.view() else {
        return Ok(None);
    };
    let gs = mvar_ids.clone();
    trace(meta_v(v), TRACE_VCGEN.get(), || {
        m!(
            "Solved by rfl ",
            lean_types::lean::message::MessageData::of_goal(goal.clone())
        )
    })?;
    Ok(Some(gs))
}

/// `liftedPreFor? scope e`: the most recently lifted pure precondition whose type is the same
/// hash-consed expression as `e`.
pub fn lifted_pre_for_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    e: &Expr,
) -> MetaResult<Option<LocalDecl>> {
    let Some(fvar_id) = scope.last_lifted_pre_q().get().cloned() else {
        return Ok(None);
    };
    let lctx = meta_v(v).lctx().clone();
    let Some(hyp) = lean_calls::lean::local_context::find_q(lctx, fvar_id)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let (ty, user_name) = match hyp.view() {
        LocalDeclView::Cdecl {
            r#type, user_name, ..
        }
        | LocalDeclView::Ldecl {
            r#type, user_name, ..
        } => (r#type.clone(), user_name.clone()),
        _ => unreachable!(),
    };
    if !is_same_expr(e, &ty) {
        return Ok(None);
    }
    trace(meta_v(v), TRACE_VCGEN.get(), || {
        m!("Solved by lifted hypothesis ", user_name.clone())
    })?;
    Ok(Some(hyp))
}

/// `hyp.toExpr`.
fn decl_to_expr(d: &LocalDecl) -> Expr {
    match d.view() {
        LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
            Expr::fvar(fvar_id.clone())
        }
        _ => unreachable!(),
    }
}

/// `e.isTrue`: `e.cleanupAnnotations.isConstOf True`.
fn expr_is_true(e: &Expr) -> bool {
    crate::util::is_const_of(&calls::cleanup_annotations(e.clone()), TRUE.get())
}

/// `α.isProp`: `α` is `Sort 0`.
fn is_prop(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u } if crate::util::level_is_zero(u))
}

/// `liftedHyp? scope goal α pre rhs`: `pre ⊑ φ` on the `Prop` lattice closed against the most
/// recently lifted pure precondition.
pub fn lifted_hyp_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    alpha: &Expr,
    pre: &Expr,
    rhs: &Expr,
) -> MetaResult<Option<List<MVarId>>> {
    with_mvar_context_v(v, goal, |v| {
        if !is_prop(alpha) {
            return Ok(None);
        }
        let Some(hyp) = lifted_pre_for_q(v, scope, rhs)? else {
            return Ok(None);
        };
        let prf = calls::mk_app_m(
            meta_v(v),
            LE_PROP_OF_RIGHT.get(),
            &[pre.clone(), rhs.clone(), decl_to_expr(&hyp)],
        )?;
        calls::assign(meta_v(v), goal, prf);
        Ok(Some(List::nil()))
    })
}

/// `liftedHypBare? scope goal target`: a bare `Prop` residual closed against the most recently
/// lifted pure precondition.
pub fn lifted_hyp_bare_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<List<MVarId>>> {
    with_mvar_context_v(v, goal, |v| {
        let Some(hyp) = lifted_pre_for_q(v, scope, target)? else {
            return Ok(None);
        };
        calls::assign(meta_v(v), goal, decl_to_expr(&hyp));
        Ok(Some(List::nil()))
    })
}

/// `setAppArg e i n v`: the `i`-th argument of the application `e` (with `n` arguments)
/// replaced.
pub fn set_app_arg(e: &Expr, i: usize, n: usize, v: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, arg } => {
            if n == i + 1 {
                lean_calls::lean::expr::update_app_bang_impl(e, r#fn.clone(), v.clone())
            } else {
                let f2 = set_app_arg(r#fn, i, n.saturating_sub(1), v);
                lean_calls::lean::expr::update_app_bang_impl(e, f2, arg.clone())
            }
        }
        _ => e.clone(),
    }
}

/// `instantiateWPProg? rhs`: an assigned metavariable in the program of a `wp` application
/// instantiated.
pub fn instantiate_wp_prog_q(v: &mut VCGenM<'_>, rhs: &Expr) -> MetaResult<Option<Expr>> {
    if !slean_core::rt::views::ExprExt::has_mvar(rhs) {
        return Ok(None);
    }
    let args = get_app_args(rhs);
    let n = args.len();
    if !(n > 7 && crate::util::is_const_of(get_app_fn(rhs), STD_WP_WP.get())) {
        return Ok(None);
    }
    let prog = args[7].clone();
    let prog2 = instantiate_mvars_if_mvar_app_s(sym_v(v), prog.clone())?;
    if is_same_expr(&prog, &prog2) {
        return Ok(None);
    }
    Ok(Some(share_common(
        sym_v(v),
        set_app_arg(rhs, 7, n, &prog2),
    )?))
}

/// `instantiateGoal? goal target`: assigned head metavariables of the entailment instantiated.
pub fn instantiate_goal_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<MVarId>> {
    let Some(args) = match_expr(target, PARTIAL_ORDER_REL.get(), 4) else {
        return Ok(None);
    };
    let c = get_app_fn(&calls::cleanup_annotations(target.clone())).clone();
    let (alpha, inst, pre, rhs) = (&args[0], &args[1], &args[2], &args[3]);
    let alpha2 = instantiate_mvars_if_mvar_app_s(sym_v(v), alpha.clone())?;
    let pre2 = instantiate_mvars_if_mvar_app_s(sym_v(v), pre.clone())?;
    let rhs2 = instantiate_mvars_if_mvar_app_s(sym_v(v), rhs.clone())?;
    let rhs2 = instantiate_wp_prog_q(v, &rhs2)?.unwrap_or(rhs2);
    if is_same_expr(alpha, &alpha2) && is_same_expr(pre, &pre2) && is_same_expr(rhs, &rhs2) {
        return Ok(None);
    }
    let t = mk_app_n_s(
        sym_v(v),
        c,
        &LArray::from_vec(vec![alpha2, inst.clone(), pre2, rhs2]),
    )?;
    Ok(Some(replace_target_def_eq_fast(meta_v(v), goal, &t)?))
}

/// The goal of an application with exactly one, or an error with `msg`.
fn one_goal(
    v: &mut VCGenM<'_>,
    r: &lean_types::lean::meta::sym::apply::ApplyResult,
    msg: impl FnOnce() -> lean_types::lean::message::MessageData,
) -> MetaResult<MVarId> {
    match r.view() {
        ApplyResultView::Goals { mvar_ids } if mvar_ids.len() == 1 => {
            Ok(mvar_ids.iter().next().cloned().unwrap())
        }
        _ => throw_error(meta_v(v), msg()),
    }
}

/// `stripMeetTopPre? goal pre`: a redundant `P ⊓ ⊤` precondition cancelled.
pub fn strip_meet_top_pre_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    pre: &Expr,
) -> MetaResult<Option<MVarId>> {
    let Some(args) = match_expr(pre, MEET.get(), 4) else {
        return Ok(None);
    };
    if !is_app_of(&args[3], TOP.get()) {
        return Ok(None);
    }
    let rule = v.ctx().backward_rules().meet_top().clone();
    let r = backward_rule_apply_checked(v, &rule, goal, None)?;
    Ok(Some(one_goal(v, &r, || {
        m!(
            "Failed to cancel the `⊓ ⊤` precondition of ",
            lean_types::lean::message::MessageData::of_goal(goal.clone())
        )
    })?))
}

/// `ofPropPreIntro? goal pre`: an embedded pure precondition `⌜φ⌝` lifted into the context.
pub fn of_prop_pre_intro_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    pre: &Expr,
) -> MetaResult<Option<(MVarId, FVarId)>> {
    let Some(args) = match_expr(pre, OF_PROP.get(), 3) else {
        return Ok(None);
    };
    if expr_is_true(&args[2]) {
        return Ok(None);
    }
    let rule = v.ctx().backward_rules().of_prop_pre_intro().clone();
    Ok(Some(intro_pre(v, &rule, goal)?))
}

/// `ofPropMeetPreIntro? goal pre`: the guard of a `⌜φ⌝ ⊓ P` precondition lifted.
pub fn of_prop_meet_pre_intro_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    pre: &Expr,
) -> MetaResult<Option<(MVarId, FVarId)>> {
    let Some(args) = match_expr(pre, MEET.get(), 4) else {
        return Ok(None);
    };
    if match_expr(&args[2], OF_PROP.get(), 3).is_none() {
        return Ok(None);
    }
    let rule = v.ctx().backward_rules().of_prop_meet_pre_intro().clone();
    Ok(Some(intro_pre(v, &rule, goal)?))
}

/// `iSupPreIntro? goal pre`: an `iSup` precondition eliminated via `iSup_le`.
pub fn i_sup_pre_intro_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    pre: &Expr,
) -> MetaResult<Option<MVarId>> {
    if !is_app_of_arity(pre, I_SUP.get(), 4) {
        return Ok(None);
    }
    let rule = v.ctx().backward_rules().i_sup_pre_intro().clone();
    let r = backward_rule_apply_checked(v, &rule, goal, None)?;
    Ok(Some(one_goal(v, &r, || {
        m!(
            "Failed to eliminate the `iSup` precondition of ",
            lean_types::lean::message::MessageData::of_goal(goal.clone())
        )
    })?))
}

/// `barePreIntro? goal α pre`: a bare `Prop` precondition moved into the local context.
pub fn bare_pre_intro_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    alpha: &Expr,
    pre: &Expr,
) -> MetaResult<Option<(MVarId, FVarId)>> {
    if !is_prop(alpha) {
        return Ok(None);
    }
    if is_app_of(pre, TOP.get()) {
        return Ok(None);
    }
    let rule = v.ctx().backward_rules().prop_pre_intro().clone();
    Ok(Some(intro_pre(v, &rule, goal)?))
}

/// `normalizePreToTop? goal pre target`: a `True` or lifted `⊤ s₁ … sₙ` precondition turned into
/// the bare `⊤`.
pub fn normalize_pre_to_top_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    pre: &Expr,
    target: &Expr,
) -> MetaResult<Option<List<MVarId>>> {
    if expr_is_true(pre) {
        let rule = v.ctx().backward_rules().true_pre_intro().clone();
        let r = backward_rule_apply_checked(v, &rule, goal, None)?;
        let g = one_goal(v, &r, || {
            m!(
                "Failed to apply ",
                calls::of_const_name(TRUE_LE_OF_TOP_LE.get()),
                " to",
                slean_core::rt::message::indent_expr(target)
            )
        })?;
        return Ok(Some(List::cons(g, List::nil())));
    }
    if let Some(g) = reduce_top_applied_pre_q(sym_v(v), goal, target, pre)? {
        return Ok(Some(List::cons(g, List::nil())));
    }
    Ok(None)
}

/// `normalizePre? scope goal α pre target`: the precondition driven toward `⊤`, pure content
/// lifted into the local context.
pub fn normalize_pre_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    alpha: &Expr,
    pre: &Expr,
    target: &Expr,
) -> MetaResult<Option<(Scope, List<MVarId>)>> {
    let one = |g: MVarId| List::cons(g, List::nil());
    if let Some(g) = strip_meet_top_pre_q(v, goal, pre)? {
        return Ok(Some((scope.clone(), one(g))));
    }
    if let Some((g, h)) = of_prop_pre_intro_q(v, goal, pre)? {
        return Ok(Some((
            scope.clone().with_last_lifted_pre_q(LOption::some(h)),
            one(g),
        )));
    }
    if let Some((g, h)) = of_prop_meet_pre_intro_q(v, goal, pre)? {
        return Ok(Some((
            scope.clone().with_last_lifted_pre_q(LOption::some(h)),
            one(g),
        )));
    }
    if let Some(g) = i_sup_pre_intro_q(v, goal, pre)? {
        return Ok(Some((scope.clone(), one(g))));
    }
    if let Some(g) = intros_excess_args(v, goal)? {
        return Ok(Some((scope.clone(), one(g))));
    }
    if let Some(gs) = normalize_pre_to_top_q(v, goal, pre, target)? {
        return Ok(Some((scope.clone(), gs)));
    }
    if let Some((g, h)) = bare_pre_intro_q(v, goal, alpha, pre)? {
        return Ok(Some((
            scope.clone().with_last_lifted_pre_q(LOption::some(h)),
            one(g),
        )));
    }
    Ok(None)
}

/// `info.args.set! 7 prog`.
fn args_with_prog(info: &WPApp, prog: Expr) -> Vec<Expr> {
    let mut args: Vec<Expr> = info.args().iter().cloned().collect();
    if args.len() > 7 {
        args[7] = prog;
    }
    args
}

/// `replaceProgDefEq goal info prog`: the program in the target replaced by the definitionally
/// equal `prog`.
pub fn replace_prog_def_eq(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    info: &WPApp,
    prog: &Expr,
) -> MetaResult<MVarId> {
    let wp = mk_app_n_s(
        sym_v(v),
        info.head().clone(),
        &LArray::from_vec(args_with_prog(info, prog.clone())),
    )?;
    let rhs = mk_app_n_s(sym_v(v), wp, info.excess_args())?;
    let target = get_type(meta_v(v), goal)?;
    let mut rel_args = get_app_args(&target);
    if let Some(last) = rel_args.last_mut() {
        *last = rhs;
    }
    let new_target = mk_app_n_s(
        sym_v(v),
        get_app_fn(&target).clone(),
        &LArray::from_vec(rel_args),
    )?;
    replace_target_def_eq_fast(meta_v(v), goal, &new_target)
}

/// `wpConsumeMData? goal info`: an `mdata` wrapper on the program stripped.
pub fn wp_consume_mdata_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<MVarId>> {
    let prog = super::wp_app::prog(info);
    if !matches!(prog.view(), ExprView::Mdata { .. }) {
        return Ok(None);
    }
    Ok(Some(replace_prog_def_eq(
        v,
        goal,
        info,
        &consume_mdata(&prog),
    )?))
}

/// `wpLet? goal info`: a `let` at the program head hoisted or zeta-substituted.
pub fn wp_let_q(v: &mut VCGenM<'_>, goal: &MVarId, info: &WPApp) -> MetaResult<Option<MVarId>> {
    let prog = super::wp_app::prog(info);
    let ExprView::LetE {
        decl_name: name,
        r#type,
        value,
        body,
        nondep,
    } = get_app_fn(&prog).view()
    else {
        return Ok(None);
    };
    let app_args = get_app_rev_args(&prog);
    throw_if_unsupported_jp(v, name, value)?;
    let val = reduce_head(sym_v(v), value)?;
    if is_duplicable(&val) {
        trace(meta_v(v), TRACE_VCGEN.get(), || {
            m!("let-zeta-dup: ", name.clone())
        })?;
        let body2 = instantiate_rev_beta_s(sym_v(v), body, &LArray::from_vec(vec![val]))?;
        let prog2 = mk_app_rev_s(sym_v(v), body2, &LArray::from_vec(app_args))?;
        return Ok(Some(replace_prog_def_eq(v, goal, info, &prog2)?));
    }
    trace(meta_v(v), TRACE_VCGEN.get(), || {
        m!("let-hoist: ", name.clone())
    })?;
    let prog2 = mk_app_rev_s(sym_v(v), body.clone(), &LArray::from_vec(app_args))?;
    let wp = mk_app_n_s(
        sym_v(v),
        info.head().clone(),
        &LArray::from_vec(args_with_prog(info, prog2)),
    )?;
    let rhs = mk_app_n_s(sym_v(v), wp, info.excess_args())?;
    let target = get_type(meta_v(v), goal)?;
    let mut rel_args = get_app_args(&target);
    if let Some(last) = rel_args.last_mut() {
        *last = rhs;
    }
    let target = mk_app_n_s(
        sym_v(v),
        get_app_fn(&target).clone(),
        &LArray::from_vec(rel_args),
    )?;
    let target = Expr::let_e(name.clone(), r#type.clone(), val, target, nondep);
    let goal = replace_target_def_eq_fast(meta_v(v), goal, &target)?;
    let name = if is_program_name(name) {
        name.clone()
    } else {
        lean_calls::lean::meta::tactic::intro::mk_fresh_binder_name_for_tactic(
            meta_v(v),
            name.clone(),
        )?
    };
    let r = slean_sym::intro::intros(sym_v(v), goal, &LArray::from_vec(vec![name]), true)?;
    match r.view() {
        IntrosResultView::Goal { mvar_id, .. } => Ok(Some(mvar_id.clone())),
        _ => throw_error(
            meta_v(v),
            m!(
                "Failed to intro the `let` of",
                slean_core::rt::message::indent_expr(&prog)
            ),
        ),
    }
}

/// `wpFVarZeta? goal info`: a local `let`-bound program head zeta-unfolded.
pub fn wp_fvar_zeta_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<MVarId>> {
    let prog = super::wp_app::prog(info);
    let f = get_app_fn(&prog);
    let ExprView::Fvar { fvar_id } = f.view() else {
        return Ok(None);
    };
    let decl = meta_v(v).get_fvar_local_decl(f)?;
    let val = match decl.view() {
        LocalDeclView::Ldecl { value, nondep, .. } if !nondep => value.clone(),
        _ => return Ok(None),
    };
    let user_name = match decl.view() {
        LocalDeclView::Cdecl { user_name, .. } | LocalDeclView::Ldecl { user_name, .. } => {
            user_name.clone()
        }
        _ => unreachable!(),
    };
    let _ = fvar_id;
    trace(meta_v(v), TRACE_VCGEN.get(), || {
        m!("fvar-zeta: ", user_name.clone())
    })?;
    let prog2 = share_common_inc(
        sym_v(v),
        crate::util::beta_rev(val, &get_app_rev_args(&prog)),
    )?;
    Ok(Some(replace_prog_def_eq(v, goal, info, &prog2)?))
}

/// `wpHeadReduce? goal info`: a projection head in the program reduced.
pub fn wp_head_reduce_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<MVarId>> {
    let prog = super::wp_app::prog(info);
    let f = get_app_fn(&prog).clone();
    if !matches!(f.view(), ExprView::Proj { .. }) {
        return Ok(None);
    }
    let r = super::handles::with_reducible_and_instances(meta_v(v), |m| {
        lean_calls::lean::meta::whnf::reduce_proj_q(m, f.clone())
    })?;
    let Some(f2) = r.get().cloned() else {
        return Ok(None);
    };
    let f2 = lean_calls::lean::meta::sym::sym_m::unfold_reducible(meta_v(v), f2)?;
    let f2 = share_common(sym_v(v), f2)?;
    let prog2 = beta_rev_s(sym_v(v), &f2, &LArray::from_vec(get_app_rev_args(&prog)))?;
    Ok(Some(replace_prog_def_eq(v, goal, info, &prog2)?))
}

/// `stopOrErrorOnMissingSpec prog monad thms`.
pub fn stop_or_error_on_missing_spec(
    v: &mut VCGenM<'_>,
    prog: &Expr,
    monad: &Expr,
    thms: &[VCGenSpecAttrSpecTheorem],
) -> MetaResult<SolveResult> {
    if !v.ctx().error_on_missing_spec() {
        return Ok(SolveResult::stop(StopReason::no_spec_found(
            prog.clone(),
            monad.clone(),
            LArray::from_vec(thms.to_vec()),
        )));
    }
    if thms.is_empty() {
        return throw_error(
            meta_v(v),
            m!("No spec found for program ", prog.clone(), "."),
        );
    }
    // `{thms.map (·.proof)}`: the array's `ToMessageData`, each proof by its instance.
    let inst =
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(lean_obj::Value::into_obj(
            lean_calls::lean::elab::tactic::r#do::attr::SPEC_ATTR_INST_TO_MESSAGE_DATA_SPEC_PROOF
                .get()
                .clone(),
        ));
    let mut mds = List::nil();
    for t in thms.iter().rev() {
        let md = lean_types::lean::message::MessageData::from_obj(
            inst.apply1(lean_obj::Value::into_obj(t.proof().clone())),
        );
        mds = List::cons(md, mds);
    }
    let proofs_md = lean_calls::lean::message::of_list(mds);
    throw_error(
        meta_v(v),
        m!(
            "No spec applicable to program ",
            prog.clone(),
            " in monad ",
            monad.clone(),
            ". Candidates were ",
            proofs_md,
            "."
        ),
    )
}

/// `matchesUntilPattern prog`: whether the program matches the `until` pattern.
pub fn matches_until_pattern(v: &mut VCGenM<'_>, prog: &Expr) -> MetaResult<bool> {
    let Some(pat) = v.ctx().until_pat_q().get().cloned() else {
        return Ok(false);
    };
    if slean_sym::pattern::pattern_match_q(sym_v(v), &pat, prog, true)?.is_some() {
        trace(meta_v(v), TRACE_VCGEN.get(), || {
            m!(
                "`until` pattern matched program ",
                prog.clone(),
                "; stopping"
            )
        })?;
        return Ok(true);
    }
    Ok(false)
}

/// `simpGoalTelescope goal` (`Lean.Elab.Tactic.VCGen.Util`, compiled).
fn simp_goal_telescope(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
) -> MetaResult<lean_types::lean::meta::sym::simp::goal::SimpGoalResult> {
    lean_calls::lean::elab::tactic::vc_gen::util::simp_goal_telescope(v, goal.clone())
}

/// `forallIntro? oldGoal target`: a `∀` target simplified and its binders introduced.
pub fn forall_intro_q(
    v: &mut VCGenM<'_>,
    old_goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<List<MVarId>>> {
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    if !matches!(target.view(), ExprView::ForallE { .. }) {
        return Ok(None);
    }
    let r = simp_goal_telescope(v, old_goal)?;
    let mut goal = match r.view() {
        SimpGoalResultView::Closed => return Ok(Some(List::nil())),
        SimpGoalResultView::Goal { mvar_id } => mvar_id.clone(),
        SimpGoalResultView::NoProgress => old_goal.clone(),
        _ => unreachable!(),
    };
    let mut target = get_type(meta_v(v), &goal)?;
    while matches!(target.view(), ExprView::ForallE { .. }) {
        let n = super::util::num_binders_to_intro(&target);
        let goal2 = if n == 0 {
            split_prod_binder(v, &goal, &target)?
        } else {
            super::util::intros_hygienic_n(v, &goal, n)?
        };
        if crate::util::name_eq(goal2.name(), goal.name()) {
            break;
        }
        goal = goal2;
        target = get_type(meta_v(v), &goal)?;
    }
    if crate::util::name_eq(goal.name(), old_goal.name()) {
        return throw_error(
            meta_v(v),
            m!(
                "Failed to intro forall target ",
                lean_types::lean::message::MessageData::of_goal(goal.clone())
            ),
        );
    }
    Ok(Some(List::cons(goal, List::nil())))
}

/// `wpMatch? goal info`: an `ite`/`dite`/`cond`/match program split, or a matcher with a concrete
/// discriminant iota-reduced.
pub fn wp_match_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<List<MVarId>>> {
    use lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfoView;
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    let prog = super::wp_app::prog(info);
    let Some(split_info) = crate::do_::vc_gen::split::get_split_info_q(meta_v(v), &prog)? else {
        return Ok(None);
    };
    if matches!(split_info.view(), SplitInfoView::Matcher { .. }) {
        let r = meta_v(v)
            .with_reducible(|m| lean_calls::lean::meta::whnf::reduce_rec_matcher_q(m, &prog))?;
        if let Some(prog2) = r.get().cloned() {
            let prog2 = share_common_inc(sym_v(v), prog2)?;
            let g = replace_prog_def_eq(v, goal, info, &prog2)?;
            return Ok(Some(List::cons(g, List::nil())));
        }
    }
    let rule =
        lean_calls::lean::elab::tactic::vc_gen::rule_cache::mk_backward_rule_for_split_cached(
            v,
            split_info,
            info.clone(),
        )?;
    let desc = m!(
        "split rule for",
        slean_core::rt::message::indent_expr(&prog)
    );
    let r = backward_rule_apply_checked(v, &rule, goal, Some(desc))?;
    let ApplyResultView::Goals { mvar_ids } = r.view() else {
        return throw_error(
            meta_v(v),
            m!(
                "Failed to apply split rule for ",
                slean_core::rt::message::indent_expr(&prog)
            ),
        );
    };
    let goals: Vec<MVarId> = mvar_ids.iter().cloned().collect();
    let mut simp_goals: Vec<MVarId> = Vec::new();
    for g in goals {
        let r = simp_goal_telescope(v, &g)?;
        match r.view() {
            SimpGoalResultView::Goal { mvar_id } => simp_goals.push(mvar_id.clone()),
            SimpGoalResultView::NoProgress => simp_goals.push(g),
            SimpGoalResultView::Closed => continue,
            _ => unreachable!(),
        }
    }
    Ok(Some(List::from_vec(simp_goals)))
}

/// `[g]`.
fn one(g: MVarId) -> List<MVarId> {
    List::cons(g, List::nil())
}

/// `solve scope goal`: the main VC generation step on `goal`.
pub fn solve(v: &mut VCGenM<'_>, scope: &Scope, goal: &MVarId) -> MetaResult<SolveResult> {
    with_mvar_context_v(v, goal, |v| {
        if super::context::out_of_fuel(v) {
            return Ok(SolveResult::stop(StopReason::out_of_fuel()));
        }
        let target = get_type(meta_v(v), goal)?;
        trace(meta_v(v), TRACE_VCGEN.get(), || {
            m!("🎯 Target: ", target.clone())
        })?;
        // Phase 1: simplify `target` until it is of the form `pre ⊑ rhs`.
        if let Some(g) = consume_mdata_q(v, goal, &target)? {
            return Ok(SolveResult::goals(scope.clone(), one(g)));
        }
        if let Some(g) = super::binder_name::consume_binder_name_hint_q(v, goal, &target)? {
            return Ok(SolveResult::goals(scope.clone(), one(g)));
        }
        if let Some(gs) = forall_intro_q(v, goal, &target)? {
            return Ok(SolveResult::goals(scope.clone(), gs));
        }
        if let Some(g) = target_let_intro_q(v, goal, &target)? {
            return Ok(SolveResult::goals(scope.clone(), one(g)));
        }
        if let Some(g) = triple_unfold_q(v, goal, &target)? {
            return Ok(SolveResult::goals(scope.clone(), one(g)));
        }
        if let Some(g) = bare_wp_to_le_q(v, goal, &target)? {
            return Ok(SolveResult::goals(scope.clone(), one(g)));
        }
        if let Some(gs) = lifted_hyp_bare_q(v, scope, goal, &target)? {
            return Ok(SolveResult::goals(scope.clone(), gs));
        }
        if let Some(g) = instantiate_goal_q(v, goal, &target)? {
            return Ok(SolveResult::goals(scope.clone(), one(g)));
        }
        let Some(args) = match_expr(&target, PARTIAL_ORDER_REL.get(), 4) else {
            return Ok(SolveResult::stop(StopReason::no_entailment(target)));
        };
        let (alpha, inst, pre, rhs) = (&args[0], &args[1], &args[2], &args[3]);
        // Phase 2: close reflexive goals, then drive `pre` toward `⊤`.
        if let Some(gs) = rfl_q(v, goal)? {
            return Ok(SolveResult::goals(scope.clone(), gs));
        }
        if let Some((scope2, gs)) = normalize_pre_q(v, scope, goal, alpha, pre, &target)? {
            return Ok(SolveResult::goals(scope2, gs));
        }
        // Collect new local specs before any strategy that may emit multiple subgoals or apply a
        // registered spec.
        let scope = super::context::scope_collect_local_specs(v, scope, goal)?;
        // Phase 3: shape the `rhs`.
        if let Some(g) =
            super::entails::head_reduce_fst_rhs_q(v, goal, &target, alpha, inst, pre, rhs)?
        {
            return Ok(SolveResult::goals(scope, one(g)));
        }
        let r = lean_calls::lean::elab::tactic::vc_gen::entails::split_lattice_op_q(
            v,
            goal.clone(),
            rhs.clone(),
        )?;
        if let Some(gs) = r.get().cloned() {
            return Ok(SolveResult::goals(scope, gs));
        }
        if let Some(gs) = super::entails::split_forall_le_q(v, goal, rhs)? {
            return Ok(SolveResult::goals(scope, gs));
        }
        if let Some(gs) = lifted_hyp_q(v, &scope, goal, alpha, pre, rhs)? {
            return Ok(SolveResult::goals(scope, gs));
        }
        // Phase 4: wp decomposition.
        if let Some(info) = is_wp_app_q(rhs) {
            let prog = super::wp_app::prog(&info);
            trace(meta_v(v), TRACE_VCGEN.get(), || {
                m!("📜 Program: ", prog.clone())
            })?;
            if matches_until_pattern(v, &prog)? {
                return Ok(SolveResult::stop(StopReason::until_pattern_matched(
                    super::wp_app::m(&info),
                )));
            }
            if let Some(g) = wp_consume_mdata_q(v, goal, &info)? {
                return Ok(SolveResult::goals(scope, one(g)));
            }
            if let Some(g) = wp_let_q(v, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, one(g)));
            }
            let r = lean_calls::lean::elab::tactic::vc_gen::solve::wp_simp_state_args_q(
                v,
                goal.clone(),
                info.clone(),
            )?;
            if let Some(gs) = r.get().cloned() {
                return Ok(SolveResult::goals(scope, gs));
            }
            if let Some(gs) = wp_match_q(v, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, gs));
            }
            if let Some(g) = wp_fvar_zeta_q(v, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, one(g)));
            }
            if let Some(g) = wp_head_reduce_q(v, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, one(g)));
            }
            let f = get_app_fn(&prog);
            if matches!(f.view(), ExprView::Const { .. } | ExprView::Fvar { .. }) {
                super::context::burn_one(v);
                return lean_calls::lean::elab::tactic::vc_gen::solve::apply_specs(
                    v,
                    scope,
                    goal.clone(),
                    info,
                );
            }
            return stop_or_error_on_missing_spec(v, &prog, &super::wp_app::m(&info), &[]);
        }
        Ok(SolveResult::stop(StopReason::no_progress(
            pre.clone(),
            rhs.clone(),
        )))
    })
}

/// The generated entries' signatures (ports.txt, src/gen/exports.rs).
pub mod exports {
    use super::*;
    use lean_types::Prod;

    pub fn is_duplicable(e: &Expr) -> bool {
        super::is_duplicable(e)
    }

    pub fn consume_mdata_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::consume_mdata_q(
            v, &goal, target,
        )?))
    }

    pub fn split_prod_binder(v: &mut VCGenM<'_>, goal: MVarId, target: Expr) -> MetaResult<MVarId> {
        super::split_prod_binder(v, &goal, &target)
    }

    pub fn throw_if_unsupported_jp(v: &mut VCGenM<'_>, name: Name, val: &Expr) -> MetaResult<()> {
        super::throw_if_unsupported_jp(v, &name, val)
    }

    pub fn target_let_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::util::init();
        Ok(LOption::from_option(super::target_let_intro_q(
            v, &goal, &target,
        )?))
    }

    pub fn triple_unfold_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::util::init();
        Ok(LOption::from_option(super::triple_unfold_q(
            v, &goal, target,
        )?))
    }

    pub fn bare_wp_to_le_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::bare_wp_to_le_q(
            v, &goal, &target,
        )?))
    }

    pub fn rfl_q(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<LOption<List<MVarId>>> {
        Ok(LOption::from_option(super::rfl_q(v, &goal)?))
    }

    pub fn lifted_pre_for_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        e: &Expr,
    ) -> MetaResult<LOption<LocalDecl>> {
        Ok(LOption::from_option(super::lifted_pre_for_q(v, &scope, e)?))
    }

    pub fn lifted_hyp_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        alpha: &Expr,
        pre: Expr,
        rhs: Expr,
    ) -> MetaResult<LOption<List<MVarId>>> {
        Ok(LOption::from_option(super::lifted_hyp_q(
            v, &scope, &goal, alpha, &pre, &rhs,
        )?))
    }

    pub fn lifted_hyp_bare_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        target: Expr,
    ) -> MetaResult<LOption<List<MVarId>>> {
        Ok(LOption::from_option(super::lifted_hyp_bare_q(
            v, &scope, &goal, &target,
        )?))
    }

    pub fn set_app_arg(e: Expr, i: &Nat, n: &Nat, v: Expr) -> Expr {
        super::set_app_arg(
            &e,
            i.to_small().unwrap_or(usize::MAX),
            n.to_small().unwrap_or(usize::MAX),
            &v,
        )
    }

    pub fn instantiate_wp_prog_q(v: &mut VCGenM<'_>, rhs: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::instantiate_wp_prog_q(v, &rhs)?))
    }

    pub fn instantiate_goal_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::instantiate_goal_q(
            v, &goal, &target,
        )?))
    }

    pub fn strip_meet_top_pre_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::util::init();
        Ok(LOption::from_option(super::strip_meet_top_pre_q(
            v, &goal, &pre,
        )?))
    }

    pub fn of_prop_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: Expr,
    ) -> MetaResult<LOption<Prod<MVarId, FVarId>>> {
        crate::util::init();
        Ok(LOption::from_option(
            super::of_prop_pre_intro_q(v, &goal, &pre)?.map(|(g, h)| Prod::new(g, h)),
        ))
    }

    pub fn of_prop_meet_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: Expr,
    ) -> MetaResult<LOption<Prod<MVarId, FVarId>>> {
        crate::util::init();
        Ok(LOption::from_option(
            super::of_prop_meet_pre_intro_q(v, &goal, &pre)?.map(|(g, h)| Prod::new(g, h)),
        ))
    }

    pub fn i_sup_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::util::init();
        Ok(LOption::from_option(super::i_sup_pre_intro_q(
            v, &goal, pre,
        )?))
    }

    pub fn bare_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        alpha: &Expr,
        pre: &Expr,
    ) -> MetaResult<LOption<Prod<MVarId, FVarId>>> {
        crate::util::init();
        Ok(LOption::from_option(
            super::bare_pre_intro_q(v, &goal, alpha, pre)?.map(|(g, h)| Prod::new(g, h)),
        ))
    }

    pub fn normalize_pre_to_top_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: Expr,
        target: Expr,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::util::init();
        Ok(LOption::from_option(super::normalize_pre_to_top_q(
            v, &goal, &pre, &target,
        )?))
    }

    pub fn normalize_pre_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        alpha: &Expr,
        pre: Expr,
        target: Expr,
    ) -> MetaResult<LOption<Prod<Scope, List<MVarId>>>> {
        crate::util::init();
        Ok(LOption::from_option(
            super::normalize_pre_q(v, &scope, &goal, alpha, &pre, &target)?
                .map(|(s, gs)| Prod::new(s, gs)),
        ))
    }

    pub fn replace_prog_def_eq(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
        prog: Expr,
    ) -> MetaResult<MVarId> {
        super::replace_prog_def_eq(v, &goal, &info, &prog)
    }

    pub fn wp_consume_mdata_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::wp_consume_mdata_q(
            v, &goal, &info,
        )?))
    }

    pub fn wp_let_q(v: &mut VCGenM<'_>, goal: MVarId, info: WPApp) -> MetaResult<LOption<MVarId>> {
        crate::util::init();
        Ok(LOption::from_option(super::wp_let_q(v, &goal, &info)?))
    }

    pub fn wp_fvar_zeta_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::wp_fvar_zeta_q(
            v, &goal, &info,
        )?))
    }

    pub fn wp_head_reduce_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::wp_head_reduce_q(
            v, &goal, &info,
        )?))
    }

    pub fn stop_or_error_on_missing_spec(
        v: &mut VCGenM<'_>,
        prog: Expr,
        monad: Expr,
        thms: LArray<VCGenSpecAttrSpecTheorem>,
    ) -> MetaResult<SolveResult> {
        let thms: Vec<VCGenSpecAttrSpecTheorem> = thms.iter().cloned().collect();
        super::stop_or_error_on_missing_spec(v, &prog, &monad, &thms)
    }

    pub fn matches_until_pattern(v: &mut VCGenM<'_>, prog: Expr) -> MetaResult<bool> {
        super::matches_until_pattern(v, &prog)
    }

    pub fn forall_intro_q(
        v: &mut VCGenM<'_>,
        old_goal: MVarId,
        target: &Expr,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::util::init();
        Ok(LOption::from_option(super::forall_intro_q(
            v, &old_goal, target,
        )?))
    }

    pub fn wp_match_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::util::init();
        Ok(LOption::from_option(super::wp_match_q(v, &goal, &info)?))
    }

    pub fn solve(v: &mut VCGenM<'_>, scope: Scope, goal: MVarId) -> MetaResult<SolveResult> {
        crate::util::init();
        super::solve(v, &scope, &goal)
    }
}
