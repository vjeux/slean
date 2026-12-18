//! `Lean.Elab.Tactic.Do.Internal.VCGen.Solve` (`Lean/Elab/Tactic/Do/Internal/VCGen/Solve.lean`): the strategies of
//! `vcgen`'s main `solve` step.
//!
//! Stays compiled: `solve` itself, `forallIntro?` and `wpMatch?` (they run `simpGoalTelescope`),
//! the frame machinery (`withLetDeclsDND`, `elabFrame`, `matchFrame?`, `isFramedPost`,
//! `applyFrameRule`, `applySpec`, `applySpecs`).

use super::entails::{intro_pre, reduce_top_applied_pre_q, unfold_triple};
use super::handles::{meta_v, sym_v, with_mvar_context_v};
use super::reduce::get_app_rev_args;
use super::util::{
    backward_rule_apply, backward_rule_apply_checked, intros_excess_args,
    replace_target_def_eq_fast,
};
use super::wp_app::is_wp_app_q;
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::sym::alpha_share_builder::{mk_app_n_s, mk_app_rev_s};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::instantiate_mvars_s::instantiate_mvars_if_mvar_app_s;
use crate::sym::instantiate_s::{beta_rev_s, instantiate_rev_beta_s};
use crate::sym::sym_m::{share_common, share_common_inc};
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic_do::util::match_expr;
use crate::tactic_do::util::{
    consume_mdata, get_app_args, get_app_fn, is_app_of, mk_app_n, mk_const0, mvar_id_bang,
};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::attr::{
    InternalSpecAttrSpecTheorem, InternalSpecAttrSpecTheoremApi,
};
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::{
    BackwardRulesApi, ContextApi, Scope, ScopeApi,
};
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::solve::{
    SolveResult, SolveResultApi, SolveResultView, StopReason, StopReasonApi,
};
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::wp_app::{WPApp, WPAppApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::meta::sym::apply::ApplyResultView;
use lean_types::lean::meta::sym::intro::IntrosResultView;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

tactic_do_name! {
    OF_NAT_OF_NAT = "OfNat.ofNat",
    UPPER_ADJOINT = "Lean.Order.PreservesSup.upperAdjoint",
    TRIPLE = "Std.Internal.Do.Triple",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    TOP = "Lean.Order.top",
    OF_TOP_LE_PROP = "Lean.Order.of_top_le_prop",
    LE_OF_RIGHT = "Lean.Order.le_of_right",
    MEET = "Lean.Order.meet",
    OF_PROP = "Lean.Order.CompleteLattice.ofProp",
    TRUE = "True",
    TRUE_LE_OF_TOP_LE = "Lean.Order.true_le_of_top_le",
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

/// `throwIfUnsupportedJP name val`.
pub fn throw_if_unsupported_jp(v: &mut VCGenM<'_>, name: &Name, val: &Expr) -> MetaResult<()> {
    if v.ctx().use_jp()
        && crate::tactic_do::do_::vc_gen::basic::is_jp(name)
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
        Ok(Some(super::util::intros_hygienic(v, goal, &[])?))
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
    let top = crate::meta::app_builder::exports::mk_app_opt_m(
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
    let Some(hyp) = crate::data::vocab::local_context::find_q(lctx, fvar_id)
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
    crate::tactic_do::util::is_const_of(&calls::cleanup_annotations(e.clone()), TRUE.get())
}

/// `α.isProp`: `α` is `Sort 0`.
fn is_prop(e: &Expr) -> bool {
    matches!(e.view(), ExprView::Sort { u } if crate::tactic_do::util::level_is_zero(u))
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
            LE_OF_RIGHT.get(),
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
                crate::core::rt::message::indent_expr(target)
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
    let val = value.clone();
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
    let r = crate::sym::intro::intros(sym_v(v), goal, &LArray::from_vec(vec![]), true)?;
    match r.view() {
        IntrosResultView::Goal { mvar_id, .. } => Ok(Some(mvar_id.clone())),
        _ => throw_error(meta_v(v), m!("Failed to intro hoisted let")),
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
        crate::tactic_do::util::beta_rev(val, &get_app_rev_args(&prog)),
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
        crate::meta::whnf::exports::reduce_proj_q(m, f.clone())
    })?;
    let Some(f2) = r.get().cloned() else {
        return Ok(None);
    };
    let f2 = crate::sym::sym_m::entry_unfold_reducible(meta_v(v), f2)?;
    let f2 = share_common(sym_v(v), f2)?;
    let prog2 = beta_rev_s(sym_v(v), &f2, &LArray::from_vec(get_app_rev_args(&prog)))?;
    Ok(Some(replace_prog_def_eq(v, goal, info, &prog2)?))
}

/// `stopOrErrorOnMissingSpec prog monad thms`.
pub fn stop_or_error_on_missing_spec(
    v: &mut VCGenM<'_>,
    prog: &Expr,
    monad: &Expr,
    thms: &[InternalSpecAttrSpecTheorem],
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
    let mut mds = List::nil();
    for t in thms.iter().rev() {
        mds = List::cons(
            crate::tactic_do::do_::attr::spec_proof_to_message_data(t.proof()),
            mds,
        );
    }
    let proofs_md = crate::data::vocab::message::message_of_list(mds);
    throw_error(
        meta_v(v),
        m!(
            "No spec matching the monad ",
            monad.clone(),
            " found for program ",
            prog.clone(),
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
    if crate::sym::pattern::pattern_match_q(sym_v(v), &pat, prog, true)?.is_some() {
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

/// `simpGoalTelescope goal` (`Lean.Elab.Tactic.Do.Internal.VCGen.Util`, compiled).
fn simp_goal_telescope(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
) -> MetaResult<lean_types::lean::meta::sym::simp::goal::SimpGoalResult> {
    super::util::simp_goal_telescope(v, goal)
}

/// `forallIntro? goal target`: a `∀` target simplified and its binders introduced.
pub fn forall_intro_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<List<MVarId>>> {
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    if !matches!(target.view(), ExprView::ForallE { .. }) {
        return Ok(None);
    }
    let r = simp_goal_telescope(v, goal)?;
    let (goal, simped) = match r.view() {
        SimpGoalResultView::Closed => return Ok(Some(List::nil())),
        SimpGoalResultView::Goal { mvar_id } => (mvar_id.clone(), true),
        SimpGoalResultView::NoProgress => (goal.clone(), false),
        _ => unreachable!(),
    };
    let goal2 = super::util::intros_hygienic(v, &goal, &[])?;
    if !simped && crate::tactic_do::util::name_eq(goal2.name(), goal.name()) {
        return throw_error(
            meta_v(v),
            m!(
                "Failed to intro forall target ",
                lean_types::lean::message::MessageData::of_goal(goal.clone())
            ),
        );
    }
    Ok(Some(List::cons(goal2, List::nil())))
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
    let Some(split_info) =
        crate::tactic_do::do_::vc_gen::split::get_split_info_q(meta_v(v), &prog)?
    else {
        return Ok(None);
    };
    if matches!(split_info.view(), SplitInfoView::Matcher { .. }) {
        let r = meta_v(v)
            .with_reducible(|m| crate::meta::whnf::exports::reduce_rec_matcher_q(m, &prog))?;
        if let Some(prog2) = r.get().cloned() {
            let prog2 = share_common_inc(sym_v(v), prog2)?;
            let g = replace_prog_def_eq(v, goal, info, &prog2)?;
            return Ok(Some(List::cons(g, List::nil())));
        }
    }
    let rule = super::rule_cache::mk_backward_rule_for_split_cached(v, &split_info, &info.clone())?;
    let desc = m!(
        "split rule for",
        crate::core::rt::message::indent_expr(&prog)
    );
    let r = backward_rule_apply_checked(v, &rule, goal, Some(desc))?;
    let ApplyResultView::Goals { mvar_ids } = r.view() else {
        return throw_error(
            meta_v(v),
            m!(
                "Failed to apply split rule for ",
                crate::core::rt::message::indent_expr(&prog)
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
        let Some(args) = match_expr(&target, PARTIAL_ORDER_REL.get(), 4) else {
            return Ok(SolveResult::stop(StopReason::no_entailment(target)));
        };
        let (alpha, inst) = (&args[0], &args[1]);
        // A previous rule application may have assigned the entailment's sides to fresh
        // metavariables (e.g. a lattice-split operand). Instantiate those heads so the shape tests
        // below see the assigned form.
        let pre = &instantiate_mvars_if_mvar_app_s(sym_v(v), args[2].clone())?;
        let rhs = &instantiate_mvars_if_mvar_app_s(sym_v(v), args[3].clone())?;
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
            super::entails::reduce_epost_head_q(v, goal, &target, alpha, inst, pre, rhs)?
        {
            return Ok(SolveResult::goals(scope, one(g)));
        }
        let r = crate::tactic_do::vc_gen::entails::exports::split_lattice_op_q(
            v,
            goal.clone(),
            rhs.clone(),
        )?;
        if let Some(gs) = r.get().cloned() {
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
                return apply_frame_or_spec(v, &scope, goal, pre, &info);
            }
            return throw_error(
                meta_v(v),
                m!(
                    "Failed to decompose weakest precondition for ",
                    prog,
                    ". This should not happen."
                ),
            );
        }
        Ok(SolveResult::stop(StopReason::no_progress(
            pre.clone(),
            rhs.clone(),
        )))
    })
}

/// `isFramedPost post`: whether `post` is the post a frame residual leaves,
/// `fun a => PreservesSup.upperAdjoint (op frame) (Q a)`; such a program is already framed and is
/// not framed again.
pub fn is_framed_post(post: &Expr) -> bool {
    let body = match post.view() {
        ExprView::Lam { body, .. } => body.clone(),
        _ => post.clone(),
    };
    crate::tactic_do::util::is_const_of(get_app_fn(&consume_mdata(&body)), UPPER_ADJOINT.get())
}

/// `isStructuralCombinator prog`: whether the program's head is a monad structural combinator
/// (`bind`/`pure`/`map`/`seq`/`seqLeft`/`seqRight`), which decomposes through its own spec so that
/// frame inference reaches the leaf calls.
pub fn is_structural_combinator(prog: &Expr) -> bool {
    let ExprView::Const { decl_name, .. } = get_app_fn(prog).view() else {
        return false;
    };
    [
        &BIND_BIND,
        &PURE_PURE,
        &FUNCTOR_MAP,
        &SEQ_SEQ,
        &SEQ_RIGHT,
        &SEQ_LEFT,
    ]
    .iter()
    .any(|h| crate::tactic_do::util::name_eq(decl_name, h.get()))
}

tactic_do_name! {
    BIND_BIND = "Bind.bind",
    PURE_PURE = "Pure.pure",
    FUNCTOR_MAP = "Functor.map",
    SEQ_SEQ = "Seq.seq",
    SEQ_RIGHT = "SeqRight.seqRight",
    SEQ_LEFT = "SeqLeft.seqLeft",
}

/// `applyFrameRule goal info fp F`: the upper-adjoint frame rule for `fp`'s operator (built here,
/// as this runs only when a frame applies) applied to `goal`, its schematic frame variable (the
/// first goal) assigned `F`; the frame VCs, the frame condition and the precondition that carries
/// on to the program's own spec.
pub fn apply_frame_rule(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    info: &WPApp,
    fp: &lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProc,
    frame: &Expr,
) -> MetaResult<List<MVarId>> {
    use crate::data::vocab::message_format::indent_expr_port;
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProcApi;
    let mk_op_app_m =
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(fp.mk_op_app_m().clone());
    let op = mk_op_app_m
        .call(meta_v(v), vec![lean_obj::Value::into_obj(info.clone())])
        .map(<Expr as lean_obj::Value>::from_obj)
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let rule = super::rule_cache::mk_frame_backward_rule_cached(v, &op, info)?;
    let prog = super::wp_app::prog(info);
    let r = super::util::backward_rule_apply_checked(
        v,
        &rule,
        goal,
        Some(m!("frame rule for", indent_expr_port(prog.clone()))),
    )?;
    let goals = match r.view() {
        ApplyResultView::Goals { mvar_ids } if !mvar_ids.is_nil() => mvar_ids.clone(),
        _ => {
            return throw_error(
                meta_v(v),
                m!("frame: failed to apply rule for", indent_expr_port(prog)),
            );
        }
    };
    let mut it = goals.iter();
    let f_goal = it.next().cloned().expect("a non-empty goal list");
    // `f_goal` is the schematic frame variable, of the operator's resource type `R`; `F` was
    // inferred at that same `R`, so it assigns directly without a definitional-equality check.
    calls::assign(meta_v(v), &f_goal, frame.clone());
    Ok(List::from_vec(it.cloned().collect()))
}

/// `specPreOf? subgoals`: the spec precondition instantiated at the call site, the right-hand side
/// of the bare `pre ⊑ specPre` premise among a spec rule's subgoals (an assigned head metavariable
/// resolved).
pub fn spec_pre_of_q(v: &mut VCGenM<'_>, subgoals: &List<MVarId>) -> MetaResult<Option<Expr>> {
    for g in subgoals.iter() {
        let ty = get_type(meta_v(v), g)?;
        if let Some((_, _, _, spec_pre)) =
            crate::tactic_do::util::app_q4(&ty, PARTIAL_ORDER_REL.get())
        {
            return Ok(Some(instantiate_mvars_if_mvar_app_s(sym_v(v), spec_pre)?));
        }
    }
    Ok(None)
}

/// `Term.Context`'s `{}`, as the compiled code builds it (`autoBoundImplicitForbidden := fun _ =>
/// false`; the other fields their declared defaults).
pub fn term_context_default() -> lean_types::lean::elab::term::term_elab_m::Context {
    use lean_types::lean::elab::term::term_elab_m::{
        Context as TermContext, ContextApi as TermContextApi,
    };
    let forbidden = lean_obj::closure::Closure::from_fn(1, |_args| lean_obj::Obj::boxed(0));
    TermContext::mk(
        LOption::none(),
        List::nil(),
        true,
        true,
        LOption::none(),
        lean_obj::Value::into_obj(forbidden),
        lean_obj::Obj::boxed(1),
        lean_obj::Obj::boxed(1),
        true,
        true,
        false,
        false,
        false,
        false,
        LOption::none(),
        true,
        false,
        true,
        LArray::new(),
    )
}

/// `Term.State`'s `{}`.
pub fn term_state_default() -> lean_types::lean::elab::term::term_elab_m::TermState {
    use lean_types::lean::elab::term::term_elab_m::{TermState, TermStateApi};
    TermState::mk(
        List::nil(),
        lean_obj::Obj::boxed(1),
        List::nil(),
        List::nil(),
        List::nil(),
        lean_obj::Obj::boxed(1),
        List::nil(),
    )
}

/// `TermElabM.run' x` with the `{}` context and state, built as the compiled code builds them
/// (`Lean/Elab/Term/TermElabM.lean`'s field defaults; `autoBoundImplicitForbidden := fun _ =>
/// false`).
pub fn term_elab_run_default<R>(
    m: &mut lean_types::monad::MetaM<'_>,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = term_context_default();
    let st = term_state_default();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, m.reborrow(), |t| {
        let mut t2 = t.reborrow();
        x(&mut t2)
    });
    r
}

/// `withLetDeclsDND declInfos k`: each `name : type := value` brought into scope as a `let`
/// declaration, then `k` on the new free variables.
pub fn with_let_decls_dnd(
    v: &mut VCGenM<'_>,
    decl_infos: &[(Name, Expr, Expr)],
    k: &mut dyn FnMut(&mut VCGenM<'_>, &[Expr]) -> MetaResult<Expr>,
) -> MetaResult<Expr> {
    fn go(
        v: &mut VCGenM<'_>,
        decl_infos: &[(Name, Expr, Expr)],
        acc: &mut Vec<Expr>,
        k: &mut dyn FnMut(&mut VCGenM<'_>, &[Expr]) -> MetaResult<Expr>,
    ) -> MetaResult<Expr> {
        if acc.len() < decl_infos.len() {
            let (name, ty, val) = &decl_infos[acc.len()];
            let (ctx, fv) = meta_v(v).with_let_decl(
                name.clone(),
                ty.clone(),
                val.clone(),
                false,
                0,
                |m, fv| Ok((m.ctx().clone(), fv)),
            )?;
            super::handles::with_meta_ctx_v(v, &ctx, |v| {
                acc.push(fv);
                let r = go(v, decl_infos, acc, k);
                acc.pop();
                r
            })
        } else {
            let fvs = acc.clone();
            k(v, &fvs)
        }
    }
    go(v, decl_infos, &mut Vec::new(), k)
}

/// `elabFrame resourceTy entry res`: the matched `frames` alternative's frame term elaborated at
/// `resourceTy`, each named pattern variable `let`-bound to the subterm it matched.
pub fn elab_frame(
    v: &mut VCGenM<'_>,
    resource_ty: &Expr,
    entry: &lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::FrameEntry,
    res: &lean_types::lean::meta::sym::pattern::MatchUnifyResult,
) -> MetaResult<Expr> {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::FrameEntryApi;
    use lean_types::lean::meta::basic::ContextApi as MetaContextApi;
    use lean_types::lean::meta::sym::pattern::MatchUnifyResultApi;
    let mut decls = Vec::new();
    for (nm_q, arg) in entry.var_names().iter().zip(res.args().iter()) {
        if let Some(nm) = nm_q.get() {
            let ty = meta_v(v).infer_type(arg.clone())?;
            decls.push((nm.clone(), ty, arg.clone()));
        }
    }
    // `Meta.withDefault`
    let mctx = meta_v(v).ctx().clone();
    let cfg = crate::meta::basic_state::exports::config_with_key_set_transparency(
        lean_types::init::meta_types::TransparencyMode::Default,
        mctx.keyed_config().clone(),
    );
    let mctx = mctx.with_keyed_config(cfg);
    let frame_stx = entry.frame_stx().clone();
    let resource_ty = resource_ty.clone();
    super::handles::with_meta_ctx_v(v, &mctx, |v| {
        with_let_decls_dnd(v, &decls, &mut |v, fvs| {
            let fvs = LArray::from_vec(fvs.to_vec());
            let frame_expr = term_elab_run_default(meta_v(v), |t| {
                let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                    t,
                    frame_stx.clone(),
                    LOption::some(resource_ty.clone()),
                    true,
                    true,
                    LOption::none(),
                )?;
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(t, false)?;
                crate::meta::binding::exports::mk_let_fvars(
                    t.inner_mut(),
                    &fvs,
                    e,
                    true,
                    true,
                    lean_types::lean::expr::BinderInfo::from_repr(1),
                )
            })?;
            crate::sym::instantiate_mvars_s::instantiate_mvars_s(sym_v(v), frame_expr)
        })
    })
}

crate::tactic_do_name! {
    TRACE_VCGEN_SOLVE = "Elab.Tactic.Do.vcgen",
}

/// `matchFrame? resourceTy info`: the earliest unretired `frames` alternative matching the
/// program, its frame elaborated at `resourceTy`; the alternative is retired.
pub fn match_frame_q(
    v: &mut VCGenM<'_>,
    resource_ty: &Expr,
    info: &WPApp,
) -> MetaResult<Option<Expr>> {
    use crate::data::vocab::message_format::indent_expr_port;
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::{
        FrameDBApi, FrameEntry, FrameEntryApi, StateApi as VStateApi,
    };
    let db = v.state().frame_db().clone();
    let prog = super::wp_app::prog(info);
    // v4.33.1's `Sym.getMatch` reads no metavariable context (an empty one here).
    let mctx = crate::core::rt::imports::metavar_context_default();
    let idxs = lean_obj::retype::<_, LArray<Nat>>(crate::sym::simp::discr_tree::get_match(
        &mctx,
        lean_obj::retype_ref(db.tree()),
        &prog,
    ));
    let mut best: Option<(
        FrameEntry,
        lean_types::lean::meta::sym::pattern::MatchUnifyResult,
    )> = None;
    for src_idx in idxs.iter() {
        let Some(entry) = src_idx
            .to_small()
            .and_then(|i| db.entries().get(i))
            .cloned()
        else {
            continue;
        };
        if entry.retired() {
            continue;
        }
        if let Some(res) = crate::sym::pattern::pattern_match_q(sym_v(v), entry.pat(), &prog, true)?
        {
            let better = match &best {
                None => true,
                Some((b, _)) => entry.src_idx() < b.src_idx(),
            };
            if better {
                best = Some((entry, res));
            }
        }
    }
    let Some((entry, res)) = best else {
        return Ok(None);
    };
    let retired = entry.clone().with_retired(true);
    let idx = entry.src_idx().to_small().unwrap_or(usize::MAX);
    v.state().update(|st| {
        let db = st.frame_db().clone();
        let entries = if idx < db.entries().len() {
            db.entries().clone().set(idx, retired)
        } else {
            db.entries().clone()
        };
        st.with_frame_db(db.with_entries(entries))
    });
    let frame = elab_frame(v, resource_ty, &entry, &res)?;
    trace(v, TRACE_VCGEN_SOLVE.get(), || {
        m!(
            "`frames` matched ",
            prog.clone(),
            "; frame:",
            indent_expr_port(frame.clone())
        )
    })?;
    Ok(Some(frame))
}

/// `msg` for an `Array Expr` (`ofList (map ofExpr)`).
fn exprs_msg(es: &LArray<Expr>) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message::message_of_list(List::from_vec(
        es.iter()
            .map(|e| crate::data::vocab::message_format::of_expr_port(e.clone()))
            .collect(),
    ))
}

/// `toMessageData proof` for a spec proof.
fn spec_proof_msg(
    proof: &lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecProof,
) -> lean_types::lean::message::MessageData {
    crate::tactic_do::do_::attr::spec_proof_to_message_data(proof)
}

/// `findSpec scope prog monad`: the highest-priority `@[spec]` theorem matching `prog`, or the
/// missing-spec outcome; the scope's spec database (handed to `findSpecs` alone, so its in-place
/// internalization does not copy the tree) threaded back into the returned scope.
pub fn find_spec(
    v: &mut VCGenM<'_>,
    scope: &lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
    prog: &Expr,
    monad: &Expr,
) -> MetaResult<(
    lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
    Result<lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorem, SolveResult>,
)> {
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::ScopeApi;
    let specs = scope.specs().clone();
    let scope = scope.clone().with_specs(
        crate::lean_globals::lean::elab::tactic::r#do::attr::SPEC_ATTR_INST_INHABITED_SPEC_THEOREMS_
            .get()
            .default()
            .clone(),
    );
    let (result, specs) = super::spec_db::spec_theorems_find_specs(sym_v(v), specs, prog)?;
    let scope = scope.with_specs(specs);
    match result {
        Ok(thm) => Ok((scope, Ok(thm))),
        Err(thms) => {
            let res = stop_or_error_on_missing_spec(v, prog, monad, &thms)?;
            Ok((scope, Err(res)))
        }
    }
}

/// `applySpec scope goal info thm`: the cached backward rule of the selected `@[spec]` theorem
/// applied to the goal, its subgoals; the missing-spec outcome when no rule fits the goal's
/// monad.
pub fn apply_spec(
    v: &mut VCGenM<'_>,
    scope: &lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
    goal: &MVarId,
    info: &WPApp,
    thm: &lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorem,
) -> MetaResult<SolveResult> {
    use crate::data::vocab::message_format::indent_expr_port;
    use lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheoremApi;
    let prog = super::wp_app::prog(info);
    trace(v, TRACE_VCGEN_SOLVE.get(), || {
        m!(
            "Applying spec ",
            spec_proof_msg(thm.proof()),
            " for ",
            prog.clone(),
            ". Excess args: ",
            exprs_msg(info.excess_args())
        )
    })?;
    let rule = match super::rule_cache::mk_backward_rule_from_spec_cached(
        v,
        &thm.clone(),
        &info.clone(),
    ) {
        Ok(r) => r,
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            let target = crate::tactic::meta::tactic::util::get_type(meta_v(v), goal)?;
            return crate::tactic::meta::tactic::util::throw_error(
                meta_v(v),
                m!(
                    "Failed to construct rule ",
                    spec_proof_msg(thm.proof()),
                    " for ",
                    indent_expr_port(prog.clone()),
                    "\nerror: ",
                    crate::env::exception::to_message_data(ex),
                    "\ntarget:",
                    indent_expr_port(target),
                    "\nPred:",
                    indent_expr_port(super::wp_app::pred(info)),
                    "\nexcessArgs: ",
                    exprs_msg(info.excess_args())
                ),
            );
        }
    };
    let Some(rule) = rule else {
        let monad = super::wp_app::m(info);
        return stop_or_error_on_missing_spec(v, &prog, &monad, std::slice::from_ref(thm));
    };
    let r = super::util::backward_rule_apply_checked(
        v,
        &rule,
        goal,
        Some(m!("spec rule for", indent_expr_port(prog.clone()))),
    )?;
    match r.view() {
        ApplyResultView::Goals { mvar_ids } => {
            Ok(SolveResult::goals(scope.clone(), mvar_ids.clone()))
        }
        _ => {
            use lean_types::lean::meta::sym::apply::BackwardRuleApi as _;
            let rule_type = meta_v(v).infer_type(rule.expr().clone())?;
            let target = crate::tactic::meta::tactic::util::get_type(meta_v(v), goal)?;
            crate::tactic::meta::tactic::util::throw_error(
                meta_v(v),
                m!(
                    "Failed to apply rule ",
                    spec_proof_msg(thm.proof()),
                    " for ",
                    indent_expr_port(prog),
                    "\ntarget:",
                    indent_expr_port(target),
                    "\nPred:",
                    indent_expr_port(super::wp_app::pred(info)),
                    "\nexcessArgs: ",
                    exprs_msg(info.excess_args()),
                    "\nrule type:",
                    indent_expr_port(rule_type)
                ),
            )
        }
    }
}

/// `applyFrameOrSpec scope goal pre info`: a spec-ready program's `@[spec]` theorem selected, then
/// either framed or applied. A structural combinator or an already-framed residual applies its
/// spec directly. Otherwise the frame operator for the monad is selected (the `@[frameproc]`
/// registered for the program type, else the meet frame): an explicit `frames` clause frames
/// eagerly; failing that, the spec is applied speculatively and its precondition VC handed to the
/// frame procedure: no frame keeps the application, a frame `F` rolls it back and applies the frame
/// rule instead.
pub fn apply_frame_or_spec(
    v: &mut VCGenM<'_>,
    scope: &lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
    goal: &MVarId,
    pre: &Expr,
    info: &WPApp,
) -> MetaResult<SolveResult> {
    use crate::data::vocab::message_format::indent_expr_port;
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::ContextApi as VContextApi;
    use lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::{
        FrameProcApi, FrameProcsApi,
    };
    use slean_rt::containers::hash_map::HashMapExt;
    with_mvar_context_v(v, goal, |v| {
        let prog = super::wp_app::prog(info);
        let monad = super::wp_app::m(info);
        let (scope, spec) = find_spec(v, scope, &prog, &monad)?;
        let thm = match spec {
            Ok(thm) => thm,
            Err(res) => return Ok(res),
        };
        if is_structural_combinator(&prog) || is_framed_post(&super::wp_app::post(info)) {
            return apply_spec(v, &scope, goal, info, &thm);
        }
        let procs = v.ctx().frame_procs().by_prog().clone();
        let fp = match get_app_fn(&monad).view() {
            ExprView::Const { decl_name, .. } => procs.get(decl_name).cloned(),
            _ => None,
        }
        .unwrap_or_else(super::frame_proc::meet_frame_proc);
        let resource_ty_fn =
            <lean_obj::closure::Closure as Value>::from_obj(fp.resource_ty().clone());
        let resource_ty = resource_ty_fn
            .call(meta_v(v), vec![Value::into_obj(info.clone())])
            .map(<Expr as Value>::from_obj)
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        if let Some(frame) = match_frame_q(v, &resource_ty, info)? {
            let goals = apply_frame_rule(v, goal, info, &fp, &frame)?;
            return Ok(SolveResult::goals(scope, goals));
        }
        let Some(proc_) = fp.proc().get().cloned() else {
            return apply_spec(v, &scope, goal, info, &thm);
        };
        // Apply the spec speculatively, then let the frame procedure inspect its precondition VC.
        // No frame keeps the application; a frame rolls it back and frames instead.
        let saved = crate::meta::imports::save_state(meta_v(v))?;
        let res = apply_spec(v, &scope, goal, info, &thm)?;
        let SolveResultView::Goals { subgoals, .. } = res.view() else {
            return throw_error(
                meta_v(v),
                m!(
                    "vcgen: speculative spec application for",
                    indent_expr_port(prog),
                    " did not produce goals"
                ),
            );
        };
        let subgoals = subgoals.clone();
        let frame_q = match spec_pre_of_q(v, &subgoals)? {
            Some(spec_pre) => {
                let proc_ = <lean_obj::closure::Closure as Value>::from_obj(proc_);
                <LOption<Expr> as Value>::from_obj(
                    proc_
                        .call(
                            sym_v(v),
                            vec![
                                resource_ty.clone().into_obj(),
                                pre.clone().into_obj(),
                                info.clone().into_obj(),
                                spec_pre.into_obj(),
                            ],
                        )
                        .map_err(lean_types::lean::exception::Exception::from_obj)?,
                )
                .get()
                .cloned()
            }
            None => None,
        };
        let Some(frame) = frame_q else {
            return Ok(SolveResult::goals(scope, subgoals));
        };
        // Capture the frame before rolling back: `saved.restore` un-assigns the speculative
        // metavariables, so instantiate `F` against them now (and reshare).
        let frame = crate::sym::instantiate_mvars_s::instantiate_mvars_s(sym_v(v), frame)?;
        trace(v, TRACE_VCGEN_SOLVE.get(), || {
            m!(
                "`@[frameproc]` matched ",
                prog.clone(),
                "; frame:",
                indent_expr_port(frame.clone())
            )
        })?;
        crate::meta::imports::saved_state_restore(meta_v(v), saved)?;
        let goals = apply_frame_rule(v, goal, info, &fp, &frame)?;
        Ok(SolveResult::goals(scope, goals))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.isFramedPost",
        boxed
    )]
    pub fn is_framed_post(post: &Expr) -> bool {
        super::is_framed_post(post)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.applyFrameRule",
        boxed
    )]
    pub fn apply_frame_rule(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
        fp: lean_types::lean::elab::tactic::r#do::internal::vc_gen::frame_proc::FrameProc,
        frame: Expr,
    ) -> MetaResult<List<MVarId>> {
        crate::tactic_do::util::init();
        super::apply_frame_rule(v, &goal, &info, &fp, &frame)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.isStructuralCombinator",
        boxed
    )]
    pub fn is_structural_combinator(prog: &Expr) -> bool {
        super::is_structural_combinator(prog)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.specPreOf?",
        boxed
    )]
    pub fn spec_pre_of_q(v: &mut VCGenM<'_>, subgoals: List<MVarId>) -> MetaResult<LOption<Expr>> {
        crate::tactic_do::util::init();
        super::spec_pre_of_q(v, &subgoals).map(LOption::from_option)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.findSpec",
        boxed
    )]
    pub fn find_spec(
        v: &mut VCGenM<'_>,
        scope: lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
        prog: Expr,
        monad: Expr,
    ) -> MetaResult<
        Prod<
            lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
            lean_types::init::prelude::Except<
                SolveResult,
                lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorem,
            >,
        >,
    > {
        use lean_types::init::prelude::{Except, ExceptApi as _};
        crate::tactic_do::util::init();
        let (scope, r) = super::find_spec(v, &scope, &prog, &monad)?;
        let r = match r {
            Ok(thm) => Except::ok(thm),
            Err(res) => Except::error(res),
        };
        Ok(Prod::new(scope, r))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.withLetDeclsDND",
        boxed
    )]
    pub fn with_let_decls_dnd(
        v: &mut VCGenM<'_>,
        decl_infos: LArray<lean_types::Prod<Name, lean_types::Prod<Expr, Expr>>>,
        k: lean_obj::Obj,
    ) -> MetaResult<Expr> {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        let decls: Vec<(Name, Expr, Expr)> = decl_infos
            .iter()
            .map(|p| {
                (
                    p.fst().clone(),
                    p.snd().fst().clone(),
                    p.snd().snd().clone(),
                )
            })
            .collect();
        let k = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(k);
        super::with_let_decls_dnd(v, &decls, &mut |v, fvs| {
            k.call(
                v,
                vec![lean_obj::Value::into_obj(LArray::from_vec(fvs.to_vec()))],
            )
            .map(<Expr as lean_obj::Value>::from_obj)
            .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.elabFrame",
        boxed
    )]
    pub fn elab_frame(
        v: &mut VCGenM<'_>,
        resource_ty: Expr,
        entry: lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::FrameEntry,
        res: lean_types::lean::meta::sym::pattern::MatchUnifyResult,
    ) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::elab_frame(v, &resource_ty, &entry, &res)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.matchFrame?", boxed)]
    pub fn match_frame_q(
        v: &mut VCGenM<'_>,
        resource_ty: Expr,
        info: WPApp,
    ) -> MetaResult<LOption<Expr>> {
        crate::tactic_do::util::init();
        super::match_frame_q(v, &resource_ty, &info).map(LOption::from_option)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.applySpec",
        boxed
    )]
    pub fn apply_spec(
        v: &mut VCGenM<'_>,
        scope: lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
        goal: MVarId,
        info: WPApp,
        thm: lean_types::lean::elab::tactic::r#do::attr::InternalSpecAttrSpecTheorem,
    ) -> MetaResult<SolveResult> {
        crate::tactic_do::util::init();
        super::apply_spec(v, &scope, &goal, &info, &thm)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.applyFrameOrSpec",
        boxed
    )]
    pub fn apply_frame_or_spec(
        v: &mut VCGenM<'_>,
        scope: lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::Scope,
        goal: MVarId,
        pre: Expr,
        info: WPApp,
    ) -> MetaResult<SolveResult> {
        crate::tactic_do::util::init();
        super::apply_frame_or_spec(v, &scope, &goal, &pre, &info)
    }
    use lean_types::Prod;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.isDuplicable",
        boxed
    )]
    pub fn is_duplicable(e: &Expr) -> bool {
        super::is_duplicable(e)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.throwIfUnsupportedJP", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn throw_if_unsupported_jp(v: &mut VCGenM<'_>, name: Name, val: &Expr) -> MetaResult<()> {
        super::throw_if_unsupported_jp(v, &name, val)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.targetLetIntro?",
        boxed
    )]
    pub fn target_let_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::target_let_intro_q(
            v, &goal, &target,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.tripleUnfold?",
        boxed
    )]
    pub fn triple_unfold_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::triple_unfold_q(
            v, &goal, target,
        )?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.bareWPToLe?", boxed, red_arg(x0, x1, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn bare_wp_to_le_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::bare_wp_to_le_q(
            v, &goal, &target,
        )?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.rfl?", boxed, red_arg(x0, x1 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn rfl_q(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<LOption<List<MVarId>>> {
        Ok(LOption::from_option(super::rfl_q(v, &goal)?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.liftedPreFor?", boxed, red_arg(x0, x1 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn lifted_pre_for_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        e: &Expr,
    ) -> MetaResult<LOption<LocalDecl>> {
        Ok(LOption::from_option(super::lifted_pre_for_q(v, &scope, e)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.liftedHyp?",
        boxed
    )]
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

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.liftedHypBare?",
        boxed
    )]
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

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.stripMeetTopPre?",
        boxed
    )]
    pub fn strip_meet_top_pre_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::strip_meet_top_pre_q(
            v, &goal, &pre,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.ofPropPreIntro?",
        boxed
    )]
    pub fn of_prop_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: Expr,
    ) -> MetaResult<LOption<Prod<MVarId, FVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::of_prop_pre_intro_q(v, &goal, &pre)?.map(|(g, h)| Prod::new(g, h)),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.barePreIntro?",
        boxed
    )]
    pub fn bare_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        alpha: &Expr,
        pre: &Expr,
    ) -> MetaResult<LOption<Prod<MVarId, FVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::bare_pre_intro_q(v, &goal, alpha, pre)?.map(|(g, h)| Prod::new(g, h)),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.normalizePreToTop?",
        boxed
    )]
    pub fn normalize_pre_to_top_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: Expr,
        target: Expr,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::normalize_pre_to_top_q(
            v, &goal, &pre, &target,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.normalizePre?",
        boxed
    )]
    pub fn normalize_pre_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        alpha: &Expr,
        pre: Expr,
        target: Expr,
    ) -> MetaResult<LOption<Prod<Scope, List<MVarId>>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::normalize_pre_q(v, &scope, &goal, alpha, &pre, &target)?
                .map(|(s, gs)| Prod::new(s, gs)),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.replaceProgDefEq",
        boxed
    )]
    pub fn replace_prog_def_eq(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
        prog: Expr,
    ) -> MetaResult<MVarId> {
        super::replace_prog_def_eq(v, &goal, &info, &prog)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.wpConsumeMData?",
        boxed
    )]
    pub fn wp_consume_mdata_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::wp_consume_mdata_q(
            v, &goal, &info,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.wpLet?",
        boxed
    )]
    pub fn wp_let_q(v: &mut VCGenM<'_>, goal: MVarId, info: WPApp) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::wp_let_q(v, &goal, &info)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.wpFVarZeta?",
        boxed
    )]
    pub fn wp_fvar_zeta_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::wp_fvar_zeta_q(
            v, &goal, &info,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.wpHeadReduce?",
        boxed
    )]
    pub fn wp_head_reduce_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::wp_head_reduce_q(
            v, &goal, &info,
        )?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.stopOrErrorOnMissingSpec", boxed, red_arg(x0, x1, x2, x3 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
    pub fn stop_or_error_on_missing_spec(
        v: &mut VCGenM<'_>,
        prog: Expr,
        monad: Expr,
        thms: LArray<InternalSpecAttrSpecTheorem>,
    ) -> MetaResult<SolveResult> {
        let thms: Vec<InternalSpecAttrSpecTheorem> = thms.iter().cloned().collect();
        super::stop_or_error_on_missing_spec(v, &prog, &monad, &thms)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.matchesUntilPattern", boxed, red_arg(x0, x1 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn matches_until_pattern(v: &mut VCGenM<'_>, prog: Expr) -> MetaResult<bool> {
        super::matches_until_pattern(v, &prog)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.forallIntro?",
        boxed
    )]
    pub fn forall_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: &Expr,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::forall_intro_q(
            v, &goal, target,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Solve.0.Lean.Elab.Tactic.Do.Internal.VCGen.wpMatch?",
        boxed
    )]
    pub fn wp_match_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::wp_match_q(v, &goal, &info)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.solve", boxed)]
    pub fn solve(v: &mut VCGenM<'_>, scope: Scope, goal: MVarId) -> MetaResult<SolveResult> {
        crate::tactic_do::util::init();
        super::solve(v, &scope, &goal)
    }
}
