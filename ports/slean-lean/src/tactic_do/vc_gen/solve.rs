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
use crate::core::rt::trace::trace;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::sym::alpha_share_builder::{mk_app_n_s, mk_app_rev_s};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::instantiate_mvars_s::instantiate_mvars_if_mvar_app_s;
use crate::sym::instantiate_s::instantiate_rev_beta_s;
use crate::sym::sym_m::{share_common, share_common_inc};
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::util::{
    consume_mdata, get_app_args, get_app_fn, is_app_of, is_app_of_arity, mk_app_n, mk_const0,
    mvar_id_bang,
};
use crate::tactic_do_name;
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
use lean_types::lean::elab::term::term_elab_m::TermStateApi as _;
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::local_context::{LocalDecl, LocalDeclView};
use lean_types::lean::meta::sym::apply::ApplyResultView;
use lean_types::lean::meta::sym::intro::IntrosResultView;
use lean_types::monad::VCGenM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

tactic_do_name! {
    OF_NAT_OF_NAT = "OfNat.ofNat",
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
    TRACE_VCGEN = "Elab.Tactic.Do.vcgen",
    HAVE_VAL_CONGR_PRIME = "have_val_congr'",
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
        ExprView::App { .. } => {
            is_app_of(e, OF_NAT_OF_NAT.get())
                || crate::sym::lit_values::get_bitvec_value(e).is_some()
                || crate::sym::lit_values::get_char_value(e).is_some()
        }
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
                crate::data::vocab::expr_odb::app_spine_entries::update_app_bang_impl(
                    e,
                    r#fn.clone(),
                    v.clone(),
                )
            } else {
                let f2 = set_app_arg(r#fn, i, n.saturating_sub(1), v);
                crate::data::vocab::expr_odb::app_spine_entries::update_app_bang_impl(
                    e,
                    f2,
                    arg.clone(),
                )
            }
        }
        _ => e.clone(),
    }
}

/// `instantiateWPProg? rhs`: an assigned metavariable in the program of a `wp` application
/// instantiated.
pub fn instantiate_wp_prog_q(v: &mut VCGenM<'_>, rhs: &Expr) -> MetaResult<Option<Expr>> {
    if !crate::core::rt::views::ExprExt::has_mvar(rhs) {
        return Ok(None);
    }
    let args = get_app_args(rhs);
    let n = args.len();
    if !(n > 7 && crate::tactic_do::util::is_const_of(get_app_fn(rhs), STD_WP_WP.get())) {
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

/// `instantiateGoal? goal target`: the heads of the entailment's components reduced (assigned
/// metavariables instantiated), so the following steps see the assigned form.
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
    let alpha2 = reduce_head(sym_v(v), alpha)?;
    let pre2 = reduce_head(sym_v(v), pre)?;
    let rhs2 = reduce_head(sym_v(v), rhs)?;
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
) -> MetaResult<Option<MVarId>> {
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
) -> MetaResult<Option<MVarId>> {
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
) -> MetaResult<Option<MVarId>> {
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

fn fvar_cmp_vcgen(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    use lean_obj::Value as _;
    slean_leanobj::expr_lt::name_cmp(a.name().as_obj(), b.name().as_obj())
}

/// `recordEqs scope goal start` (Lean v4.38 `VCGen/Solve.lean`): record `h : x = t` hypotheses from
/// `start` onward into `scope.eqs` (and `scope.substs` when no other local mentions `x` and `t` has
/// no metavariables).
fn record_eqs(v: &mut VCGenM<'_>, scope: &Scope, goal: &MVarId, start: usize) -> MetaResult<Scope> {
    use lean_obj::Value as _;
    use lean_types::Prod;
    use lean_types::lean::elab::tactic::vc_gen::context::ScopeApi as _;
    use lean_types::lean::local_context::LocalDeclView;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    with_mvar_context_v(v, goal, |v| {
        let lctx = meta_v(v).lctx().clone();
        let decls = crate::tactic::calls::lctx_decls(&lctx);
        let mut eqs = TreeMap::<FVarId, Prod<Expr, FVarId>>::from_obj(scope.eqs().clone());
        let mut substs = TreeMap::<FVarId, Prod<Expr, FVarId>>::from_obj(scope.substs().clone());
        for d in &decls {
            let (idx, fvar_id, ty) = match d.view() {
                LocalDeclView::Cdecl {
                    index,
                    fvar_id,
                    r#type,
                    ..
                }
                | LocalDeclView::Ldecl {
                    index,
                    fvar_id,
                    r#type,
                    ..
                } => (
                    index.to_small().unwrap_or(0),
                    fvar_id.clone(),
                    r#type.clone(),
                ),
                _ => continue,
            };
            if idx < start {
                continue;
            }
            let Some((x_id, t)) = super::entails::fvar_eq_q(&ty) else {
                continue;
            };
            eqs = eqs.insert(
                &fvar_cmp_vcgen,
                x_id.clone(),
                Prod::new(t.clone(), fvar_id.clone()),
            );
            let x_start = crate::data::vocab::local_context::find_q_export(&lctx, &x_id)
                .get()
                .map(|xd| match xd.view() {
                    LocalDeclView::Cdecl { index, .. } | LocalDeclView::Ldecl { index, .. } => {
                        index.to_small().unwrap_or(0) + 1
                    }
                    _ => 0,
                })
                .unwrap_or(0);
            let mut mentioned = false;
            for d2 in &decls {
                let (idx2, fvar_id2, ty2, val2) = match d2.view() {
                    LocalDeclView::Cdecl {
                        index,
                        fvar_id,
                        r#type,
                        ..
                    } => (index.to_small().unwrap_or(0), fvar_id, r#type, None),
                    LocalDeclView::Ldecl {
                        index,
                        fvar_id,
                        r#type,
                        value,
                        ..
                    } => (index.to_small().unwrap_or(0), fvar_id, r#type, Some(value)),
                    _ => continue,
                };
                if idx2 < x_start || fvar_id2.name() == fvar_id.name() {
                    continue;
                }
                if crate::data::vocab::expr2::contains_fvar(ty2, &x_id)
                    || val2.is_some_and(|vl| crate::data::vocab::expr2::contains_fvar(vl, &x_id))
                {
                    mentioned = true;
                    break;
                }
            }
            if !mentioned && !crate::data::vocab::expr::has_mvar(&t) {
                substs = substs.insert(&fvar_cmp_vcgen, x_id, Prod::new(t, fvar_id));
            }
        }
        Ok(scope
            .clone()
            .with_eqs(eqs.into_obj())
            .with_substs(substs.into_obj()))
    })
}

/// `liftPre scope goal` (Lean v4.38 `VCGen/Solve.lean`): introduce `φ → rhs` left by `introPre`
/// via `forallIntro?` (looping while target is `∀`), recording the newest local in `lastLiftedPre?`.
fn lift_pre(v: &mut VCGenM<'_>, scope: &Scope, goal: &MVarId) -> MetaResult<(Scope, List<MVarId>)> {
    use lean_types::lean::local_context::LocalDeclView;
    let n = crate::data::vocab::local_context::num_indices_export(
        crate::meta::imports::mvar_id_get_decl(meta_v(v), goal.clone())?.lctx(),
    )
    .to_small()
    .unwrap_or(0);
    let mut scope = scope.clone();
    let mut g = goal.clone();
    loop {
        let ty = get_type(meta_v(v), &g)?;
        if !matches!(ty.view(), ExprView::ForallE { .. }) {
            break;
        }
        let Some((scope2, gs)) = forall_intro_q(v, &scope, &g, &ty)? else {
            return throw_error(
                meta_v(v),
                m!(
                    "Failed to intro the lifted precondition of ",
                    lean_types::lean::message::MessageData::of_goal(goal.clone())
                ),
            );
        };
        scope = scope2;
        let gs_vec: Vec<MVarId> = gs.iter().cloned().collect();
        if gs_vec.len() != 1 {
            return Ok((scope, gs));
        }
        g = gs_vec[0].clone();
    }
    let lctx = crate::meta::imports::mvar_id_get_decl(meta_v(v), g.clone())?
        .lctx()
        .clone();
    if crate::data::vocab::local_context::num_indices_export(&lctx)
        .to_small()
        .unwrap_or(0)
        == n
    {
        return Ok((scope, one(g)));
    }
    let last = crate::data::vocab::local_context::last_decl(&lctx)
        .get()
        .map(|decl| match decl.view() {
            LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
                fvar_id.clone()
            }
            _ => unreachable!(),
        });
    let scope = match last {
        Some(h) => scope.with_last_lifted_pre_q(LOption::some(h)),
        None => scope,
    };
    Ok((scope, one(g)))
}

/// `MatcherApp.toExprS m`: rebuild `MatcherApp` via `SymM` builders.
fn matcher_app_to_expr_s(
    s: &mut lean_types::monad::SymM<'_>,
    m: &lean_types::lean::meta::r#match::matcher_app::basic::MatcherApp,
) -> MetaResult<Expr> {
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    let lvls = List::from_vec(m.matcher_levels().iter().cloned().collect());
    let head = crate::sym::alpha_share_builder::mk_const_s(s, m.matcher_name().clone(), lvls)?;
    let mut args: Vec<Expr> = m.params().iter().cloned().collect();
    args.push(m.motive().clone());
    args.extend(m.discrs().iter().cloned());
    args.extend(m.alts().iter().cloned());
    args.extend(m.remaining().iter().cloned());
    mk_app_n_s(s, head, &LArray::from_vec(args))
}

/// `reduceMatchByEq? scope splitInfo e` (Lean v4.38 `VCGen/Solve.lean`).
fn reduce_match_by_eq_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    split_info: &lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
    e: &Expr,
) -> MetaResult<Option<(Expr, Expr)>> {
    use lean_obj::Value as _;
    use lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfoView;
    use lean_types::lean::elab::tactic::vc_gen::context::ScopeApi as _;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    let SplitInfoView::Matcher { matcher_app } = split_info.view() else {
        return Ok(None);
    };
    let eqs = TreeMap::<FVarId, lean_types::Prod<Expr, FVarId>>::from_obj(scope.eqs().clone());
    if eqs.is_empty() || crate::tactic_do::do_::vc_gen::split::res_ty(split_info).is_none() {
        return Ok(None);
    }
    let discrs: Vec<Expr> = matcher_app.discrs().iter().cloned().collect();
    for (i, x) in discrs.iter().enumerate() {
        let ExprView::Fvar { fvar_id: x_id } = x.view() else {
            continue;
        };
        let Some(pair) = eqs.get(&fvar_cmp_vcgen, x_id) else {
            continue;
        };
        let t = pair.fst().clone();
        let h_id = pair.snd().clone();
        let with_discr = |d: Expr| {
            let mut ds = discrs.clone();
            ds[i] = d;
            matcher_app.clone().with_discrs(LArray::from_vec(ds))
        };
        let cand = matcher_app_to_expr_s(sym_v(v), &with_discr(t.clone()))?;
        let Some(e2) = super::reduce::reduce_head_q(sym_v(v), &cand)? else {
            continue;
        };
        let x_ty = crate::sym::infer_type::infer_type(sym_v(v), x.clone())?;
        let e_ty = crate::sym::infer_type::infer_type(sym_v(v), e.clone())?;
        let ux = crate::sym::infer_type::get_level(sym_v(v), x_ty.clone())?;
        let ue = crate::sym::infer_type::get_level(sym_v(v), e_ty.clone())?;
        let body = crate::meta_match::match_::matcher_app::basic::exports::to_expr(with_discr(
            Expr::bvar(Nat::small(0)),
        ));
        let f = Expr::lam(
            crate::core::rt::names::name(&["x"]),
            x_ty.clone(),
            body,
            BinderInfo::Default,
        );
        let prf = mk_app_n(
            Expr::r#const(
                crate::core::rt::names::name(&["congrArg"]),
                List::cons(ux, List::cons(ue, List::nil())),
            ),
            &[x_ty, e_ty, x.clone(), t, f, Expr::fvar(h_id)],
        );
        return Ok(Some((e2, prf)));
    }
    Ok(None)
}

/// `replaceTargetCongr goal α a a' C target' prf` (Lean v4.38 `VCGen/Solve.lean`).
#[allow(clippy::too_many_arguments)]
fn replace_target_congr(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    alpha: &Expr,
    a: &Expr,
    a2: &Expr,
    c: Expr,
    target2: Expr,
    prf: Expr,
) -> MetaResult<MVarId> {
    let target = get_type(meta_v(v), goal)?;
    let tag = crate::tactic::meta::tactic::util::get_tag(meta_v(v), goal)?;
    let g2 = calls::mk_fresh_expr_synthetic_opaque_mvar(meta_v(v), target2.clone(), tag)?;
    let u = crate::sym::infer_type::get_level(sym_v(v), alpha.clone())?;
    let h_eq = mk_app_n(
        Expr::r#const(
            crate::core::rt::names::name(&["congrArg"]),
            List::cons(
                u,
                List::cons(
                    lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero()),
                    List::nil(),
                ),
            ),
        ),
        &[
            alpha.clone(),
            Expr::sort(lean_types::lean::level::Level::zero()),
            a.clone(),
            a2.clone(),
            c,
            prf,
        ],
    );
    let val = mk_app_n(
        Expr::r#const(
            crate::core::rt::names::name(&["Eq", "mpr"]),
            List::cons(lean_types::lean::level::Level::zero(), List::nil()),
        ),
        &[target, target2, h_eq, g2.clone()],
    );
    calls::assign(meta_v(v), goal, val);
    Ok(crate::data::vocab::expr::mvar_id_bang(&g2))
}

fn non_dependent_domains_q(mut ty: Expr, n: usize) -> Option<Vec<Expr>> {
    let mut acc = Vec::with_capacity(n);
    for _ in 0..n {
        match ty.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                if crate::data::vocab::expr::has_loose_bvars(body) {
                    return None;
                }
                acc.push(binder_type.clone());
                ty = body.clone();
            }
            _ => return None,
        }
    }
    Some(acc)
}

fn split_info_extra_args_len(
    split_info: &lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
) -> usize {
    use lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfoView;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    match split_info.view() {
        SplitInfoView::Ite { e } | SplitInfoView::Dite { e } => {
            crate::data::vocab::expr::get_app_num_args(e)
                .to_small()
                .unwrap_or(0)
                .saturating_sub(5)
        }
        SplitInfoView::Cond { e } => crate::data::vocab::expr::get_app_num_args(e)
            .to_small()
            .unwrap_or(0)
            .saturating_sub(4),
        SplitInfoView::Matcher { matcher_app } => matcher_app.remaining().len(),
        _ => 0,
    }
}

fn split_info_discrs_have_fvar(
    split_info: &lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfo,
) -> bool {
    use lean_types::lean::elab::tactic::r#do::vc_gen::split::SplitInfoView;
    use lean_types::lean::meta::r#match::matcher_app::basic::MatcherAppApi as _;
    match split_info.view() {
        SplitInfoView::Ite { e } | SplitInfoView::Dite { e } | SplitInfoView::Cond { e } => {
            let d = crate::data::vocab::expr_odb::more_entries::get_arg_bang(
                e,
                &Nat::small(1),
                &crate::data::vocab::expr::get_app_num_args(e),
            );
            crate::data::vocab::expr::has_fvar(&d)
        }
        SplitInfoView::Matcher { matcher_app } => matcher_app
            .discrs()
            .iter()
            .any(|d| crate::data::vocab::expr::has_fvar(d)),
        _ => false,
    }
}

/// `assertionMatch? scope goal target inPre` (Lean v4.38 `VCGen/Solve.lean`).
fn assertion_match_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    target: &Expr,
    in_pre: bool,
) -> MetaResult<Option<List<MVarId>>> {
    let Some(args) = match_expr(target, PARTIAL_ORDER_REL.get(), 4) else {
        return Ok(None);
    };
    let c = get_app_fn(target).clone();
    let (alpha, inst, pre, rhs) = (&args[0], &args[1], &args[2], &args[3]);
    let e = if in_pre { pre } else { rhs };
    let Some(split_info) = crate::tactic_do::do_::vc_gen::split::get_split_info_q(meta_v(v), e)?
    else {
        return Ok(None);
    };
    if let Some((e2, prf)) = reduce_match_by_eq_q(v, scope, &split_info, e)? {
        let target2 = if in_pre {
            mk_app_n_s(
                sym_v(v),
                c.clone(),
                &LArray::from_vec(vec![alpha.clone(), inst.clone(), e2.clone(), rhs.clone()]),
            )?
        } else {
            mk_app_n_s(
                sym_v(v),
                c.clone(),
                &LArray::from_vec(vec![alpha.clone(), inst.clone(), pre.clone(), e2.clone()]),
            )?
        };
        let target_c = if in_pre {
            mk_app_n(
                c,
                &[
                    alpha.clone(),
                    inst.clone(),
                    Expr::bvar(Nat::small(0)),
                    rhs.clone(),
                ],
            )
        } else {
            mk_app_n(
                c,
                &[
                    alpha.clone(),
                    inst.clone(),
                    pre.clone(),
                    Expr::bvar(Nat::small(0)),
                ],
            )
        };
        let g = replace_target_congr(
            v,
            goal,
            alpha,
            e,
            &e2,
            Expr::lam(
                crate::core::rt::names::name(&["a"]),
                alpha.clone(),
                target_c,
                BinderInfo::Default,
            ),
            target2,
            prf,
        )?;
        return Ok(Some(one(g)));
    }
    if !split_info_discrs_have_fvar(&split_info) {
        return Ok(None);
    }
    let Some(res_ty) = crate::tactic_do::do_::vc_gen::split::res_ty(&split_info) else {
        return Ok(None);
    };
    let num_states = split_info_extra_args_len(&split_info);
    if non_dependent_domains_q(res_ty, num_states).is_none() {
        return Ok(None);
    }
    let rel = mk_app_n_s(
        sym_v(v),
        c,
        &LArray::from_vec(vec![alpha.clone(), inst.clone()]),
    )?;
    let rule = super::rule_cache::mk_backward_rule_for_assertion_split_cached(
        v,
        &split_info,
        &rel,
        num_states,
        in_pre,
    )?;
    let desc = m!("split rule for", crate::core::rt::message::indent_expr(e));
    let r = backward_rule_apply_checked(v, &rule, goal, Some(desc))?;
    let ApplyResultView::Goals { mvar_ids } = r.view() else {
        return throw_error(
            meta_v(v),
            m!(
                "Failed to apply split rule for ",
                crate::core::rt::message::indent_expr(e)
            ),
        );
    };
    Ok(Some(mvar_ids.clone()))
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
    if let Some(g) = strip_meet_top_pre_q(v, goal, pre)? {
        return Ok(Some((scope.clone(), one(g))));
    }
    if let Some(g) = of_prop_pre_intro_q(v, goal, pre)? {
        return Ok(Some(lift_pre(v, scope, &g)?));
    }
    if let Some(g) = of_prop_meet_pre_intro_q(v, goal, pre)? {
        return Ok(Some(lift_pre(v, scope, &g)?));
    }
    if let Some(g) = i_sup_pre_intro_q(v, goal, pre)? {
        return Ok(Some((scope.clone(), one(g))));
    }
    if let Some(gs) = assertion_match_q(v, scope, goal, target, true)? {
        return Ok(Some((scope.clone(), gs)));
    }
    if let Some(g) = intros_excess_args(v, goal)? {
        return Ok(Some((scope.clone(), one(g))));
    }
    if let Some(gs) = normalize_pre_to_top_q(v, goal, pre, target)? {
        return Ok(Some((scope.clone(), gs)));
    }
    if let Some(g) = bare_pre_intro_q(v, goal, alpha, pre)? {
        return Ok(Some(lift_pre(v, scope, &g)?));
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

/// `replaceRhsDefEq goal rhs`: the right-hand side of the entailment in `goal`'s target replaced by
/// the definitionally equal `rhs`.
pub fn replace_rhs_def_eq(v: &mut VCGenM<'_>, goal: &MVarId, rhs: Expr) -> MetaResult<MVarId> {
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
    replace_rhs_def_eq(v, goal, rhs)
}

/// `introLet goal name type val body nondep`: `let name : type := val; body` put in front of the
/// entailment in `goal`'s target, `body` the new right-hand side, and introduced as a local
/// definition; the local and the new goal.
#[allow(clippy::too_many_arguments)]
pub fn intro_let(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    name: &Name,
    r#type: &Expr,
    val: &Expr,
    body: &Expr,
    nondep: bool,
) -> MetaResult<(FVarId, MVarId)> {
    trace(meta_v(v), TRACE_VCGEN.get(), || {
        m!("let-intro: ", name.clone())
    })?;
    let target = get_type(meta_v(v), goal)?;
    let mut rel_args = get_app_args(&target);
    if let Some(last) = rel_args.last_mut() {
        *last = body.clone();
    }
    let target = mk_app_n_s(
        sym_v(v),
        get_app_fn(&target).clone(),
        &LArray::from_vec(rel_args),
    )?;
    let target = Expr::let_e(name.clone(), r#type.clone(), val.clone(), target, nondep);
    let goal = replace_target_def_eq_fast(meta_v(v), goal, &target)?;
    let name = if is_program_name(name) {
        name.clone()
    } else {
        crate::tactic::meta::tactic::intro::exports::mk_fresh_binder_name_for_tactic(
            meta_v(v),
            name.clone(),
        )?
    };
    let r = crate::sym::intro::intros(sym_v(v), goal, &LArray::from_vec(vec![name.clone()]), true)?;
    match r.view() {
        IntrosResultView::Goal { new_decls, mvar_id } if !new_decls.is_empty() => {
            Ok((new_decls.iter().next().cloned().unwrap(), mvar_id.clone()))
        }
        _ => throw_error(meta_v(v), m!("Failed to intro the `let` ", name)),
    }
}

/// `simpHaveValue goal name type val body nondep`: the value `val` of `goal`'s target
/// `pre ⊑ have name : type := val; body` simplified with `Context.simpMethods`; the new goal and the
/// simplified value. The value of a dependent `let` stays as written, since `body` can depend on it
/// definitionally.
#[allow(clippy::too_many_arguments)]
pub fn simp_have_value(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    name: &Name,
    r#type: &Expr,
    val: &Expr,
    body: &Expr,
    nondep: bool,
) -> MetaResult<(MVarId, Expr)> {
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    use lean_types::lean::meta::sym::simp::simp_m::{
        Result as SResult, ResultApi as _, ResultView as SResultView,
    };
    if !nondep {
        return Ok((goal.clone(), val.clone()));
    }
    let r = super::simp::run_simp_fn(v, scope, val.clone(), crate::sym::simp::simp_m::simp)?;
    let (val2, h) = match r.view() {
        SResultView::Step { e_prime, proof, .. } => (e_prime.clone(), proof.clone()),
        _ => return Ok((goal.clone(), val.clone())),
    };
    let target = get_type(meta_v(v), goal)?;
    let rel_args = get_app_args(&target);
    let n = rel_args.len();
    let head = get_app_fn(&target).clone();
    let mut rel_body = rel_args.clone();
    rel_body[n - 1] = body.clone();
    let rel = mk_app_n_s(sym_v(v), head.clone(), &LArray::from_vec(rel_body))?;
    let have = crate::sym::alpha_share_builder::mk_have_s(
        sym_v(v),
        name.clone(),
        r#type.clone(),
        val2.clone(),
        body.clone(),
    )?;
    let mut rel_have = rel_args;
    rel_have[n - 1] = have;
    let target2 = mk_app_n_s(sym_v(v), head, &LArray::from_vec(rel_have))?;
    let u = crate::sym::infer_type::get_level(sym_v(v), r#type.clone())?;
    let h = mk_app_n(
        Expr::r#const(
            HAVE_VAL_CONGR_PRIME.get().clone(),
            List::cons(
                u,
                List::cons(
                    lean_types::lean::level::Level::succ(lean_types::lean::level::Level::zero()),
                    List::nil(),
                ),
            ),
        ),
        &[
            r#type.clone(),
            Expr::sort(lean_types::lean::level::Level::zero()),
            val.clone(),
            val2.clone(),
            Expr::lam(name.clone(), r#type.clone(), rel, BinderInfo::Default),
            h,
        ],
    );
    let res = SResult::step(target2, h, false, false);
    let r = crate::sym::simp::goal::result_to_simp_goal_result(sym_v(v), &res, goal)?;
    match r.view() {
        SimpGoalResultView::Goal { mvar_id } => Ok((mvar_id.clone(), val2)),
        _ => Ok((goal.clone(), val.clone())),
    }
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

/// `wpReduceHead? goal info`: the program's head redexes reduced (`reduceHead?`).
pub fn wp_reduce_head_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<MVarId>> {
    let prog = super::wp_app::prog(info);
    let Some(prog2) = super::reduce::reduce_head_q(sym_v(v), &prog)? else {
        return Ok(None);
    };
    Ok(Some(replace_prog_def_eq(v, goal, info, &prog2)?))
}

/// `wpLet? scope goal info`: a `let` at the program head introduced or zeta-substituted. Under
/// `+jp`, an introduced join point is registered, which adds the goal for its RHS.
pub fn wp_let_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<(Scope, Vec<MVarId>)>> {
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
    let val = reduce_head(sym_v(v), value)?;
    if is_duplicable(&val) {
        trace(meta_v(v), TRACE_VCGEN.get(), || {
            m!("let-zeta-dup: ", name.clone())
        })?;
        let body2 = instantiate_rev_beta_s(sym_v(v), body, &LArray::from_vec(vec![val]))?;
        let prog2 = mk_app_rev_s(sym_v(v), body2, &LArray::from_vec(app_args))?;
        return Ok(Some((
            scope.clone(),
            vec![replace_prog_def_eq(v, goal, info, &prog2)?],
        )));
    }
    let prog2 = mk_app_rev_s(sym_v(v), body.clone(), &LArray::from_vec(app_args.clone()))?;
    let wp = mk_app_n_s(
        sym_v(v),
        info.head().clone(),
        &LArray::from_vec(args_with_prog(info, prog2)),
    )?;
    let rhs = mk_app_n_s(sym_v(v), wp, info.excess_args())?;
    let (jp, goal) = intro_let(v, goal, name, r#type, &val, &rhs, nondep)?;
    if app_args.is_empty() {
        if let Some(r) = super::join_point::register_join_point(v, scope, &goal, &jp, &val, info)? {
            return Ok(Some(r));
        }
    }
    Ok(Some((scope.clone(), vec![goal])))
}

/// `rhsLet? goal rhs`: a `let` or `have` at the head of the right-hand side of `pre ⊑ rhs`
/// substituted or introduced (a spec precondition `fun s => have v := e s; P v s` gives one), the
/// value of a `have` simplified first.
pub fn rhs_let_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    rhs: &Expr,
) -> MetaResult<Option<MVarId>> {
    let ExprView::LetE {
        decl_name: name,
        r#type,
        value,
        body,
        nondep,
    } = rhs.view()
    else {
        return Ok(None);
    };
    let val = reduce_head(sym_v(v), value)?;
    let (goal, val) = simp_have_value(v, scope, goal, name, r#type, &val, body, nondep)?;
    if is_duplicable(&val) {
        trace(meta_v(v), TRACE_VCGEN.get(), || {
            m!("let-zeta-dup: ", name.clone())
        })?;
        let rhs2 = instantiate_rev_beta_s(sym_v(v), body, &LArray::from_vec(vec![val]))?;
        return Ok(Some(replace_rhs_def_eq(v, &goal, rhs2)?));
    }
    Ok(Some(
        intro_let(v, &goal, name, r#type, &val, body, nondep)?.1,
    ))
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

/// `applyRIntroRule goal rule`: the backward rule `rule` of a `@[vcgen_rintro]` rule applied to
/// `goal`, the types of the new goals instantiated (so that the rule parameter `G` is beta-reduced
/// at its arguments).
fn apply_rintro_rule(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    rule: &lean_types::lean::meta::sym::apply::BackwardRule,
) -> MetaResult<Option<List<MVarId>>> {
    let r = super::util::backward_rule_apply(sym_v(v), rule, goal)?;
    let ApplyResultView::Goals { mvar_ids } = r.view() else {
        return Ok(None);
    };
    let gs: Vec<MVarId> = mvar_ids.iter().cloned().collect();
    let mut out = Vec::with_capacity(gs.len());
    for g in gs {
        let ty = get_type(meta_v(v), &g)?;
        let ty2 = crate::sym::instantiate_mvars_s::instantiate_mvars_s(sym_v(v), ty.clone())?;
        if is_same_expr(&ty, &ty2) {
            out.push(g);
        } else {
            out.push(replace_target_def_eq_fast(meta_v(v), &g, &ty2)?);
        }
    }
    Ok(Some(List::from_vec(out)))
}

/// `applyRIntroRules goal entries` (strategy 1a): the first of the `@[vcgen_rintro]` rules
/// `entries`, in priority order, that applies to the target of `goal`.
fn apply_rintro_rules(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    entries: Vec<lean_types::lean::elab::tactic::vc_gen::r_intro_attr::RIntroEntry>,
) -> MetaResult<Option<List<MVarId>>> {
    use lean_types::lean::elab::tactic::vc_gen::r_intro_attr::RIntroEntryApi as _;
    let mut entries = entries;
    // `insertionSort (·.prio > ·.prio)`: a stable sort, the highest priority first.
    entries.sort_by(|a, b| b.prio().cmp(a.prio()));
    for entry in entries {
        let rule = super::rule_cache::mk_backward_rule_for_rintro_cached(v, &entry)?;
        if let Some(gs) = apply_rintro_rule(v, goal, &rule)? {
            trace(meta_v(v), TRACE_VCGEN.get(), || {
                m!("Applied rintro rule ", entry.decl_name().clone())
            })?;
            return Ok(Some(gs));
        }
        trace(meta_v(v), TRACE_VCGEN.get(), || {
            m!("Rintro rule ", entry.decl_name().clone(), " does not apply")
        })?;
    }
    Ok(None)
}

/// `forallIntro? oldGoal target` (strategy 1): the target simplified, then its binders introduced.
/// One pass over the binders matches each `∀` binder against the `@[vcgen_rintro]` rules once: a
/// matching rule destructures the binder, and the binders between two matches are introduced at
/// once.
pub fn forall_intro_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    old_goal: &MVarId,
    target: &Expr,
) -> MetaResult<Option<(Scope, List<MVarId>)>> {
    use lean_types::lean::local_context::LocalContextApi as _;
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    if !matches!(target.view(), ExprView::ForallE { .. }) {
        return Ok(None);
    }
    let old_goal = super::util::instantiate_binder_domains(v, old_goal)?;
    let start = crate::data::vocab::local_context::num_indices_export(
        crate::meta::imports::mvar_id_get_decl(meta_v(v), old_goal.clone())?.lctx(),
    )
    .to_small()
    .unwrap_or(0);
    let r = super::simp::scope_simp_goal_fn(
        v,
        scope,
        &old_goal,
        crate::sym::simp::telescope::simp_telescope,
    )?;
    let mut goal = match r.view() {
        SimpGoalResultView::Closed => return Ok(Some((scope.clone(), List::nil()))),
        SimpGoalResultView::Goal { mvar_id } => mvar_id.clone(),
        SimpGoalResultView::NoProgress => old_goal.clone(),
        _ => unreachable!(),
    };
    let rintros = v.ctx().rintros().clone();
    let mut e = get_type(meta_v(v), &goal)?;
    let mut n = 0;
    loop {
        match e.view() {
            ExprView::ForallE { body, .. } => {
                let body = body.clone();
                let mctx = meta_v(v).mctx().clone();
                let entries = crate::sym::simp::discr_tree::get_match(
                    &mctx,
                    &lean_obj::retype_ref(&rintros),
                    &e,
                );
                if !entries.is_empty() {
                    goal = super::util::intros_hygienic_n(v, &goal, n)?;
                    n = 0;
                    let entries = entries
                        .iter()
                        .map(|o| lean_obj::Value::from_obj(o.clone()))
                        .collect();
                    if let Some(gs) = apply_rintro_rules(v, &goal, entries)? {
                        let scope2 = record_eqs(v, scope, &goal, start)?;
                        return Ok(Some((scope2, gs)));
                    }
                }
                n += 1;
                e = body;
            }
            ExprView::LetE { body, .. } => {
                let body = body.clone();
                n += 1;
                e = body;
            }
            _ => break,
        }
    }
    let goal = super::util::intros_hygienic_n(v, &goal, n)?;
    if crate::tactic_do::util::name_eq(goal.name(), old_goal.name()) {
        return throw_error(
            meta_v(v),
            m!(
                "Failed to intro forall target ",
                lean_types::lean::message::MessageData::of_goal(goal.clone())
            ),
        );
    }
    let scope2 = record_eqs(v, scope, &goal, start)?;
    Ok(Some((scope2, List::cons(goal, List::nil()))))
}

/// `wpMatch? scope goal info` (Lean v4.38 `VCGen/Solve.lean`).
pub fn wp_match_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<List<MVarId>>> {
    let prog = super::wp_app::prog(info);
    let Some(split_info) =
        crate::tactic_do::do_::vc_gen::split::get_split_info_q(meta_v(v), &prog)?
    else {
        return Ok(None);
    };
    if let Some((prog2, prf)) = reduce_match_by_eq_q(v, scope, &split_info, &prog)? {
        let target = get_type(meta_v(v), goal)?;
        let Some(targs) = match_expr(&target, PARTIAL_ORDER_REL.get(), 4) else {
            return Ok(None);
        };
        let c = get_app_fn(&target).clone();
        let (alpha, inst, pre) = (&targs[0], &targs[1], &targs[2]);
        let mut head_args: Vec<Expr> = info.args().iter().cloned().collect();
        head_args[7] = prog2.clone();
        let rhs2_inner = mk_app_n_s(sym_v(v), info.head().clone(), &LArray::from_vec(head_args))?;
        let rhs2 = mk_app_n_s(sym_v(v), rhs2_inner, info.excess_args())?;
        let target2 = mk_app_n_s(
            sym_v(v),
            c.clone(),
            &LArray::from_vec(vec![alpha.clone(), inst.clone(), pre.clone(), rhs2]),
        )?;
        let mut c_args: Vec<Expr> = info.args().iter().cloned().collect();
        c_args[7] = Expr::bvar(Nat::small(0));
        let excess: Vec<Expr> = info.excess_args().iter().cloned().collect();
        let rhs_c = mk_app_n(mk_app_n(info.head().clone(), &c_args), &excess);
        let prog_ty = super::wp_app::prog_ty(info);
        let ctx_lam = Expr::lam(
            crate::core::rt::names::name(&["p"]),
            prog_ty.clone(),
            mk_app_n(c, &[alpha.clone(), inst.clone(), pre.clone(), rhs_c]),
            BinderInfo::Default,
        );
        let g = replace_target_congr(v, goal, &prog_ty, &prog, &prog2, ctx_lam, target2, prf)?;
        return Ok(Some(one(g)));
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
    Ok(Some(mvar_ids.clone()))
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
        if let Some((scope2, gs)) = forall_intro_q(v, scope, goal, &target)? {
            return Ok(SolveResult::goals(scope2, gs));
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
        let (alpha, pre, rhs) = (&args[0], &args[2], &args[3]);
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
        if let Some(g) = rhs_let_q(v, &scope, goal, rhs)? {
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
        if let Some(gs) = assertion_match_q(v, &scope, goal, &target, false)? {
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
            if let Some(g) = wp_reduce_head_q(v, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, one(g)));
            }
            if let Some((scope, gs)) = wp_let_q(v, &scope, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, List::from_vec(gs)));
            }
            if let Some(gs) = wp_simp_state_args_q(v, &scope, goal, &info)? {
                return Ok(SolveResult::goals(scope, List::from_vec(gs)));
            }
            if let Some(gs) = wp_match_q(v, &scope, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, gs));
            }
            if let Some(gs) = super::join_point::wp_jump_q(v, &scope, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, List::from_vec(gs)));
            }
            if let Some(g) = wp_fvar_zeta_q(v, goal, &info)? {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope, one(g)));
            }
            let f = get_app_fn(&prog);
            if matches!(f.view(), ExprView::Const { .. } | ExprView::Fvar { .. }) {
                super::context::burn_one(v);
                return apply_specs(v, &scope, goal, &info);
            }
            return stop_or_error_on_missing_spec(v, &prog, &super::wp_app::m(&info), &[]);
        }
        Ok(SolveResult::stop(StopReason::no_progress(
            pre.clone(),
            rhs.clone(),
        )))
    })
}

tactic_do_name! {
    SOLVE_PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
}

/// `commitFrameRule goal info fp`: the frame rule applied to a copy of `goal`, and the weakest
/// footprint `W` read off its split VC `pre ⊑ (op ?F W) s⃗` (the copy, the rule, its goals, `W`).
pub fn commit_frame_rule(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    info: &WPApp,
    fp: &lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc,
) -> MetaResult<(
    Expr,
    lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameBackwardRule,
    Vec<MVarId>,
    Expr,
)> {
    use crate::data::vocab::message_format::indent_expr_port;
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameBackwardRuleApi;
    let frule = super::rule_cache::mk_frame_backward_rule_cached(v, &fp.clone(), &info.clone())?;
    let ty = crate::tactic::meta::tactic::util::get_type(meta_v(v), goal)?;
    let copy = crate::tactic::calls::mk_fresh_expr_mvar(
        meta_v(v),
        ty,
        lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
        Name::anonymous(),
    )?;
    let prog = super::wp_app::prog(info);
    let r = super::util::backward_rule_apply_checked(
        v,
        frule.rule(),
        &crate::data::vocab::expr::mvar_id_bang(&copy),
        Some(m!("frame rule for", indent_expr_port(prog.clone()))),
    )?;
    let ApplyResultView::Goals { mvar_ids } = r.view() else {
        return crate::tactic::meta::tactic::util::throw_error(
            meta_v(v),
            m!("frame: failed to apply rule for", indent_expr_port(prog)),
        );
    };
    let goals: Vec<MVarId> = mvar_ids.iter().cloned().collect();
    let idx = frule.split_vc_idx().to_small().unwrap_or(usize::MAX);
    let split_goal = goals
        .get(idx)
        .cloned()
        .unwrap_or_else(|| lean_obj::Value::from_obj(lean_obj::Obj::boxed(0)));
    let vc_type = crate::tactic::meta::tactic::util::get_type(meta_v(v), &split_goal)?;
    let Some(args) = match_expr(&vc_type, SOLVE_PARTIAL_ORDER_REL.get(), 4) else {
        return crate::tactic::meta::tactic::util::throw_error(
            meta_v(v),
            m!(
                "frame: split VC is not an entailment",
                indent_expr_port(vc_type)
            ),
        );
    };
    let rhs = args[3].clone();
    let w = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::strip_args_n(
        &rhs,
        Nat::small(info.excess_args().len()),
    ));
    Ok((copy, frule, goals, w))
}

/// `applySpecToFootprint info specRule le W excessStates frame splitLatticeOp?`: `specRule` applied
/// to a fresh target `?fp ⊑ wp prog ?Q E ?s⃗`, and the completed `FrameGoal` for the frameproc
/// (with the spec rule's subgoals).
pub fn apply_spec_to_footprint(
    g: &mut lean_types::monad::GrindM<'_>,
    info: &WPApp,
    spec_rule: &lean_types::lean::meta::sym::apply::BackwardRule,
    le: &Expr,
    w: &Expr,
    excess_states: &LArray<Expr>,
    frame: &MVarId,
    split_lattice_op_q: &lean_obj::Obj,
) -> MetaResult<
    Option<(
        lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameGoal,
        Vec<MVarId>,
    )>,
> {
    use crate::data::vocab::message_format::indent_expr_port;
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::{FrameGoal, FrameGoalApi};
    let s = g.inner_mut().inner_mut();
    let fp_ty = crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(le));
    let fp = crate::tactic_do::do_::proof_mode::basic::mk_fresh_expr_mvar(
        super::handles::meta_s(s),
        fp_ty,
    )?;
    let fp = crate::sym::sym_m::share(s, fp)?;
    let rhs = mk_app_n_s(s, w.clone(), excess_states)?;
    let tgt_ty = mk_app_n_s(
        s,
        le.clone(),
        &LArray::from_vec(vec![fp.clone(), rhs.clone()]),
    )?;
    let target = crate::tactic::calls::mk_fresh_expr_mvar(
        super::handles::meta_s(s),
        tgt_ty,
        lean_types::lean::metavar_context::MetavarKind::SyntheticOpaque,
        Name::anonymous(),
    )?;
    let target = crate::sym::sym_m::share(s, target)?;
    let r = crate::sym::apply::backward_rule_apply(
        s,
        &crate::data::vocab::expr::mvar_id_bang(&target),
        spec_rule,
    )?;
    let ApplyResultView::Goals { mvar_ids } = r.view() else {
        return Ok(None);
    };
    let sgs: Vec<MVarId> = mvar_ids.iter().cloned().collect();
    let mut pre_vc = None;
    for sg in &sgs {
        let ty = crate::tactic::meta::tactic::util::get_type(super::handles::meta_s(s), sg)?;
        if crate::data::vocab::expr::is_app_of(&ty, SOLVE_PARTIAL_ORDER_REL.get()) {
            pre_vc = Some(sg.clone());
            break;
        }
    }
    let prog = super::wp_app::prog(info);
    let Some(pre_vc) = pre_vc else {
        return crate::tactic::meta::tactic::util::throw_error(
            super::handles::meta_s(s),
            m!(
                "frame: spec rule left no precondition VC for",
                indent_expr_port(prog)
            ),
        );
    };
    let Some(framed_app) = is_wp_app_q(&rhs) else {
        return crate::tactic::meta::tactic::util::throw_error(
            super::handles::meta_s(s),
            m!(
                "frame: the weakest footprint is not a `wp` application for",
                indent_expr_port(prog)
            ),
        );
    };
    let pre_ty = crate::tactic::meta::tactic::util::get_type(super::handles::meta_s(s), &pre_vc)?;
    let goal = FrameGoal::mk(
        frame.clone(),
        crate::data::vocab::expr::mvar_id_bang(&fp),
        framed_app,
        crate::data::vocab::expr::app_arg_bang(&pre_ty),
        pre_vc,
        target,
        split_lattice_op_q.clone(),
    );
    Ok(Some((goal, sgs)))
}

/// `Term.State`'s `{}`.
pub fn term_state_default() -> lean_types::lean::elab::term::term_elab_m::TermState {
    lean_types::lean::elab::term::term_elab_m::TermState::mk(
        List::nil(),
        lean_obj::Obj::boxed(1),
        List::nil(),
        List::nil(),
        List::nil(),
        lean_obj::Obj::boxed(1),
        List::nil(),
        lean_obj::Obj::boxed(1),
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
    let ctx = crate::elab::term::term_elab_m::default_term_context();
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
    entry: &lean_types::lean::elab::tactic::vc_gen::context::FrameEntry,
    res: &lean_types::lean::meta::sym::pattern::MatchUnifyResult,
) -> MetaResult<Expr> {
    use lean_types::lean::elab::tactic::vc_gen::context::FrameEntryApi;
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
            let frame_expr = meta_v(v).instantiate_mvars(frame_expr);
            Ok(share_common(sym_v(v), frame_expr)?)
        })
    })
}

crate::tactic_do_name! {
    TRACE_VCGEN_SOLVE = "Elab.Tactic.Do.vcgen",
}

/// `matchFrame? fp info`: the earliest unretired `frames` alternative matching the program, its
/// frame elaborated at the resource type of `fp`'s operator; the alternative is retired.
pub fn match_frame_q(
    v: &mut VCGenM<'_>,
    fp: &lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc,
    info: &WPApp,
) -> MetaResult<Option<Expr>> {
    use crate::data::vocab::message_format::indent_expr_port;
    use lean_types::lean::elab::tactic::vc_gen::context::{
        FrameDBApi, FrameEntry, FrameEntryApi, StateApi as VStateApi,
    };
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcApi;
    let db = v.state().frame_db().clone();
    if db.entries().is_empty() {
        return Ok(None);
    }
    let prog = super::wp_app::prog(info);
    let mctx = meta_v(v).mctx().clone();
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
    let mk_resource_ty =
        <lean_obj::closure::Closure as lean_obj::Value>::from_obj(fp.mk_resource_ty().clone());
    let resource_ty = mk_resource_ty
        .call(meta_v(v), vec![lean_obj::Value::into_obj(info.clone())])
        .map(<Expr as lean_obj::Value>::from_obj)
        .map_err(lean_types::lean::exception::Exception::from_obj)?;
    let frame = elab_frame(v, &resource_ty, &entry, &res)?;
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

/// `wpSimpStateArgs? goal info` (strategy 11b): the state arguments of the program's `wp`
/// application rewritten with `Context.simpMethods`, so the symbolic state a spec application
/// threads through the goal is normalized as it is produced; `none` without the methods, without
/// state arguments, or when nothing simplifies.
fn simp_wp_args(
    d: &mut lean_types::monad::SimpM<'_>,
    target: Expr,
    start: usize,
    stop: usize,
) -> crate::sym::simp::simp_m::Res<lean_types::lean::meta::sym::simp::simp_m::Result> {
    use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultApi as SResultApi};
    let (f, rhs) = match target.view() {
        ExprView::App { r#fn, arg } => (r#fn.clone(), arg.clone()),
        _ => return Ok(SResult::rfl(false, false)),
    };
    let ar = crate::sym::simp::app::simp_app_arg_range(d, &rhs, start, stop)?;
    let s = d.inner_mut().inner_mut();
    crate::sym::simp::app::mk_congr(s, &target, &f, &rhs, &SResult::rfl(false, false), &ar)
}

/// `wpSimpStateArgs? scope goal info` (Lean v4.38 `VCGen/Solve.lean`).
pub fn wp_simp_state_args_q(
    v: &mut VCGenM<'_>,
    scope: &Scope,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<Option<Vec<MVarId>>> {
    use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
    if info.excess_args().is_empty() {
        return Ok(None);
    }
    let start = info.args().len();
    let stop = start + info.excess_args().len();
    let r = super::simp::scope_simp_goal_fn(v, scope, goal, |d, tgt| {
        simp_wp_args(d, tgt, start, stop)
    })?;
    Ok(match r.view() {
        SimpGoalResultView::Closed => Some(Vec::new()),
        SimpGoalResultView::Goal { mvar_id } => Some(vec![mvar_id.clone()]),
        _ => None,
    })
}

/// `splitLatticeOpCallback`: `splitLatticeOp?` as the `GrindM` callback a `FrameGoal` carries,
/// closed over this `VCGenM` context and state (`liftWith`'s `run`).
pub fn split_lattice_op_callback(v: &mut VCGenM<'_>) -> lean_obj::closure::Closure {
    use lean_obj::Value;
    use lean_obj::monad::MonadHandle as _;
    let ctx = v.ctx().clone();
    let st = v.state_ref();
    lean_obj::closure::Closure::from_monadic_fn_local::<lean_types::monad::GrindFamily>(
        1,
        move |g, args| {
            let m = <MVarId as Value>::from_obj(args[0].clone());
            lean_obj::monad::Layer::with_state_ref(&ctx, &st, g.reborrow(), |v| {
                let ty = crate::tactic::meta::tactic::util::get_type(meta_v(v), &m)?;
                let Some(a) = match_expr(&ty, SOLVE_PARTIAL_ORDER_REL.get(), 4) else {
                    return Ok(LOption::<List<MVarId>>::none());
                };
                crate::tactic_do::vc_gen::entails::exports::split_lattice_op_q(
                    v,
                    m.clone(),
                    a[3].clone(),
                )
            })
            .map(Value::into_obj)
            .map_err(Value::into_obj)
        },
    )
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
    proof: &lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecProof,
) -> lean_types::lean::message::MessageData {
    crate::tactic_do::do_::attr::spec_proof_to_message_data(proof)
}

/// `applySpec scope goal info thm fp providedFrame?`: the `@[spec]` theorem `thm` applied to the
/// spec-ready program (directly for a conjunctive precondition or a declining frameproc, through
/// the frame rule at the weakest footprint on `commit`); `none` when no rule fits or applies.
pub fn apply_spec(
    v: &mut VCGenM<'_>,
    scope: &lean_types::lean::elab::tactic::vc_gen::context::Scope,
    goal: &MVarId,
    info: &WPApp,
    thm: &lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem,
    fp: &lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc,
    provided_frame_q: Option<&Expr>,
) -> MetaResult<Option<SolveResult>> {
    use crate::data::vocab::message_format::indent_expr_port;
    use lean_obj::Value;
    use lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheoremApi;
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::{
        FrameBackwardRuleApi, FrameDecision, FrameDecisionView, FrameGoalApi, FrameInferenceInfo,
        FrameInferenceInfoApi, FrameProcApi, FrameSplit, FrameSplitApi,
    };
    let prog = super::wp_app::prog(info);
    let spec_rule =
        match super::rule_cache::mk_backward_rule_from_spec_cached(v, &thm.clone(), &info.clone())
            .map(lean_types::Option::from_option)
        {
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
    let Some(spec_rule) = spec_rule.get().cloned() else {
        return Ok(None);
    };
    if !thm.conjunctive_pre() {
        let target = crate::tactic::meta::tactic::util::get_type(meta_v(v), goal)?;
        let le = crate::data::vocab::expr::strip_args_n(&target, Nat::small(2));
        let pre =
            crate::data::vocab::expr::app_arg_bang(&crate::data::vocab::expr::app_fn_bang(&target));
        let mk_op_app_m = <lean_obj::closure::Closure as Value>::from_obj(fp.mk_op_app_m().clone());
        let info2 = info.clone();
        let mk_op_app = lean_obj::closure::Closure::from_monadic_fn_local::<
            lean_types::monad::SymFamily,
        >(0, move |s, _| {
            let e = mk_op_app_m.call(
                super::handles::meta_s(s),
                vec![Value::into_obj(info2.clone())],
            )?;
            share_common(s, <Expr as Value>::from_obj(e))
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        });
        let infer_info = FrameInferenceInfo::mk(
            pre,
            le.clone(),
            info.clone(),
            LOption::from_option(provided_frame_q.cloned()),
            LOption::from_option(super::spec_db::spec_theorem_global_q(thm)),
            mk_op_app.into_obj(),
        );
        let proc_ = <lean_obj::closure::Closure as Value>::from_obj(fp.proc().clone());
        let decision = <FrameDecision as Value>::from_obj(
            proc_
                .call(super::handles::grind_v(v), vec![infer_info.into_obj()])
                .map_err(lean_types::lean::exception::Exception::from_obj)?,
        );
        if let FrameDecisionView::Commit { excess_states, k } = decision.view() {
            let (excess_states, k) = (excess_states.clone(), k.clone());
            if excess_states.len() != info.excess_args().len() {
                return crate::tactic::meta::tactic::util::throw_error(
                    meta_v(v),
                    m!(
                        "frameproc: the spec must run at ",
                        crate::core::rt::message::of_text(&info.excess_args().len().to_string()),
                        " state arguments for now, got ",
                        crate::core::rt::message::of_text(&excess_states.len().to_string())
                    ),
                );
            }
            let (copy, frule, goals, w) = commit_frame_rule(v, goal, info, fp)?;
            let frame_idx = frule.frame_idx().to_small().unwrap_or(usize::MAX);
            let frame_goal = goals
                .get(frame_idx)
                .cloned()
                .unwrap_or_else(|| Value::from_obj(lean_obj::Obj::boxed(0)));
            let callback = split_lattice_op_callback(v).into_obj();
            let Some((fgoal, sgs)) = apply_spec_to_footprint(
                super::handles::grind_v(v),
                info,
                &spec_rule,
                &le,
                &w,
                &excess_states,
                &frame_goal,
                &callback,
            )?
            else {
                return Ok(None);
            };
            let k = <lean_obj::closure::Closure as Value>::from_obj(k);
            let split = <FrameSplit as Value>::from_obj(
                k.call(super::handles::grind_v(v), vec![fgoal.clone().into_obj()])
                    .map_err(lean_types::lean::exception::Exception::from_obj)?,
            );
            trace(v, TRACE_VCGEN_SOLVE.get(), || {
                m!("`@[frameproc]` framed ", prog.clone())
            })?;
            let split_idx = frule.split_vc_idx().to_small().unwrap_or(usize::MAX);
            if let Some(split_goal) = goals.get(split_idx) {
                crate::tactic::calls::assign(meta_v(v), split_goal, split.split_vc_proof().clone());
            }
            crate::tactic::calls::assign(meta_v(v), goal, copy);
            let mut all: Vec<MVarId> = goals.clone();
            all.push(fgoal.pre_vc().clone());
            all.extend(sgs);
            all.extend(split.subgoals().iter().cloned());
            return Ok(Some(SolveResult::goals(scope.clone(), List::from_vec(all))));
        }
    }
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
    let r = super::util::backward_rule_apply_checked(
        v,
        &spec_rule,
        goal,
        Some(m!("spec rule for", indent_expr_port(prog))),
    )?;
    match r.view() {
        ApplyResultView::Goals { mvar_ids } => {
            Ok(Some(SolveResult::goals(scope.clone(), mvar_ids.clone())))
        }
        _ => Ok(None),
    }
}

/// `applySpecs scope goal info`: the highest-priority `@[spec]` theorem whose backward rule applies
/// to the spec-ready program; the missing-spec outcome when none does.
pub fn apply_specs(
    v: &mut VCGenM<'_>,
    scope: &lean_types::lean::elab::tactic::vc_gen::context::Scope,
    goal: &MVarId,
    info: &WPApp,
) -> MetaResult<SolveResult> {
    use lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheoremApi;
    use lean_types::lean::elab::tactic::vc_gen::context::{ContextApi as VContextApi, ScopeApi};
    use lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcsApi;
    use slean_rt::containers::hash_map::HashMapExt;
    with_mvar_context_v(v, goal, |v| {
        let prog = super::wp_app::prog(info);
        let candidates = super::spec_db::spec_theorems_find_specs(sym_v(v), scope.specs(), &prog)?;
        let procs = v.ctx().frame_procs().by_prog().clone();
        let monad = super::wp_app::m(info);
        let fp = match get_app_fn(&monad).view() {
            ExprView::Const { decl_name, .. } => procs.get(decl_name).cloned(),
            _ => None,
        }
        .unwrap_or_else(|| super::frame_proc::meet_frame_proc());
        let provided_frame_q = if candidates.is_empty() {
            None
        } else {
            match_frame_q(v, &fp, info)?
        };
        for thm in &candidates {
            if let Some(res) =
                apply_spec(v, scope, goal, info, thm, &fp, provided_frame_q.as_ref())?
            {
                return Ok(res);
            }
            trace(v, TRACE_VCGEN_SOLVE.get(), || {
                m!(
                    "Failed to apply spec ",
                    spec_proof_msg(thm.proof()),
                    " for ",
                    prog.clone()
                )
            })?;
        }
        // Lean v4.38 (`VCGen/Solve.lean`): if `info.prog` mentions a `scope.substs` local, rewrite
        // argument 7 of the `wp` application and retry.
        if super::simp::expr_has_any_fvar_in_substs(scope, &prog) {
            use lean_types::lean::meta::sym::simp::goal::SimpGoalResultView;
            let ty = get_type(meta_v(v), goal)?;
            let sr = super::simp::run_substs_fn(v, scope, ty, |d, tgt| simp_wp_args(d, tgt, 7, 8))?;
            let gr = crate::sym::simp::goal::result_to_simp_goal_result(sym_v(v), &sr, goal)?;
            if let SimpGoalResultView::Goal { mvar_id } = gr.view() {
                super::context::burn_one(v);
                return Ok(SolveResult::goals(scope.clone(), one(mvar_id.clone())));
            }
        }
        stop_or_error_on_missing_spec(v, &prog, &monad, &candidates)
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.wpSimpStateArgs?",
        boxed
    )]
    pub fn wp_simp_state_args_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        info: &WPApp,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        super::wp_simp_state_args_q(v, &scope, &goal, info)
            .map(|r| LOption::from_option(r.map(List::from_vec)))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.commitFrameRule",
        boxed
    )]
    pub fn commit_frame_rule(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
        fp: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc,
    ) -> MetaResult<
        lean_types::Prod<
            Expr,
            lean_types::Prod<
                lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameBackwardRule,
                lean_types::Prod<LArray<MVarId>, Expr>,
            >,
        >,
    > {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        let (copy, frule, goals, w) = super::commit_frame_rule(v, &goal, &info, &fp)?;
        Ok(lean_types::Prod::new(
            copy,
            lean_types::Prod::new(frule, lean_types::Prod::new(LArray::from_vec(goals), w)),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.applySpecToFootprint",
        boxed
    )]
    pub fn apply_spec_to_footprint(
        g: &mut lean_types::monad::GrindM<'_>,
        info: &WPApp,
        spec_rule: lean_types::lean::meta::sym::apply::BackwardRule,
        le: Expr,
        w: Expr,
        excess_states: &LArray<Expr>,
        frame: MVarId,
        split_lattice_op_q: lean_obj::Obj,
    ) -> MetaResult<
        LOption<
            lean_types::Prod<
                lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameGoal,
                List<MVarId>,
            >,
        >,
    > {
        use lean_types::ProdApi;
        crate::tactic_do::util::init();
        let r = super::apply_spec_to_footprint(
            g,
            info,
            &spec_rule,
            &le,
            &w,
            excess_states,
            &frame,
            &split_lattice_op_q,
        )?;
        Ok(LOption::from_option(r.map(|(fg, sgs)| {
            lean_types::Prod::new(fg, List::from_vec(sgs))
        })))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.withLetDeclsDND",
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
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.elabFrame",
        boxed
    )]
    pub fn elab_frame(
        v: &mut VCGenM<'_>,
        resource_ty: Expr,
        entry: lean_types::lean::elab::tactic::vc_gen::context::FrameEntry,
        res: lean_types::lean::meta::sym::pattern::MatchUnifyResult,
    ) -> MetaResult<Expr> {
        crate::tactic_do::util::init();
        super::elab_frame(v, &resource_ty, &entry, &res)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.matchFrame?", boxed)]
    pub fn match_frame_q(
        v: &mut VCGenM<'_>,
        fp: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc,
        info: WPApp,
    ) -> MetaResult<LOption<Expr>> {
        crate::tactic_do::util::init();
        super::match_frame_q(v, &fp, &info).map(LOption::from_option)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.splitLatticeOpCallback", boxed, red_arg(x0 borrowed, x1 borrowed, void), red_arg_boxed)]
    pub fn split_lattice_op_callback(v: &mut VCGenM<'_>) -> MetaResult<lean_obj::Obj> {
        crate::tactic_do::util::init();
        Ok(lean_obj::Value::into_obj(super::split_lattice_op_callback(
            v,
        )))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.applySpec",
        boxed
    )]
    pub fn apply_spec(
        v: &mut VCGenM<'_>,
        scope: lean_types::lean::elab::tactic::vc_gen::context::Scope,
        goal: MVarId,
        info: WPApp,
        thm: lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorem,
        fp: lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc,
        provided_frame_q: LOption<Expr>,
    ) -> MetaResult<LOption<SolveResult>> {
        crate::tactic_do::util::init();
        super::apply_spec(v, &scope, &goal, &info, &thm, &fp, provided_frame_q.get())
            .map(LOption::from_option)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.applySpecs",
        boxed
    )]
    pub fn apply_specs(
        v: &mut VCGenM<'_>,
        scope: lean_types::lean::elab::tactic::vc_gen::context::Scope,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<SolveResult> {
        crate::tactic_do::util::init();
        super::apply_specs(v, &scope, &goal, &info)
    }
    use lean_types::Prod;

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.isDuplicable",
        boxed
    )]
    pub fn is_duplicable(e: &Expr) -> bool {
        super::is_duplicable(e)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.consumeMData?", boxed, red_arg(x0, x1 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn consume_mdata_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::consume_mdata_q(
            v, &goal, target,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.targetLetIntro?",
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
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.tripleUnfold?",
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

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.bareWPToLe?",
        boxed
    )]
    pub fn bare_wp_to_le_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::bare_wp_to_le_q(
            v, &goal, &target,
        )?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.rfl?", boxed, red_arg(x0, x1 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn rfl_q(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<LOption<List<MVarId>>> {
        Ok(LOption::from_option(super::rfl_q(v, &goal)?))
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.liftedPreFor?", boxed, red_arg(x0, x1 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn lifted_pre_for_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        e: &Expr,
    ) -> MetaResult<LOption<LocalDecl>> {
        Ok(LOption::from_option(super::lifted_pre_for_q(v, &scope, e)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.liftedHyp?",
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
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.liftedHypBare?",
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
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.setAppArg",
        boxed
    )]
    pub fn set_app_arg(e: Expr, i: &Nat, n: &Nat, v: Expr) -> Expr {
        super::set_app_arg(
            &e,
            i.to_small().unwrap_or(usize::MAX),
            n.to_small().unwrap_or(usize::MAX),
            &v,
        )
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.instantiateWPProg?", boxed, red_arg(x0, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn instantiate_wp_prog_q(v: &mut VCGenM<'_>, rhs: Expr) -> MetaResult<LOption<Expr>> {
        Ok(LOption::from_option(super::instantiate_wp_prog_q(v, &rhs)?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.instantiateGoal?",
        boxed
    )]
    pub fn instantiate_goal_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::instantiate_goal_q(
            v, &goal, target,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.stripMeetTopPre?",
        boxed
    )]
    pub fn strip_meet_top_pre_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::strip_meet_top_pre_q(
            v, &goal, pre,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.ofPropPreIntro?",
        boxed
    )]
    pub fn of_prop_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::of_prop_pre_intro_q(
            v, &goal, pre,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.ofPropMeetPreIntro?",
        boxed
    )]
    pub fn of_prop_meet_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::of_prop_meet_pre_intro_q(
            v, &goal, pre,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.iSupPreIntro?",
        boxed
    )]
    pub fn i_sup_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        pre: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::i_sup_pre_intro_q(
            v, &goal, pre,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.barePreIntro?",
        boxed
    )]
    pub fn bare_pre_intro_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        alpha: &Expr,
        pre: &Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::bare_pre_intro_q(
            v, &goal, alpha, pre,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.normalizePreToTop?",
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
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.normalizePre?",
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
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.replaceProgDefEq",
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
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.wpConsumeMData?",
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
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.wpLet?",
        boxed
    )]
    pub fn wp_let_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<Prod<Scope, List<MVarId>>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::wp_let_q(v, &scope, &goal, &info)?
                .map(|(s, gs)| Prod::new(s, List::from_vec(gs))),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.wpReduceHead?",
        boxed
    )]
    pub fn wp_reduce_head_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::wp_reduce_head_q(
            v, &goal, &info,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.replaceRhsDefEq",
        boxed
    )]
    pub fn replace_rhs_def_eq(v: &mut VCGenM<'_>, goal: MVarId, rhs: Expr) -> MetaResult<MVarId> {
        super::replace_rhs_def_eq(v, &goal, rhs)
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.introLet",
        boxed
    )]
    pub fn intro_let(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        name: Name,
        r#type: Expr,
        val: Expr,
        body: Expr,
        nondep: bool,
    ) -> MetaResult<Prod<FVarId, MVarId>> {
        crate::tactic_do::util::init();
        let (fv, g) = super::intro_let(v, &goal, &name, &r#type, &val, &body, nondep)?;
        Ok(Prod::new(fv, g))
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.simpHaveValue",
        boxed
    )]
    pub fn simp_have_value(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        name: Name,
        r#type: Expr,
        val: Expr,
        body: Expr,
        nondep: bool,
    ) -> MetaResult<Prod<MVarId, Expr>> {
        crate::tactic_do::util::init();
        let (g, e) = super::simp_have_value(v, &scope, &goal, &name, &r#type, &val, &body, nondep)?;
        Ok(Prod::new(g, e))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.rhsLet?",
        boxed
    )]
    pub fn rhs_let_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        goal: MVarId,
        rhs: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::rhs_let_q(
            v, &scope, &goal, &rhs,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.applyRIntroRule",
        boxed
    )]
    pub fn apply_rintro_rule(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        rule: lean_types::lean::meta::sym::apply::BackwardRule,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::apply_rintro_rule(
            v, &goal, &rule,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.applyRIntroRules",
        boxed
    )]
    pub fn apply_rintro_rules(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        entries: LArray<lean_types::lean::elab::tactic::vc_gen::r_intro_attr::RIntroEntry>,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::apply_rintro_rules(
            v,
            &goal,
            entries.iter().cloned().collect(),
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.wpFVarZeta?",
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

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.stopOrErrorOnMissingSpec", boxed, red_arg(x0, x1, x2, x3 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
    pub fn stop_or_error_on_missing_spec(
        v: &mut VCGenM<'_>,
        prog: Expr,
        monad: Expr,
        thms: LArray<VCGenSpecAttrSpecTheorem>,
    ) -> MetaResult<SolveResult> {
        let thms: Vec<VCGenSpecAttrSpecTheorem> = thms.iter().cloned().collect();
        super::stop_or_error_on_missing_spec(v, &prog, &monad, &thms)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.matchesUntilPattern", boxed, red_arg(x0, x1 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn matches_until_pattern(v: &mut VCGenM<'_>, prog: Expr) -> MetaResult<bool> {
        super::matches_until_pattern(v, &prog)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.forallIntro?",
        boxed
    )]
    pub fn forall_intro_q(
        v: &mut VCGenM<'_>,
        scope: Scope,
        old_goal: MVarId,
        target: &Expr,
    ) -> MetaResult<LOption<Prod<Scope, List<MVarId>>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(
            super::forall_intro_q(v, &scope, &old_goal, target)?.map(|(s, gs)| Prod::new(s, gs)),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.VCGen.Solve.0.Lean.Elab.Tactic.VCGen.wpMatch?",
        boxed
    )]
    pub fn wp_match_q(
        v: &mut VCGenM<'_>,
        scope: &Scope,
        goal: MVarId,
        info: WPApp,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::wp_match_q(
            v, scope, &goal, &info,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.solve", boxed)]
    pub fn solve(v: &mut VCGenM<'_>, scope: Scope, goal: MVarId) -> MetaResult<SolveResult> {
        crate::tactic_do::util::init();
        super::solve(v, &scope, &goal)
    }
}
