//! `Lean.Elab.Tactic.Do.Internal.VCGen.Entails` (`Lean/Elab/Tactic/Do/Internal/VCGen/Entails.lean`): decomposition of
//! entailment goals `pre ⊑ rhs`: unfolding `Triple`, introducing pure preconditions, reducing
//! exception-postcondition (`EPost`) projections, `∀` on the right, and `⊤` preconditions.
//!
//! Stays compiled: `splitLatticeOp?` (over the `latticeOps` table and the lattice rule cache).

use super::handles::{meta_v, sym_v, with_mvar_context_v};
use super::util::{backward_rule_apply, backward_rule_apply_checked, intros_hygienic};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::sym::alpha_share_builder::mk_app_n_s;
use crate::sym::instantiate_mvars_s::instantiate_mvars_if_mvar_app_s;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_type, throw_error};
use crate::tactic_do::util::{app_c1, get_app_args, get_app_fn, is_app_of, mk_app_n, mvar_id_bang};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::r#do::internal::vc_gen::context::{
    BackwardRulesApi, ContextApi,
};
use lean_types::lean::expr::{BinderInfo, Expr, ExprApi, ExprView, FVarId, MVarId};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::lean::meta::sym::apply::{ApplyResultView, BackwardRule};
use lean_types::monad::{SymM, VCGenM};
use lean_types::prelude::*;

tactic_do_name! {
    EPOST_CONS_HEAD = "Std.Internal.Do.EPost.Cons.head",
    BOT = "Lean.Order.bot",
    UPPER_ADJOINT = "Lean.Order.PreservesSup.upperAdjoint",
    MEET = "Lean.Order.meet",
    HIMP = "Lean.Order.himp",
    TOP = "Lean.Order.top",
    INST_COMPLETE_LATTICE_PI = "Lean.Order.instCompleteLatticePi",
    TOP_APPLY = "Lean.Order.top_apply",
    CONGR_FUN = "congrFun",
    CONGR_ARG = "congrArg",
    EQ_TRANS = "Eq.trans",
    EQ_REFL = "Eq.refl",
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    X = "x",
    P = "p",
}

/// The single goal of an application result, if it has exactly one.
fn single_goal(r: &lean_types::lean::meta::sym::apply::ApplyResult) -> Option<MVarId> {
    match r.view() {
        ApplyResultView::Goals { mvar_ids } if mvar_ids.len() == 1 => {
            mvar_ids.iter().next().cloned()
        }
        _ => None,
    }
}

/// `unfoldTriple goal`: `⦃P⦄ x ⦃Q; E⦄` unfolded into `P ⊑ wp x Q E`.
pub fn unfold_triple(v: &mut VCGenM<'_>, goal: &MVarId) -> MetaResult<MVarId> {
    let rule = v.ctx().backward_rules().triple_intro().clone();
    let r = backward_rule_apply_checked(v, &rule, goal, None)?;
    match single_goal(&r) {
        Some(g) => Ok(g),
        None => throw_error(
            meta_v(v),
            m!(
                "Failed to unfold the Triple target of ",
                MessageData::of_goal(goal.clone())
            ),
        ),
    }
}

/// `introPre rule goal`: the precondition-intro `rule` applied and the freed hypothesis
/// introduced; the new goal and the hypothesis.
pub fn intro_pre(
    v: &mut VCGenM<'_>,
    rule: &BackwardRule,
    goal: &MVarId,
) -> MetaResult<(MVarId, FVarId)> {
    let r = backward_rule_apply_checked(v, rule, goal, None)?;
    let Some(goal) = single_goal(&r) else {
        return throw_error(
            meta_v(v),
            m!(
                "Failed to apply precondition intro rule to ",
                MessageData::of_goal(goal.clone())
            ),
        );
    };
    let goal = intros_hygienic(v, &goal, &[])?;
    let lctx = with_mvar_context_v(v, &goal, |v| Ok(meta_v(v).lctx().clone()))?;
    let Some(decl) = crate::data::vocab::local_context::last_decl(&lctx)
        .get()
        .cloned()
    else {
        return throw_error(
            meta_v(v),
            m!(
                "Failed to intro the lifted precondition of ",
                MessageData::of_goal(goal.clone())
            ),
        );
    };
    let fvar_id = match decl.view() {
        LocalDeclView::Cdecl { fvar_id, .. } | LocalDeclView::Ldecl { fvar_id, .. } => {
            fvar_id.clone()
        }
        _ => unreachable!(),
    };
    Ok((goal, fvar_id))
}

/// `reduceEPostHead? goal target α inst pre rhs`: an `EPost.Cons.head` projection on the right
/// reduced to the component it selects: a concrete `epost⟨…⟩` projects to the component (the
/// excess arguments beta-applied), and `⊥.head x₁ … xₙ` rewrites to `⊥` through
/// `replaceEPostHeadBot?`; `none` when the right-hand side is not such a projection.
#[allow(clippy::too_many_arguments)]
pub fn reduce_epost_head_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    target: &Expr,
    alpha: &Expr,
    inst: &Expr,
    pre: &Expr,
    rhs: &Expr,
) -> MetaResult<Option<MVarId>> {
    let head = get_app_fn(rhs).clone();
    let args = get_app_args(rhs);
    if !crate::tactic_do::util::is_const_of(&head, EPOST_CONS_HEAD.get()) {
        return Ok(None);
    }
    let Some(epost_arg) = args.get(2) else {
        return Ok(None);
    };
    // `⊥.head x₁ … xₙ` is propositionally `⊥`; reduce it to a clean `pre ⊑ ⊥` VC.
    if is_app_of(epost_arg, BOT.get()) {
        return super::epost::replace_epost_head_bot_q(sym_v(v), goal, target, &head, &args);
    }
    let (epost_target, index) = super::epost::peel_epost_tail_chain(epost_arg, 0);
    let Some(epost) = super::epost::mk_epost_at_index(&epost_target, index) else {
        return Ok(None);
    };
    let excess_args = LArray::from_vec(args[3..].to_vec());
    let rhs = crate::sym::instantiate_s::beta_s(sym_v(v), &epost, &excess_args)?;
    let new_target = mk_app_n_s(
        sym_v(v),
        get_app_fn(target).clone(),
        &LArray::from_vec(vec![alpha.clone(), inst.clone(), pre.clone(), rhs]),
    )?;
    Ok(Some(super::util::replace_target_def_eq_fast(
        meta_v(v),
        goal,
        &new_target,
    )?))
}

/// `refoldHimpUpperAdjoint? goal rhs`: a meet upper adjoint `upperAdjoint (meet F) Q s⃗` on the
/// right refolded to `(F ⇨ Q) s⃗`; the rewritten goal and its new right-hand side.
pub fn refold_himp_upper_adjoint_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    rhs: &Expr,
) -> MetaResult<Option<(MVarId, Expr)>> {
    let head = get_app_fn(rhs);
    let args = get_app_args(rhs);
    if !crate::tactic_do::util::is_const_of(head, UPPER_ADJOINT.get()) {
        return Ok(None);
    }
    let Some(slice) = args.get(2) else {
        return Ok(None);
    };
    if !is_app_of(slice, MEET.get()) {
        return Ok(None);
    }
    let Some(q) = args.get(3) else {
        return Ok(None);
    };
    let slice_arg = match slice.view() {
        ExprView::App { arg, .. } => arg.clone(),
        _ => unreachable!(),
    };
    let himp = calls::mk_app_m(meta_v(v), HIMP.get(), &[slice_arg, q.clone()])?;
    let rhs2 = mk_app_n(himp, &args[4.min(args.len())..]);
    let target = get_type(meta_v(v), goal)?;
    let mut targs = get_app_args(&target);
    if targs.len() > 3 {
        targs[3] = rhs2.clone();
    }
    let new_target = mk_app_n(get_app_fn(&target).clone(), &targs);
    let g = super::util::replace_target_def_eq_fast(meta_v(v), goal, &new_target)?;
    Ok(Some((g, rhs2)))
}

/// `splitLatticeOp? goal rhs`: the lattice operator heading `rhs` decomposed by its split
/// (`latticeOps`): saturated with the split's rewrites and closed by its terminal through the cached
/// backward rule; `none` when no split applies.
pub fn split_lattice_op_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    rhs: &Expr,
) -> MetaResult<Option<List<MVarId>>> {
    use slean_rt::containers::hash_map::HashMapExt;
    // Refold a meet upper adjoint to `F ⇨ Q` up front, so the dispatch takes the clean `⇨` path.
    let (goal, rhs) =
        refold_himp_upper_adjoint_q(v, goal, rhs)?.unwrap_or((goal.clone(), rhs.clone()));
    let Some(head_name) = crate::data::vocab::expr::const_name_q(&get_app_fn(&rhs))
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let ops = super::lattice_op::lattice_ops();
    let Some(op) = ops.get(&head_name).cloned() else {
        return Ok(None);
    };
    let rule = super::rule_cache::mk_lattice_op_rule_cached(v, &rhs, &op)?;
    let r = backward_rule_apply_checked(v, &rule, &goal, None)?;
    match r.view() {
        ApplyResultView::Goals { mvar_ids } => Ok(Some(mvar_ids.clone())),
        _ => Ok(None),
    }
}

/// `splitForallLe? goal rhs`: a `∀` on the right decomposed via `le_forall`.
pub fn split_forall_le_q(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
    rhs: &Expr,
) -> MetaResult<Option<List<MVarId>>> {
    if !matches!(rhs.view(), ExprView::ForallE { .. }) {
        return Ok(None);
    }
    let rule = v.ctx().backward_rules().forall_intro().clone();
    let r = backward_rule_apply_checked(v, &rule, goal, None)?;
    match r.view() {
        ApplyResultView::Goals { mvar_ids } => Ok(Some(mvar_ids.clone())),
        _ => Ok(None),
    }
}

/// `decLevel u`.
fn dec_level(s: &mut SymM<'_>, u: Level) -> MetaResult<Level> {
    crate::meta::dec_level::exports::dec_level(s.inner_mut(), u)
}

/// `reduceTopAppliedPre? goal target pre`: a precondition `(⊤ : σ₁ → … → Prop) s₁ … sₙ` reduced
/// to the bare `⊤`, the target rewritten with the folded `top_apply` equation.
pub fn reduce_top_applied_pre_q(
    s: &mut SymM<'_>,
    goal: &MVarId,
    target: &Expr,
    pre: &Expr,
) -> MetaResult<Option<MVarId>> {
    let args = get_app_args(pre);
    if !(is_app_of(pre, TOP.get()) && args.len() > 2) {
        return Ok(None);
    }
    let carrier = args[0].clone();
    let inst_top = args[1].clone();
    // `base = @top carrier instTop`, the unapplied lifted top; `pre = base s₁ … sₙ`.
    let base = mk_app_n(
        get_app_fn(pre).clone(),
        &[carrier.clone(), inst_top.clone()],
    );
    // Fold `top_apply` over the excess arguments: `acc : base s₁ … sᵢ = (⊤ : …)`.
    let u_carrier = crate::sym::infer_type::get_level(s, carrier.clone())?;
    let mut acc = mk_app_n(
        Expr::r#const(EQ_REFL.get().clone(), List::cons(u_carrier, List::nil())),
        &[carrier.clone(), base.clone()],
    );
    let mut cur_top = base.clone();
    let mut cur_bare = base;
    let mut cur_ty = carrier;
    let mut cur_cl = inst_top;
    for x in &args[2..] {
        let ty = instantiate_mvars_if_mvar_app_s(s, cur_ty.clone())?;
        let ExprView::ForallE {
            binder_type: sigma,
            body: tau,
            ..
        } = ty.view()
        else {
            return Ok(None);
        };
        let (sigma, tau) = (sigma.clone(), tau.clone());
        if crate::data::vocab::expr::has_loose_bvars(&tau) {
            return Ok(None);
        }
        if !is_app_of(&cur_cl, INST_COMPLETE_LATTICE_PI.get()) {
            return Ok(None);
        }
        let cl_arg = match cur_cl.view() {
            ExprView::App { arg, .. } => arg.clone(),
            _ => unreachable!(),
        };
        let ExprView::Lam { body: tau_cl, .. } = cl_arg.view() else {
            return Ok(None);
        };
        let tau_cl = tau_cl.clone();
        let u_sigma = crate::sym::infer_type::get_level(s, sigma.clone())?;
        let u_tau = crate::sym::infer_type::get_level(s, tau.clone())?;
        // `tfa : (⊤ : σ → τ) x = (⊤ : τ)`
        let l1 = dec_level(s, u_sigma.clone())?;
        let l2 = dec_level(s, u_tau.clone())?;
        let tfa = mk_app_n(
            Expr::r#const(
                TOP_APPLY.get().clone(),
                List::cons(l1, List::cons(l2, List::nil())),
            ),
            &[sigma.clone(), tau.clone(), tau_cl.clone(), x.clone()],
        );
        let tfa_ty = crate::sym::infer_type::infer_type(s, tfa.clone())?;
        let Some((_, _, new_bare)) = calls::eq_q(&tfa_ty) else {
            return Ok(None);
        };
        // `cf : curTop x = curBare x` (congrFun acc x), then `acc : curTop x = newBare`.
        let cf = mk_app_n(
            Expr::r#const(
                CONGR_FUN.get().clone(),
                List::cons(u_sigma.clone(), List::cons(u_tau.clone(), List::nil())),
            ),
            &[
                sigma.clone(),
                Expr::lam(
                    X.get().clone(),
                    sigma.clone(),
                    tau.clone(),
                    BinderInfo::Default,
                ),
                cur_top.clone(),
                cur_bare.clone(),
                acc,
                x.clone(),
            ],
        );
        acc = mk_app_n(
            Expr::r#const(
                EQ_TRANS.get().clone(),
                List::cons(u_tau.clone(), List::nil()),
            ),
            &[
                tau.clone(),
                Expr::app(cur_top.clone(), x.clone()),
                Expr::app(cur_bare.clone(), x.clone()),
                new_bare.clone(),
                cf,
                tfa,
            ],
        );
        cur_top = Expr::app(cur_top, x.clone());
        cur_bare = new_bare;
        cur_ty = tau;
        cur_cl = tau_cl;
    }
    // `acc : pre = (⊤ : Prop)`; lift through `· ⊑ rhs` and replace the target.
    let rel_args = get_app_args(target);
    let (Some(alpha), Some(inst), Some(rhs)) = (rel_args.first(), rel_args.get(1), rel_args.get(3))
    else {
        return Ok(None);
    };
    let u_alpha = crate::sym::infer_type::get_level(s, alpha.clone())?;
    // `f := (· ⊑ rhs) : α → Prop`
    let rel_fn = get_app_fn(target).clone();
    let f = Expr::lam(
        P.get().clone(),
        alpha.clone(),
        mk_app_n(
            rel_fn.clone(),
            &[
                alpha.clone(),
                inst.clone(),
                Expr::bvar(Nat::small(0)),
                rhs.clone(),
            ],
        ),
        BinderInfo::Default,
    );
    let eq_proof = mk_app_n(
        Expr::r#const(
            CONGR_ARG.get().clone(),
            List::cons(u_alpha, List::cons(Level::succ(Level::zero()), List::nil())),
        ),
        &[
            alpha.clone(),
            Expr::sort(Level::zero()),
            pre.clone(),
            cur_bare.clone(),
            f,
            acc,
        ],
    );
    let new_target = mk_app_n(
        rel_fn,
        &[alpha.clone(), inst.clone(), cur_bare, rhs.clone()],
    );
    let g = crate::tactic::meta::tactic::replace::exports::replace_target_eq(
        s.inner_mut(),
        goal.clone(),
        new_target,
        eq_proof,
    )?;
    Ok(Some(g))
}

/// `elimTopPre goal`: a `Prop`-lattice goal `(⊤ : Prop) ⊑ φ` reduced to `φ`.
pub fn elim_top_pre(v: &mut VCGenM<'_>, goal: &MVarId) -> MetaResult<MVarId> {
    let ty = get_type(meta_v(v), goal)?;
    let args = get_app_args(&ty);
    if !(crate::tactic_do::util::is_app_of_arity(&ty, PARTIAL_ORDER_REL.get(), 4)
        && matches!(args[0].view(), ExprView::Sort { u } if crate::tactic_do::util::level_is_zero(u)))
    {
        return Ok(goal.clone());
    }
    let pre = instantiate_mvars_if_mvar_app_s(sym_v(v), args[2].clone())?;
    if !is_app_of(&pre, TOP.get()) {
        return Ok(goal.clone());
    }
    let rule = v.ctx().backward_rules().elim_pre().clone();
    let r = backward_rule_apply(sym_v(v), &rule, goal)?;
    match single_goal(&r) {
        Some(g) => Ok(g),
        None => throw_error(
            meta_v(v),
            m!(
                "Failed to strip the `⊤ ⊑` wrapper of ",
                MessageData::of_goal(goal.clone())
            ),
        ),
    }
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.splitLatticeOp?", boxed)]
    pub fn split_lattice_op_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        rhs: Expr,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::split_lattice_op_q(
            v, &goal, &rhs,
        )?))
    }
    use lean_types::{Option as LOption, Prod};

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.unfoldTriple", boxed)]
    pub fn unfold_triple(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<MVarId> {
        crate::tactic_do::util::init();
        super::unfold_triple(v, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.introPre", boxed)]
    pub fn intro_pre(
        v: &mut VCGenM<'_>,
        rule: BackwardRule,
        goal: MVarId,
    ) -> MetaResult<Prod<MVarId, FVarId>> {
        crate::tactic_do::util::init();
        let (g, h) = super::intro_pre(v, &rule, &goal)?;
        Ok(Prod::new(g, h))
    }

    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.reduceEPostHead?", boxed)]
    pub fn reduce_epost_head_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        target: Expr,
        alpha: Expr,
        inst: Expr,
        pre: Expr,
        rhs: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::reduce_epost_head_q(
            v, &goal, &target, &alpha, &inst, &pre, &rhs,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.Internal.VCGen.Entails.0.Lean.Elab.Tactic.Do.Internal.VCGen.refoldHimpUpperAdjoint?",
        boxed
    )]
    pub fn refold_himp_upper_adjoint_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        rhs: Expr,
    ) -> MetaResult<LOption<Prod<MVarId, Expr>>> {
        Ok(LOption::from_option(
            super::refold_himp_upper_adjoint_q(v, &goal, &rhs)?.map(|(g, e)| Prod::new(g, e)),
        ))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.splitForallLe?", boxed)]
    pub fn split_forall_le_q(
        v: &mut VCGenM<'_>,
        goal: MVarId,
        rhs: &Expr,
    ) -> MetaResult<LOption<List<MVarId>>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::split_forall_le_q(
            v, &goal, rhs,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.reduceTopAppliedPre?", boxed)]
    pub fn reduce_top_applied_pre_q(
        s: &mut SymM<'_>,
        goal: MVarId,
        target: Expr,
        pre: Expr,
    ) -> MetaResult<LOption<MVarId>> {
        Ok(LOption::from_option(super::reduce_top_applied_pre_q(
            s, &goal, &target, &pre,
        )?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.Internal.VCGen.elimTopPre", boxed, red_arg(x0, x1 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn elim_top_pre(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<MVarId> {
        super::elim_top_pre(v, &goal)
    }

    #[allow(dead_code)]
    fn _unused(_: Name, _: &dyn Fn() -> Expr) {
        let _ = app_c1;
        let _ = mvar_id_bang;
    }
}
