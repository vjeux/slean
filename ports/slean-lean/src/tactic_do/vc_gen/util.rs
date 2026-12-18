//! `Lean.Elab.Tactic.VCGen.Util` (`Lean/Elab/Tactic/VCGen/Util.lean`): generic `VCGenM` helpers:
//! checked backward-rule application, hygienic binder introduction, excess state arguments and the
//! emission-time cleanup `cleanupVC`.
//!
//! Stays compiled: `processHypotheses` (grind's `processHypotheses` is not reachable from Rust
//! yet) and `simpGoalTelescope` (runs a `Sym.Simp.SimpM` computation).

use super::handles::{meta_s, meta_v, sym_v, with_mvar_context_v};
use super::reduce::{reduce_head, reduce_head_q};
use super::spec_db::pattern_share_common;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::meta::tactic::util::{get_tag, get_type, throw_error};
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::util::{app3_q, has_macro_scopes, is_app_of, mk_const0, mvar_id_bang};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::vc_gen::context::{BackwardRulesApi, ContextApi};
use lean_types::lean::expr::{Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::meta::sym::apply::{
    ApplyResult, ApplyResultView, BackwardRule, BackwardRuleApi,
};
use lean_types::lean::meta::sym::intro::IntrosResultView;
use lean_types::monad::{MetaM, SymM, VCGenM};
use lean_types::prelude::*;

tactic_do_name! {
    PARTIAL_ORDER_REL = "Lean.Order.PartialOrder.rel",
    LE_OF_FORALL_LE = "Lean.Order.le_of_forall_le",
    TRUE = "True",
    TRUE_INTRO = "True.intro",
    AND = "And",
    AND_INTRO = "And.intro",
    AND_LEFT = "And.left",
    AND_RIGHT = "And.right",
    EQ = "Eq",
    EQ_REFL = "Eq.refl",
}

/// `synthInstanceOpt? cls xs`: the class application `@cls x₁ … xₙ` completed to an instance,
/// with all of the class's arguments.
pub fn synth_instance_opt_q(
    m: &mut MetaM<'_>,
    cls: &Name,
    xs: &[Option<Expr>],
) -> MetaResult<Option<(Vec<Expr>, Expr)>> {
    m.with_new_mctx_depth(false, |m| {
        let c = calls::mk_const_with_fresh_mvar_levels(m, cls.clone())?;
        let c_ty = m.infer_type(c.clone())?;
        let (args, _, _) = calls::forall_meta_telescope_reducing(m, c_ty, None)?;
        if xs.len() > args.len() {
            return throw_error(
                m,
                m!(
                    "synthInstanceOpt?: too many arguments for `",
                    cls.clone(),
                    "`"
                ),
            );
        }
        for (arg, x) in args.iter().zip(xs.iter()) {
            if let Some(x) = x
                && !m.is_def_eq(arg.clone(), x.clone())?
            {
                return Ok(None);
            }
        }
        let Some(inst) = calls::synth_instance_q(m, crate::tactic_do::util::mk_app_n(c, &args))?
        else {
            return Ok(None);
        };
        let args: Vec<Expr> = args.into_iter().map(|a| m.instantiate_mvars(a)).collect();
        let inst = m.instantiate_mvars(inst);
        if inst.has_expr_mvar() || args.iter().any(|a| a.has_expr_mvar()) {
            return Ok(None);
        }
        Ok(Some((args, inst)))
    })
}

/// `goal.replaceTargetDefEqFast targetNew`: `goal` assigned a fresh synthetic opaque goal for the
/// definitionally equal `targetNew`.
pub fn replace_target_def_eq_fast(
    m: &mut MetaM<'_>,
    goal: &MVarId,
    target_new: &Expr,
) -> MetaResult<MVarId> {
    let d = m.get_mvar_decl(goal)?;
    use lean_types::lean::metavar_context::MetavarDeclApi;
    let ctx = m
        .ctx()
        .clone()
        .with_lctx(d.lctx().clone())
        .with_local_instances(d.local_instances().clone());
    m.with_ctx(&ctx, |m| {
        let tag = get_tag(m, goal)?;
        let mvar_new = calls::mk_fresh_expr_synthetic_opaque_mvar(m, target_new.clone(), tag)?;
        calls::assign(m, goal, mvar_new.clone());
        Ok(mvar_id_bang(&mvar_new))
    })
}

/// `rule.shareCommon`: the rule's pattern internalized into the `SymM` share table.
pub fn backward_rule_share_common(
    s: &mut SymM<'_>,
    rule: &BackwardRule,
) -> MetaResult<BackwardRule> {
    let p = pattern_share_common(s, rule.pattern())?;
    Ok(rule.clone().with_pattern(p))
}

/// `rule.apply goal` from `SymM`.
pub fn backward_rule_apply(
    s: &mut SymM<'_>,
    rule: &BackwardRule,
    goal: &MVarId,
) -> MetaResult<ApplyResult> {
    crate::sym::apply::backward_rule_apply(s, goal, rule)
}

/// `rule.applyChecked goal ruleDesc?`: `rule.apply goal`, retried on the `unfoldReducible`d goal
/// in `+debug` mode, where a retry that succeeds is a hard error.
pub fn backward_rule_apply_checked(
    v: &mut VCGenM<'_>,
    rule: &BackwardRule,
    goal: &MVarId,
    rule_desc_q: Option<lean_types::lean::message::MessageData>,
) -> MetaResult<ApplyResult> {
    let r = backward_rule_apply(sym_v(v), rule, goal)?;
    match r.view() {
        ApplyResultView::Goals { .. } => return Ok(r),
        ApplyResultView::Failed => {}
        _ => unreachable!(),
    }
    if !v.ctx().debug() {
        return Ok(r);
    }
    let original_type = get_type(meta_v(v), goal)?;
    let normalized = crate::sym::sym_m::entry_unfold_reducible(meta_v(v), original_type.clone())?;
    if calls::expr_eqv(&normalized, &original_type) {
        return Ok(r);
    }
    // `Lean.Meta.withoutModifyingMCtx do …`
    let saved_mctx = meta_v(v).mctx();
    let saved_cache = meta_v(v).with_state(|s| s.cache().clone());
    let succeeded = (|| -> MetaResult<bool> {
        let goal2 = calls::mk_fresh_expr_synthetic_opaque_mvar(
            meta_v(v),
            normalized.clone(),
            Name::anonymous(),
        )?;
        let r2 = backward_rule_apply(sym_v(v), rule, &mvar_id_bang(&goal2))?;
        Ok(matches!(r2.view(), ApplyResultView::Goals { .. }))
    })();
    meta_v(v)
        .state()
        .update(|s| s.with_cache(saved_cache).with_mctx(saved_mctx));
    let succeeded = succeeded?;
    if succeeded {
        let rule_desc = match rule_desc_q {
            Some(d) => d,
            None => match crate::tactic_do::util::get_app_fn(rule.expr()).view() {
                ExprView::Const { decl_name, .. } => m!("`", calls::of_const_name(decl_name), "`"),
                _ => m!("<rule constructed from expression>"),
            },
        };
        return throw_error(
            meta_v(v),
            m!(
                "[vcgen +debug] BackwardRule ",
                rule_desc,
                " failed to apply to:",
                crate::core::rt::message::indent_expr(&original_type),
                "\nbut succeeded after `unfoldReducible`-normalization to:",
                crate::core::rt::message::indent_expr(&normalized),
                "\nAn earlier step is missing a normalization. Re-run with `set_option pp.all true` to see the structural difference."
            ),
        );
    }
    Ok(r)
}

/// `isProgramName n`: whether `n` stays accessible in a verification condition.
pub fn is_program_name(n: &Name) -> bool {
    !has_macro_scopes(n) && !crate::data::data::name::is_implementation_detail(n)
}

/// `numBindersToIntro type`: the number of leading `∀` and `let` binders of `type`.
pub fn num_binders_to_intro(e: &Expr) -> usize {
    let mut n = 0;
    let mut e = e;
    loop {
        match e.view() {
            ExprView::ForallE { body, .. } | ExprView::LetE { body, .. } => {
                n += 1;
                e = body;
            }
            _ => return n,
        }
    }
}

/// `introsHygienicN.collectBinders n type acc`.
fn collect_binders(n: usize, ty: &Expr, mut acc: Vec<Name>) -> Vec<Name> {
    let mut ty = ty;
    for _ in 0..n {
        match ty.view() {
            ExprView::ForallE {
                binder_name, body, ..
            } => {
                acc.push(binder_name.clone());
                ty = body;
            }
            ExprView::LetE {
                decl_name, body, ..
            } => {
                acc.push(decl_name.clone());
                ty = body;
            }
            _ => break,
        }
    }
    acc
}

/// `introsHygienicN goal n`: the first `n` binders of `goal` introduced inaccessibly.
pub fn intros_hygienic_n(v: &mut VCGenM<'_>, goal: &MVarId, n: usize) -> MetaResult<MVarId> {
    with_mvar_context_v(v, goal, |v| {
        let ty = get_type(meta_v(v), goal)?;
        let binder_names = collect_binders(n, &ty, Vec::new());
        if binder_names.is_empty() {
            return Ok(goal.clone());
        }
        let mut names = Vec::with_capacity(binder_names.len());
        for nm in binder_names {
            names.push(
                crate::tactic::meta::tactic::intro::exports::mk_fresh_binder_name_for_tactic(
                    meta_v(v),
                    nm,
                )?,
            );
        }
        let r = crate::sym::intro::intros(sym_v(v), goal.clone(), &LArray::from_vec(names), true)?;
        match r.view() {
            IntrosResultView::Goal { mvar_id, .. } => Ok(mvar_id.clone()),
            _ => Ok(goal.clone()),
        }
    })
}

/// `instantiateBinderDomains goal`: the instantiated metavariables of the domains of the target's
/// leading `∀` and `let` binders substituted.
pub fn instantiate_binder_domains(v: &mut VCGenM<'_>, goal: &MVarId) -> MetaResult<MVarId> {
    /// `instantiateBinderDomains.go e`.
    fn go(s: &mut lean_types::monad::SymM<'_>, e: &Expr) -> crate::sym::simp::simp_m::Res<Expr> {
        use crate::sym::alpha_share_builder::{update_forall_s, update_let_s};
        use crate::sym::instantiate_mvars_s::instantiate_mvars_s;
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = instantiate_mvars_s(s, binder_type.clone())?;
                let b = go(s, body)?;
                update_forall_s(s, e, d, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let t = instantiate_mvars_s(s, r#type.clone())?;
                let b = go(s, body)?;
                update_let_s(s, e, t, value.clone(), b)
            }
            _ => Ok(e.clone()),
        }
    }
    let target = get_type(meta_v(v), goal)?;
    let target2 = go(sym_v(v), &target)?;
    if crate::sym::expr_ptr::is_same_expr(&target2, &target) {
        Ok(goal.clone())
    } else {
        replace_target_def_eq_fast(meta_v(v), goal, &target2)
    }
}

/// `introsHygienic goal`: the leading binders introduced inaccessibly, their domains instantiated
/// first.
pub fn intros_hygienic(v: &mut VCGenM<'_>, goal: &MVarId) -> MetaResult<MVarId> {
    let goal = instantiate_binder_domains(v, goal)?;
    let ty = get_type(meta_v(v), &goal)?;
    intros_hygienic_n(v, &goal, num_binders_to_intro(&ty))
}

/// `introsExcessArgs goal`: the excess state arguments of an entailment over a function lattice
/// introduced; `none` when the carrier is not a function type.
pub fn intros_excess_args(v: &mut VCGenM<'_>, goal: &MVarId) -> MetaResult<Option<MVarId>> {
    with_mvar_context_v(v, goal, |v| {
        let ty = get_type(meta_v(v), goal)?;
        let Some(args) = match_expr(&ty, PARTIAL_ORDER_REL.get(), 4) else {
            return Ok(None);
        };
        if !matches!(args[0].view(), ExprView::ForallE { .. }) {
            return Ok(None);
        }
        let rule = v.ctx().backward_rules().state_arg_intro().clone();
        let r = backward_rule_apply_checked(v, &rule, goal, None)?;
        let goal = match r.view() {
            ApplyResultView::Goals { mvar_ids } if mvar_ids.len() == 1 => {
                mvar_ids.iter().next().unwrap().clone()
            }
            _ => {
                return throw_error(
                    meta_v(v),
                    m!(
                        "failed to apply ",
                        calls::of_const_name(LE_OF_FORALL_LE.get()),
                        " to goal",
                        crate::core::rt::message::indent_expr(&ty)
                    ),
                );
            }
        };
        // A state binder that a `@[vcgen_rintro]` rule matches stays for `solve` to destructure.
        let target = get_type(meta_v(v), &goal)?;
        let mctx = meta_v(v).mctx().clone();
        if !crate::sym::simp::discr_tree::get_match(
            &mctx,
            &lean_obj::retype_ref(v.ctx().rintros()),
            &target,
        )
        .is_empty()
        {
            return Ok(Some(goal));
        }
        let goal = intros_hygienic(v, &goal)?;
        // `(← introsExcessArgs goal) <|> some goal` (`Option`'s `<|>`)
        Ok(Some(intros_excess_args(v, &goal)?.unwrap_or(goal)))
    })
}

/// `cleanupVC goal`: the conjunctions with `True` and `e₁ = e₂` leaves solved, the residual goal
/// returned (`none` when everything was solved).
pub fn cleanup_vc(v: &mut VCGenM<'_>, goal: &MVarId) -> MetaResult<Option<MVarId>> {
    with_mvar_context_v(v, goal, |v| {
        let ty0 = get_type(meta_v(v), goal)?;
        let ty = crate::sym::instantiate_mvars_s::instantiate_mvars_if_mvar_app_s(sym_v(v), ty0)?;
        let (goal, ty) = match reduce_head_q(sym_v(v), &ty)? {
            Some(ty2) => (replace_target_def_eq_fast(meta_v(v), goal, &ty2)?, ty2),
            None => (goal.clone(), ty),
        };
        if is_app_of(&ty, TRUE.get()) {
            calls::assign(meta_v(v), &goal, mk_const0(TRUE_INTRO.get()));
            return Ok(None);
        }
        if is_app_of(&ty, AND.get()) {
            let rule = v.ctx().backward_rules().and_intro().clone();
            let r = backward_rule_apply_checked(v, &rule, &goal, None)?;
            let (g1, g2) = match r.view() {
                ApplyResultView::Goals { mvar_ids } if mvar_ids.len() == 2 => {
                    let mut it = mvar_ids.iter();
                    (it.next().unwrap().clone(), it.next().unwrap().clone())
                }
                _ => {
                    return throw_error(
                        meta_v(v),
                        m!(
                            "cleanupVC: failed to apply ",
                            calls::of_const_name(AND_INTRO.get()),
                            " to",
                            crate::core::rt::message::indent_expr(&ty)
                        ),
                    );
                }
            };
            let r1 = cleanup_vc(v, &g1)?;
            let r2 = cleanup_vc(v, &g2)?;
            return match (r1, r2) {
                (None, None) => Ok(None),
                (Some(g), None) | (None, Some(g)) => Ok(Some(g)),
                (Some(g1p), Some(g2p)) => {
                    let m = meta_v(v);
                    let t1 = get_type(m, &g1p)?;
                    let t2 = get_type(m, &g2p)?;
                    let combined = calls::mk_fresh_expr_synthetic_opaque_mvar(
                        m,
                        crate::tactic_do::util::mk_app_n(
                            mk_const0(AND.get()),
                            &[t1.clone(), t2.clone()],
                        ),
                        Name::anonymous(),
                    )?;
                    calls::assign(
                        m,
                        &g1p,
                        crate::tactic_do::util::mk_app_n(
                            mk_const0(AND_LEFT.get()),
                            &[t1.clone(), t2.clone(), combined.clone()],
                        ),
                    );
                    calls::assign(
                        m,
                        &g2p,
                        crate::tactic_do::util::mk_app_n(
                            mk_const0(AND_RIGHT.get()),
                            &[t1, t2, combined.clone()],
                        ),
                    );
                    Ok(Some(mvar_id_bang(&combined)))
                }
            };
        }
        if let Some((eq_ty, lhs, rhs)) = app3_q(&ty, EQ.get()) {
            let lhs = reduce_head(sym_v(v), &lhs)?;
            let rhs = reduce_head(sym_v(v), &rhs)?;
            let u = calls::get_level(meta_v(v), eq_ty.clone())?;
            let goal = replace_target_def_eq_fast(
                meta_v(v),
                &goal,
                &crate::tactic_do::util::mk_app_n(
                    Expr::r#const(EQ.get().clone(), List::cons(u, List::nil())),
                    &[eq_ty.clone(), lhs.clone(), rhs.clone()],
                ),
            )?;
            // Synthetic opaque metavariables (e.g. invariant holes) stay rigid; natural
            // metavariables may be assigned (e.g. `?m := e` for `e = ?m` leaves).
            if crate::sym::pattern::is_def_eq_s(
                sym_v(v),
                &lhs,
                &rhs,
                true,
                true,
                Vec::new(),
                Vec::new(),
            )? {
                let u2 = calls::get_level(meta_v(v), eq_ty.clone())?;
                calls::assign(
                    meta_v(v),
                    &goal,
                    crate::tactic_do::util::mk_app_n(
                        Expr::r#const(EQ_REFL.get().clone(), List::cons(u2, List::nil())),
                        &[eq_ty, lhs],
                    ),
                );
                return Ok(None);
            }
            return Ok(Some(goal));
        }
        Ok(Some(goal))
    })
}

/// `processHypotheses goal`: `Grind.processHypotheses` when `Context.internalize` is set, otherwise
/// the goal unchanged.
pub fn process_hypotheses(
    v: &mut VCGenM<'_>,
    goal: lean_types::lean::meta::tactic::grind::types::Goal,
) -> MetaResult<lean_types::lean::meta::tactic::grind::types::Goal> {
    if v.ctx().internalize() {
        crate::grind::main_hyps::entry_process_hypotheses(
            super::handles::grind_v(v),
            goal,
            lean_types::Option::none(),
        )
    } else {
        Ok(goal)
    }
}

/// `simpGoalTelescope goal`: the hypotheses of the goal's target `h₁ → … → hₙ → G` simplified with
/// `Context.simpMethods`, `G` untouched, the simp state threaded through `VCGenM`'s state;
/// `.noProgress` without the methods.
pub fn simp_goal_telescope(
    v: &mut VCGenM<'_>,
    goal: &MVarId,
) -> MetaResult<lean_types::lean::meta::sym::simp::goal::SimpGoalResult> {
    use lean_types::lean::meta::sym::simp::goal::{SimpGoalResult, SimpGoalResultApi};
    let Some(methods) = v.ctx().simp_methods().get().cloned() else {
        return Ok(SimpGoalResult::no_progress());
    };
    let target = get_type(meta_v(v), goal)?;
    let result = super::context::run_simp(v, &methods, |d| {
        crate::sym::simp::telescope::simp_telescope(d, target)
    })?;
    crate::sym::simp::goal::result_to_simp_goal_result(sym_v(v), &result, goal)
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.processHypotheses", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn process_hypotheses(
        v: &mut VCGenM<'_>,
        goal: lean_types::lean::meta::tactic::grind::types::Goal,
    ) -> MetaResult<lean_types::lean::meta::tactic::grind::types::Goal> {
        crate::tactic_do::util::init();
        super::process_hypotheses(v, goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.simpGoalTelescope", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
    pub fn simp_goal_telescope(
        v: &mut VCGenM<'_>,
        goal: MVarId,
    ) -> MetaResult<lean_types::lean::meta::sym::simp::goal::SimpGoalResult> {
        crate::tactic_do::util::init();
        super::simp_goal_telescope(v, &goal)
    }
    use lean_types::{Option as LOption, Prod};

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.synthInstanceOpt?", boxed)]
    pub fn synth_instance_opt_q(
        m: &mut MetaM<'_>,
        cls: Name,
        xs: LArray<LOption<Expr>>,
    ) -> MetaResult<LOption<Prod<LArray<Expr>, Expr>>> {
        let xs: Vec<Option<Expr>> = xs.iter().map(|x| x.get().cloned()).collect();
        Ok(LOption::from_option(
            super::synth_instance_opt_q(m, &cls, &xs)?
                .map(|(a, i)| Prod::new(LArray::from_vec(a), i)),
        ))
    }

    #[lean_obj::lean_export("Lean.MVarId.replaceTargetDefEqFast", boxed)]
    pub fn replace_target_def_eq_fast(
        m: &mut MetaM<'_>,
        goal: MVarId,
        target_new: Expr,
    ) -> MetaResult<MVarId> {
        super::replace_target_def_eq_fast(m, &goal, &target_new)
    }

    #[lean_obj::lean_export("Lean.Meta.Sym.BackwardRule.shareCommon", boxed)]
    pub fn backward_rule_share_common(
        s: &mut SymM<'_>,
        rule: BackwardRule,
    ) -> MetaResult<BackwardRule> {
        super::backward_rule_share_common(s, &rule)
    }

    #[lean_obj::lean_export(
        "Lean.Elab.Tactic.VCGen.Lean.Meta.Sym.BackwardRule.applyChecked",
        boxed
    )]
    pub fn backward_rule_apply_checked(
        v: &mut VCGenM<'_>,
        rule: BackwardRule,
        goal: MVarId,
        rule_desc_q: LOption<lean_types::lean::message::MessageData>,
    ) -> MetaResult<ApplyResult> {
        crate::tactic_do::util::init();
        super::backward_rule_apply_checked(v, &rule, &goal, rule_desc_q.get().cloned())
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.isProgramName", boxed)]
    pub fn is_program_name(n: &Name) -> bool {
        super::is_program_name(n)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.numBindersToIntro", boxed)]
    pub fn num_binders_to_intro(e: &Expr) -> Nat {
        Nat::small(super::num_binders_to_intro(e))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.introsHygienicN", boxed)]
    pub fn intros_hygienic_n(v: &mut VCGenM<'_>, goal: MVarId, n: Nat) -> MetaResult<MVarId> {
        super::intros_hygienic_n(v, &goal, n.to_small().unwrap_or(usize::MAX))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.introsHygienic", boxed)]
    pub fn intros_hygienic(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<MVarId> {
        super::intros_hygienic(v, &goal)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.introsExcessArgs", boxed)]
    pub fn intros_excess_args(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::intros_excess_args(v, &goal)?))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.cleanupVC", boxed)]
    pub fn cleanup_vc(v: &mut VCGenM<'_>, goal: MVarId) -> MetaResult<LOption<MVarId>> {
        crate::tactic_do::util::init();
        Ok(LOption::from_option(super::cleanup_vc(v, &goal)?))
    }

    #[allow(dead_code)]
    fn _unused(s: &mut SymM<'_>) {
        let _ = meta_s(s);
    }
}
