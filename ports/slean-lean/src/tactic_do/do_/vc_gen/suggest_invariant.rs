//! `Lean.Elab.Tactic.Do.VCGen.SuggestInvariant` (`Lean/Elab/Tactic/Do/VCGen/SuggestInvariant.lean`):
//! the analysis of how a loop invariant hole is used in the verification conditions, behind the
//! suggestions of `mvcgen invariants?`.
//!
//! Stays compiled: `suggestInvariant` and `postCondWithMultipleConditions` (built from syntax
//! quotations), and `collectFVarsToRevert`, `revertFVarsInTypeExcept` and
//! `collectInvariantHints` (over `CollectFVars.State`'s hash sets).

use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic_do::do_::conjunctive_pre::match_expr;
use crate::tactic_do::do_::proof_mode::m_goal::{spred_mk_pure, type_list_mk_nil};
use crate::tactic_do::util::{
    app3_q, consume_mdata, get_app_args, get_app_fn, is_app_of, is_app_of_arity, mk_app_n,
    mk_const1,
};
use crate::tactic_do_name;
use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax, SyntaxApi, SyntaxView, TSyntax, TSyntaxApi};
use lean_types::lean::elab::tactic::r#do::vc_gen::suggest_invariant::{
    ClassifyInvariantUseResult, ClassifyInvariantUseResultApi, ClassifyInvariantUseResultView,
    ExceptCondsDefault, ExceptCondsDefaultApi, FailureCondHints, FailureCondHintsApi, InvariantUse,
    InvariantUseApi, SuccessPoint, SuccessPointApi,
};
use lean_types::lean::expr::{Expr, ExprApi, ExprView, MVarId};
use lean_types::lean::level::{Level, LevelApi};
use lean_types::lean::local_context::LocalDeclView;
use lean_types::lean::metavar_context::MetavarDeclApi;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

tactic_do_name! {
    MGOAL_ENTAILS = "Std.Tactic.Do.MGoalEntails",
    SPRED_ENTAILS = "Std.Do.SPred.entails",
    ULIFT_DOWN = "ULift.down",
    PROD_FST = "Prod.fst",
    PROD_SND = "Prod.snd",
    PROD_MK = "Prod.mk",
    PROD = "Prod",
    OPTION = "Option",
    LIST_CURSOR_MK = "List.Cursor.mk",
    LIST_NIL = "List.nil",
    OPTION_NONE = "Option.none",
    SPRED_AND = "Std.Do.SPred.and",
    SPRED_OR = "Std.Do.SPred.or",
    SPRED_PURE = "Std.Do.SPred.pure",
    SPRED_FORALL = "Std.Do.SPred.forall",
    AND = "And",
    SPRED = "Std.Do.SPred",
    PREFIX = "prefix",
    SUFFIX = "suffix",
    EXCEPT_CONDS_ENTAILS = "Std.Do.ExceptConds.entails",
    EXCEPT_CONDS_FALSE = "Std.Do.ExceptConds.false",
    EXCEPT_CONDS_TRUE = "Std.Do.ExceptConds.true",
    PUNIT_UNIT = "PUnit.unit",
    OR = "Or",
}

/// `getSPredGoalHypsAndTarget.getULiftDownLevel expr`.
fn get_ulift_down_level(e: &Expr) -> Option<Level> {
    if is_app_of_arity(e, ULIFT_DOWN.get(), 2) {
        Some(crate::tactic_do::util::first_level(
            &crate::tactic_do::util::const_levels(get_app_fn(e)),
        ))
    } else {
        None
    }
}

/// `getSPredGoalHypsAndTarget.toAssertion lvl prop`.
fn to_assertion(lvl: &Level, prop: &Expr) -> Expr {
    if is_app_of_arity(prop, ULIFT_DOWN.get(), 2) {
        get_app_args(prop)[1].clone()
    } else {
        spred_mk_pure(lvl, &type_list_mk_nil(lvl), prop)
    }
}

/// `getSPredGoalHypsAndTarget type`: the hypotheses and the target of an `SPred` goal
/// (`(H ⊢ₛ T) args`, or `ULift.down (T args)` after `mframe`/`mleave`), as `SPred []`s.
pub fn get_spred_goal_hyps_and_target(
    m: &mut MetaM<'_>,
    ty: &Expr,
) -> MetaResult<Option<(Level, Expr, Expr)>> {
    let args = get_app_args(ty);
    if (is_app_of(ty, MGOAL_ENTAILS.get()) || is_app_of(ty, SPRED_ENTAILS.get())) && args.len() > 2
    {
        let lvl = crate::tactic_do::util::first_level(&crate::tactic_do::util::const_levels(
            get_app_fn(ty),
        ));
        let rest = &args[3.min(args.len())..];
        return Ok(Some((
            lvl,
            crate::tactic_do::util::beta(args[1].clone(), rest),
            crate::tactic_do::util::beta(args[2].clone(), rest),
        )));
    }
    let lctx = m.lctx().clone();
    let Some(decl) = crate::data::vocab::local_context::last_decl(&lctx)
        .get()
        .cloned()
    else {
        return Ok(None);
    };
    let decl_ty = match decl.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    };
    let hyps = consume_mdata(&decl_ty);
    let lvl = get_ulift_down_level(ty)
        .or_else(|| get_ulift_down_level(&hyps))
        .unwrap_or_else(Level::zero);
    let h = to_assertion(&lvl, &hyps);
    let t = to_assertion(&lvl, ty);
    Ok(Some((lvl, h, t)))
}

/// `e.getRevArg! i`.
fn get_rev_arg(e: &Expr, i: usize) -> Expr {
    let args = get_app_args(e);
    if i < args.len() {
        args[args.len() - 1 - i].clone()
    } else {
        calls::default_expr()
    }
}

/// `e.getArg! i`.
fn get_arg(e: &Expr, i: usize) -> Expr {
    get_app_args(e)
        .get(i)
        .cloned()
        .unwrap_or_else(calls::default_expr)
}

/// `classifyInvariantUse assertion inv`: whether `assertion` is a use `?inv.2.2…1 payload args`
/// of the invariant, and its parts.
pub fn classify_invariant_use(assertion: &Expr, inv: &MVarId) -> ClassifyInvariantUseResult {
    // Looking through metadata here is important because of the name hints the proof mode leaves
    // behind
    let assertion = consume_mdata(assertion);
    if !is_app_of(&assertion, PROD_FST.get()) {
        return ClassifyInvariantUseResult::not_an_invariant_use();
    }
    let inv_e = Expr::mvar(inv.clone());
    let mut head = get_arg(&assertion, 2); // indices 0 and 1 are type args
    let mut condition_idx = 0usize;
    while !calls::expr_eqv(&head, &inv_e) {
        if !is_app_of_arity(&head, PROD_SND.get(), 4) {
            return ClassifyInvariantUseResult::not_an_invariant_use();
        }
        condition_idx += 1;
        head = get_rev_arg(&head, 1);
    }
    let args = get_app_args(&assertion);
    if args.len() < 4 {
        return ClassifyInvariantUseResult::not_an_invariant_use();
    }
    let payload = args[3].clone();
    let state_args: Vec<Expr> = args[4..].to_vec();
    let Some(pm) = match_expr(&payload, PROD_MK.get(), 4) else {
        return ClassifyInvariantUseResult::unknown_invariant_use();
    };
    let (cursor, let_muts_tuple) = (pm[2].clone(), pm[3].clone());
    let Some(cm) = match_expr(&cursor, LIST_CURSOR_MK.get(), 5) else {
        return ClassifyInvariantUseResult::unknown_invariant_use();
    };
    let (pref, suff) = (cm[2].clone(), cm[3].clone());
    let mut acc = let_muts_tuple.clone();
    let mut let_muts = Vec::new();
    while is_app_of_arity(&acc, PROD_MK.get(), 4) {
        let_muts.push(get_arg(&acc, 2));
        acc = get_arg(&acc, 3);
    }
    let_muts.push(acc);
    ClassifyInvariantUseResult::success(InvariantUse::mk(
        Nat::small(condition_idx),
        pref,
        suff,
        LArray::from_vec(let_muts),
        let_muts_tuple,
        LArray::from_vec(state_args),
    ))
}

/// `hasEarlyReturn vcs inv letMutsTy`: `(ρ, σ)` when `letMutsTy` is `Option ρ × σ` and every VC
/// uses the `Option ρ` component with early-return semantics.
pub fn has_early_return(
    m: &mut MetaM<'_>,
    vcs: &[MVarId],
    inv: &MVarId,
    let_muts_ty: &Expr,
) -> MetaResult<Option<(Expr, Expr)>> {
    if !is_app_of(let_muts_ty, PROD.get()) || get_app_args(let_muts_ty).len() < 2 {
        return Ok(None);
    }
    let Some(om) = match_expr(&get_arg(let_muts_ty, 0), OPTION.get(), 1) else {
        return Ok(None);
    };
    let rho = om[0].clone();
    let sigma = get_arg(let_muts_ty, 1);
    for vc in vcs {
        let ty0 = crate::tactic::meta::tactic::util::get_type(m, vc)?;
        let ty = consume_mdata(&m.instantiate_mvars(ty0));
        let r = m.with_mvar_context(vc, |m| get_spred_goal_hyps_and_target(m, &ty))?;
        let Some((_, _, spred_target)) = r else {
            continue;
        };
        match classify_invariant_use(&spred_target, inv).view() {
            ClassifyInvariantUseResultView::NotAnInvariantUse => continue,
            ClassifyInvariantUseResultView::UnknownInvariantUse => return Ok(None),
            ClassifyInvariantUseResultView::Success { invariant_use } => {
                let first = invariant_use
                    .let_muts()
                    .get(0)
                    .cloned()
                    .unwrap_or_else(calls::default_expr);
                if !is_app_of(invariant_use.cursor_suffix(), LIST_NIL.get())
                    && !is_app_of(&first, OPTION_NONE.get())
                {
                    return Ok(None);
                }
            }
            _ => unreachable!(),
        }
    }
    Ok(Some((rho, sigma)))
}

/// `collectFVars` from a visited set: Lean's `CollectFVars.main` (the top-level expression is
/// not checked against or added to the visited set), each further subterm visited once.
struct CollectFVars {
    visited: std::collections::HashMap<u64, Vec<Expr>>,
    fvar_ids: Vec<lean_types::lean::expr::FVarId>,
}

impl CollectFVars {
    fn new() -> Self {
        CollectFVars {
            visited: std::collections::HashMap::new(),
            fvar_ids: Vec::new(),
        }
    }

    fn mark(&mut self, e: &Expr) -> bool {
        use lean_types::expr_data::ExprDataApi;
        let bucket = self.visited.entry(e.hash()).or_default();
        if bucket.iter().any(|x| calls::expr_eqv(x, e)) {
            return false;
        }
        bucket.push(e.clone());
        true
    }

    fn visit(&mut self, e: &Expr) {
        use lean_types::expr_data::ExprDataApi;
        if !e.has_fvar() || !self.mark(e) {
            return;
        }
        self.main(e);
    }

    fn main(&mut self, e: &Expr) {
        match e.view() {
            ExprView::Proj { r#struct, .. } => self.visit(r#struct),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                self.visit(binder_type);
                self.visit(body);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                self.visit(r#type);
                self.visit(value);
                self.visit(body);
            }
            ExprView::App { r#fn, arg } => {
                self.visit(r#fn);
                self.visit(arg);
            }
            ExprView::Mdata { expr, .. } => self.visit(expr),
            ExprView::Fvar { fvar_id } => self.fvar_ids.push(fvar_id.clone()),
            _ => {}
        }
    }
}

/// `e.fvarId!`.
fn fvar_id_of(e: &Expr) -> lean_types::lean::expr::FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => lean_types::lean::expr::FVarId::mk(Name::anonymous()),
    }
}

/// `dontRevert fvarId`: the closure applied.
fn call_dont_revert(f: &lean_obj::closure::Closure, id: &lean_types::lean::expr::FVarId) -> bool {
    f.apply1(lean_obj::Value::into_obj(id.clone())).unbox() == Some(1)
}

/// `collectFVarsToRevert e dontRevert`: the free variables of `e` and their forward
/// dependencies (and the free variables of those) that `dontRevert` keeps.
pub fn collect_fvars_to_revert(
    m: &mut MetaM<'_>,
    e: &Expr,
    dont_revert: &dyn Fn(&lean_types::lean::expr::FVarId) -> bool,
) -> MetaResult<Vec<Expr>> {
    let mut c = CollectFVars::new();
    c.main(e);
    let mut xs: Vec<Expr> = c
        .fvar_ids
        .iter()
        .filter(|id| !dont_revert(id))
        .map(|id| Expr::fvar(id.clone()))
        .collect();
    loop {
        let new = crate::meta::binding::exports::collect_forward_deps(
            m,
            LArray::from_vec(xs.clone()),
            false,
            true,
        )?;
        let new: Vec<Expr> = new
            .iter()
            .filter(|x| !dont_revert(&fvar_id_of(x)))
            .cloned()
            .collect();
        if new.len() == xs.len() {
            xs = new;
            break;
        }
        let mut types = Vec::with_capacity(new.len());
        for x in new.iter() {
            types.push(m.infer_type(x.clone())?);
        }
        // `{visitedExpr := .ofArray new}`, then `collectFVars` over the types.
        let mut c = CollectFVars::new();
        for x in new.iter() {
            c.mark(x);
        }
        for t in types.iter() {
            c.main(t);
        }
        let s: Vec<_> = c
            .fvar_ids
            .iter()
            .filter(|id| !dont_revert(id))
            .cloned()
            .collect();
        let s_empty = s.is_empty();
        xs = new;
        xs.extend(s.into_iter().map(Expr::fvar));
        if s_empty {
            break;
        }
    }
    Ok(xs)
}

/// `revertFVarsInTypeExcept e dontRevert`: `e` (an `SPred`) quantified over the free variables
/// `collectFVarsToRevert` names, after `MetavarContext.MkBinding.mkAuxMVarType`.
pub fn revert_fvars_in_type_except(
    m: &mut MetaM<'_>,
    e: &Expr,
    dont_revert: &dyn Fn(&lean_types::lean::expr::FVarId) -> bool,
) -> MetaResult<Expr> {
    use lean_types::lean::local_context::LocalDeclView;
    let xs = collect_fvars_to_revert(m, e, dont_revert)?;
    let lctx = m.lctx().clone();
    let ty = m.infer_type(e.clone())?;
    if match_expr(&ty, SPRED.get(), 1).is_none() {
        return Ok(e.clone());
    }
    let lvl = crate::tactic_do::util::first_level(&crate::tactic_do::util::const_levels(
        get_app_fn(&calls::cleanup_annotations(ty.clone())),
    ));
    let xs_arr = LArray::from_vec(xs.clone());
    let mut e = slean_leanobj::abstract_::abstract_(e, &xs_arr);
    for i in (0..xs.len()).rev() {
        let x = &xs[i];
        let decl = crate::data::vocab::local_context::get_fvar_bang(lctx.clone(), x);
        let ni = Nat::small(i);
        match decl.view() {
            LocalDeclView::Cdecl {
                user_name,
                r#type,
                bi,
                ..
            } => {
                let t = calls::head_beta(r#type.clone());
                let t = slean_leanobj::abstract_::abstract_range(&t, &ni, &xs_arr);
                let u = calls::get_level(m, t.clone())?;
                e = mk_app_n(
                    Expr::r#const(
                        SPRED_FORALL.get().clone(),
                        List::from_vec(vec![u, lvl.clone()]),
                    ),
                    &[
                        t.clone(),
                        type_list_mk_nil(&lvl),
                        Expr::lam(user_name.clone(), t, e, bi),
                    ],
                );
            }
            LocalDeclView::Ldecl {
                user_name,
                r#type,
                value,
                nondep,
                ..
            } => {
                if nondep {
                    let t = calls::head_beta(r#type.clone());
                    let t = slean_leanobj::abstract_::abstract_range(&t, &ni, &xs_arr);
                    let u = calls::get_level(m, t.clone())?;
                    e = mk_app_n(
                        Expr::r#const(
                            SPRED_FORALL.get().clone(),
                            List::from_vec(vec![u, lvl.clone()]),
                        ),
                        &[
                            t.clone(),
                            type_list_mk_nil(&lvl),
                            Expr::lam(
                                user_name.clone(),
                                t,
                                e,
                                lean_types::lean::expr::BinderInfo::Default,
                            ),
                        ],
                    );
                } else if slean_leanobj::loose_bvars::has_loose_bvar_at(&e, &Nat::small(0)) {
                    let t = calls::head_beta(r#type.clone());
                    let t = slean_leanobj::abstract_::abstract_range(&t, &ni, &xs_arr);
                    let v = slean_leanobj::abstract_::abstract_range(value, &ni, &xs_arr);
                    e = Expr::let_e(user_name.clone(), t, v, e, false);
                } else {
                    e = slean_leanobj::loose_bvars::lower(&e, &Nat::small(1), &Nat::small(1));
                }
            }
            _ => unreachable!(),
        }
    }
    Ok(e)
}

/// `collectInvariantHints vcs inv xs letMuts`: the success points of `inv`'s uses in `vcs` (the
/// `xs.prefix = []` and the `xs.suffix = []` cases) and its failure conditions.
pub fn collect_invariant_hints(
    m: &mut MetaM<'_>,
    vcs: &[MVarId],
    inv: &MVarId,
    xs: &Expr,
    let_muts: &Expr,
) -> MetaResult<Option<(SuccessPoint, SuccessPoint, FailureCondHints)>> {
    let lctx = m.lctx().clone();
    let mut prefix_point: Option<SuccessPoint> = None;
    let mut suffix_point: Option<SuccessPoint> = None;
    let mut failure_points: LArray<Expr> = LArray::new();
    let mut failure_default = ExceptCondsDefault::punit();
    let inv_e = Expr::mvar(inv.clone());
    'vcs: for vc in vcs {
        let vty = crate::tactic::meta::tactic::util::get_type(m, vc)?;
        let vty = m.instantiate_mvars(vty);
        let target = consume_mdata(&vty);
        let r = m.with_mvar_context(vc, |m| get_spred_goal_hyps_and_target(m, &target))?;
        if let Some((lvl, spred_hyps, spred_target)) = r {
            let mk_pure = |p: Expr| spred_mk_pure(&lvl, &type_list_mk_nil(&lvl), &p);
            if let ClassifyInvariantUseResultView::Success { invariant_use } =
                classify_invariant_use(&spred_target, inv).view()
            {
                if !invariant_use.condition_idx().is_zero() {
                    continue 'vcs;
                }
                if is_app_of(invariant_use.cursor_prefix(), LIST_NIL.get()) {
                    let xs_prefix = crate::meta::app_builder::exports::mk_projection(
                        m,
                        xs.clone(),
                        PREFIX.get().clone(),
                    )?;
                    let eq_nil = calls::mk_eq(m, xs_prefix, invariant_use.cursor_prefix().clone())?;
                    let eq_let_muts = mk_pure(calls::mk_eq(
                        m,
                        let_muts.clone(),
                        invariant_use.let_muts_tuple().clone(),
                    )?);
                    prefix_point =
                        Some(SuccessPoint::mk(lvl.clone(), mk_pure(eq_nil), eq_let_muts));
                }
            }
            if let ClassifyInvariantUseResultView::Success { invariant_use } =
                classify_invariant_use(&spred_hyps, inv).view()
            {
                if !invariant_use.condition_idx().is_zero() {
                    continue 'vcs;
                }
                let tuple = invariant_use.let_muts_tuple().clone();
                if is_app_of(invariant_use.cursor_suffix(), LIST_NIL.get())
                    && matches!(tuple.view(), ExprView::Fvar { .. })
                {
                    let xs_prefix = crate::meta::app_builder::exports::mk_projection(
                        m,
                        xs.clone(),
                        SUFFIX.get().clone(),
                    )?;
                    let eq_nil = calls::mk_eq(m, xs_prefix, invariant_use.cursor_suffix().clone())?;
                    let tuple_id = fvar_id_of(&tuple);
                    let dont_revert = |id: &lean_types::lean::expr::FVarId| {
                        crate::tactic_do::util::name_eq(id.name(), tuple_id.name())
                            || crate::data::vocab::local_context::contains(&lctx, id)
                    };
                    let eq_let_muts = m.with_mvar_context(vc, |m| {
                        revert_fvars_in_type_except(m, &spred_target, &dont_revert)
                    })?;
                    let eq_let_muts = crate::data::vocab::expr2::replace_fvar(
                        &eq_let_muts,
                        tuple.clone(),
                        let_muts,
                    );
                    suffix_point = Some(match suffix_point.take() {
                        Some(sp) => {
                            let p = spred_nil_mk_and(&lvl, sp.let_muts_pred(), &eq_let_muts);
                            sp.with_let_muts_pred(p)
                        }
                        None => SuccessPoint::mk(lvl.clone(), mk_pure(eq_nil), eq_let_muts),
                    });
                }
            }
        }
        if let Some((_ps, lhs, rhs)) = app3_q(&target, EXCEPT_CONDS_ENTAILS.get()) {
            if !(is_app_of_arity(&lhs, PROD_SND.get(), 3)
                && calls::expr_eqv(&get_arg(&lhs, 2), &inv_e))
            {
                continue 'vcs;
            }
            let mut conds = rhs;
            let mut points: Vec<Expr> = Vec::new();
            while is_app_of_arity(&conds, PROD_MK.get(), 4) {
                points.push(get_arg(&conds, 2));
                conds = get_arg(&conds, 3);
            }
            if points.len() > failure_points.len() {
                failure_points = LArray::from_vec(points);
                failure_default = if crate::tactic_do::util::is_const_of(&conds, PUNIT_UNIT.get()) {
                    ExceptCondsDefault::punit()
                } else if is_app_of_arity(&conds, EXCEPT_CONDS_FALSE.get(), 1) {
                    ExceptCondsDefault::r#false()
                } else if is_app_of_arity(&conds, EXCEPT_CONDS_TRUE.get(), 1) {
                    ExceptCondsDefault::r#true()
                } else {
                    ExceptCondsDefault::other(conds)
                };
            }
        }
    }
    let failure = FailureCondHints::mk(failure_points, failure_default);
    Ok(match (prefix_point, suffix_point) {
        (Some(p), Some(s)) => Some((p, s, failure)),
        _ => None,
    })
}

/// `SPredNil.mkAnd lvl lhs rhs`.
pub fn spred_nil_mk_and(lvl: &Level, lhs: &Expr, rhs: &Expr) -> Expr {
    mk_app_n(
        mk_const1(SPRED_AND.get(), lvl),
        &[type_list_mk_nil(lvl), lhs.clone(), rhs.clone()],
    )
}

/// `SPredNil.mkOr lvl lhs rhs`.
pub fn spred_nil_mk_or(lvl: &Level, lhs: &Expr, rhs: &Expr) -> Expr {
    mk_app_n(
        mk_const1(SPRED_OR.get(), lvl),
        &[type_list_mk_nil(lvl), lhs.clone(), rhs.clone()],
    )
}

/// `SuccessPoint.clause p`.
pub fn success_point_clause(p: &SuccessPoint) -> Expr {
    spred_nil_mk_and(p.lvl(), p.cursor_pred(), p.let_muts_pred())
}

/// `duplicateMVar m`: a fresh metavariable with `m`'s declaration.
pub fn duplicate_mvar(m: &mut MetaM<'_>, mv: &MVarId) -> MetaResult<MVarId> {
    let d = m.get_mvar_decl(mv)?;
    let e = crate::meta::meta_basic::exports::mk_fresh_expr_mvar_at(
        m,
        d.lctx().clone(),
        d.local_instances().clone(),
        d.r#type().clone(),
        lean_types::lean::metavar_context::MetavarKind::from_repr(d.kind() as u8),
        d.user_name().clone(),
        d.num_scope_args().clone(),
    )?;
    Ok(crate::tactic_do::util::mvar_id_bang(&e))
}

/// `eraseQuoteMacroScopesFromSyntax stx`: the macro scopes quote expansion introduced erased
/// (an identifier whose raw value contains `@` keeps them).
pub fn erase_quote_macro_scopes_from_syntax(stx: &Syntax) -> Syntax {
    match stx.view() {
        SyntaxView::Ident {
            info,
            raw_val,
            val,
            preresolved,
        } => {
            if substring_contains(raw_val, '@') {
                stx.clone()
            } else {
                Syntax::ident(
                    info.clone(),
                    raw_val.clone(),
                    slean_init::core_data::init::prelude::name_erase_macro_scopes(val),
                    preresolved.clone(),
                )
            }
        }
        SyntaxView::Node { info, kind, args } => Syntax::node(
            info.clone(),
            kind.clone(),
            LArray::from_vec(
                args.iter()
                    .map(erase_quote_macro_scopes_from_syntax)
                    .collect(),
            ),
        ),
        SyntaxView::Atom { info, val } => Syntax::atom(info.clone(), val.clone()),
        SyntaxView::Missing => Syntax::missing(),
        _ => unreachable!(),
    }
}

/// `s.contains c` for a raw substring: whether `c` occurs between its two positions.
fn substring_contains(s: &lean_types::init::prelude::SubstringRaw, c: char) -> bool {
    let v = s.view();
    let (b, e) = (
        v.start_pos.byte_idx().to_u64(),
        v.stop_pos.byte_idx().to_u64(),
    );
    let text = v.str.as_str();
    match (b, e) {
        (Some(b), Some(e)) if b < e => text
            .get(b as usize..(e as usize).min(text.len()))
            .is_some_and(|t| t.contains(c)),
        _ => false,
    }
}

/// `tryHoistPure e`: an `SPred` built from pure assertions with `∧`, `∨`, `∀` and `let` turned
/// into one pure assertion.
pub fn try_hoist_pure(e: &Expr) -> Expr {
    match try_hoist_pure_go(e) {
        None => e.clone(),
        Some((lvl, e)) => spred_mk_pure(&lvl, &type_list_mk_nil(&lvl), &e),
    }
}

/// `tryHoistPure.go e`.
fn try_hoist_pure_go(e: &Expr) -> Option<(Level, Expr)> {
    if is_app_of_arity(e, SPRED_PURE.get(), 2) {
        return Some((
            crate::tactic_do::util::first_level(&crate::tactic_do::util::const_levels(get_app_fn(
                e,
            ))),
            get_arg(e, 1),
        ));
    }
    if let Some((_, lhs, rhs)) = app3_q(e, SPRED_AND.get()) {
        let (_, lhs) = try_hoist_pure_go(&lhs)?;
        let (lvl, rhs) = try_hoist_pure_go(&rhs)?;
        return Some((
            lvl,
            mk_app_n(crate::tactic_do::util::mk_const0(AND.get()), &[lhs, rhs]),
        ));
    }
    if let Some((_, lhs, rhs)) = app3_q(e, SPRED_OR.get()) {
        let (_, lhs) = try_hoist_pure_go(&lhs)?;
        let (lvl, rhs) = try_hoist_pure_go(&rhs)?;
        return Some((
            lvl,
            mk_app_n(crate::tactic_do::util::mk_const0(OR.get()), &[lhs, rhs]),
        ));
    }
    if let Some((_, _, f)) = app3_q(e, SPRED_FORALL.get())
        && let ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } = f.view()
    {
        let (lvl, body) = try_hoist_pure_go(body)?;
        return Some((
            lvl,
            Expr::forall_e(binder_name.clone(), binder_type.clone(), body, binder_info),
        ));
    }
    if let ExprView::LetE {
        decl_name,
        r#type,
        value,
        body,
        nondep,
    } = e.view()
    {
        let (lvl, body) = try_hoist_pure_go(body)?;
        return Some((
            lvl,
            Expr::let_e(
                decl_name.clone(),
                r#type.clone(),
                value.clone(),
                body,
                nondep,
            ),
        ));
    }
    None
}

tactic_do_name! {
    KIND_TERM_POST = "Std.Do.termPost⟨_,,⟩",
    KIND_NULL_SI = "null",
    KIND_BY_TACTIC = "Lean.Parser.Term.byTactic",
    KIND_TACTIC_SEQ_SI = "Lean.Parser.Tactic.tacticSeq",
    KIND_TACTIC_SEQ1_INDENTED_SI = "Lean.Parser.Tactic.tacticSeq1Indented",
    KIND_EXACT_SI = "Lean.Parser.Tactic.exact",
    KIND_ANONYMOUS_CTOR = "Lean.Parser.Term.anonymousCtor",
    NAME_EXCEPT_CONDS_FALSE = "ExceptConds.false",
    NAME_EXCEPT_CONDS_TRUE = "ExceptConds.true",
    NAME_STD_EXCEPT_CONDS_FALSE = "Std.Do.ExceptConds.false",
    NAME_STD_EXCEPT_CONDS_TRUE = "Std.Do.ExceptConds.true",
}

/// The quotation context of `MetaM`: the source info of `getRef` and an identifier `n` (written
/// `raw`) with the current macro scope and the global preresolutions `pre`.
struct Quot {
    info: lean_types::init::prelude::SourceInfo,
    core_ctx: lean_types::lean::core_m::Context,
}

impl Quot {
    fn new(m: &MetaM<'_>) -> Quot {
        use lean_types::lean::core_m::ContextApi as CoreContextApi;
        let core_ctx = m.inner().ctx().clone();
        let info =
            slean_init::core_data::init::prelude::source_info_from_ref(core_ctx.r#ref(), false);
        Quot { info, core_ctx }
    }
    fn atom(&self, v: &str) -> Syntax {
        Syntax::atom(self.info.clone(), lean_obj::LString::new(v))
    }
    fn node(&self, k: &Name, args: Vec<Syntax>) -> Syntax {
        Syntax::node(self.info.clone(), k.clone(), LArray::from_vec(args))
    }
    fn ident(&self, raw: &str, n: &Name, pre: &[Name]) -> Syntax {
        use lean_types::init::prelude::{Preresolved, PreresolvedApi};
        use lean_types::lean::core_m::ColdApi as CoreColdApi;
        let pre: Vec<Preresolved> = pre
            .iter()
            .map(|d| Preresolved::decl(d.clone(), List::nil()))
            .collect();
        Syntax::ident(
            self.info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                lean_obj::LString::new(raw),
            ),
            slean_init::core_data::init::prelude::add_macro_scope(
                self.core_ctx.to_cold().quot_context().clone(),
                n.clone(),
                self.core_ctx.to_cold().curr_macro_scope().clone(),
            ),
            List::from_vec(pre),
        )
    }
}

/// `postCondWithMultipleConditions handlers default`: `post⟨$handlers,*⟩` for a `PUnit.unit`
/// default, otherwise `by exact ⟨$handlers,*, $default⟩` (`ExceptConds.false`/`ExceptConds.true`
/// or the delaborated condition).
pub fn post_cond_with_multiple_conditions(
    m: &mut MetaM<'_>,
    handlers: &[Syntax],
    default: &lean_types::lean::elab::tactic::r#do::vc_gen::suggest_invariant::ExceptCondsDefault,
) -> MetaResult<Syntax> {
    use lean_types::lean::elab::tactic::r#do::vc_gen::suggest_invariant::ExceptCondsDefaultView;
    let elems = slean_init::core_data::init::meta::defs::sep_array_of_elems(
        lean_obj::LString::new(","),
        &LArray::from_vec(handlers.to_vec()),
    );
    // `SepArray` is a structure of one field (`elemsAndSeps : Array Syntax`), the array itself.
    let elems: LArray<Syntax> = lean_obj::Value::from_obj(lean_obj::Value::into_obj(elems));
    let elems: Vec<Syntax> = elems.iter().cloned().collect();
    let by_exact = |m: &mut MetaM<'_>, last: Syntax| -> Syntax {
        let q = Quot::new(m);
        let mut args = elems.clone();
        args.push(q.atom(","));
        args.push(last);
        let ctor = q.node(
            KIND_ANONYMOUS_CTOR.get(),
            vec![q.atom("⟨"), q.node(KIND_NULL_SI.get(), args), q.atom("⟩")],
        );
        let exact = q.node(KIND_EXACT_SI.get(), vec![q.atom("exact"), ctor]);
        let seq = q.node(KIND_NULL_SI.get(), vec![exact]);
        let seq = q.node(KIND_TACTIC_SEQ1_INDENTED_SI.get(), vec![seq]);
        let seq = q.node(KIND_TACTIC_SEQ_SI.get(), vec![seq]);
        q.node(KIND_BY_TACTIC.get(), vec![q.atom("by"), seq])
    };
    Ok(match default.view() {
        ExceptCondsDefaultView::Punit => {
            let q = Quot::new(m);
            q.node(
                KIND_TERM_POST.get(),
                vec![
                    q.atom("post⟨"),
                    q.node(KIND_NULL_SI.get(), elems.clone()),
                    q.atom("⟩"),
                ],
            )
        }
        ExceptCondsDefaultView::False => {
            let q = Quot::new(m);
            let id = q.ident(
                "ExceptConds.false",
                NAME_EXCEPT_CONDS_FALSE.get(),
                &[NAME_STD_EXCEPT_CONDS_FALSE.get().clone()],
            );
            by_exact(m, id)
        }
        ExceptCondsDefaultView::True => {
            let q = Quot::new(m);
            let id = q.ident(
                "ExceptConds.true",
                NAME_EXCEPT_CONDS_TRUE.get(),
                &[NAME_STD_EXCEPT_CONDS_TRUE.get().clone()],
            );
            by_exact(m, id)
        }
        ExceptCondsDefaultView::Other { e } => {
            let t = delab(m, e.clone())?;
            by_exact(m, t)
        }
        _ => unreachable!(),
    })
}

/// `Lean.PrettyPrinter.delab e` (no per-position options).
fn delab(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Syntax> {
    let t = crate::pp::delab_basic::entries7::delab_at_meta(
        m,
        e,
        lean_obj::Value::from_obj(lean_obj::Obj::boxed(1)),
    )?;
    Ok(t.raw().clone())
}

tactic_do_name! {
    KIND_MLEAVE = "Lean.Parser.Tactic.mleave",
    KIND_APP_SI = "Lean.Parser.Term.app",
    KIND_NAMED_ARGUMENT = "Lean.Parser.Term.namedArgument",
    KIND_FUN_SI = "Lean.Parser.Term.fun",
    KIND_BASIC_FUN_SI = "Lean.Parser.Term.basicFun",
    KIND_HOLE_SI = "Lean.Parser.Term.hole",
    KIND_GROUP_SI = "group",
    KIND_DOWN_ARROW_Q = "Std.Do.term_⇓?_=>_",
    KIND_DOWN_ARROW = "Std.Do.term_⇓_=>_",
    NAME_STD_DO_INVARIANT = "Std.Do.Invariant",
    NAME_LIST_CURSOR = "List.Cursor",
    NAME_PROD_MK_SI = "Prod.mk",
    NAME_REDUCE_CTOR_EQ = "reduceCtorEq",
    NAME_INVARIANT_WITH_EARLY_RETURN = "Invariant.withEarlyReturnNewDo",
    NAME_STD_INVARIANT_WITH_EARLY_RETURN = "Std.Do.Invariant.withEarlyReturnNewDo",
    NAME_ON_RETURN = "onReturn",
    NAME_ON_CONTINUE = "onContinue",
    NAME_ON_EXCEPT = "onExcept",
    NAME_XS_SI = "xs",
    NAME_R_SI = "r",
    NAME_LET_MUTS_SI = "letMuts",
}

impl Quot {
    /// `$id := $t` as a named argument `($id := $t)`.
    fn named_arg(&self, raw: &str, n: &Name, t: Syntax) -> Syntax {
        self.node(
            KIND_NAMED_ARGUMENT.get(),
            vec![
                self.atom("("),
                self.ident(raw, n, &[]),
                self.atom(":="),
                t,
                self.atom(")"),
            ],
        )
    }
    /// `fun $binders* => $body`.
    fn fun(&self, binders: Vec<Syntax>, body: Syntax) -> Syntax {
        let basic = self.node(
            KIND_BASIC_FUN_SI.get(),
            vec![
                self.node(KIND_NULL_SI.get(), binders),
                self.node(KIND_NULL_SI.get(), vec![]),
                self.atom("=>"),
                body,
            ],
        );
        self.node(KIND_FUN_SI.get(), vec![self.atom("fun"), basic])
    }
    /// `$f $args*`.
    fn app(&self, f: Syntax, args: Vec<Syntax>) -> Syntax {
        self.node(
            KIND_APP_SI.get(),
            vec![f, self.node(KIND_NULL_SI.get(), args)],
        )
    }
    fn hole(&self) -> Syntax {
        self.node(KIND_HOLE_SI.get(), vec![self.atom("_")])
    }
    fn xs(&self) -> Syntax {
        self.ident("xs", NAME_XS_SI.get(), &[])
    }
    fn r(&self) -> Syntax {
        self.ident("r", NAME_R_SI.get(), &[])
    }
    fn let_muts(&self) -> Syntax {
        self.ident("letMuts", NAME_LET_MUTS_SI.get(), &[])
    }
    /// `⟨xs, letMuts⟩`.
    fn xs_let_muts(&self) -> Syntax {
        self.node(
            KIND_ANONYMOUS_CTOR.get(),
            vec![
                self.atom("⟨"),
                self.node(
                    KIND_NULL_SI.get(),
                    vec![self.xs(), self.atom(","), self.let_muts()],
                ),
                self.atom("⟩"),
            ],
        )
    }
    /// `⇓ ⟨xs, letMuts⟩ => $body` (`⇓? …` with `maybe`).
    fn down_arrow(&self, maybe: bool, body: Syntax) -> Syntax {
        let (kind, tk) = if maybe {
            (KIND_DOWN_ARROW_Q.get(), "⇓?")
        } else {
            (KIND_DOWN_ARROW.get(), "⇓")
        };
        self.node(
            kind,
            vec![
                self.node(KIND_GROUP_SI.get(), vec![]),
                self.atom(tk),
                self.node(KIND_NULL_SI.get(), vec![self.xs_let_muts()]),
                self.atom("=>"),
                body,
            ],
        )
    }
    /// `Invariant.withEarlyReturnNewDo $args*`.
    fn with_early_return(&self, args: Vec<Syntax>) -> Syntax {
        let f = self.ident(
            "Invariant.withEarlyReturnNewDo",
            NAME_INVARIANT_WITH_EARLY_RETURN.get(),
            &[],
        );
        // The quotation resolved the name to the declaration and the namespace of that name.
        let f = {
            use lean_types::init::prelude::{Preresolved, PreresolvedApi, SyntaxView};
            match f.view() {
                SyntaxView::Ident {
                    info, raw_val, val, ..
                } => Syntax::ident(
                    info.clone(),
                    raw_val.clone(),
                    val.clone(),
                    List::from_vec(vec![
                        Preresolved::decl(
                            NAME_STD_INVARIANT_WITH_EARLY_RETURN.get().clone(),
                            List::nil(),
                        ),
                        Preresolved::namespace(NAME_STD_INVARIANT_WITH_EARLY_RETURN.get().clone()),
                    ]),
                ),
                _ => f,
            }
        };
        self.app(f, args)
    }
}

/// `suggestInvariant vcs inv`: an initial assignment for the invariant `inv` suggested from its
/// uses in `vcs` (after `mleave`), as syntax for the user (`⇓ ⟨xs, letMuts⟩ => …`, the long
/// postcondition forms, or `Invariant.withEarlyReturnNewDo …` on early return), quotation macro
/// scopes erased.
pub fn suggest_invariant(
    t: &mut lean_types::monad::TacticM<'_>,
    vcs: &[MVarId],
    inv: &MVarId,
) -> crate::tactic::runtime::TacticResult<Syntax> {
    use crate::m;
    use crate::tactic::runtime::TacticOps;
    use lean_types::lean::elab::tactic::r#do::vc_gen::suggest_invariant::{
        ExceptCondsDefaultView, FailureCondHintsApi, SuccessPointApi,
    };
    let m = t.inner_mut().inner_mut();
    let inv_ty = crate::tactic::meta::tactic::util::get_type(m, inv)?;
    let inv_ty = m.instantiate_mvars(inv_ty);
    let Some(args) = match_expr(&inv_ty, NAME_STD_DO_INVARIANT.get(), 4) else {
        return crate::tactic::meta::tactic::util::throw_error(
            m,
            m!("Expected invariant type, got ", inv_ty),
        );
    };
    let head = crate::tactic_do::util::get_app_fn(&crate::data::vocab::expr2::cleanup_annotations(
        inv_ty.clone(),
    ))
    .clone();
    let us: Vec<Level> = match head.view() {
        ExprView::Const { us, .. } => us.iter().take(1).cloned().collect(),
        _ => Vec::new(),
    };
    let (alpha, l, let_muts_ty) = (args[0].clone(), args[1].clone(), args[2].clone());
    let mut vcs2: Vec<MVarId> = Vec::new();
    for vc in vcs {
        let r = t.try_catch_restore(
            |t| {
                let q = Quot::new(t.inner().inner());
                let tac = q.node(KIND_MLEAVE.get(), vec![q.atom("mleave")]);
                let dup = duplicate_mvar(t.inner_mut().inner_mut(), vc)?;
                let gs = crate::tactic::elab::tactic::basic::exports::eval_tactic_at(t, tac, dup)?;
                Ok(gs.iter().cloned().collect::<Vec<MVarId>>())
            },
            |_t, _e| Ok(vec![vc.clone()]),
        )?;
        vcs2.extend(r);
    }
    let vcs = vcs2;
    let m = t.inner_mut().inner_mut();
    m.with_mvar_context(inv, |m| {
        let cursor_ty = crate::data::vocab::expr::mk_app_b(
            crate::data::vocab::expr::mk_const(NAME_LIST_CURSOR.get().clone(), List::from_vec(us.clone())),
            alpha.clone(),
            l.clone(),
        );
        let bi = lean_types::lean::expr::BinderInfo::Default;
        let suggestion = m.with_local_decl(NAME_XS_SI.get().clone(), bi, cursor_ty.clone(), |m, xs| {
            m.with_local_decl(NAME_LET_MUTS_SI.get().clone(), bi, let_muts_ty.clone(), |m, let_muts| {
                let Some((prefix, suffix, failure)) = collect_invariant_hints(m, &vcs, inv, &xs, &let_muts)? else {
                    return Ok(None);
                };
                let pred = spred_nil_mk_or(prefix.lvl(), &success_point_clause(&prefix), &success_point_clause(&suffix));
                let success = crate::meta::imports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(vec![xs.clone(), let_muts.clone()]),
                    try_hoist_pure(&pred),
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )?;
                let on_return = crate::meta::imports::mk_lambda_fvars(
                    m,
                    &LArray::from_vec(vec![let_muts.clone()]),
                    try_hoist_pure(suffix.let_muts_pred()),
                    false,
                    true,
                    false,
                    true,
                    lean_types::lean::expr::BinderInfo::Implicit,
                )?;
                Ok(Some((success, on_return, failure)))
            })
        })?;
        let stx = if let Some((rho, sigma)) = has_early_return(m, &vcs, inv, &let_muts_ty)? {
            if let Some((success, on_return, failure)) = suggestion {
                let (on_continue_stx, on_return_stx) = m.with_local_decl(NAME_XS_SI.get().clone(), bi, cursor_ty.clone(), |m, xs| {
                    m.with_local_decl(NAME_R_SI.get().clone(), bi, rho.clone(), |m, r| {
                        m.with_local_decl(NAME_LET_MUTS_SI.get().clone(), bi, sigma.clone(), |m, let_muts| {
                            let none = crate::meta::app_builder::mk_none(m, rho.clone())?;
                            let p1 = crate::meta::app_builder::mk_app_m(m, NAME_PROD_MK_SI.get(), &[none, let_muts.clone()])?;
                            let on_continue = crate::tactic_do::util::beta(success.clone(), &[xs.clone(), p1]);
                            let some = crate::meta::app_builder::mk_some(m, rho.clone(), r.clone())?;
                            let p2 = crate::meta::app_builder::mk_app_m(m, NAME_PROD_MK_SI.get(), &[some, let_muts.clone()])?;
                            let on_return = crate::tactic_do::util::beta(on_return.clone(), &[p2]);
                            let simp_thms = crate::simp::attr::exports::get_simp_theorems(m.inner_mut())?;
                            let congr = crate::simp::simp_congr_theorems::exports::get_simp_congr_theorems_core(m.inner_mut())?;
                            let ctx = crate::simp::types::exports::mk_context(
                                m,
                                slean_init::lean_globals::init::meta_types::INST_INHABITED_CONFIG_DEFAULT.get().clone(),
                                LArray::from_vec(vec![simp_thms]),
                                congr,
                                crate::lean_globals::lean::data::options::EMPTY.get().clone(),
                            )?;
                            let simprocs = crate::simp::simproc::simprocs_array_add(
                                m.inner_mut(),
                                LArray::new(),
                                NAME_REDUCE_CTOR_EQ.get().clone(),
                                false,
                            )?;
                            let stats = crate::lean_globals::lean::meta::tactic::simp::types::INST_INHABITED_STATS_DEFAULT.get().clone();
                            let r1 = crate::simp::main::exports::meta_simp(m, on_continue, ctx.clone(), simprocs.clone(), lean_types::Option::none(), &stats)?;
                            let r2 = crate::simp::main::exports::meta_simp(m, on_return, ctx, simprocs, lean_types::Option::none(), &stats)?;
                            use lean_types::lean::meta::tactic::simp::types::ResultApi as SimpResultApi;
                            use lean_types::ProdApi;
                            let a = delab(m, r1.fst().expr().clone())?;
                            let b = delab(m, r2.fst().expr().clone())?;
                            Ok((a, b))
                        })
                    })
                })?;
                if failure.points().is_empty() {
                    let q = Quot::new(m);
                    let on_cont_body = match failure.default().view() {
                        ExceptCondsDefaultView::False | ExceptCondsDefaultView::Punit => on_continue_stx,
                        ExceptCondsDefaultView::True => q.app(
                            on_continue_stx,
                            vec![q.named_arg(
                                "onExcept",
                                NAME_ON_EXCEPT.get(),
                                q.ident("ExceptConds.true", NAME_EXCEPT_CONDS_TRUE.get(), &[NAME_STD_EXCEPT_CONDS_TRUE.get().clone()]),
                            )],
                        ),
                        ExceptCondsDefaultView::Other { e } => {
                            let e = delab(m, e.clone())?;
                            let q = Quot::new(m);
                            q.app(on_continue_stx, vec![q.named_arg("onExcept", NAME_ON_EXCEPT.get(), e)])
                        }
                        _ => unreachable!(),
                    };
                    let q = Quot::new(m);
                    q.with_early_return(vec![
                        q.named_arg("onReturn", NAME_ON_RETURN.get(), q.fun(vec![q.r(), q.let_muts()], on_return_stx)),
                        q.named_arg("onContinue", NAME_ON_CONTINUE.get(), q.fun(vec![q.xs(), q.let_muts()], on_cont_body)),
                    ])
                } else {
                    let mut terms = Vec::new();
                    for p in failure.points().iter() {
                        terms.push(delab(m, p.clone())?);
                    }
                    let on_except = post_cond_with_multiple_conditions(m, &terms, failure.default())?;
                    let q = Quot::new(m);
                    q.with_early_return(vec![
                        q.named_arg("onReturn", NAME_ON_RETURN.get(), q.fun(vec![q.r(), q.let_muts()], on_return_stx)),
                        q.named_arg("onContinue", NAME_ON_CONTINUE.get(), q.fun(vec![q.xs(), q.let_muts()], on_continue_stx)),
                        q.named_arg("onExcept", NAME_ON_EXCEPT.get(), on_except),
                    ])
                }
            } else {
                let q = Quot::new(m);
                q.with_early_return(vec![
                    q.named_arg("onReturn", NAME_ON_RETURN.get(), q.fun(vec![q.r(), q.let_muts()], q.hole())),
                    q.named_arg("onContinue", NAME_ON_CONTINUE.get(), q.fun(vec![q.xs(), q.let_muts()], q.hole())),
                ])
            }
        } else if let Some((success, _, failure)) = suggestion {
            m.with_local_decl(NAME_XS_SI.get().clone(), bi, cursor_ty.clone(), |m, xs| {
                m.with_local_decl(NAME_LET_MUTS_SI.get().clone(), bi, let_muts_ty.clone(), |m, let_muts| {
                    let body = delab(m, crate::tactic_do::util::beta(success.clone(), &[xs.clone(), let_muts.clone()]))?;
                    let is_other = matches!(failure.default().view(), ExceptCondsDefaultView::Other { .. });
                    if failure.points().is_empty() && !is_other {
                        let q = Quot::new(m);
                        let maybe = matches!(failure.default().view(), ExceptCondsDefaultView::True);
                        Ok(q.down_arrow(maybe, body))
                    } else {
                        let q = Quot::new(m);
                        let mut terms = vec![q.fun(vec![q.xs_let_muts()], body)];
                        for p in failure.points().iter() {
                            terms.push(delab(m, p.clone())?);
                        }
                        post_cond_with_multiple_conditions(m, &terms, failure.default())
                    }
                })
            })?
        } else {
            let q = Quot::new(m);
            q.down_arrow(false, q.hole())
        };
        Ok(erase_quote_macro_scopes_from_syntax(&stx))
    })
}

/// The generated entries' signatures (their `#[lean_export]` attributes).
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Elab.Tactic.Do.suggestInvariant", boxed)]
    pub fn suggest_invariant(
        t: &mut lean_types::monad::TacticM<'_>,
        vcs: &LArray<MVarId>,
        inv: MVarId,
    ) -> crate::tactic::runtime::TacticResult<TSyntax> {
        crate::tactic_do::util::init();
        let vcs: Vec<MVarId> = vcs.iter().cloned().collect();
        super::suggest_invariant(t, &vcs, &inv).map(TSyntax::mk)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.suggestInvariant.postCondWithMultipleConditions",
        boxed
    )]
    pub fn post_cond_with_multiple_conditions(
        m: &mut MetaM<'_>,
        handlers: &LArray<TSyntax>,
        default: lean_types::lean::elab::tactic::r#do::vc_gen::suggest_invariant::ExceptCondsDefault,
    ) -> MetaResult<TSyntax> {
        crate::tactic_do::util::init();
        let hs: Vec<Syntax> = handlers.iter().map(|h| h.raw().clone()).collect();
        super::post_cond_with_multiple_conditions(m, &hs, &default).map(TSyntax::mk)
    }
    use lean_types::{Option as LOption, Prod};

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.getSPredGoalHypsAndTarget.getULiftDownLevel",
        boxed
    )]
    pub fn get_ulift_down_level(e: &Expr) -> LOption<Level> {
        LOption::from_option(super::get_ulift_down_level(e))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.getSPredGoalHypsAndTarget.toAssertion"
    )]
    pub fn to_assertion(lvl: Level, prop: Expr) -> Expr {
        super::to_assertion(&lvl, &prop)
    }

    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.getSPredGoalHypsAndTarget", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn get_spred_goal_hyps_and_target(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<LOption<Prod<Level, Prod<Expr, Expr>>>> {
        Ok(LOption::from_option(
            super::get_spred_goal_hyps_and_target(m, &ty)?
                .map(|(l, h, t)| Prod::new(l, Prod::new(h, t))),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.classifyInvariantUse",
        boxed
    )]
    pub fn classify_invariant_use(assertion: &Expr, inv: MVarId) -> ClassifyInvariantUseResult {
        super::classify_invariant_use(assertion, &inv)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.hasEarlyReturn",
        boxed
    )]
    pub fn has_early_return(
        m: &mut MetaM<'_>,
        vcs: &LArray<MVarId>,
        inv: MVarId,
        let_muts_ty: &Expr,
    ) -> MetaResult<LOption<Prod<Expr, Expr>>> {
        let vcs: Vec<MVarId> = vcs.iter().cloned().collect();
        Ok(LOption::from_option(
            super::has_early_return(m, &vcs, &inv, let_muts_ty)?.map(|(a, b)| Prod::new(a, b)),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.SPredNil.mkAnd"
    )]
    pub fn spred_nil_mk_and(lvl: Level, lhs: Expr, rhs: Expr) -> Expr {
        super::spred_nil_mk_and(&lvl, &lhs, &rhs)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.SPredNil.mkOr"
    )]
    pub fn spred_nil_mk_or(lvl: Level, lhs: Expr, rhs: Expr) -> Expr {
        super::spred_nil_mk_or(&lvl, &lhs, &rhs)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.SuccessPoint.clause"
    )]
    pub fn success_point_clause(p: SuccessPoint) -> Expr {
        super::success_point_clause(&p)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.duplicateMVar",
        boxed
    )]
    pub fn duplicate_mvar(m: &mut MetaM<'_>, mv: MVarId) -> MetaResult<MVarId> {
        super::duplicate_mvar(m, &mv)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.eraseQuoteMacroScopesFromSyntax"
    )]
    pub fn erase_quote_macro_scopes_from_syntax(stx: Syntax) -> Syntax {
        super::erase_quote_macro_scopes_from_syntax(&stx)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.eraseQuoteMacroScopesFromTSyntax",
        boxed,
        red_arg(x1)
    )]
    pub fn erase_quote_macro_scopes_from_tsyntax(
        _ks: &lean_types::List<Name>,
        stx: TSyntax,
    ) -> TSyntax {
        TSyntax::mk(super::erase_quote_macro_scopes_from_syntax(stx.raw()))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.collectFVarsToRevert",
        boxed
    )]
    pub fn collect_fvars_to_revert(
        m: &mut MetaM<'_>,
        e: Expr,
        dont_revert: lean_obj::Obj,
    ) -> MetaResult<LArray<Expr>> {
        let f = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(dont_revert);
        let pred = |id: &lean_types::lean::expr::FVarId| call_dont_revert(&f, id);
        Ok(LArray::from_vec(super::collect_fvars_to_revert(
            m, &e, &pred,
        )?))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.revertFVarsInTypeExcept",
        boxed
    )]
    pub fn revert_fvars_in_type_except(
        m: &mut MetaM<'_>,
        e: Expr,
        dont_revert: lean_obj::Obj,
    ) -> MetaResult<Expr> {
        let f = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(dont_revert);
        let pred = |id: &lean_types::lean::expr::FVarId| call_dont_revert(&f, id);
        super::revert_fvars_in_type_except(m, &e, &pred)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.collectInvariantHints",
        boxed
    )]
    pub fn collect_invariant_hints(
        m: &mut MetaM<'_>,
        vcs: &LArray<MVarId>,
        inv: MVarId,
        xs: Expr,
        let_muts: Expr,
    ) -> MetaResult<LOption<Prod<SuccessPoint, Prod<SuccessPoint, FailureCondHints>>>> {
        crate::tactic_do::util::init();
        let vcs: Vec<MVarId> = vcs.iter().cloned().collect();
        Ok(LOption::from_option(
            super::collect_invariant_hints(m, &vcs, &inv, &xs, &let_muts)?
                .map(|(a, b, c)| Prod::new(a, Prod::new(b, c))),
        ))
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.tryHoistPure"
    )]
    pub fn try_hoist_pure(e: Expr) -> Expr {
        super::try_hoist_pure(&e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Do.VCGen.SuggestInvariant.0.Lean.Elab.Tactic.Do.tryHoistPure.go"
    )]
    pub fn try_hoist_pure_go(e: Expr) -> LOption<Prod<Level, Expr>> {
        LOption::from_option(super::try_hoist_pure_go(&e).map(|(l, e)| Prod::new(l, e)))
    }

    #[allow(dead_code)]
    fn _unused(_: Name, _: List<Expr>) {}
}
