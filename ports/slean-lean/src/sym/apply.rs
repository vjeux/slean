//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Apply.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): backward rules (`BackwardRule.apply`: a theorem unified with the
//! goal by its pattern, the uncovered arguments becoming new goals).
//!
//! Rules are built from a declaration or a proof (`mkBackwardRuleFrom*`). Safe code over
//! lean-types handles; its C entries are generated (by its `#[lean_export]` attributes).

use crate::sym::pattern::pattern_unify_q;
use crate::sym::sym_m::lean_panic;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView, FVarId, MVarId};
use lean_types::lean::meta::sym::apply::{ApplyResult, ApplyResultView, BackwardRule};
use lean_types::lean::meta::sym::pattern::{MatchUnifyResult, Pattern};
use lean_types::monad::SymM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

crate::name! {
    AUX_PREFIX = "_sym_pre",
}

/// `markMatchedVars pattern e offset found` (Lean v4.38 `Sym/Apply.lean`): marks pattern argument
/// positions actually examined by matching (skipping proof arguments under binders so proof
/// variables that may remain unassigned still become potential subgoals).
fn mark_matched_vars(pattern: &Pattern, e: &Expr, offset: usize, found: &mut [bool]) {
    if !crate::data::vocab::expr::has_loose_bvars(e) {
        return;
    }
    match e.view() {
        ExprView::Bvar { de_bruijn_index } => {
            if let Some(idx) = de_bruijn_index.to_u64().map(|v| v as usize)
                && idx >= offset
            {
                let rel = idx - offset;
                if rel < found.len() {
                    let pos = found.len() - rel - 1;
                    found[pos] = true;
                }
            }
        }
        ExprView::App { .. } => {
            let f = crate::data::vocab::expr::get_app_fn(e);
            let args = crate::data::vocab::expr::get_app_args(e.clone());
            let info_q = match f.view() {
                ExprView::Const { decl_name, .. } => {
                    let mut cur = pattern.fn_infos().clone();
                    let mut hit = None;
                    loop {
                        match cur.view() {
                            lean_types::lean::data::assoc_list::AssocListView::Nil => break,
                            lean_types::lean::data::assoc_list::AssocListView::Cons {
                                key,
                                value,
                                tail,
                            } => {
                                if key == decl_name {
                                    hit = Some(value.clone());
                                    break;
                                }
                                cur = tail.clone();
                            }
                            _ => break,
                        }
                    }
                    hit
                }
                _ => None,
            };
            mark_matched_vars(pattern, &f, offset, found);
            for (i, arg) in args.iter().enumerate() {
                if let Some(ref info) = info_q
                    && let Some(arg_info) = info.args_info().get(i)
                    && arg_info.is_proof()
                    && !(offset == 0 && matches!(arg.view(), ExprView::Bvar { .. }))
                {
                    continue;
                }
                mark_matched_vars(pattern, arg, offset, found);
            }
        }
        ExprView::ForallE {
            binder_type, body, ..
        }
        | ExprView::Lam {
            binder_type, body, ..
        } => {
            mark_matched_vars(pattern, binder_type, offset, found);
            mark_matched_vars(pattern, body, offset + 1, found);
        }
        ExprView::Mdata { expr, .. } => mark_matched_vars(pattern, expr, offset, found),
        _ => {}
    }
}

/// `mkResultPos pattern`: the arguments that become new goals, the non-dependent ones first
/// (instances and arguments examined by matching excluded).
pub fn mk_result_pos(pattern: &Pattern) -> Vec<usize> {
    let num_args = pattern.var_types().len();
    let mut found: Vec<bool> = match pattern.var_infos_q().get() {
        Some(vi) => vi.args_info().iter().map(|i| i.is_instance()).collect(),
        None => vec![false; num_args],
    };
    let aux_vars: Vec<Expr> = (0..num_args)
        .map(|i| {
            Expr::fvar(FVarId::mk(Name::num(
                AUX_PREFIX.get().clone(),
                Nat::from_u64(i as u64),
            )))
        })
        .collect();
    let aux_l = LArray::from_vec(aux_vars.clone());
    mark_matched_vars(pattern, pattern.pattern(), 0, &mut found);
    let arg_types: Vec<Expr> = pattern
        .var_types()
        .iter()
        .enumerate()
        .map(|(i, t)| {
            slean_leanobj::instantiate::instantiate_rev_range(
                t,
                &Nat::small(0),
                &Nat::small(i),
                &aux_l,
            )
        })
        .collect();
    let mut deps = Vec::new();
    let mut non_deps = Vec::new();
    for i in 0..num_args {
        if found.get(i).copied().unwrap_or(false) {
            continue;
        }
        let aux_id = match aux_vars[i].view() {
            ExprView::Fvar { fvar_id } => fvar_id.clone(),
            _ => unreachable!(),
        };
        let mut is_dep = false;
        for j in (i + 1)..num_args {
            if !found.get(j).copied().unwrap_or(false)
                && crate::data::vocab::expr2::contains_fvar(&arg_types[j], &aux_id)
            {
                is_dep = true;
                break;
            }
        }
        if is_dep {
            deps.push(i);
        } else {
            non_deps.push(i);
        }
    }
    non_deps.extend(deps);
    non_deps
}

/// The free variables of `e` (`collectFVars {} e`'s `fvarIds`, as a set).
fn collect_fvar_ids(e: &Expr) -> Vec<FVarId> {
    fn visit(e: &Expr, seen: &mut std::collections::HashSet<usize>, out: &mut Vec<FVarId>) {
        if !e.has_fvar() || !seen.insert(e.obj().addr()) {
            return;
        }
        match e.view() {
            ExprView::Fvar { fvar_id } => {
                if !out.contains(fvar_id) {
                    out.push(fvar_id.clone());
                }
            }
            ExprView::App { r#fn, arg } => {
                visit(r#fn, seen, out);
                visit(arg, seen, out);
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                visit(binder_type, seen, out);
                visit(body, seen, out);
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                visit(r#type, seen, out);
                visit(value, seen, out);
                visit(body, seen, out);
            }
            ExprView::Mdata { expr, .. } => visit(expr, seen, out),
            ExprView::Proj { r#struct, .. } => visit(r#struct, seen, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    visit(e, &mut std::collections::HashSet::new(), &mut out);
    out
}

/// `mkValue expr pattern result` (private): the rule's proof term for the match.
fn mk_value(expr: &Expr, pattern: &Pattern, result: &MatchUnifyResult) -> Expr {
    let args = result.args().clone();
    if let ExprView::Const { decl_name, us } = expr.view()
        && us.iter().next().is_none()
    {
        let c = Expr::r#const(decl_name.clone(), result.us().clone());
        return crate::meta::imports::mk_app_n(c, &args);
    }
    let e = crate::meta::imports::expr_instantiate_level_params(
        expr,
        pattern.level_params(),
        result.us(),
    );
    crate::meta::imports::mk_app_n(e, &args)
}

/// `mvarId.withContext x` in `SymM`.
fn with_mvar_context<R>(
    s: &mut SymM<'_>,
    id: &MVarId,
    x: impl FnOnce(&mut SymM<'_>) -> Res<R>,
) -> Res<R> {
    let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), id.clone())?;
    let ctx = s
        .inner()
        .ctx()
        .clone()
        .with_lctx(decl.lctx().clone())
        .with_local_instances(decl.local_instances().clone());
    crate::sym::sym_m::with_meta_ctx_sym(s, &ctx, x)
}

fn contains_mvar_id(e: &Expr, target: &MVarId) -> bool {
    let mut stack = vec![e.clone()];
    let mut seen = std::collections::HashSet::new();
    while let Some(cur) = stack.pop() {
        if !crate::data::vocab::expr::has_expr_mvar(&cur) || !seen.insert(cur.obj().addr()) {
            continue;
        }
        match cur.view() {
            ExprView::Mvar { mvar_id } => {
                if mvar_id == target {
                    return true;
                }
            }
            ExprView::App { r#fn, arg } => {
                stack.push(arg.clone());
                stack.push(r#fn.clone());
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                stack.push(body.clone());
                stack.push(binder_type.clone());
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                stack.push(body.clone());
                stack.push(value.clone());
                stack.push(r#type.clone());
            }
            ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                stack.push(expr.clone());
            }
            _ => {}
        }
    }
    false
}

/// `collectNewGoals args mvarCounter` (Lean v4.38 `Sym/Apply.lean`): recovers unassigned argument
/// metavariables created by this application, non-dependent goals first.
fn collect_new_goals(
    s: &mut SymM<'_>,
    args: &LArray<Expr>,
    mvar_counter: &Nat,
) -> Res<Vec<MVarId>> {
    let mut mvar_ids = Vec::new();
    for arg in args.iter() {
        if let ExprView::Mvar { mvar_id } = arg.view() {
            let assigned = {
                use slean_rt::containers::PersistentHashMapExt as _;
                let mctx = s.inner_mut().state().mctx().clone();
                mctx.e_assignment().find(mvar_id).is_some()
                    || mctx.d_assignment().find(mvar_id).is_some()
            };
            if !assigned {
                let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
                if decl.index() >= mvar_counter {
                    mvar_ids.push(mvar_id.clone());
                }
            }
        }
    }
    let mut types = Vec::with_capacity(mvar_ids.len());
    for id in &mvar_ids {
        let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), id.clone())?;
        types.push(decl.r#type().clone());
    }
    let mut non_deps = Vec::new();
    let mut deps = Vec::new();
    for id in mvar_ids {
        if types.iter().any(|t| contains_mvar_id(t, &id)) {
            deps.push(id);
        } else {
            non_deps.push(id);
        }
    }
    non_deps.extend(deps);
    Ok(non_deps)
}

/// `rule.apply mvarId`: `mvarId` closed by the rule when its type unifies with the rule's
/// pattern, the new goals returned. Restores `mctx` on `.failed` (Lean v4.38 `Sym/Apply.lean`).
pub fn backward_rule_apply(
    s: &mut SymM<'_>,
    mvar_id: &MVarId,
    rule: &BackwardRule,
) -> Res<ApplyResult> {
    with_mvar_context(s, mvar_id, |s| {
        let decl = crate::meta::imports::mvar_id_get_decl(s.inner_mut(), mvar_id.clone())?;
        let ty = decl.r#type().clone();
        let saved_mctx = s.inner_mut().state().mctx().clone();
        let mvar_counter = saved_mctx.mvar_counter().clone();
        if let Some(result) = pattern_unify_q(s, rule.pattern(), &ty, true)?
            && result.unresolved_insts().is_empty()
        {
            let v = mk_value(rule.expr(), rule.pattern(), &result);
            crate::meta::imports::mvar_id_assign(s.inner_mut(), mvar_id.clone(), v)?;
            let goals = if result.assigned_old() {
                collect_new_goals(s, result.args(), &mvar_counter)?
            } else {
                let args = result.args();
                let mut gs = Vec::new();
                for i in rule.result_pos().iter() {
                    let i = i.to_u64().map_or(usize::MAX, |v| v as usize);
                    let a = match args.get(i) {
                        Some(a) => a.clone(),
                        None => {
                            lean_panic("Error: index out of bounds");
                            Expr::bvar(Nat::small(0))
                        }
                    };
                    gs.push(match a.view() {
                        ExprView::Mvar { mvar_id } => mvar_id.clone(),
                        _ => {
                            lean_panic(
                                "PANIC at Lean.Expr.mvarId! Lean.Expr:1064:14: mvar expected",
                            );
                            MVarId::mk(Name::anonymous())
                        }
                    });
                }
                gs
            };
            let mut l = lean_types::List::nil();
            for g in goals.into_iter().rev() {
                l = lean_types::List::cons(g, l);
            }
            return Ok(ApplyResult::goals(l));
        }
        s.inner_mut().state().update(|st| st.with_mctx(saved_mctx));
        Ok(ApplyResult::failed())
    })
}

/// `rule.apply' mvarId`: `apply`, failing with an error when the rule does not apply.
pub fn backward_rule_apply_prime(
    s: &mut SymM<'_>,
    mvar_id: &MVarId,
    rule: &BackwardRule,
) -> Res<lean_types::List<MVarId>> {
    let r = backward_rule_apply(s, mvar_id, rule)?;
    match r.view() {
        ApplyResultView::Goals { mvar_ids } => Ok(mvar_ids.clone()),
        _ => {
            let msg = crate::m!(
                "rule is not applicable to goal",
                lean_types::lean::message::MessageData::of_goal(mvar_id.clone()),
                "rule:",
                crate::core::rt::message::indent_expr(rule.expr())
            );
            crate::sym::sym_m::throw_error(s, msg)
        }
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkResultPos pattern`.
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Apply.0.Lean.Meta.Sym.mkResultPos")]
pub fn entry_mk_result_pos(pattern: Pattern) -> lean_types::List<Nat> {
    let v = mk_result_pos(&pattern);
    let mut l = lean_types::List::nil();
    for i in v.into_iter().rev() {
        l = lean_types::List::cons(Nat::from_u64(i as u64), l);
    }
    l
}

/// `rule.apply mvarId`.
#[lean_obj::lean_export("Lean.Meta.Sym.BackwardRule.apply", boxed)]
pub fn entry_backward_rule_apply(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    rule: BackwardRule,
) -> Res<ApplyResult> {
    backward_rule_apply(s, &mvar_id, &rule)
}

/// `rule.apply' mvarId`.
#[lean_obj::lean_export("Lean.Meta.Sym.BackwardRule.apply'", boxed)]
pub fn entry_backward_rule_apply_prime(
    s: &mut SymM<'_>,
    mvar_id: MVarId,
    rule: BackwardRule,
) -> Res<lean_types::List<MVarId>> {
    backward_rule_apply_prime(s, &mvar_id, &rule)
}

/// `num?` as the binder bound `mkPatternFrom*` take (a bound past `usize` binds everything).
fn num_bound(num: &lean_types::Option<Nat>) -> Option<usize> {
    num.get()
        .map(|n| n.to_u64().map_or(usize::MAX, |v| v as usize))
}

/// `mkBackwardRuleFromDecl declName num?`: the rule of the theorem `declName` (at most `num?`
/// arguments).
pub fn mk_backward_rule_from_decl(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    num: &lean_types::Option<Nat>,
) -> Res<BackwardRule> {
    let pattern = crate::sym::pattern::mk_pattern_from_decl(m, &decl_name, num_bound(num))?;
    let result_pos = entry_mk_result_pos(pattern.clone());
    let expr = crate::data::vocab::expr::mk_const(decl_name, lean_types::List::nil());
    Ok(BackwardRule::mk(expr, pattern, result_pos))
}

/// `mkBackwardRuleFromExpr e levelParams num?`: the rule of the proof `e`, its universe
/// parameters renamed to the pattern's.
pub fn mk_backward_rule_from_expr(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    level_params: lean_types::List<Name>,
    num: &lean_types::Option<Nat>,
) -> Res<BackwardRule> {
    use lean_types::lean::level::{Level, LevelApi};
    let pattern = crate::sym::pattern::mk_pattern_from_expr(m, &e, &level_params, num_bound(num))?;
    let result_pos = entry_mk_result_pos(pattern.clone());
    let us: Vec<Level> = pattern
        .level_params()
        .iter()
        .map(|n| Level::param(n.clone()))
        .collect();
    let us = us
        .into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
    let e = crate::meta::imports::expr_instantiate_level_params(&e, &level_params, &us);
    Ok(BackwardRule::mk(e, pattern, result_pos))
}

/// `mkBackwardRuleFromDecl declName num?` (v4.37's argument forms: `num?` owned).
#[lean_obj::lean_export("Lean.Meta.Sym.mkBackwardRuleFromDecl", boxed)]
pub fn entry_mk_backward_rule_from_decl(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    num: lean_types::Option<Nat>,
) -> Res<BackwardRule> {
    mk_backward_rule_from_decl(m, decl_name, &num)
}

/// `mkBackwardRuleFromExpr e levelParams num?` (v4.37's argument forms: `levelParams` borrowed,
/// `num?` owned).
#[lean_obj::lean_export("Lean.Meta.Sym.mkBackwardRuleFromExpr", boxed)]
pub fn entry_mk_backward_rule_from_expr(
    m: &mut lean_types::monad::MetaM<'_>,
    e: Expr,
    level_params: &lean_types::List<Name>,
    num: lean_types::Option<Nat>,
) -> Res<BackwardRule> {
    mk_backward_rule_from_expr(m, e, level_params.clone(), &num)
}
