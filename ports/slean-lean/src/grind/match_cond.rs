//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/MatchCond.lean` (Copyright Microsoft
//! Corporation, Apache 2.0): the conditions of overlapping `match` equations
//! (`Grind.MatchCond`): their congruence-friendly abstraction, when they are satisfied or
//! contradicted by the E-graph, and their propagators.
//!
//! Safe code over lean-types handles and slean-meta's `MetaOps`;
//! entries from export!.

use crate::core::rt::message::indent_expr;
use crate::grind::handles::{
    Res, forall_telescope_reducing_goal, meta, report_issue, sym, trace_goal, with_local_decl_goal,
    with_new_mctx_depth,
};
use crate::grind::meta_calls::mk_eq;
use crate::grind::meta_calls::{infer_type, is_def_eq, is_def_eq_d};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::name;
use crate::sym::expr_match::safe::{app_of, spine};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::monad::GoalM;
use lean_types::prelude::*;
use lean_types::{BoxedApi, List, Option as LOption, Prod};

name! {
    EQ = "Eq",
    HEQ = "HEq",
    NOT = "Not",
    MATCH_COND = "Lean.Grind.MatchCond",
    TY = "ty",
    X = "x",
    CLS = "grind.debug.matchCond",
    CLS_FALSE = "grind.debug.matchCond.proveFalse",
}

pub(crate) fn has_loose_bvars(e: &Expr) -> bool {
    e.loose_bvar_range() > 0
}

fn app_args(e: &Expr) -> Vec<Expr> {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    args
}

fn app_fn(e: &Expr) -> &Expr {
    let mut f = e;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    f
}

/// `isEqHEq? e` (private): `(none, lhs, rhs)` of `lhs = rhs`, `(some α, lhs, rhs)` of
/// `@HEq α lhs _ rhs`.
fn is_eq_heq(e: &Expr) -> Option<(Option<Expr>, Expr, Expr)> {
    let (head, args) = spine(e);
    if let Some([_, lhs, rhs]) = app_of(&head, &args, EQ.get(), 3) {
        return Some((None, lhs.clone(), rhs.clone()));
    }
    if let Some([alpha, lhs, _, rhs]) = app_of(&head, &args, HEQ.get(), 4) {
        return Some((Some(alpha.clone()), lhs.clone(), rhs.clone()));
    }
    None
}

/// `collectMatchCondLhss e` (private): the closed left-hand sides of the condition's equations.
fn collect_match_cond_lhss(e: &Expr) -> Vec<(Expr, Option<Expr>)> {
    let mut r = Vec::new();
    let mut e = e.clone();
    loop {
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        } = e.view()
        else {
            return r;
        };
        if let Some((alpha, lhs, _)) = is_eq_heq(d)
            && !has_loose_bvars(&lhs)
        {
            r.push((lhs, alpha));
        }
        let b = b.clone();
        e = b;
    }
}

/// `replaceLhs? e lhsNew ty?` (private).
fn replace_lhs(e: &Expr, lhs_new: &Expr, ty: Option<&Expr>) -> Option<Expr> {
    let (head, args) = spine(e);
    if let Some([alpha, lhs, rhs]) = app_of(&head, &args, EQ.get(), 3) {
        if has_loose_bvars(lhs) {
            return None;
        }
        return Some(
            [alpha.clone(), lhs_new.clone(), rhs.clone()]
                .into_iter()
                .fold(head.clone(), Expr::app),
        );
    }
    if let Some([_, lhs, beta, rhs]) = app_of(&head, &args, HEQ.get(), 4) {
        if has_loose_bvars(lhs) {
            return None;
        }
        // `ty?.get!`: the type variable is always made for `HEq` conditions.
        let ty = ty.cloned().unwrap_or_else(|| Expr::bvar(Nat::small(0)));
        return Some(
            [ty, lhs_new.clone(), beta.clone(), rhs.clone()]
                .into_iter()
                .fold(head.clone(), Expr::app),
        );
    }
    None
}

/// `collectMatchCondLhssAndAbstract.replaceLhss e i`.
fn replace_lhss(e: &Expr, i: usize, xs: &[Expr], tys: &[Option<Expr>]) -> Expr {
    let ExprView::ForallE {
        binder_type: d,
        body: b,
        ..
    } = e.view()
    else {
        return e.clone();
    };
    if i < xs.len() {
        let ty = tys.get(i).and_then(|t| t.as_ref());
        if let Some(d_new) = replace_lhs(d, &xs[i], ty) {
            crate::data::vocab::expr3::update_forall_e_bang(
                e.clone(),
                d_new,
                replace_lhss(b, i + 1, xs, tys),
            )
        } else {
            crate::data::vocab::expr3::update_forall_e_bang(
                e.clone(),
                d.clone(),
                replace_lhss(b, i, xs, tys),
            )
        }
    } else {
        e.clone()
    }
}

/// `collectMatchCondLhssAndAbstract matchCond`: the condition's closed left-hand sides `args`,
/// and the condition as a function applied to them.
#[lean_obj::lean_export("Lean.Meta.Grind.collectMatchCondLhssAndAbstract", boxed)]
pub fn collect_match_cond_lhss_and_abstract(
    g: &mut GoalM<'_>,
    match_cond: Expr,
) -> Res<Prod<LArray<Expr>, Expr>> {
    let (head, args) = spine(&match_cond);
    let Some([e]) = app_of(&head, &args, MATCH_COND.get(), 1) else {
        return Ok(Prod::new(LArray::from_vec(Vec::new()), match_cond));
    };
    let e = e.clone();
    let lhss = collect_match_cond_lhss(&e);
    #[allow(clippy::too_many_arguments)]
    fn go(
        g: &mut GoalM<'_>,
        e: &Expr,
        lhss: &[(Expr, Option<Expr>)],
        i: usize,
        xs: Vec<Expr>,
        tys: Vec<Option<Expr>>,
        tysxs: Vec<Expr>,
        args: Vec<Expr>,
    ) -> Res<Prod<LArray<Expr>, Expr>> {
        if i < lhss.len() {
            let (lhs, alpha) = lhss[i].clone();
            if let Some(alpha) = alpha {
                let t = infer_type(meta(g), alpha.clone())?;
                let n_ty = slean_init::core_data::init::meta::defs::name_append_index_after(
                    TY.get().clone(),
                    Nat::small(i),
                );
                return with_local_decl_goal(g, n_ty, BinderInfo::Default, t, |g, ty| {
                    let n_x = slean_init::core_data::init::meta::defs::name_append_index_after(
                        X.get().clone(),
                        Nat::small(i),
                    );
                    with_local_decl_goal(g, n_x, BinderInfo::Default, ty.clone(), |g, x| {
                        let (mut xs, mut tys, mut tysxs, mut args) = (xs, tys, tysxs, args);
                        xs.push(x.clone());
                        tys.push(Some(ty.clone()));
                        tysxs.push(ty);
                        tysxs.push(x);
                        args.push(alpha);
                        args.push(lhs);
                        go(g, e, lhss, i + 1, xs, tys, tysxs, args)
                    })
                });
            }
            let t = infer_type(meta(g), lhs.clone())?;
            let n_x = slean_init::core_data::init::meta::defs::name_append_index_after(
                X.get().clone(),
                Nat::small(i),
            );
            return with_local_decl_goal(g, n_x, BinderInfo::Default, t, |g, x| {
                let (mut xs, mut tys, mut tysxs, mut args) = (xs, tys, tysxs, args);
                xs.push(x.clone());
                tys.push(None);
                tysxs.push(x);
                args.push(lhs);
                go(g, e, lhss, i + 1, xs, tys, tysxs, args)
            });
        }
        let e_abst = replace_lhss(e, 0, &xs, &tys);
        let e_lam = crate::meta::binding::exports::mk_lambda_fvars(
            meta(g),
            &LArray::from_vec(tysxs),
            e_abst,
            false,
            true,
            false,
            true,
            BinderInfo::Implicit,
        )?;
        let e2 = args.iter().cloned().fold(e_lam, Expr::app);
        let e2 = crate::sym::sym_m::share_common(sym(g), e2)?;
        Ok(Prod::new(LArray::from_vec(args), e2))
    }
    go(
        g,
        &e,
        &lhss,
        0,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
}

/// The constructor of a constructor application (`isConstructorApp?`), with its parameter and
/// field counts.
pub(crate) fn ctor_info(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<(Name, usize, usize)>> {
    Ok(
        crate::meta::dec_level::exports::is_constructor_app_q(meta(g), e.clone())?
            .get()
            .map(|c| {
                (
                    c.to_constant_val().name().clone(),
                    c.num_params().to_small().unwrap_or(0),
                    c.num_fields().to_small().unwrap_or(0),
                )
            }),
    )
}

/// `isMatchCondFalseHyp.isFalse lhs rhs`. From v4.37, with `matchCond? = some c`, `c` is registered
/// as a parent of each subterm that blocks the decision (issue #15697).
fn is_false(g: &mut GoalM<'_>, lhs: &Expr, rhs: &Expr, match_cond: Option<&Expr>) -> Res<bool> {
    if has_loose_bvars(lhs) {
        return Ok(false);
    }
    let root = crate::grind::goal_types::entry_get_root_enode(g, lhs.clone())?;
    if root.ctor() {
        let rs = root.self_().clone();
        let Some((n1, params, fields)) = ctor_info(g, &rs)? else {
            return Ok(false);
        };
        let Some((n2, _, _)) = ctor_info(g, rhs)? else {
            return Ok(false);
        };
        if n1 != n2 {
            return Ok(true);
        }
        let lhs_args = app_args(&rs);
        let rhs_args = app_args(rhs);
        for i in params..params + fields {
            let (Some(a), Some(b)) = (lhs_args.get(i), rhs_args.get(i)) else {
                return crate::grind::handles::panic_m(
                    "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
                );
            };
            if is_false(g, a, b, match_cond)? {
                return Ok(true);
            }
        }
        Ok(false)
    } else if root.interpreted() {
        if has_loose_bvars(rhs) {
            return Ok(false);
        }
        if !crate::meta::lit_values::exports::is_lit_value(meta(g), rhs.clone())? {
            return Ok(false);
        }
        let a = crate::meta::lit_values::exports::norm_lit_value(meta(g), root.self_().clone())?;
        let b = crate::meta::lit_values::exports::norm_lit_value(meta(g), rhs.clone())?;
        Ok(!lean_glue::instances::lean_expr_eqv(a.obj(), b.obj()))
    } else {
        // v4.37: pattern variables are loose bound variables in the condition.

        if let Some(c) = match_cond
            && !matches!(app_fn(rhs).view(), ExprView::Bvar { .. })
        {
            crate::grind::goal_types::register_parent(g, c.clone(), lhs)?;
        }

        let _ = match_cond;
        Ok(false)
    }
}

/// `isMatchCondFalseHyp e matchCond?` (private): the equation `e` is false in the E-graph.
fn is_match_cond_false_hyp(g: &mut GoalM<'_>, e: &Expr, match_cond: Option<&Expr>) -> Res<bool> {
    let Some((_, lhs, rhs)) = is_eq_heq(e) else {
        return Ok(false);
    };
    is_false(g, &lhs, &rhs, match_cond)
}

/// The body of `Grind.MatchCond body` after `instantiateMVars` (`let_expr … ← e`).
fn match_cond_body(g: &mut GoalM<'_>, e: &Expr) -> Option<Expr> {
    let e = meta(g).instantiate_mvars(e.clone());
    let (head, args) = spine(&e);
    app_of(&head, &args, MATCH_COND.get(), 1).map(|a| a[0].clone())
}

/// `isSatisfied e` (private): one of the condition's equations is false.
fn is_satisfied(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    // v4.37: the condition is registered as a parent of the subterms blocking the decision.
    let match_cond = Some(e.clone());
    let Some(mut e) = match_cond_body(g, e) else {
        return Ok(false);
    };
    loop {
        let ExprView::ForallE {
            binder_type: d,
            body: b,
            ..
        } = e.view()
        else {
            break;
        };
        let (d, b) = (d.clone(), b.clone());
        if is_match_cond_false_hyp(g, &d, match_cond.as_ref())? {
            let (e2, d2) = (e.clone(), d.clone());
            trace_goal(g, CLS.get(), |_| {
                Ok(m!(
                    "satifised",
                    indent_expr(&e2),
                    "\nthe following equality is false",
                    indent_expr(&d2)
                ))
            })?;
            return Ok(true);
        }
        e = b;
    }
    Ok(false)
}

/// `mkMatchCondProof?.go? h` (private).
fn mk_proof_go(g: &mut GoalM<'_>, outer: &Expr, h: Expr) -> Res<Option<Expr>> {
    let h2 = h.clone();
    trace_goal(g, CLS.get(), |g| {
        let t = infer_type(meta(g), h2.clone())?;
        Ok(m!("go?: ", t))
    })?;
    let t = infer_type(meta(g), h.clone())?;
    let Some((alpha, lhs, rhs)) = is_eq_heq(&t) else {
        return Ok(None);
    };
    let lhs = crate::sym::sym_m::share_common(sym(g), lhs)?;
    let Some(root) = crate::grind::goal_types::get_root_enode_q(g, &lhs)?
        .get()
        .cloned()
    else {
        report_issue(
            g,
            m!(
                "found term that has not been internalized",
                indent_expr(&lhs),
                "\nwhile trying to construct a proof for `MatchCond`",
                indent_expr(outer)
            ),
        )?;
        return Ok(None);
    };
    let is_heq = alpha.is_some();
    let rs = root.self_().clone();
    if !crate::grind::goal_types::has_same_type(meta(g), rs.clone(), rhs.clone())? {
        return Ok(None);
    }
    let h = if is_heq {
        let p = crate::grind::proof::mk_heq_proof(g, rs.clone(), lhs.clone())?;
        let t = crate::meta::app_builder::exports::mk_heq_trans(meta(g), p, h)?;
        crate::meta::app_builder::exports::mk_eq_of_heq(meta(g), t, false)?
    } else {
        let p = crate::grind::proof::mk_eq_proof(g, rs.clone(), lhs.clone())?;
        crate::meta::app_builder::exports::mk_eq_trans(meta(g), p, h)?
    };
    if root.ctor() {
        let Some((n1, _, _)) = ctor_info(g, &rs)? else {
            return Ok(None);
        };
        let Some((n2, _, _)) = ctor_info(g, &rhs)? else {
            return Ok(None);
        };
        let f = crate::sym::sym_m::get_false_expr(sym(g))?;
        let h = crate::meta::app_builder::exports::mk_no_confusion(meta(g), f, h)?;
        if n1 != n2 {
            return Ok(Some(h));
        }
        let ht = infer_type(meta(g), h.clone())?;
        let ht = crate::meta::meta_basic::exports::whnf_d(meta(g), ht)?;
        let ExprView::ForallE { binder_type: k, .. } = ht.view() else {
            return Ok(None);
        };
        let k = k.clone();
        return forall_telescope_reducing_goal(g, k, |g, xs, _| {
            for x in &xs {
                let Some(hx) = mk_proof_go(g, outer, x.clone())? else {
                    continue;
                };
                let lam = crate::meta::binding::exports::mk_lambda_fvars(
                    meta(g),
                    &LArray::from_vec(xs.clone()),
                    hx,
                    false,
                    true,
                    false,
                    true,
                    BinderInfo::Implicit,
                )?;
                return Ok(Some(Expr::app(h.clone(), lam)));
            }
            Ok(None)
        });
    }
    if root.interpreted() {
        // v4.37: `rhs` may be a pattern variable, as in `3 ≍ x` from `(3, false) = (x, true)`
        // (issue #16168).

        if !crate::meta::lit_values::exports::is_lit_value(meta(g), rhs.clone())? {
            return Ok(None);
        }

        let a = crate::meta::lit_values::exports::norm_lit_value(meta(g), rs.clone())?;
        let b = crate::meta::lit_values::exports::norm_lit_value(meta(g), rhs.clone())?;
        if !lean_glue::instances::lean_expr_eqv(a.obj(), b.obj()) {
            let eq = mk_eq(meta(g), rs, rhs)?;
            let hne = crate::meta::app_builder::exports::mk_decide_proof(
                meta(g),
                Expr::app(Expr::r#const(NOT.get().clone(), List::nil()), eq),
            )?;
            return Ok(Some(Expr::app(hne, h)));
        }
        return Ok(None);
    }
    Ok(None)
}

/// `mkMatchCondProof? e` (private): a proof of the condition `e` from one false equation.
fn mk_match_cond_proof_q(g: &mut GoalM<'_>, e: &Expr) -> Res<Option<Expr>> {
    let Some(f) = match_cond_body(g, e) else {
        return Ok(None);
    };
    let outer = e.clone();
    forall_telescope_reducing_goal(g, f, |g, xs, _| {
        for x in &xs {
            let ty = infer_type(meta(g), x.clone())?;
            if is_match_cond_false_hyp(g, &ty, None)? {
                let t2 = ty.clone();
                trace_goal(g, CLS.get(), |_| Ok(m!(">>> ", t2.clone())))?;
                let Some(h) = mk_proof_go(g, &outer, x.clone())? else {
                    continue;
                };
                let lam = crate::meta::binding::exports::mk_lambda_fvars(
                    meta(g),
                    &LArray::from_vec(xs.clone()),
                    h,
                    false,
                    true,
                    false,
                    true,
                    BinderInfo::Implicit,
                )?;
                return Ok(Some(lam));
            }
        }
        Ok(None)
    })
}

/// `isPatternLike e` (private).
fn is_pattern_like(g: &mut GoalM<'_>, e: &Expr) -> Res<bool> {
    if matches!(app_fn(e).view(), ExprView::Mvar { .. }) {
        return Ok(true);
    }
    if crate::meta::dec_level::exports::is_constructor_app_q(meta(g), e.clone())?
        .get()
        .is_some()
    {
        return Ok(true);
    }
    crate::meta::lit_values::exports::is_lit_value(meta(g), e.clone())
}

/// `tryToProveFalse.go e pat` (v4.37): a term equal to `e` built from constructor applications
/// and literals, following the pattern `pat` (stopping at its pattern variables; equivalence
/// classes may be cyclic, issue #15640).
fn prove_false_go_pat(g: &mut GoalM<'_>, e: &Expr, pat: &Expr) -> Res<Expr> {
    if matches!(app_fn(pat).view(), ExprView::Mvar { .. }) {
        return Ok(e.clone());
    }
    let root = crate::grind::goal_types::entry_get_root_enode(g, e.clone())?;
    if root.ctor() {
        let ctor = root.self_().clone();
        let Some((ctor_name, params, fields)) = ctor_info(g, &ctor)? else {
            return Ok(ctor);
        };
        let Some((pat_name, _, _)) = ctor_info(g, pat)? else {
            return Ok(ctor);
        };
        let num_args = params + fields;
        let pat_args = app_args(pat);
        if ctor_name != pat_name || pat_args.len() != num_args {
            return Ok(ctor);
        }
        let mut args = app_args(&ctor);
        let mut modified = false;
        for i in params..num_args {
            let (Some(arg), Some(p)) = (args.get(i).cloned(), pat_args.get(i).cloned()) else {
                return crate::grind::handles::panic_m(
                    "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
                );
            };
            let arg2 = prove_false_go_pat(g, &arg, &p)?;
            if !arg.ptr_eq(&arg2) {
                args[i] = arg2;
                modified = true;
            }
        }
        if modified {
            let r = args.into_iter().fold(app_fn(&ctor).clone(), Expr::app);
            return crate::sym::sym_m::share_common(sym(g), r);
        }
        return Ok(root.self_().clone());
    }
    if root.interpreted() {
        return Ok(root.self_().clone());
    }
    Ok(e.clone())
}

/// `tryToProveFalse.go e`: a term equal to `e` built from constructor applications and literals.
#[allow(dead_code)]
fn prove_false_go(g: &mut GoalM<'_>, e: &Expr) -> Res<Expr> {
    let root = crate::grind::goal_types::entry_get_root_enode(g, e.clone())?;
    if root.ctor() {
        let ctor = root.self_().clone();
        let Some((_, params, fields)) = ctor_info(g, &ctor)? else {
            return Ok(ctor);
        };
        let mut args = app_args(&ctor);
        let mut modified = false;
        for i in params..params + fields {
            let Some(arg) = args.get(i).cloned() else {
                return crate::grind::handles::panic_m(
                    "PANIC at Array.get!Internal Init.GetElem:242:14: index out of bounds",
                );
            };
            let arg2 = prove_false_go(g, &arg)?;
            if !arg.ptr_eq(&arg2) {
                args[i] = arg2;
                modified = true;
            }
        }
        if modified {
            let r = args.into_iter().fold(app_fn(&ctor).clone(), Expr::app);
            return crate::sym::sym_m::share_common(sym(g), r);
        }
        return Ok(root.self_().clone());
    }
    if root.interpreted() {
        return Ok(root.self_().clone());
    }
    Ok(e.clone())
}

/// `tryToProveFalse e`: closes the goal when the true condition `e` cannot hold (each of its
/// equations is matched by the E-graph).
#[lean_obj::lean_export("Lean.Meta.Grind.tryToProveFalse", boxed)]
pub fn try_to_prove_false(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let e2 = e.clone();
    trace_goal(g, CLS_FALSE.get(), |_| Ok(m!(e2.clone())))?;
    let Some(body) = match_cond_body(g, &e) else {
        return Ok(());
    };
    let proof = with_new_mctx_depth(g, false, |g| -> Res<Option<Expr>> {
        let r = crate::meta::meta_telescope::exports::forall_meta_telescope(
            meta(g),
            body.clone(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        )?;
        let args: Vec<Expr> = r.fst().iter().cloned().collect();
        let mask: Vec<bool> =
            crate::tactic::meta::tactic::contradiction::exports::mk_gen_diseq_mask(&body)
                .iter()
                .map(|b| b.get())
                .collect();
        for (arg, target) in args.iter().zip(mask.iter()) {
            if !*target {
                continue;
            }
            let t = infer_type(meta(g), arg.clone())?;
            let Some((alpha, lhs, rhs)) = is_eq_heq(&t) else {
                return Ok(None);
            };
            let is_heq = alpha.is_some();
            let rhs = meta(g).instantiate_mvars(rhs);
            let lhs2 = if !rhs.has_expr_mvar() && crate::grind::goal_types::is_eqv(g, &lhs, &rhs)? {
                rhs.clone()
            } else {
                let lhs2 = prove_false_go_pat(g, &lhs, &rhs)?;
                let (l2, r2) = (lhs2.clone(), rhs.clone());
                crate::grind::handles::trace(g, CLS_FALSE.get(), |_| {
                    Ok(m!(l2.clone(), " =?= ", r2.clone()))
                })?;
                if !is_pattern_like(g, &rhs)? {
                    return Ok(None);
                }
                if !is_def_eq_d(meta(g), lhs2.clone(), rhs.clone())? {
                    return Ok(None);
                }
                lhs2
            };
            let h = if is_heq {
                crate::grind::prove_eq::prove_heq_q(g, lhs, lhs2)?
            } else {
                crate::grind::prove_eq::prove_eq_q(g, lhs, lhs2, false)?
            };
            let Some(h) = h.get().cloned() else {
                return Ok(None);
            };
            if !is_def_eq(meta(g), arg.clone(), h)? {
                return Ok(None);
            }
        }
        let he = crate::grind::goal_types::mk_eq_true_proof(g, e.clone())?;
        let he = crate::meta::app_builder::exports::mk_of_eq_true_core_e(e.clone(), he);
        let false_proof = args.iter().cloned().fold(he, Expr::app);
        let false_proof = meta(g).instantiate_mvars(false_proof);
        if crate::meta::has_assignable_mvar::exports::has_assignable_mvar(
            meta(g),
            false_proof.clone(),
        )? {
            return Ok(None);
        }
        let fp = false_proof.clone();
        crate::grind::handles::trace(g, CLS_FALSE.get(), |g| {
            let t = infer_type(meta(g), fp.clone())?;
            Ok(m!(fp.clone(), " : ", t))
        })?;
        Ok(Some(false_proof))
    })?;
    if let Some(p) = proof {
        crate::grind::types_misc::close_goal(g, p)?;
    }
    Ok(())
}

/// `propagateMatchCondUp` (`↑Grind.MatchCond`).
#[lean_obj::builtin_grind_propagator(
    "Lean.Grind.MatchCond",
    decl = "Lean.Meta.Grind.propagateMatchCondUp",
    lean_src = "Lean/Meta/Tactic/Grind/MatchCond.lean:434",
    up
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateMatchCondUp", boxed)]
pub fn propagate_match_cond_up(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    let e2 = e.clone();
    trace_goal(g, CLS.get(), |_| Ok(m!("visiting", indent_expr(&e2))))?;
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? {
        if !is_satisfied(g, &e)? {
            try_to_prove_false(g, e)?;
        }
        return Ok(());
    }
    if !is_satisfied(g, &e)? {
        return Ok(());
    }
    let Some(h) = mk_match_cond_proof_q(g, &e)? else {
        return report_issue(g, m!("failed to construct proof for", indent_expr(&e)));
    };
    let h2 = h.clone();
    trace_goal(g, CLS.get(), |g| {
        let t = infer_type(meta(g), h2.clone())?;
        Ok(m!(t))
    })?;
    crate::grind::goal_types::push_eq_true(
        g,
        e.clone(),
        crate::meta::app_builder::exports::mk_eq_true_core_e(e, h),
    )?;
    Ok(())
}

/// `propagateMatchCondDown` (`↓Grind.MatchCond`).
#[lean_obj::builtin_grind_propagator(
    "Lean.Grind.MatchCond",
    decl = "Lean.Meta.Grind.propagateMatchCondDown",
    lean_src = "Lean/Meta/Tactic/Grind/MatchCond.lean:447",
    down
)]
#[lean_obj::lean_export("Lean.Meta.Grind.propagateMatchCondDown", boxed)]
pub fn propagate_match_cond_down(g: &mut GoalM<'_>, e: Expr) -> Res<()> {
    if crate::grind::goal_types::entry_is_eq_true(g, e.clone())? && !is_satisfied(g, &e)? {
        try_to_prove_false(g, e)?;
    }
    Ok(())
}

/// `isMatchCondFalseHyp e matchCond?`'s C entry signature (v4.37 added `matchCond?`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.MatchCond.0.Lean.Meta.Grind.isMatchCondFalseHyp",
    boxed
)]
pub fn entry_is_match_cond_false_hyp(
    g: &mut GoalM<'_>,
    e: &Expr,
    match_cond: LOption<Expr>,
) -> Res<bool> {
    is_match_cond_false_hyp(g, e, match_cond.get())
}

/// `isSatisfied`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.MatchCond.0.Lean.Meta.Grind.isSatisfied",
    boxed
)]
pub fn entry_is_satisfied(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    // v4.37's change is gated in `is_satisfied` (`if_else_ge_4_37!`).
    is_satisfied(g, &e)
}

/// `mkMatchCondProof?`'s C entry signature.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.MatchCond.0.Lean.Meta.Grind.mkMatchCondProof?",
    boxed
)]
pub fn entry_mk_match_cond_proof_q(g: &mut GoalM<'_>, e: Expr) -> Res<LOption<Expr>> {
    // v4.37's `isLitValue rhs` check is gated in `mk_proof_go` (`if_ge_4_37!`).
    Ok(LOption::from_option(mk_match_cond_proof_q(g, &e)?))
}

/// `isPatternLike`'s C entry signature.
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.MatchCond.0.Lean.Meta.Grind.isPatternLike", boxed, red_arg(x0, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_is_pattern_like(g: &mut GoalM<'_>, e: Expr) -> Res<bool> {
    is_pattern_like(g, &e)
}
