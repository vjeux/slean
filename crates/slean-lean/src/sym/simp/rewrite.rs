//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/Rewrite.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): rewriting with simp theorems in `Sym.simp`, each candidate
//! matched by its pattern, the hypotheses it leaves discharged by the discharger.
//!
//! Safe code over lean-types handles, calling compiled Lean through lean-calls; its C entries
//! are generated (`ports.txt`, `gen/exports.rs`).

use crate::core::rt::views::ExprExt;
use crate::meta::basic::MetaOps;
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::instantiate_mvars_s::instantiate_mvars_s;
use crate::sym::instantiate_s::instantiate_rev_beta_s;
use crate::sym::pattern::pattern_match_q;
use crate::sym::simp::simp_m::{
    Res, meta, mk_rfl_result_cd, result_is_context_dependent, result_with_context_dependent, sym,
};
use crate::sym::sym_m::{share, share_common};
use lean_containers::PersistentHashMapExt;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::sym::pattern::Pattern;
use lean_types::lean::meta::sym::simp::discharger::{DischargeResult, DischargeResultView};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::lean::meta::sym::simp::theorems::{Theorem, Theorems};
use lean_types::monad::{MetaM, SimpM};
use lean_types::prelude::*;

/// `mkValue expr pattern us args` (private): the proof of a rewriting step, `expr` at the
/// levels `us` applied to `args` (a constant without levels needs no `instantiateLevelParams`).
pub fn mk_value(
    expr: &Expr,
    pattern: &Pattern,
    us: &lean_types::List<Level>,
    args: &LArray<Expr>,
) -> Expr {
    if let ExprView::Const { decl_name, us: cus } = expr.view()
        && cus.iter().next().is_none()
    {
        return crate::meta::imports::mk_app_n(
            crate::data::vocab::expr::mk_const(decl_name.clone(), us.clone()),
            args,
        );
    }
    let e = crate::meta::imports::expr_instantiate_level_params(expr, pattern.level_params(), us);
    crate::meta::imports::mk_app_n(e, args)
}

/// `withNewMCtxDepth x` in `SimpM`: `x` one metavariable depth deeper, the metavariable context
/// and the postponed constraints restored afterwards.
fn with_new_mctx_depth<R>(d: &mut SimpM<'_>, x: impl FnOnce(&mut SimpM<'_>) -> Res<R>) -> Res<R> {
    let m = meta(d);
    let (saved_mctx, saved_postponed) = m.with_state(|s| (s.mctx().clone(), s.postponed().clone()));
    m.state().update(|s| {
        let mc = s.mctx().clone();
        s.with_mctx(crate::meta::imports::metavar_context_inc_depth(mc, false))
            .with_postponed(crate::core::rt::imports::persistent_array_empty())
    });
    let r = x(d);
    meta(d)
        .state()
        .update(|s| s.with_mctx(saved_mctx).with_postponed(saved_postponed));
    r
}

/// `d e`: the discharger (a `SimpM` closure) on the hypothesis `e`.
fn discharge(d: &mut SimpM<'_>, dis: &Obj, e: Expr) -> Res<DischargeResult> {
    match Closure::from_obj(dis.clone()).call(d, vec![e.into_obj()]) {
        Ok(r) => Ok(DischargeResult::from_obj(r)),
        Err(ex) => Err(Exception::from_obj(ex)),
    }
}

/// `Theorem.rewrite.checkPerm perm e result` (private): a permutation theorem's result must be
/// smaller than `e` in the AC order.
fn check_perm(m: &mut MetaM<'_>, perm: bool, e: &Expr, result: &Expr) -> Res<bool> {
    if !perm {
        return Ok(true);
    }
    crate::meta::ac_lt::exports::ac_lt(
        m,
        result.clone(),
        e.clone(),
        lean_types::lean::meta::ac_lt::ReduceMode::from_repr(2),
    )
}

/// `thm.rewrite e d`: `e` rewritten by `thm` when its pattern matches and the discharger `d`
/// solves the hypotheses the pattern leaves; the result is context dependent when a discharger
/// answer was.
pub fn theorem_rewrite(d: &mut SimpM<'_>, thm: &Theorem, e: &Expr, dis: &Obj) -> Res<SResult> {
    with_new_mctx_depth(d, |d| {
        let mvar_counter_saved = meta(d).mctx().mvar_counter().clone();
        let Some(result) = pattern_match_q(sym(d), thm.pattern(), e, true)? else {
            return Ok(SResult::rfl(false, false));
        };
        let mut args: Vec<Expr> = result.args().iter().cloned().collect();
        let mut us = Vec::new();
        for u in result.us().iter() {
            us.push(crate::meta::imports::instantiate_level_mvars(
                meta(d),
                u.clone(),
            ));
        }
        let mut is_cd = false;
        for i in 0..args.len() {
            let arg = args[i].clone();
            if let ExprView::Mvar { mvar_id } = arg.view() {
                if meta(d).mctx().e_assignment().contains(mvar_id) {
                    args[i] = instantiate_mvars_s(sym(d), arg.clone())?;
                } else {
                    let decl = crate::meta::imports::mvar_id_get_decl(meta(d), mvar_id.clone())?;
                    // Metavariables `match?` created stand for hypotheses and instances the
                    // pattern does not cover; those of `e` itself are atoms.
                    if *decl.index() >= mvar_counter_saved {
                        match discharge(d, dis, decl.r#type().clone())?.view() {
                            DischargeResultView::Failed { context_dependent } => {
                                is_cd = is_cd || context_dependent;
                                return Ok(mk_rfl_result_cd(is_cd));
                            }
                            DischargeResultView::Solved {
                                proof,
                                context_dependent,
                            } => {
                                is_cd = is_cd || context_dependent;
                                let proof = proof.clone();
                                // `Theorem.rhsVarMask` exists from v4.34 (Sym.Simp is held on
                                // v4.33, spec 036).
                                let mask_v433 = Nat::small(0);
                                let _ = &mask_v433;
                                let mask = thm.rhs_var_mask();
                                let val = meta(d).instantiate_mvars(proof);
                                let val =
                                    if slean_init::arith::init::data::nat::bitwise::basic::test_bit(
                                        mask,
                                        &Nat::from_u64(i as u64),
                                    ) {
                                        share_common(sym(d), val)?
                                    } else {
                                        val
                                    };
                                crate::meta::imports::mvar_id_assign(
                                    meta(d),
                                    mvar_id.clone(),
                                    val.clone(),
                                )?;
                                args[i] = val;
                            }
                            DischargeResultView::_Phantom(..) => unreachable!(),
                        }
                    }
                }
            } else if arg.has_mvar() {
                args[i] = instantiate_mvars_s(sym(d), arg)?;
            }
        }
        let us_l = us
            .into_iter()
            .rev()
            .fold(lean_types::List::nil(), |l, u| lean_types::List::cons(u, l));
        let args = LArray::from_vec(args);
        let proof = mk_value(thm.expr(), thm.pattern(), &us_l, &args);
        let rhs = crate::meta::imports::expr_instantiate_level_params(
            thm.rhs(),
            thm.pattern().level_params(),
            &us_l,
        );
        let rhs = share(sym(d), rhs)?;
        let expr = instantiate_rev_beta_s(sym(d), &rhs, &args)?;
        if is_same_expr(e, &expr) {
            return Ok(mk_rfl_result_cd(is_cd));
        }
        if !check_perm(meta(d), thm.perm(), e, &expr)? {
            return Ok(mk_rfl_result_cd(is_cd));
        }
        Ok(SResult::step(expr, proof, false, is_cd))
    })
}

fn is_rfl(r: &SResult) -> bool {
    matches!(r.view(), ResultView::Rfl { .. })
}

/// `rewriteUsing candidates e d anyCD` (private): the first candidate that rewrites `e`, and
/// whether any attempt was context dependent (a result after a context-dependent failure is
/// context dependent too: elsewhere the earlier theorem might apply).
fn rewrite_using(
    d: &mut SimpM<'_>,
    candidates: &LArray<lean_types::Prod<Theorem, Nat>>,
    e: &Expr,
    dis: &Obj,
    any_cd: bool,
) -> Res<(SResult, bool)> {
    let mut any_cd = any_cd;
    for c in candidates.iter() {
        let thm = c.fst().clone();
        let num_extra = c.snd().to_u64().map_or(usize::MAX, |v| v as usize);
        let result = if num_extra == 0 {
            theorem_rewrite(d, &thm, e, dis)?
        } else {
            crate::sym::simp::app::simp_over_applied(
                d,
                e,
                num_extra,
                &mut |d: &mut SimpM<'_>, e: &Expr| theorem_rewrite(d, &thm, e, dis),
            )?
        };
        any_cd = any_cd || result_is_context_dependent(&result);
        if !is_rfl(&result) {
            let result = if any_cd && !result_is_context_dependent(&result) {
                result_with_context_dependent(result)
            } else {
                result
            };
            return Ok((result, any_cd));
        }
    }
    Ok((mk_rfl_result_cd(any_cd), any_cd))
}

/// `thms.rewrite d e`: `e` rewritten by the first applicable theorem of `thms`, the fallback
/// theorems only when no other one rewrites it.
pub fn theorems_rewrite(d: &mut SimpM<'_>, thms: &Theorems, dis: &Obj, e: &Expr) -> Res<SResult> {
    let mctx = meta(d).mctx();
    let cands = crate::sym::simp::theorems::theorems_get_match_with_extra(thms, &mctx, e);
    let (result, any_cd) = rewrite_using(d, &cands, e, dis, false)?;
    if is_rfl(&result) {
        if !thms.fallback().root().is_empty() {
            let mctx = meta(d).mctx();
            let cands =
                crate::sym::simp::theorems::theorems_get_fallback_match_with_extra(thms, &mctx, e);
            return Ok(rewrite_using(d, &cands, e, dis, any_cd)?.0);
        }
    }
    Ok(result)
}

// ----- entries (the compiled signatures' argument forms)

/// `mkValue expr pattern us args`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Rewrite.0.Lean.Meta.Sym.Simp.mkValue",
    boxed
)]
pub fn entry_mk_value(
    expr: Expr,
    pattern: Pattern,
    us: lean_types::List<Level>,
    args: &LArray<Expr>,
) -> Expr {
    mk_value(&expr, &pattern, &us, args)
}

/// `Theorem.rewrite thm e d`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Theorem.rewrite", boxed)]
pub fn entry_theorem_rewrite(d: &mut SimpM<'_>, thm: Theorem, e: Expr, dis: Obj) -> Res<SResult> {
    theorem_rewrite(d, &thm, &e, &dis)
}

/// `Theorem.rewrite.checkPerm perm e result`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Rewrite.0.Lean.Meta.Sym.Simp.Theorem.rewrite.checkPerm",
    boxed
)]
pub fn entry_check_perm(m: &mut MetaM<'_>, perm: bool, e: Expr, result: Expr) -> Res<bool> {
    check_perm(m, perm, &e, &result)
}

/// `rewriteUsing candidates e d anyCD`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Rewrite.0.Lean.Meta.Sym.Simp.rewriteUsing",
    boxed
)]
pub fn entry_rewrite_using(
    d: &mut SimpM<'_>,
    candidates: &LArray<lean_types::Prod<Theorem, Nat>>,
    e: Expr,
    dis: Obj,
    any_cd: bool,
) -> Res<lean_types::Prod<SResult, lean_types::Boxed<bool>>> {
    let (r, cd) = rewrite_using(d, candidates, &e, &dis, any_cd)?;
    Ok(lean_types::Prod::new(r, lean_types::Boxed::new(cd)))
}

/// `Theorems.rewrite thms d e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.Theorems.rewrite", boxed)]
pub fn entry_theorems_rewrite(
    d: &mut SimpM<'_>,
    thms: &Theorems,
    dis: Obj,
    e: Expr,
) -> Res<SResult> {
    theorems_rewrite(d, thms, &dis, &e)
}
