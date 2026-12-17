//! Port of `simpHaveTelescope` and its helpers from Lean v4.36.0's
//! `src/Lean/Meta/HaveTelescope.lean` (Copyright Microsoft Corporation, Apache 2.0) for `SimpM`
//! (its `MonadSimp` instance from `Simp/Main.lean`: `simp`, `dsimp`, `withNewLemmas`), and the
//! `Simp.simpHaveTelescope` adapter. The telescope analysis is slean-meta's `have_telescope`.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::m;
use crate::meta::have_telescope::HaveTelescopeInfo;
use crate::simp::runtime::*;
use crate::simp::types::{R, mk_result};
use lean_obj::{LArray, Nat};
use lean_types::lean::meta::tactic::simp::types::Result as SimpResult;

crate::static_name! {
    N_HAVE_UNUSED_DEP = "have_unused_dep'";
    N_HAVE_UNUSED = "have_unused'";
    N_HAVE_BODY_CONGR_DEP = "have_body_congr_dep'";
    N_HAVE_VAL_CONGR = "have_val_congr'";
    N_HAVE_BODY_CONGR = "have_body_congr'";
    N_HAVE_CONGR = "have_congr'";
    N_EQ_REFL = "Eq.refl";
    N_EQ_TRANS = "Eq.trans";
    N_EQ = "Eq";
    N_ID = "id";
    N_SIMP_LET_UNUSED_DUMMY = "_simp_let_unused_dummy";
}

/// `MonadSimp.Result`.
pub enum MonadSimpResult {
    Rfl,
    Step(Expr, Expr),
}

/// `ZetaUnusedMode`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ZetaUnusedMode {
    No,
    SinglePass,
    TwoPasses,
}

/// `SimpHaveResult`.
struct SimpHaveResult {
    expr: Expr,
    expr_type: Expr,
    expr_init: Expr,
    expr_result: Expr,
    proof: Expr,
    modified: bool,
}

fn us(a: &Level, b: &Level) -> List<Level> {
    List::cons(a.clone(), List::cons(b.clone(), List::nil()))
}

fn c(n: &Name, levels: List<Level>) -> Expr {
    Expr::r#const(n.clone(), levels)
}

fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

fn lam(n: &Name, t: &Expr, b: Expr) -> Expr {
    Expr::lam(
        n.clone(),
        t.clone(),
        b,
        lean_types::lean::expr::BinderInfo::Default,
    )
}

fn eq_refl(u: &Level, ty: Expr, e: Expr) -> Expr {
    app_n(
        c(N_EQ_REFL.get(), List::cons(u.clone(), List::nil())),
        &[ty, e],
    )
}

fn lower1(e: &Expr) -> Expr {
    slean_leanobj::loose_bvars::lower(e, &Nat::small(1), &Nat::small(1))
}

fn abstract_xs(e: &Expr, xs: &[Expr]) -> Expr {
    slean_leanobj::abstract_::abstract_(e, &LArray::from_vec(xs.to_vec()))
}

/// `MonadSimp.simp e` for `SimpM`.
fn monad_simp(m: &mut SimpM<'_>, e: &Expr) -> R<MonadSimpResult> {
    let r = crate::simp::types::simp(m, e.clone())?;
    if r.expr() == e {
        return Ok(MonadSimpResult::Rfl);
    }
    let p = crate::simp::types::result_get_proof(m.meta_m(), &r)?;
    Ok(MonadSimpResult::Step(r.expr().clone(), p))
}

/// `withExistingLocalDecls [decl] k` seen from `SimpM` (`withExistingLocalDeclsImp`, then
/// `withLocalInstancesImp`).
fn with_existing_local_decl<T>(
    m: &mut SimpM<'_>,
    decl: &lean_types::lean::local_context::LocalDecl,
    k: impl FnOnce(&mut SimpM<'_>) -> R<T>,
) -> R<T> {
    use crate::meta::basic::{LocalDeclExt as _, MetaOps as _};
    use lean_types::lean::meta::basic::ContextApi as _;
    use lean_types::lean::metavar_context::LocalInstanceApi as _;
    let lctx = crate::data::vocab::local_context::add_decl(m.meta_m().lctx().clone(), decl.clone());
    let ctx1 = crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_lctx(lctx);
    crate::simp::main::with_meta_ctx(m, &ctx1, |m| {
        let mut insts = m.meta_m().local_instances().clone();
        let size = insts.len();
        if !crate::data::vocab::local_context::is_implementation_detail(decl) {
            if let Some(cn) = m.meta_m().is_class(decl.type_().clone())? {
                let fid = decl.fvar_id().clone();
                if !insts.iter().any(|li| li.fvar().fvar_id() == &fid) {
                    insts = insts.push(lean_types::lean::metavar_context::LocalInstance::mk(
                        cn,
                        crate::data::vocab::local_context::to_expr(decl.clone()),
                    ));
                }
            }
        }
        if insts.len() == size {
            k(m)
        } else {
            let ctx2 =
                crate::core::rt::core_m::copy_of(m.meta_m().ctx()).with_local_instances(insts);
            crate::simp::main::with_meta_ctx(m, &ctx2, k)
        }
    })
}

/// `simpHaveTelescopeAux info fixed used e i xs`.
fn simp_have_telescope_aux(
    m: &mut SimpM<'_>,
    info: &HaveTelescopeInfo,
    fixed: &[bool],
    used: &[bool],
    e: &Expr,
    i: usize,
    xs: &mut Vec<Expr>,
) -> R<SimpHaveResult> {
    if i < info.have_info.len() {
        let hinfo = &info.have_info[i];
        let x = crate::data::vocab::local_context::to_expr(hinfo.decl.clone());
        let val = crate::data::vocab::local_context::value(&hinfo.decl, true);
        let ExprView::LetE {
            decl_name: n,
            r#type: t,
            value: v,
            body: b,
            nondep: true,
        } = e.view()
        else {
            unreachable!("simpHaveTelescopeAux: a have")
        };
        let (n, t, v, b) = (n.clone(), t.clone(), v.clone(), b.clone());
        let lvls = us(&hinfo.level, &info.level);
        if !used.get(i).copied().unwrap_or(true) {
            crate::simp::main::trace_debug(m, || {
                m!("have telescope; unused ", n.clone(), " := ", val.clone())
            })?;
            let dummy = Expr::r#const(N_SIMP_LET_UNUSED_DUMMY.get().clone(), List::nil());
            xs.push(dummy);
            let rb = simp_have_telescope_aux(m, info, fixed, used, &b, i + 1, xs)?;
            xs.pop();
            let expr = lower1(&rb.expr);
            let expr_type = lower1(&rb.expr_type);
            let expr_init = Expr::app(lam(&n, &t, rb.expr_init.clone()), v.clone());
            let expr_result = lower1(&rb.expr_result);
            let proof = if rb.modified {
                app_n(
                    c(N_HAVE_UNUSED_DEP.get(), lvls),
                    &[
                        t.clone(),
                        expr_type.clone(),
                        v.clone(),
                        lam(&n, &t, rb.expr_init),
                        expr.clone(),
                        lam(&n, &t, rb.proof),
                    ],
                )
            } else {
                app_n(
                    c(N_HAVE_UNUSED.get(), lvls),
                    &[
                        t.clone(),
                        expr_type.clone(),
                        v.clone(),
                        expr.clone(),
                        expr.clone(),
                        eq_refl(&info.level, expr_type.clone(), expr.clone()),
                    ],
                )
            };
            return Ok(SimpHaveResult {
                expr,
                expr_type,
                expr_init,
                expr_result,
                proof,
                modified: true,
            });
        }
        if fixed.get(i).copied().unwrap_or(true) {
            let val2 = crate::simp::types::dsimp(m, val.clone())?;
            crate::simp::main::trace_debug(m, || {
                m!(
                    "have telescope; fixed ",
                    n.clone(),
                    " := ",
                    val.clone(),
                    " => ",
                    val2.clone()
                )
            })?;
            let v_modified = val != val2;
            let v2 = if v_modified {
                abstract_xs(&val2, xs)
            } else {
                v.clone()
            };
            let decl = hinfo.decl.clone();
            return with_existing_local_decl(m, &decl, |m| {
                crate::simp::main::with_new_lemmas(m, std::slice::from_ref(&x), |m| {
                    xs.push(x.clone());
                    let rb = simp_have_telescope_aux(m, info, fixed, used, &b, i + 1, xs);
                    xs.pop();
                    let rb = rb?;
                    let expr = Expr::app(lam(&n, &t, rb.expr.clone()), v2.clone());
                    let expr_type = Expr::app(lam(&n, &t, rb.expr_type.clone()), v2.clone());
                    let expr_init = Expr::app(lam(&n, &t, rb.expr_init.clone()), v.clone());
                    let expr_result = Expr::let_e(
                        n.clone(),
                        t.clone(),
                        v2.clone(),
                        rb.expr_result.clone(),
                        true,
                    );
                    if rb.modified {
                        let proof = app_n(
                            c(N_HAVE_BODY_CONGR_DEP.get(), lvls.clone()),
                            &[
                                t.clone(),
                                lam(&n, &t, rb.expr_type),
                                v2.clone(),
                                lam(&n, &t, rb.expr_init),
                                lam(&n, &t, rb.expr),
                                lam(&n, &t, rb.proof),
                            ],
                        );
                        Ok(SimpHaveResult {
                            expr,
                            expr_type,
                            expr_init,
                            expr_result,
                            proof,
                            modified: true,
                        })
                    } else {
                        let proof = eq_refl(&info.level, expr_type.clone(), expr.clone());
                        Ok(SimpHaveResult {
                            expr,
                            expr_type,
                            expr_init,
                            expr_result,
                            proof,
                            modified: v_modified,
                        })
                    }
                })
            });
        }
        let (v2, val_modified, vproof) = match monad_simp(m, &val)? {
            MonadSimpResult::Rfl => (
                v.clone(),
                false,
                app_n(
                    c(
                        N_EQ_REFL.get(),
                        List::cons(hinfo.level.clone(), List::nil()),
                    ),
                    &[t.clone(), v.clone()],
                ),
            ),
            MonadSimpResult::Step(val2, h) => {
                crate::simp::main::trace_debug(m, || {
                    m!(
                        "have telescope; non-fixed ",
                        n.clone(),
                        " := ",
                        val.clone(),
                        " => ",
                        val2.clone()
                    )
                })?;
                (abstract_xs(&val2, xs), true, abstract_xs(&h, xs))
            }
        };
        let decl = hinfo.decl.clone();
        return with_existing_local_decl(m, &decl, |m| {
            crate::simp::main::with_new_lemmas(m, std::slice::from_ref(&x), |m| {
                xs.push(x.clone());
                let rb = simp_have_telescope_aux(m, info, fixed, used, &b, i + 1, xs);
                xs.pop();
                let rb = rb?;
                let expr = Expr::app(lam(&n, &t, rb.expr.clone()), v2.clone());
                let expr_type = lower1(&rb.expr_type);
                let expr_init = Expr::app(lam(&n, &t, rb.expr_init.clone()), v.clone());
                let expr_result = Expr::let_e(
                    n.clone(),
                    t.clone(),
                    v2.clone(),
                    rb.expr_result.clone(),
                    true,
                );
                match (val_modified, rb.modified) {
                    (false, false) => {
                        let proof = eq_refl(&info.level, expr_type.clone(), expr.clone());
                        Ok(SimpHaveResult {
                            expr,
                            expr_type,
                            expr_init,
                            expr_result,
                            proof,
                            modified: false,
                        })
                    }
                    (true, false) => {
                        let proof = app_n(
                            c(N_HAVE_VAL_CONGR.get(), lvls.clone()),
                            &[
                                t.clone(),
                                expr_type.clone(),
                                v.clone(),
                                v2.clone(),
                                lam(&n, &t, rb.expr_init),
                                vproof.clone(),
                            ],
                        );
                        Ok(SimpHaveResult {
                            expr,
                            expr_type,
                            expr_init,
                            expr_result,
                            proof,
                            modified: true,
                        })
                    }
                    (false, true) => {
                        let proof = app_n(
                            c(N_HAVE_BODY_CONGR.get(), lvls.clone()),
                            &[
                                t.clone(),
                                expr_type.clone(),
                                v.clone(),
                                lam(&n, &t, rb.expr_init),
                                lam(&n, &t, rb.expr),
                                lam(&n, &t, rb.proof),
                            ],
                        );
                        Ok(SimpHaveResult {
                            expr,
                            expr_type,
                            expr_init,
                            expr_result,
                            proof,
                            modified: true,
                        })
                    }
                    (true, true) => {
                        let proof = app_n(
                            c(N_HAVE_CONGR.get(), lvls.clone()),
                            &[
                                t.clone(),
                                expr_type.clone(),
                                v.clone(),
                                v2.clone(),
                                lam(&n, &t, rb.expr_init),
                                lam(&n, &t, rb.expr),
                                vproof.clone(),
                                lam(&n, &t, rb.proof),
                            ],
                        );
                        Ok(SimpHaveResult {
                            expr,
                            expr_type,
                            expr_init,
                            expr_result,
                            proof,
                            modified: true,
                        })
                    }
                }
            })
        });
    }
    crate::simp::main::trace_debug(m, || {
        m!("have telescope; simplifying body ", info.body.clone())
    })?;
    let expr_type = abstract_xs(&info.body_type, xs);
    match monad_simp(m, &info.body)? {
        MonadSimpResult::Rfl => {
            let proof = eq_refl(&info.level, expr_type.clone(), e.clone());
            Ok(SimpHaveResult {
                expr: e.clone(),
                expr_type,
                expr_init: e.clone(),
                expr_result: e.clone(),
                proof,
                modified: false,
            })
        }
        MonadSimpResult::Step(body2, h) => {
            let expr = abstract_xs(&body2, xs);
            let proof = abstract_xs(&h, xs);
            if let Some(r) = detect_simp_have_lemma(&proof, &expr_type, &expr) {
                return Ok(r);
            }
            Ok(SimpHaveResult {
                expr: expr.clone(),
                expr_type,
                expr_init: e.clone(),
                expr_result: expr,
                proof,
                modified: true,
            })
        }
    }
}

/// `detectSimpHaveLemma proof`.
fn detect_simp_have_lemma(proof: &Expr, expr_type: &Expr, expr: &Expr) -> Option<SimpHaveResult> {
    let match_expr = |e: &Expr, cn: &Name, n: usize| -> Option<Vec<Expr>> {
        crate::meta::expr_match::safe::app_args(e, cn, n)
    };
    let a = match_expr(proof, N_ID.get(), 2)?;
    let (eq, proof1) = (a[0].clone(), a[1].clone());
    if !crate::data::vocab::expr::is_app_of_arity(&eq, N_EQ.get(), Nat::small(3)) {
        return None;
    }
    let a = match_expr(&proof1, N_ID.get(), 2)?;
    let (eq1, proof2) = (a[0].clone(), a[1].clone());
    let a = match_expr(&eq1, N_EQ.get(), 3)?;
    let (lhs, rhs) = (a[1].clone(), a[2].clone());
    let ExprView::Const { decl_name, .. } = proof2.get_app_fn().view() else {
        return None;
    };
    let ok = [
        &N_HAVE_UNUSED_DEP,
        &N_HAVE_UNUSED,
        &N_HAVE_BODY_CONGR_DEP,
        &N_HAVE_VAL_CONGR,
        &N_HAVE_BODY_CONGR,
        &N_HAVE_CONGR,
    ]
    .iter()
    .any(|n| *n.get() == *decl_name);
    if !ok {
        return None;
    }
    Some(SimpHaveResult {
        expr: rhs,
        expr_type: expr_type.clone(),
        expr_init: lhs,
        expr_result: expr.clone(),
        proof: proof2,
        modified: true,
    })
}

/// `SimpHaveResult.toResult u source result keepUnused`.
fn to_result(
    m: &mut SimpM<'_>,
    u: &Level,
    source: &Expr,
    r: SimpHaveResult,
    keep_unused: bool,
) -> R<MonadSimpResult> {
    let eq = |ty: &Expr, a: &Expr, b: &Expr| {
        app_n(
            c(N_EQ.get(), List::cons(u.clone(), List::nil())),
            &[ty.clone(), a.clone(), b.clone()],
        )
    };
    if r.modified {
        let inner = crate::meta::app_builder::mk_expected_prop_hint(
            r.proof.clone(),
            eq(&r.expr_type, &r.expr_init, &r.expr),
        );
        let proof = crate::meta::app_builder::mk_expected_prop_hint(
            inner,
            eq(&r.expr_type, source, &r.expr_result),
        );
        if keep_unused {
            return Ok(MonadSimpResult::Step(r.expr_result, proof));
        }
        let res2 = crate::meta::have_telescope::zeta_unused(m.meta_m(), &r.expr_result)?;
        if res2 == r.expr_result {
            return Ok(MonadSimpResult::Step(r.expr_result, proof));
        }
        let proof = app_n(
            c(N_EQ_TRANS.get(), List::cons(u.clone(), List::nil())),
            &[
                r.expr_type.clone(),
                source.clone(),
                r.expr_result.clone(),
                res2.clone(),
                proof,
                eq_refl(u, r.expr_type.clone(), res2.clone()),
            ],
        );
        return Ok(MonadSimpResult::Step(res2, proof));
    }
    if keep_unused {
        return Ok(MonadSimpResult::Rfl);
    }
    let res = crate::meta::have_telescope::zeta_unused(m.meta_m(), source)?;
    if res == *source {
        return Ok(MonadSimpResult::Rfl);
    }
    let proof = eq_refl(u, r.expr_type.clone(), res.clone());
    Ok(MonadSimpResult::Step(res, proof))
}

/// `Meta.simpHaveTelescope e zetaUnusedMode` for `SimpM`.
pub fn meta_simp_have_telescope(
    m: &mut SimpM<'_>,
    e: &Expr,
    mode: ZetaUnusedMode,
) -> R<MonadSimpResult> {
    let info = crate::meta::have_telescope::get_have_telescope_info(m.meta_m(), e)?;
    let (fixed, used) = info.compute_fixed_used(matches!(
        mode,
        ZetaUnusedMode::No | ZetaUnusedMode::TwoPasses
    ));
    let mut xs = Vec::with_capacity(info.have_info.len());
    let r = simp_have_telescope_aux(m, &info, &fixed, &used, e, 0, &mut xs)?;
    let level = info.level.clone();
    to_result(
        m,
        &level,
        e,
        r,
        matches!(mode, ZetaUnusedMode::No | ZetaUnusedMode::SinglePass),
    )
}

/// `Simp.simpHaveTelescope e`.
pub fn simp_have_telescope(m: &mut SimpM<'_>, e: &Expr) -> R<SimpResult> {
    let mode = if m.simp_ctx().config().zeta_unused() {
        ZetaUnusedMode::SinglePass
    } else {
        ZetaUnusedMode::No
    };
    match meta_simp_have_telescope(m, e, mode)? {
        MonadSimpResult::Rfl => Ok(mk_result(e.clone(), None, true)),
        MonadSimpResult::Step(e2, h) => {
            let opts = {
                use crate::core::rt::core_m::CoreOps as _;
                m.meta_m().inner().options().clone()
            };
            if crate::simp::main::option_bool(
                &opts,
                crate::lean_globals::lean::meta::tactic::simp::main::HAVE.get(),
            ) {
                let all = lean_types::init::meta_types::TransparencyMode::All;
                crate::meta::check::check(m.meta_m(), &e2, all)?;
                crate::meta::check::check(m.meta_m(), &h, all)?;
            }
            Ok(mk_result(e2, Some(h), true))
        }
    }
}

/// The compiled entries.
pub mod exports {
    use super::*;

    /// `Lean.Meta.Simp.simpHaveTelescope`.
    #[lean_obj::lean_export("Lean.Meta.Simp.simpHaveTelescope", monad = MetaSimpM, boxed)]
    pub fn simp_have_telescope(m: &mut SimpM<'_>, e: Expr) -> R<SimpResult> {
        super::simp_have_telescope(m, &e)
    }
}
