//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Simp/App.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): simplifying the arguments of an application and building its
//! congruence proof, by the function's `CongrInfo` (a fixed prefix, interlaced rewritable
//! arguments, or a congruence theorem), without inferring the type of any proof.
//!
//! `simpOverApplied` and `propagateOverApplied` take a Rust closure; their compiled entries wrap
//! the compiled one they are given. Safe code over lean-types handles;
//! its C entries are generated (by its `#[lean_export]` attributes).

use crate::core::rt::views::ExprExt;
use crate::name;
use crate::sym::alpha_share_builder::mk_app_s;
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::infer_type::{get_level, infer_type, mk_eq_refl};
use crate::sym::simp::congr_info::get_congr_info;
use crate::sym::simp::simp_m::{
    Res, meta, mk_app_n, mk_const, mk_rfl_result_cd, result_is_context_dependent,
    result_with_context_dependent, simp, sym,
};
use crate::sym::sym_m::{is_def_eq_i, lean_panic, share, throw_error};
use lean_obj::{LArray, Nat};
use lean_types::Boxed;
use lean_types::BoxedApi;
use lean_types::lean::data::l_option::LOptionView;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::meta::congr_theorems::{CongrArgKind, CongrTheorem};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::lean::meta::sym::sym_m::CongrInfoView;
use lean_types::monad::{SimpM, SymM};
use lean_types::prelude::*;

name! {
    CONGR_FUN_PRIME = "congrFun'",
    CONGR_ARG = "congrArg",
    CONGR = "congr",
    CONGR_FUN = "congrFun",
    EQ = "Eq",
}

/// The module and private prefix of this file's panics.
const MODULE: &str = "Lean.Meta.Sym.Simp.App";
const PRIVATE: &str = "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.";

/// `unreachable!` in `decl` (private) at `line:col`.
fn unreachable_msg(decl: &str, line: u32, col: u32) -> String {
    format!("PANIC at {PRIVATE}{decl} {MODULE}:{line}:{col}: unreachable code has been reached")
}

/// `unreachable!` at a `SimpM` type: the panic, then `SimpM`'s `default`.
fn unreachable_simp<T>(d: &mut SimpM<'_>, decl: &str, line: u32, col: u32) -> Res<T> {
    crate::sym::simp::simp_m::panic_default(d, &unreachable_msg(decl, line, col))
}

/// `unreachable!` at a `SymM` type: the panic, then `SymM`'s `default`.
fn unreachable_sym<T>(s: &mut SymM<'_>, decl: &str, line: u32, col: u32) -> Res<T> {
    crate::sym::sym_m::panic_default(s, &unreachable_msg(decl, line, col))
}

/// `Result.rfl` with its default flags.
fn rfl() -> SResult {
    SResult::rfl(false, false)
}

/// `e.bindingBody!`: the body, or Lean's panic and `default` (`.bvar 0`).
fn binding_body_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { body, .. } | ExprView::Lam { body, .. } => body.clone(),
        _ => {
            lean_panic("PANIC at Lean.Expr.bindingBody! Lean.Expr:1079:23: binding expected");
            Expr::bvar(Nat::small(0))
        }
    }
}

/// `e.bindingDomain!`: the domain, or Lean's panic and `default` (`.bvar 0`).
fn binding_domain_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::ForallE { binder_type, .. } | ExprView::Lam { binder_type, .. } => {
            binder_type.clone()
        }
        _ => {
            lean_panic("PANIC at Lean.Expr.bindingDomain! Lean.Expr:1074:23: binding expected");
            Expr::bvar(Nat::small(0))
        }
    }
}

/// `e.appFn!`: the function, or Lean's panic and `default` (`.bvar 0`).
fn app_fn_bang(e: &Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, .. } => r#fn.clone(),
        _ => {
            lean_panic("PANIC at Lean.Expr.appFn! Lean.Expr:974:15: application expected");
            Expr::bvar(Nat::small(0))
        }
    }
}

/// `mkCongr e f a fr ar` (`e = f a`): the congruence result from those of `f` and `a`
/// (`congrFun'`, `congrArg` or `congr`).
pub fn mk_congr(
    s: &mut SymM<'_>,
    e: &Expr,
    f: &Expr,
    a: &Expr,
    fr: &SResult,
    ar: &SResult,
) -> Res<SResult> {
    // `mkCongrPrefix declName`.
    let mk_congr_prefix = |s: &mut SymM<'_>, decl: &lean_types::init::prelude::Name| -> Res<Expr> {
        let alpha = infer_type(s, a.clone())?;
        let u = get_level(s, alpha.clone())?;
        let beta = infer_type(s, e.clone())?;
        let v = get_level(s, beta.clone())?;
        Ok(mk_app_n(mk_const(decl, vec![u, v]), vec![alpha, beta]))
    };
    match (fr.view(), ar.view()) {
        (
            ResultView::Rfl {
                context_dependent: cd1,
                ..
            },
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
        ) => Ok(mk_rfl_result_cd(cd1 || cd2)),
        (
            ResultView::Step {
                e_prime: f2,
                proof: hf,
                context_dependent: cd1,
                ..
            },
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
        ) => {
            let e2 = mk_app_s(s, f2.clone(), a.clone())?;
            let p = mk_congr_prefix(s, CONGR_FUN_PRIME.get())?;
            let h = mk_app_n(p, vec![f.clone(), f2.clone(), hf.clone(), a.clone()]);
            Ok(SResult::step(e2, h, false, cd1 || cd2))
        }
        (
            ResultView::Rfl {
                context_dependent: cd1,
                ..
            },
            ResultView::Step {
                e_prime: a2,
                proof: ha,
                context_dependent: cd2,
                ..
            },
        ) => {
            let e2 = mk_app_s(s, f.clone(), a2.clone())?;
            let p = mk_congr_prefix(s, CONGR_ARG.get())?;
            let h = mk_app_n(p, vec![a.clone(), a2.clone(), f.clone(), ha.clone()]);
            Ok(SResult::step(e2, h, false, cd1 || cd2))
        }
        (
            ResultView::Step {
                e_prime: f2,
                proof: hf,
                context_dependent: cd1,
                ..
            },
            ResultView::Step {
                e_prime: a2,
                proof: ha,
                context_dependent: cd2,
                ..
            },
        ) => {
            let e2 = mk_app_s(s, f2.clone(), a2.clone())?;
            let p = mk_congr_prefix(s, CONGR.get())?;
            let h = mk_app_n(
                p,
                vec![
                    f.clone(),
                    f2.clone(),
                    a.clone(),
                    a2.clone(),
                    hf.clone(),
                    ha.clone(),
                ],
            );
            Ok(SResult::step(e2, h, false, cd1 || cd2))
        }
        _ => unreachable!(),
    }
}

/// `mkCongrArg e f a ar` (`e = f a`): `mkCongr` for an unchanged `f`.
pub fn mk_congr_arg(s: &mut SymM<'_>, e: &Expr, f: &Expr, a: &Expr, ar: &SResult) -> Res<SResult> {
    match ar.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => Ok(mk_rfl_result_cd(context_dependent)),
        ResultView::Step {
            e_prime: a2,
            proof: ha,
            context_dependent,
            ..
        } => {
            let alpha = infer_type(s, a.clone())?;
            let u = get_level(s, alpha.clone())?;
            let beta = infer_type(s, e.clone())?;
            let v = get_level(s, beta.clone())?;
            let e2 = mk_app_s(s, f.clone(), a2.clone())?;
            let h = mk_app_n(
                mk_const(CONGR_ARG.get(), vec![u, v]),
                vec![alpha, beta, a.clone(), a2.clone(), f.clone(), ha.clone()],
            );
            Ok(SResult::step(e2, h, false, context_dependent))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `mkCongrFun e f a f' hf done contextDependent` (private, `e = f a`): `congrFun hf a`.
#[allow(clippy::too_many_arguments)]
fn mk_congr_fun(
    s: &mut SymM<'_>,
    e: &Expr,
    f: &Expr,
    a: &Expr,
    f2: &Expr,
    hf: &Expr,
    done: bool,
    context_dependent: bool,
) -> Res<SResult> {
    let ft = infer_type(s, f.clone())?;
    let w = crate::meta::imports::whnf_d(s.inner_mut(), ft)?;
    let ExprView::ForallE {
        binder_name: x,
        body: beta_x,
        ..
    } = w.view()
    else {
        let msg = crate::m!(
            "failed to build congruence proof, function expected",
            crate::core::rt::message::indent_expr(f)
        );
        return throw_error(s, msg);
    };
    let (x, beta_x) = (x.clone(), beta_x.clone());
    let alpha = infer_type(s, a.clone())?;
    let u = get_level(s, alpha.clone())?;
    let et = infer_type(s, e.clone())?;
    let v = get_level(s, et)?;
    let beta = Expr::lam(x, alpha.clone(), beta_x, BinderInfo::Default);
    let e2 = mk_app_s(s, f2.clone(), a.clone())?;
    let h = mk_app_n(
        mk_const(CONGR_FUN.get(), vec![u, v]),
        vec![alpha, beta, f.clone(), f2.clone(), hf.clone(), a.clone()],
    );
    Ok(SResult::step(e2, h, done, context_dependent))
}

/// A simplification strategy for the function of an over-applied term.
pub type SimpFn<'f> = dyn FnMut(&mut SimpM<'_>, &Expr) -> Res<SResult> + 'f;

/// `simpOverApplied e numArgs simpFn`: `numArgs` trailing arguments peeled off, the rest
/// simplified with `simpFn`, the trailing arguments simplified and re-applied.
pub fn simp_over_applied(
    d: &mut SimpM<'_>,
    e: &Expr,
    num_args: usize,
    simp_fn: &mut SimpFn<'_>,
) -> Res<SResult> {
    fn visit(d: &mut SimpM<'_>, e: &Expr, i: usize, simp_fn: &mut SimpFn<'_>) -> Res<SResult> {
        if i == 0 {
            return simp_fn(d, e);
        }
        match e.view() {
            ExprView::Mdata { expr: b, .. } => visit(d, b, i, simp_fn),
            ExprView::App { r#fn: f, arg: a } => {
                let i = i - 1;
                let fr = visit(d, f, i, simp_fn)?;
                let ft = infer_type(sym(d), f.clone())?;
                let w = crate::meta::imports::whnf_d(meta(d), ft)?;
                let ExprView::ForallE {
                    binder_type: alpha,
                    body: beta,
                    ..
                } = w.view()
                else {
                    return unreachable_simp(d, "simpOverApplied.visit", 140, 55);
                };
                if !crate::data::vocab::expr::has_loose_bvars(beta) {
                    if crate::meta::infer_type::is_prop(meta(d), alpha)? {
                        mk_congr(sym(d), e, f, a, &fr, &rfl())
                    } else {
                        let ar = simp(d, a.clone())?;
                        mk_congr(sym(d), e, f, a, &fr, &ar)
                    }
                } else {
                    match fr.view() {
                        ResultView::Rfl {
                            context_dependent, ..
                        } => Ok(mk_rfl_result_cd(context_dependent)),
                        ResultView::Step {
                            e_prime,
                            proof,
                            context_dependent,
                            ..
                        } => {
                            mk_congr_fun(sym(d), e, f, a, e_prime, proof, false, context_dependent)
                        }
                        ResultView::_Phantom(..) => unreachable!(),
                    }
                }
            }
            _ => unreachable_simp(d, "simpOverApplied.visit", 152, 13),
        }
    }
    visit(d, e, num_args, simp_fn)
}

/// `propagateOverApplied e numArgs simpFn`: like `simpOverApplied`, but the trailing
/// arguments are only re-applied (`congrFun`), not simplified.
pub fn propagate_over_applied(
    d: &mut SimpM<'_>,
    e: &Expr,
    num_args: usize,
    simp_fn: &mut SimpFn<'_>,
) -> Res<SResult> {
    fn visit(d: &mut SimpM<'_>, e: &Expr, i: usize, simp_fn: &mut SimpFn<'_>) -> Res<SResult> {
        if i == 0 {
            return simp_fn(d, e);
        }
        let i = i - 1;
        match e.view() {
            ExprView::App { r#fn: f, arg: a } => {
                let r = visit(d, f, i, simp_fn)?;
                match r.view() {
                    ResultView::Rfl { .. } => Ok(r.clone()),
                    ResultView::Step {
                        e_prime,
                        proof,
                        done,
                        context_dependent,
                    } => mk_congr_fun(sym(d), e, f, a, e_prime, proof, done, context_dependent),
                    ResultView::_Phantom(..) => unreachable!(),
                }
            }
            _ => unreachable_simp(d, "propagateOverApplied.visit", 189, 13),
        }
    }
    visit(d, e, num_args, simp_fn)
}

/// `whnfToForall type` (private): `type` in weak head normal form, a `∀`, shared.
fn whnf_to_forall(s: &mut SymM<'_>, ty: &Expr) -> Res<Expr> {
    if ty.is_forall() {
        return Ok(ty.clone());
    }
    let ty = crate::meta::imports::whnf_d(s.inner_mut(), ty.clone())?;
    if !ty.is_forall() {
        let msg = crate::m!(
            "function type expected",
            crate::core::rt::message::indent_d(crate::core::rt::message::of_expr(&ty))
        );
        return throw_error(s, msg);
    }
    share(s, ty)
}

/// `getFnType e n` (private): the type of `e`, through the type of its function with `n`
/// fewer (non-dependent) arguments.
fn get_fn_type(s: &mut SymM<'_>, e: &Expr, n: usize) -> Res<Expr> {
    if n == 0 {
        return infer_type(s, e.clone());
    }
    let ty = get_fn_type(s, &app_fn_bang(e), n - 1)?;
    let w = whnf_to_forall(s, &ty)?;
    let ExprView::ForallE { body, .. } = w.view() else {
        return unreachable_sym(s, "getFnType", 220, 47);
    };
    Ok(body.clone())
}

/// `simpFixedPrefix e prefixSize suffixSize`: the `suffixSize` trailing arguments simplified,
/// the prefix kept.
pub fn simp_fixed_prefix(
    d: &mut SimpM<'_>,
    e: &Expr,
    prefix_size: usize,
    suffix_size: usize,
) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if num_args <= prefix_size {
        Ok(rfl())
    } else if num_args > prefix_size + suffix_size {
        simp_over_applied(d, e, num_args - prefix_size - suffix_size, &mut |d, e| {
            fixed_prefix_main(d, suffix_size, e)
        })
    } else {
        fixed_prefix_main(d, num_args - prefix_size, e)
    }
}

/// `simpFixedPrefix.main n e`.
fn fixed_prefix_main(d: &mut SimpM<'_>, n: usize, e: &Expr) -> Res<SResult> {
    Ok(fixed_prefix_go(d, n, e)?.0)
}

/// `simpFixedPrefix.go i e`: the result for the last `i` arguments, and the function type at
/// that position when the result is a step.
fn fixed_prefix_go(d: &mut SimpM<'_>, i: usize, e: &Expr) -> Res<(SResult, Expr)> {
    let default = || Expr::bvar(Nat::small(0));
    if i == 0 {
        return Ok((rfl(), default()));
    }
    let ExprView::App { r#fn: f, arg: a } = e.view() else {
        return unreachable_simp(d, "simpFixedPrefix.go", 267, 26);
    };
    let (f, a) = (f.clone(), a.clone());
    let (hf, f_type) = fixed_prefix_go(d, i - 1, &f)?;
    let ar = simp(d, a.clone())?;
    match (hf.view(), ar.view()) {
        (
            ResultView::Rfl {
                context_dependent: cd1,
                ..
            },
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
        ) => Ok((mk_rfl_result_cd(cd1 || cd2), default())),
        (
            ResultView::Step {
                e_prime: f2,
                proof: hf,
                context_dependent: cd1,
                ..
            },
            ResultView::Rfl {
                context_dependent: cd2,
                ..
            },
        ) => {
            let w = whnf_to_forall(sym(d), &f_type)?;
            let ExprView::ForallE {
                binder_type: alpha,
                body: beta,
                ..
            } = w.view()
            else {
                return unreachable_simp(d, "simpFixedPrefix.go", 274, 52);
            };
            let e2 = mk_app_s(sym(d), f2.clone(), a.clone())?;
            let u = get_level(sym(d), alpha.clone())?;
            let v = get_level(sym(d), beta.clone())?;
            let h = mk_app_n(
                mk_const(CONGR_FUN_PRIME.get(), vec![u, v]),
                vec![alpha.clone(), beta.clone(), f, f2.clone(), hf.clone(), a],
            );
            Ok((SResult::step(e2, h, false, cd1 || cd2), beta.clone()))
        }
        (
            ResultView::Rfl {
                context_dependent: cd1,
                ..
            },
            ResultView::Step {
                e_prime: a2,
                proof: ha,
                context_dependent: cd2,
                ..
            },
        ) => {
            let f_type = get_fn_type(sym(d), &f, i - 1)?;
            let w = whnf_to_forall(sym(d), &f_type)?;
            let ExprView::ForallE {
                binder_type: alpha,
                body: beta,
                ..
            } = w.view()
            else {
                return unreachable_simp(d, "simpFixedPrefix.go", 282, 52);
            };
            let e2 = mk_app_s(sym(d), f.clone(), a2.clone())?;
            let u = get_level(sym(d), alpha.clone())?;
            let v = get_level(sym(d), beta.clone())?;
            let h = mk_app_n(
                mk_const(CONGR_ARG.get(), vec![u, v]),
                vec![alpha.clone(), beta.clone(), a, a2.clone(), f, ha.clone()],
            );
            Ok((SResult::step(e2, h, false, cd1 || cd2), beta.clone()))
        }
        (
            ResultView::Step {
                e_prime: f2,
                proof: hf,
                context_dependent: cd1,
                ..
            },
            ResultView::Step {
                e_prime: a2,
                proof: ha,
                context_dependent: cd2,
                ..
            },
        ) => {
            let w = whnf_to_forall(sym(d), &f_type)?;
            let ExprView::ForallE {
                binder_type: alpha,
                body: beta,
                ..
            } = w.view()
            else {
                return unreachable_simp(d, "simpFixedPrefix.go", 289, 52);
            };
            let e2 = mk_app_s(sym(d), f2.clone(), a2.clone())?;
            let u = get_level(sym(d), alpha.clone())?;
            let v = get_level(sym(d), beta.clone())?;
            let h = mk_app_n(
                mk_const(CONGR.get(), vec![u, v]),
                vec![
                    alpha.clone(),
                    beta.clone(),
                    f,
                    f2.clone(),
                    a,
                    a2.clone(),
                    hf.clone(),
                    ha.clone(),
                ],
            );
            Ok((SResult::step(e2, h, false, cd1 || cd2), beta.clone()))
        }
        _ => unreachable!(),
    }
}

/// `simpInterlaced e rewritable`: the arguments marked rewritable simplified, the others
/// propagated by `congrFun`.
pub fn simp_interlaced(
    d: &mut SimpM<'_>,
    e: &Expr,
    rewritable: &LArray<Boxed<bool>>,
) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if num_args == 0 {
        Ok(rfl())
    } else if num_args > rewritable.len() {
        let n = rewritable.len();
        simp_over_applied(d, e, num_args - n, &mut |d, e| {
            interlaced_go(d, rewritable, n, e)
        })
    } else {
        interlaced_go(d, rewritable, num_args, e)
    }
}

/// `simpInterlaced.go i e`.
fn interlaced_go(
    d: &mut SimpM<'_>,
    rewritable: &LArray<Boxed<bool>>,
    i: usize,
    e: &Expr,
) -> Res<SResult> {
    if i == 0 {
        return Ok(rfl());
    }
    let ExprView::App { r#fn: f, arg: a } = e.view() else {
        return unreachable_simp(d, "simpInterlaced.go", 325, 13);
    };
    let fr = interlaced_go(d, rewritable, i - 1, f)?;
    let rw = rewritable.get(i - 1).is_some_and(|b| b.get());
    if rw {
        let ar = simp(d, a.clone())?;
        mk_congr(sym(d), e, f, a, &fr, &ar)
    } else {
        match fr.view() {
            ResultView::Rfl {
                context_dependent, ..
            } => Ok(mk_rfl_result_cd(context_dependent)),
            ResultView::Step {
                e_prime,
                proof,
                context_dependent,
                ..
            } => mk_congr_fun(sym(d), e, f, a, e_prime, proof, false, context_dependent),
            ResultView::_Phantom(..) => unreachable!(),
        }
    }
}

/// `pushResult argResults numEqs result` (private): `argResults` initialized lazily at the
/// first step.
fn push_result(mut arg_results: Vec<SResult>, num_eqs: usize, result: SResult) -> Vec<SResult> {
    match result.view() {
        ResultView::Rfl { .. } => {
            if !arg_results.is_empty() {
                arg_results.push(result);
            }
            arg_results
        }
        ResultView::Step { .. } => {
            if arg_results.len() < num_eqs {
                let mut v: Vec<SResult> = (0..num_eqs).map(|_| rfl()).collect();
                v.push(result);
                v
            } else {
                arg_results.push(result);
                arg_results
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// The kind of argument `i` of a congruence theorem (`argKinds[i]!`, `.fixed` when out of
/// bounds, after the panic).
fn arg_kind(kinds: &LArray<Boxed<CongrArgKind>>, i: usize) -> CongrArgKind {
    match kinds.get(i) {
        Some(k) => k.get(),
        None => {
            lean_panic("Error: index out of bounds");
            CongrArgKind::Fixed
        }
    }
}

/// `simpUsingCongrThm e thm` (private): the `.eq` arguments simplified, the proof by the
/// congruence theorem, the subsingleton instances re-synthesized when their types changed.
fn simp_using_congr_thm(
    d: &mut SimpM<'_>,
    e: &Expr,
    thm: &CongrTheorem,
    rhs_var_mask: &Nat,
) -> Res<SResult> {
    let arg_kinds = thm.arg_kinds().clone();
    let n = arg_kinds.len();
    let num_args = e.get_app_num_args();
    if num_args > n {
        simp_over_applied(d, e, num_args - n, &mut |d, e2| {
            simp_eq_args(
                d,
                e,
                thm,
                rhs_var_mask,
                &arg_kinds,
                e2,
                n.wrapping_sub(1),
                0,
                Vec::new(),
                false,
                false,
            )
        })
    } else if num_args < n {
        simp_over_applied(d, e, num_args, &mut |_, _| Ok(rfl()))
    } else {
        simp_eq_args(
            d,
            e,
            thm,
            rhs_var_mask,
            &arg_kinds,
            e,
            n.wrapping_sub(1),
            0,
            Vec::new(),
            false,
            false,
        )
    }
}

/// `simpUsingCongrThm.simpEqArgs e i numEqs argResults anyCD hasInst` (`e0` the term
/// `simpUsingCongrThm` started from; `hasInst`, v4.37's, whether a `.subsingletonInst` argument
/// was passed).
#[allow(clippy::too_many_arguments)]
fn simp_eq_args(
    d: &mut SimpM<'_>,
    e0: &Expr,
    thm: &CongrTheorem,
    rhs_var_mask: &Nat,
    arg_kinds: &LArray<Boxed<CongrArgKind>>,
    e: &Expr,
    i: usize,
    num_eqs: usize,
    arg_results: Vec<SResult>,
    any_cd: bool,
    has_inst: bool,
) -> Res<SResult> {
    match e.view() {
        ExprView::App { r#fn: f, arg: a } => {
            // `i - 1` on a `Nat`.
            let prev = i.saturating_sub(1);
            match arg_kind(arg_kinds, i) {
                CongrArgKind::SubsingletonInst => simp_eq_args(
                    d,
                    e0,
                    thm,
                    rhs_var_mask,
                    arg_kinds,
                    f,
                    prev,
                    num_eqs,
                    arg_results,
                    any_cd,
                    true,
                ),
                CongrArgKind::Fixed | CongrArgKind::Cast => simp_eq_args(
                    d,
                    e0,
                    thm,
                    rhs_var_mask,
                    arg_kinds,
                    f,
                    prev,
                    num_eqs,
                    arg_results,
                    any_cd,
                    has_inst,
                ),
                CongrArgKind::Eq => {
                    let r = simp(d, a.clone())?;
                    let cd = result_is_context_dependent(&r);
                    let arg_results = push_result(arg_results, num_eqs, r);
                    simp_eq_args(
                        d,
                        e0,
                        thm,
                        rhs_var_mask,
                        arg_kinds,
                        f,
                        prev,
                        num_eqs + 1,
                        arg_results,
                        any_cd || cd,
                        has_inst,
                    )
                }
                _ => unreachable_simp(d, "simpUsingCongrThm.simpEqArgs", 458, 13),
            }
        }
        _ => {
            if arg_results.is_empty() {
                Ok(mk_rfl_result_cd(any_cd))
            } else {
                let mut rs = arg_results;
                rs.reverse();
                let r = mk_non_rfl_result(d, e0, thm, rhs_var_mask, arg_kinds, &rs, has_inst)?;
                Ok(if any_cd && !result_is_context_dependent(&r) {
                    result_with_context_dependent(r)
                } else {
                    r
                })
            }
        }
    }
}

/// `simpUsingCongrThm`'s `mkNonRflResult argResults`: the theorem applied to the arguments
/// of `e` and the results of its `.eq` arguments (at least one a step).
fn mk_non_rfl_result(
    d: &mut SimpM<'_>,
    e: &Expr,
    thm: &CongrTheorem,
    rhs_var_mask: &Nat,
    arg_kinds: &LArray<Boxed<CongrArgKind>>,
    arg_results: &[SResult],
    has_inst: bool,
) -> Res<SResult> {
    let mut proof = thm.proof().clone();
    let mut ty = thm.r#type().clone();
    let mut j = 0usize;
    let mut subst: Vec<Expr> = Vec::new();
    // v4.37: `subst` with the original arguments in place of the simplified ones, kept only when
    // there is a `.subsingletonInst` argument (its class changed exactly when it differs between
    // the two instantiations), spec 036 FR4.
    let v437 = true;
    let keep_old = v437 && has_inst;
    let mut subst_old: Vec<Expr> = Vec::new();
    let args = e.get_app_args();
    for (arg, kind) in args.iter().zip(arg_kinds.iter()) {
        let arg = arg.clone();
        proof = Expr::app(proof, arg.clone());
        ty = binding_body_bang(&ty);
        match kind.get() {
            CongrArgKind::Fixed | CongrArgKind::Cast => {
                if keep_old {
                    subst_old.push(arg.clone());
                }
                subst.push(arg)
            }
            CongrArgKind::SubsingletonInst => {
                subst.push(arg.clone());
                if v437 {
                    subst_old.push(arg.clone());
                }
                let cls_new = slean_leanobj::instantiate::instantiate_rev(
                    &binding_domain_bang(&ty),
                    &LArray::from_vec(subst.clone()),
                );
                // v4.37 reuses the old instance only when its class is unchanged (structural
                // equality of the two instantiations); v4.36 compares `isDefEqI` with the old
                // instance's type.
                let reuse = if v437 {
                    let cls_old = slean_leanobj::instantiate::instantiate_rev(
                        &binding_domain_bang(&ty),
                        &LArray::from_vec(subst_old.clone()),
                    );
                    cls_new == cls_old
                } else {
                    let arg_ty = infer_type(sym(d), arg.clone())?;
                    is_def_eq_i(sym(d), arg_ty, cls_new.clone())?
                };
                let inst_new = if reuse {
                    arg
                } else {
                    match crate::meta::synth_instance::exports::try_synth_instance(
                        meta(d),
                        cls_new,
                        lean_types::Option::none(),
                    )?
                    .view()
                    {
                        LOptionView::Some { a0 } => a0.clone(),
                        _ => return Ok(rfl()),
                    }
                };
                proof = Expr::app(proof, inst_new.clone());
                if v437 {
                    subst_old.push(inst_new.clone());
                }
                subst.push(inst_new);
                ty = binding_body_bang(&ty);
            }
            CongrArgKind::Eq => {
                subst.push(arg.clone());
                if keep_old {
                    subst_old.push(arg.clone());
                }
                let r = match arg_results.get(j) {
                    Some(r) => r.clone(),
                    None => {
                        lean_panic("Error: index out of bounds");
                        rfl()
                    }
                };
                match r.view() {
                    ResultView::Rfl { .. } => {
                        let h = mk_eq_refl(sym(d), arg.clone())?;
                        proof = Expr::app(Expr::app(proof, arg.clone()), h.clone());
                        if keep_old {
                            subst_old.push(arg.clone());
                            subst_old.push(h.clone());
                        }
                        subst.push(arg);
                        subst.push(h);
                    }
                    ResultView::Step {
                        e_prime: arg2,
                        proof: h,
                        ..
                    } => {
                        subst.push(arg2.clone());
                        // Lean v4.38 (`App.lean`): a proof substituted into the RHS must be shared
                        // before rebuilding the application.
                        let bit_idx = subst.len();
                        let bit_set = if let Some(v) = rhs_var_mask.to_u64() {
                            bit_idx < 64 && ((v >> bit_idx) & 1) != 0
                        } else if let Some(limbs) = rhs_var_mask.limbs() {
                            let w = bit_idx / 64;
                            w < limbs.len() && ((limbs[w] >> (bit_idx % 64)) & 1) != 0
                        } else {
                            false
                        };
                        let h = if bit_set {
                            crate::sym::sym_m::share_common(sym(d), h.clone())?
                        } else {
                            h.clone()
                        };
                        proof = Expr::app(Expr::app(proof, arg2.clone()), h.clone());
                        if keep_old {
                            subst_old.push(arg.clone());
                            subst_old.push(h.clone());
                        }
                        subst.push(h);
                    }
                    ResultView::_Phantom(..) => unreachable!(),
                }
                ty = binding_body_bang(&binding_body_bang(&ty));
                j += 1;
            }
            _ => return unreachable_simp(d, "simpUsingCongrThm", 431, 13),
        }
    }
    let (fty, targs) = spine(&ty);
    let Some([_, _, rhs]) = app_of(&fty, &targs, EQ.get(), 3) else {
        return unreachable_simp(d, "simpUsingCongrThm", 432, 34);
    };
    let rhs = slean_leanobj::instantiate::instantiate_rev(rhs, &LArray::from_vec(subst));
    let has_cast = arg_kinds.iter().any(|k| k.get() == CongrArgKind::Cast);
    let rhs = if has_cast {
        crate::simp::types::exports::remove_unnecessary_casts(meta(d), rhs)?
    } else {
        rhs
    };
    let rhs = share(sym(d), rhs)?;
    let cd = arg_results.iter().any(result_is_context_dependent);
    Ok(SResult::step(rhs, proof, false, cd))
}

/// `simpAppArgs e`: the arguments of `e` simplified by its function's `CongrInfo`.
pub fn simp_app_args(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let f = e.get_app_fn().clone();
    // v4.37: an assigned metavariable head is instantiated first.
    if matches!(f.view(), ExprView::Mvar { .. })
        && let Some(e2) =
            crate::sym::instantiate_mvars_s::instantiate_assigned_mvar_head_s_q(sym(d), e)?
    {
        let h = mk_eq_refl(sym(d), e2.clone())?;
        return Ok(SResult::step(e2, h, false, false));
    }
    let info = get_congr_info(sym(d), f)?;
    match info.view() {
        CongrInfoView::None => Ok(rfl()),
        CongrInfoView::FixedPrefix {
            prefix_size,
            suffix_size,
        } => {
            let (p, s) = (nat_usize(prefix_size), nat_usize(suffix_size));
            simp_fixed_prefix(d, e, p, s)
        }
        CongrInfoView::Interlaced { rewritable } => simp_interlaced(d, e, rewritable),
        CongrInfoView::CongrTheorem { thm, rhs_var_mask } => {
            simp_using_congr_thm(d, e, thm, rhs_var_mask)
        }
        CongrInfoView::_Phantom(..) => unreachable!(),
    }
}

/// A `Nat` argument count (a small number).
fn nat_usize(n: &Nat) -> usize {
    n.to_u64().map_or(usize::MAX, |v| v as usize)
}

/// `simpAppArgRange e start stop`: only the arguments at positions `start ≤ i < stop`
/// simplified.
pub fn simp_app_arg_range(d: &mut SimpM<'_>, e: &Expr, start: usize, stop: usize) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if start >= stop {
        return crate::sym::simp::simp_m::panic_default(
            d,
            "PANIC at Lean.Meta.Sym.Simp.simpAppArgRange Lean.Meta.Sym.Simp.App:504:2: assertion violation: start < stop\n  ",
        );
    }
    if num_args < start {
        return Ok(rfl());
    }
    let num_args = num_args - start;
    let stop = stop - start;
    arg_range_visit(d, e, num_args, stop)
}

/// `simpAppArgRange.visit e i`.
fn arg_range_visit(d: &mut SimpM<'_>, e: &Expr, i: usize, stop: usize) -> Res<SResult> {
    if i == 0 {
        return Ok(rfl());
    }
    let i = i - 1;
    let ExprView::App { r#fn: f, arg: a } = e.view() else {
        return unreachable_simp(d, "simpAppArgRange.visit", 529, 11);
    };
    let fr = arg_range_visit(d, f, i, stop)?;
    // `skip`: the argument kept, the function's result propagated.
    let skip = |d: &mut SimpM<'_>| -> Res<SResult> {
        match fr.view() {
            ResultView::Rfl {
                context_dependent, ..
            } => Ok(mk_rfl_result_cd(context_dependent)),
            ResultView::Step {
                e_prime,
                proof,
                context_dependent,
                ..
            } => mk_congr_fun(sym(d), e, f, a, e_prime, proof, false, context_dependent),
            ResultView::_Phantom(..) => unreachable!(),
        }
    };
    if i < stop {
        let ft = infer_type(sym(d), f.clone())?;
        let w = crate::meta::imports::whnf_d(meta(d), ft)?;
        let ExprView::ForallE {
            binder_type: alpha,
            body: beta,
            ..
        } = w.view()
        else {
            return unreachable_simp(d, "simpAppArgRange.visit", 521, 55);
        };
        if !crate::data::vocab::expr::has_loose_bvars(beta) {
            if crate::meta::infer_type::is_prop(meta(d), alpha)? {
                mk_congr(sym(d), e, f, a, &fr, &rfl())
            } else {
                let ar = simp(d, a.clone())?;
                mk_congr(sym(d), e, f, a, &fr, &ar)
            }
        } else {
            skip(d)
        }
    } else {
        skip(d)
    }
}

// ----- C entries (the compiled signatures' argument forms)

/// `mkCongr e f a fr ar h`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.mkCongr", erased = [5], boxed, red_arg(x0, x1, x2, x3, x4, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_mk_congr(
    s: &mut SymM<'_>,
    e: Expr,
    f: Expr,
    a: Expr,
    fr: SResult,
    ar: SResult,
) -> Res<SResult> {
    mk_congr(s, &e, &f, &a, &fr, &ar)
}

/// `mkCongrArg e f a ar h`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.mkCongrArg", erased = [4], boxed, red_arg(x0, x1, x2, x3, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn entry_mk_congr_arg(
    s: &mut SymM<'_>,
    e: Expr,
    f: Expr,
    a: Expr,
    ar: SResult,
) -> Res<SResult> {
    mk_congr_arg(s, &e, &f, &a, &ar)
}

/// `mkCongrFun e f a f' hf h done contextDependent`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.mkCongrFun", erased = [5], boxed, red_arg(x0, x1, x2, x3, x4, x6, x7, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, x13 borrowed, void), red_arg_boxed)]
pub fn entry_mk_congr_fun(
    s: &mut SymM<'_>,
    e: Expr,
    f: Expr,
    a: Expr,
    f2: Expr,
    hf: Expr,
    done: bool,
    context_dependent: bool,
) -> Res<SResult> {
    mk_congr_fun(s, &e, &f, &a, &f2, &hf, done, context_dependent)
}

/// `whnfToForall type`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.whnfToForall",
    boxed
)]
pub fn entry_whnf_to_forall(s: &mut SymM<'_>, ty: Expr) -> Res<Expr> {
    whnf_to_forall(s, &ty)
}

/// `getFnType e n`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.getFnType",
    boxed
)]
pub fn entry_get_fn_type(s: &mut SymM<'_>, e: Expr, n: &Nat) -> Res<Expr> {
    get_fn_type(s, &e, nat_usize(n))
}

/// `simpFixedPrefix e prefixSize suffixSize`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpFixedPrefix", boxed)]
pub fn entry_simp_fixed_prefix(
    d: &mut SimpM<'_>,
    e: Expr,
    prefix_size: &Nat,
    suffix_size: Nat,
) -> Res<SResult> {
    simp_fixed_prefix(d, &e, nat_usize(prefix_size), nat_usize(&suffix_size))
}

/// `simpInterlaced e rewritable`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpInterlaced", boxed)]
pub fn entry_simp_interlaced(
    d: &mut SimpM<'_>,
    e: Expr,
    rewritable: LArray<Boxed<bool>>,
) -> Res<SResult> {
    simp_interlaced(d, &e, &rewritable)
}

/// `simpUsingCongrThm e thm numArgs`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.simpUsingCongrThm",
    boxed
)]
pub fn entry_simp_using_congr_thm(
    d: &mut SimpM<'_>,
    e: Expr,
    thm: CongrTheorem,
    rhs_var_mask: Nat,
) -> Res<SResult> {
    simp_using_congr_thm(d, &e, &thm, &rhs_var_mask)
}

/// `simpAppArgs e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpAppArgs", boxed)]
pub fn entry_simp_app_args(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    simp_app_args(d, &e)
}

/// `simpAppArgRange e start stop`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpAppArgRange", boxed)]
pub fn entry_simp_app_arg_range(
    d: &mut SimpM<'_>,
    e: Expr,
    start: &Nat,
    stop: &Nat,
) -> Res<SResult> {
    simp_app_arg_range(d, &e, nat_usize(start), nat_usize(stop))
}

/// `numArgs` as the count `simpOverApplied`/`propagateOverApplied` take (a count past `usize`
/// exceeds every application).
fn arg_count(n: &lean_obj::Nat) -> usize {
    n.to_u64()
        .map_or(usize::MAX, |v| usize::try_from(v).unwrap_or(usize::MAX))
}

/// `simpOverApplied e numArgs simpFn` for a compiled `simpFn`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpOverApplied", boxed)]
pub fn entry_simp_over_applied(
    d: &mut SimpM<'_>,
    e: Expr,
    num_args: &lean_obj::Nat,
    simp_fn: lean_obj::Obj,
) -> Res<SResult> {
    let c = simp_fn;
    simp_over_applied(d, &e, arg_count(num_args), &mut |d, f| {
        crate::sym::simp::simp_m::call_simproc(d, &c, f.clone())
    })
}

/// `propagateOverApplied e numArgs simpFn` for a compiled `simpFn`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.propagateOverApplied", boxed)]
pub fn entry_propagate_over_applied(
    d: &mut SimpM<'_>,
    e: Expr,
    num_args: &lean_obj::Nat,
    simp_fn: lean_obj::Obj,
) -> Res<SResult> {
    let c = simp_fn;
    propagate_over_applied(d, &e, arg_count(num_args), &mut |d, f| {
        crate::sym::simp::simp_m::call_simproc(d, &c, f.clone())
    })
}
