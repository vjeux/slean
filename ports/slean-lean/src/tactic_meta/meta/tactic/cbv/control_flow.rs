//! `Lean.Meta.Tactic.Cbv.ControlFlow` (`Lean/Meta/Tactic/Cbv/ControlFlow.lean`): `cbv`'s simprocs for
//! `ite`, `dite`, `cond`, `match`, `Decidable.rec` and `Decidable.decide`. Unlike `Sym.Simp`'s
//! `simpIte`/`simpDIte`, they evaluate `Decidable.decide` on a condition that does not reduce to
//! `True` or `False` and take the corresponding branch.
//!
//! The `builtin_cbv_simproc` registrations stay the module's compiled initializer.

use crate::core::rt::views::ExprExt;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::expr_match::safe::{app_args, app_args_m};
use crate::meta::imports::MetaResult;
use crate::sym::simp::simp_m::{
    Res, meta, result_is_context_dependent, result_with_context_dependent, simp, sym,
};
use crate::sym::sym_m::{
    get_bool_false_expr, get_bool_true_expr, is_false_expr, is_true_expr, share, share_common,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::level::Level;
use lean_types::lean::meta::basic::{Config, ConfigWithKeyApi, ContextApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::{CoreFamily, MetaM, SimpM};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption};

crate::name! {
    DECIDABLE = "Decidable",
    DECIDABLE_INTRO = "Decidable.intro",
    BOOL_TRUE_N = "Bool.true",
    BOOL_FALSE_N = "Bool.false",
    EQ_REFL = "Eq.refl",
    ITE = "ite",
    DITE = "dite",
    DECIDABLE_DECIDE = "Decidable.decide",
    SYM_ITE_TRUE = "Lean.Sym.ite_true",
    SYM_ITE_FALSE = "Lean.Sym.ite_false",
    SYM_ITE_TRUE_CONGR = "Lean.Sym.ite_true_congr",
    SYM_ITE_FALSE_CONGR = "Lean.Sym.ite_false_congr",
    SYM_ITE_OF_DECIDE_EQ_TRUE = "Lean.Sym.ite_of_decide_eq_true",
    SYM_ITE_OF_DECIDE_EQ_FALSE = "Lean.Sym.ite_of_decide_eq_false",
    SYM_ITE_OF_DECIDE_EQ_TRUE_CONGR = "Lean.Sym.ite_of_decide_eq_true_congr",
    SYM_ITE_OF_DECIDE_EQ_FALSE_CONGR = "Lean.Sym.ite_of_decide_eq_false_congr",
    SYM_ITE_COND_CONGR = "Lean.Sym.ite_cond_congr",
    ITE_TRUE = "ite_true",
    ITE_FALSE = "ite_false",
    ITE_EQ_LEFT_OF_EQ_TRUE = "ite_eq_left_of_eq_true",
    ITE_EQ_RIGHT_OF_EQ_FALSE = "ite_eq_right_of_eq_false",
    SYM_DITE_TRUE = "Lean.Sym.dite_true",
    SYM_DITE_FALSE = "Lean.Sym.dite_false",
    SYM_DITE_TRUE_CONGR = "Lean.Sym.dite_true_congr",
    SYM_DITE_FALSE_CONGR = "Lean.Sym.dite_false_congr",
    SYM_DITE_COND_CONGR = "Lean.Sym.dite_cond_congr",
    DITE_TRUE = "dite_true",
    DITE_FALSE = "dite_false",
    DITE_EQ_LEFT_OF_EQ_TRUE = "dite_eq_left_of_eq_true",
    DITE_EQ_RIGHT_OF_EQ_FALSE = "dite_eq_right_of_eq_false",
    TRACE_REWRITE = "Meta.Tactic.cbv.rewrite",
    TRACE_CONTROL_FLOW = "Meta.Tactic.cbv.controlFlow",
}

crate::const_exprs! {
    DECIDE = "Decidable.decide",
    BOOL = "Bool",
    EQ_MPR_PROP = "Eq.mpr_prop",
    EQ_MPR_NOT = "Eq.mpr_not",
    OF_DECIDE_EQ_TRUE = "of_decide_eq_true",
    OF_DECIDE_EQ_FALSE = "of_decide_eq_false",
    TRUE_INTRO = "True.intro",
    NOT_FALSE = "not_false",
    DECIDE_TRUE = "decide_true",
    DECIDE_FALSE = "decide_false",
    SYM_DECIDE_IS_TRUE = "Lean.Sym.decide_isTrue",
    SYM_DECIDE_IS_FALSE = "Lean.Sym.decide_isFalse",
    SYM_DECIDE_PROP_EQ_TRUE = "Lean.Sym.decide_prop_eq_true",
    SYM_DECIDE_PROP_EQ_FALSE = "Lean.Sym.decide_prop_eq_false",
    DECIDABLE_DECIDE_CONGR_SIMP = "Decidable.decide.congr_simp",
    DECIDABLE_DECIDE_CONST = "Decidable.decide",
    SYM_DECIDE_IS_TRUE_CONGR = "Lean.Sym.decide_isTrue_congr",
    SYM_DECIDE_IS_FALSE_CONGR = "Lean.Sym.decide_isFalse_congr",
    SYM_DECIDE_EQ_CONGR = "Lean.Sym.decide_eq_congr",
}

/// `Eq.refl.{1} Bool`, a closed term.
static EQ_REFL_BOOL: lean_obj::statics::LeanLazy<Expr> = lean_obj::statics::LeanLazy::new(|| {
    let one = Level::succ(Level::zero());
    Expr::app(
        Expr::r#const(EQ_REFL.get().clone(), List::cons(one, List::nil())),
        BOOL.get().clone(),
    )
});

/// `mkAppN f args`.
fn app_n(f: Expr, args: &[Expr]) -> Expr {
    args.iter().fold(f, |f, a| Expr::app(f, a.clone()))
}

/// `f.constLevels!` (Lean's panic gives `[]`).
fn const_levels(f: &Expr) -> List<Level> {
    match f.view() {
        ExprView::Const { us, .. } => us.clone(),
        _ => {
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Expr.constLevels! Lean.Expr:1048:18: constant expected",
            );
            List::nil()
        }
    }
}

/// `mkConst n f.constLevels!`.
fn cst_at(n: &lean_types::init::prelude::Name, f: &Expr) -> Expr {
    Expr::r#const(n.clone(), const_levels(f))
}

fn rfl() -> SResult {
    SResult::rfl(false, false)
}

/// `match_expr e with | Decidable.intro _ bool hp => ...`, in a `do` block (`instantiateMVarsIfMVarApp`
/// first): the boolean and the proof.
fn match_decidable_intro(m: &mut MetaM<'_>, inst: &Expr) -> Option<(Expr, Expr)> {
    let args = app_args_m(m, inst, DECIDABLE_INTRO.get(), 3)?;
    Some((args[1].clone(), args[2].clone()))
}

/// `match_expr bool with | Bool.true => .. | Bool.false => ..`, in a `do` block.
fn match_bool(m: &mut MetaM<'_>, b: &Expr) -> Option<bool> {
    if app_args_m(m, b, BOOL_TRUE_N.get(), 0).is_some() {
        Some(true)
    } else if app_args_m(m, b, BOOL_FALSE_N.get(), 0).is_some() {
        Some(false)
    } else {
        None
    }
}

/// `withCbvOpaqueGuard x`: `x` with `whnf` blocked from unfolding `@[cbv_opaque]` definitions, so
/// that kernel-level reduction (`reduceRecMatcher?`, `reduceProj?`) cannot bypass the attribute.
pub fn with_cbv_opaque_guard<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let ctx = m.context().clone();
    let prev_custom: Option<Obj> = ctx.custom_can_unfold_predicate_q().get().cloned();
    let prev_at_matcher = ctx.keyed_config().config().can_unfold_predicate_config();
    let caps: Vec<Obj> = prev_custom.into_iter().collect();
    let p = Closure::from_monadic_fn_with::<CoreFamily>(caps, 2, move |c, caps, mut args| {
        let prev_custom = caps.first();
        let info = ConstantInfo::from_obj(args.pop().expect("two arguments"));
        let cfg = Config::from_obj(args.pop().expect("two arguments"));
        let name = crate::data::vocab::declaration::ci_name(&info);
        if super::opaque::is_cbv_opaque(c, &name).map_err(|e| e.into_obj())? {
            return Ok(Boxed::new(false).into_obj());
        }
        let r = match prev_custom {
            Some(f) => {
                return Closure::from_obj(f.clone()).call(c, vec![cfg.into_obj(), info.into_obj()]);
            }
            None if !prev_at_matcher => {
                crate::meta::get_unfoldable_const::exports::can_unfold_default(c, &cfg, &info)
            }
            None => {
                crate::meta::get_unfoldable_const::exports::can_unfold_at_matcher(c, &cfg, &info)
            }
        };
        r.map(|b| Boxed::new(b).into_obj())
            .map_err(|e| e.into_obj())
    });
    let ctx2 = ctx.with_custom_can_unfold_predicate_q(LOption::some(p.into_obj()));
    m.with_meta_ctx(&ctx2, x)
}

/// `rewriteDecidableInstance inst`: for `inst : Decidable p`, a result for `p = p'` and the instance
/// for `Decidable p'`.
pub fn rewrite_decidable_instance(d: &mut SimpM<'_>, inst: &Expr) -> Res<(SResult, Expr)> {
    let f = inst.get_app_fn().clone();
    let args = inst.get_app_args();
    if args.is_empty() {
        return Ok((rfl(), inst.clone()));
    }
    let ty = meta(d).infer_type(f.clone())?;
    let nargs = args.len();
    // `return (.rfl, inst)` inside the telescope leaves the whole function.
    let p = meta(d).forall_telescope_reducing(ty, false, true, |m, vars, body| {
        let Some(a) = app_args(&body, DECIDABLE.get(), 1) else {
            return Ok(None);
        };
        if vars.len() != nargs {
            return Ok(None);
        }
        Ok(Some(crate::tactic::calls::mk_lambda_fvars(
            m,
            vars,
            a[0].clone(),
        )?))
    })?;
    let Some(p) = p else {
        return Ok((rfl(), inst.clone()));
    };
    let p = share_common(sym(d), p)?;
    let app = crate::sym::alpha_share_builder::mk_app_n_s(
        sym(d),
        p.clone(),
        &LArray::from_vec(args.clone()),
    )?;
    let res = crate::sym::simp::app::simp_app_arg_range(d, &app, 0, nargs)?;
    match res.view() {
        ResultView::Rfl { .. } => Ok((res.clone(), inst.clone())),
        ResultView::Step {
            e_prime,
            proof,
            done,
            context_dependent,
        } => {
            // We assume that the function stayed the same.
            let mut rev_args = e_prime.get_app_args();
            rev_args.reverse();
            let rev = LArray::from_vec(rev_args.clone());
            let e2 = crate::sym::instantiate_s::beta_rev_s(sym(d), &p, &rev)?;
            let inst2 = rev_args
                .iter()
                .rev()
                .fold(f, |f, a| Expr::app(f, a.clone()));
            Ok((
                SResult::step(e2, proof.clone(), done, context_dependent),
                inst2,
            ))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

type Fallback<'f> = &'f mut dyn FnMut(&mut SimpM<'_>) -> Res<SResult>;

/// `matchIteDecidable f α c inst a b instToMatch fallback`: `ite` reduced by matching the instance
/// on `isTrue`/`isFalse`.
#[allow(clippy::too_many_arguments)]
pub fn match_ite_decidable(
    d: &mut SimpM<'_>,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
    inst_to_match: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    let Some((bool_, hp)) = match_decidable_intro(meta(d), inst_to_match) else {
        return fallback(d);
    };
    let args = [
        alpha.clone(),
        c.clone(),
        inst.clone(),
        a.clone(),
        b.clone(),
        hp,
    ];
    match match_bool(meta(d), &bool_) {
        Some(true) => Ok(SResult::step(
            a.clone(),
            app_n(cst_at(SYM_ITE_TRUE.get(), f), &args),
            false,
            false,
        )),
        Some(false) => Ok(SResult::step(
            b.clone(),
            app_n(cst_at(SYM_ITE_FALSE.get(), f), &args),
            false,
            false,
        )),
        None => fallback(d),
    }
}

/// `matchIteDecidableCongr f α c inst a b c' h inst' fallback`: as [`match_ite_decidable`] when
/// `c` was simplified to `c'` with proof `h`.
#[allow(clippy::too_many_arguments)]
pub fn match_ite_decidable_congr(
    d: &mut SimpM<'_>,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
    c2: &Expr,
    h: &Expr,
    inst2: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    let Some((bool_, hp)) = match_decidable_intro(meta(d), inst2) else {
        return fallback(d);
    };
    let args = [
        alpha.clone(),
        c.clone(),
        inst.clone(),
        a.clone(),
        b.clone(),
        c2.clone(),
        h.clone(),
        hp,
    ];
    match match_bool(meta(d), &bool_) {
        Some(true) => Ok(SResult::step(
            a.clone(),
            app_n(cst_at(SYM_ITE_TRUE_CONGR.get(), f), &args),
            false,
            false,
        )),
        Some(false) => Ok(SResult::step(
            b.clone(),
            app_n(cst_at(SYM_ITE_FALSE_CONGR.get(), f), &args),
            false,
            false,
        )),
        None => fallback(d),
    }
}

/// `withImplicit <| project? inst 0` under the opaque guard.
fn reduce_instance(d: &mut SimpM<'_>, inst: &Expr) -> Res<Option<Expr>> {
    let inst = inst.clone();
    with_cbv_opaque_guard(meta(d), |m| {
        m.with_transparency(crate::meta::basic::TransparencyMode::Implicit, |m| {
            crate::meta::whnf::project_q(m, inst, 0)
        })
    })
}

/// The `decide c inst` reduction both `ite` cases share: `reduced` simplified, and the equation
/// `decide c inst = bool` with its proof.
fn decide_result(
    d: &mut SimpM<'_>,
    c: &Expr,
    inst: &Expr,
    reduced: Expr,
) -> Res<(Expr, Expr, bool)> {
    let decide = Expr::app(Expr::app(DECIDE.get().clone(), c.clone()), inst.clone());
    let reduced = share(sym(d), reduced)?;
    let refl = Expr::app(EQ_REFL_BOOL.get().clone(), reduced.clone());
    let result = simp(d, reduced.clone())?;
    let result = crate::sym::simp::result::mk_eq_trans_result(
        sym(d),
        &decide,
        reduced,
        refl,
        &result,
        false,
    )?;
    match result.view() {
        ResultView::Step {
            e_prime,
            proof,
            context_dependent,
            ..
        } => Ok((e_prime.clone(), proof.clone(), context_dependent)),
        _ => {
            // `let .step bool hbool _ cd := result | unreachable!`
            crate::sym::sym_m::lean_panic(
                "PANIC at Lean.Meta.Sym.Simp.simpAndMatchIteDecidable Lean.Meta.Tactic.Cbv.ControlFlow:124:42: unreachable code has been reached",
            );
            crate::sym::simp::simp_m::throw_error(d, m!("<default>"))
        }
    }
}

/// `if cd && !r.isContextDependent then r.withContextDependent else r`.
fn propagate_cd(cd: bool, r: SResult) -> SResult {
    if cd && !result_is_context_dependent(&r) {
        result_with_context_dependent(r)
    } else {
        r
    }
}

/// `simpAndMatchIteDecidable f α c inst a b fallback`: the instance simplified, then
/// [`match_ite_decidable`].
#[allow(clippy::too_many_arguments)]
pub fn simp_and_match_ite_decidable(
    d: &mut SimpM<'_>,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    match reduce_instance(d, inst)? {
        Some(reduced) => {
            let (bool_, hbool, cd) = decide_result(d, c, inst, reduced)?;
            let args = [
                alpha.clone(),
                c.clone(),
                inst.clone(),
                a.clone(),
                b.clone(),
                hbool,
            ];
            match match_bool(meta(d), &bool_) {
                Some(true) => Ok(SResult::step(
                    a.clone(),
                    app_n(cst_at(SYM_ITE_OF_DECIDE_EQ_TRUE.get(), f), &args),
                    false,
                    cd,
                )),
                Some(false) => Ok(SResult::step(
                    b.clone(),
                    app_n(cst_at(SYM_ITE_OF_DECIDE_EQ_FALSE.get(), f), &args),
                    false,
                    cd,
                )),
                None => fallback(d),
            }
        }
        None => {
            // Propagate cd from `simp inst`: in another context the instance might simplify
            // differently.
            let r = simp(d, inst.clone())?;
            let (inst2, cd) = match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => (inst.clone(), context_dependent),
                ResultView::Step {
                    e_prime,
                    context_dependent,
                    ..
                } => (e_prime.clone(), context_dependent),
                ResultView::_Phantom(..) => unreachable!(),
            };
            let r = match_ite_decidable(d, f, alpha, c, inst, a, b, &inst2, fallback)?;
            Ok(propagate_cd(cd, r))
        }
    }
}

/// `simpAndMatchIteDecidableCongr f α c inst a b c' h inst' fallback`.
#[allow(clippy::too_many_arguments)]
pub fn simp_and_match_ite_decidable_congr(
    d: &mut SimpM<'_>,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
    c2: &Expr,
    h: &Expr,
    inst2: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    match reduce_instance(d, inst2)? {
        Some(reduced) => {
            let (bool_, hbool, cd) = decide_result(d, c2, inst2, reduced)?;
            let args = [
                alpha.clone(),
                c.clone(),
                inst.clone(),
                a.clone(),
                b.clone(),
                c2.clone(),
                h.clone(),
                inst2.clone(),
                hbool,
            ];
            match match_bool(meta(d), &bool_) {
                Some(true) => Ok(SResult::step(
                    a.clone(),
                    app_n(cst_at(SYM_ITE_OF_DECIDE_EQ_TRUE_CONGR.get(), f), &args),
                    false,
                    cd,
                )),
                Some(false) => Ok(SResult::step(
                    b.clone(),
                    app_n(cst_at(SYM_ITE_OF_DECIDE_EQ_FALSE_CONGR.get(), f), &args),
                    false,
                    cd,
                )),
                None => fallback(d),
            }
        }
        None => {
            let r = simp(d, inst2.clone())?;
            let (inst3, cd) = match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => (inst2.clone(), context_dependent),
                ResultView::Step {
                    e_prime,
                    context_dependent,
                    ..
                } => (e_prime.clone(), context_dependent),
                ResultView::_Phantom(..) => unreachable!(),
            };
            let r = match_ite_decidable_congr(d, f, alpha, c, inst, a, b, c2, h, &inst3, fallback)?;
            Ok(propagate_cd(cd, r))
        }
    }
}

/// `e.getBoundedAppFn n`.
fn get_bounded_app_fn(e: &Expr, n: usize) -> Expr {
    let mut e = e.clone();
    for _ in 0..n {
        match e.view() {
            ExprView::App { r#fn, .. } => {
                let f = r#fn.clone();
                e = f;
            }
            _ => break,
        }
    }
    e
}

/// `e.replaceFn n`.
fn replace_fn(e: &Expr, n: &lean_types::init::prelude::Name) -> Expr {
    crate::data::vocab::expr3::replace_fn(e.clone(), n.clone())
}

/// `simpIteCbv e`: `ite`, also evaluating `Decidable.decide` when the condition does not reduce to
/// `True`/`False`.
pub fn simp_ite_cbv(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if num_args < 5 {
        return Ok(SResult::rfl(true, false));
    }
    crate::sym::simp::app::propagate_over_applied(d, e, num_args - 5, &mut |d, e| {
        let (head, args) = crate::meta::expr_match::safe::spine(e);
        let Some([alpha, c, inst, a, b]) =
            crate::meta::expr_match::safe::app_of(&head, &args, ITE.get(), 5)
        else {
            return Ok(rfl());
        };
        let f = head.clone();
        // See Sym.Simp.ControlFlow.simpIte for why cd is propagated to all branches.
        let rc = simp(d, c.clone())?;
        match rc.view() {
            ResultView::Rfl {
                context_dependent: cd,
                ..
            } => {
                if is_true_expr(sym(d), c)? {
                    let h = app_n(
                        cst_at(ITE_TRUE.get(), &f),
                        &[alpha.clone(), inst.clone(), a.clone(), b.clone()],
                    );
                    Ok(SResult::step(a.clone(), h, false, cd))
                } else if is_false_expr(sym(d), c)? {
                    let h = app_n(
                        cst_at(ITE_FALSE.get(), &f),
                        &[alpha.clone(), inst.clone(), a.clone(), b.clone()],
                    );
                    Ok(SResult::step(b.clone(), h, false, cd))
                } else {
                    simp_and_match_ite_decidable(d, &f, alpha, c, inst, a, b, &mut |_| {
                        Ok(SResult::rfl(true, cd))
                    })
                }
            }
            ResultView::Step {
                e_prime: c2,
                proof: h,
                context_dependent: cd,
                ..
            } => {
                let (c2, h) = (c2.clone(), h.clone());
                if is_true_expr(sym(d), &c2)? {
                    let p = Expr::app(replace_fn(e, ITE_EQ_LEFT_OF_EQ_TRUE.get()), h);
                    Ok(SResult::step(a.clone(), p, false, cd))
                } else if is_false_expr(sym(d), &c2)? {
                    let p = Expr::app(replace_fn(e, ITE_EQ_RIGHT_OF_EQ_FALSE.get()), h);
                    Ok(SResult::step(b.clone(), p, false, cd))
                } else {
                    let (cond_res, inst2) = rewrite_decidable_instance(d, inst)?;
                    match cond_res.view() {
                        ResultView::Rfl {
                            context_dependent: cd,
                            ..
                        } => simp_and_match_ite_decidable(d, &f, alpha, c, inst, a, b, &mut |_| {
                            Ok(SResult::rfl(true, cd))
                        }),
                        ResultView::Step {
                            e_prime: c3,
                            proof: h3,
                            context_dependent: cd,
                            ..
                        } => {
                            let (c3, h3) = (c3.clone(), h3.clone());
                            let (c3b, h3b, inst2b) = (c3.clone(), h3.clone(), inst2.clone());
                            let (ab, bb) = (a.clone(), b.clone());
                            simp_and_match_ite_decidable_congr(
                                d,
                                &f,
                                alpha,
                                c,
                                inst,
                                a,
                                b,
                                &c3,
                                &h3,
                                &inst2,
                                &mut |d| {
                                    let e2 = get_bounded_app_fn(e, 4);
                                    let e2 = crate::sym::alpha_share_builder::mk_apps_s(
                                        sym(d),
                                        e2,
                                        &[c3b.clone(), inst2b.clone(), ab.clone(), bb.clone()],
                                    )?;
                                    let h2 = app_n(
                                        replace_fn(e, SYM_ITE_COND_CONGR.get()),
                                        &[c3b.clone(), inst2b.clone(), h3b.clone()],
                                    );
                                    Ok(SResult::step(e2, h2, true, cd))
                                },
                            )
                        }
                        ResultView::_Phantom(..) => unreachable!(),
                    }
                }
            }
            ResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `share (f.betaRev #[h])`.
fn beta_share(d: &mut SimpM<'_>, f: &Expr, h: Expr) -> Res<Expr> {
    let e =
        crate::data::vocab::expr2::beta_rev(f.clone(), &LArray::from_vec(vec![h]), false, false);
    share(sym(d), e)
}

/// `matchDIteDecidable f α c inst a b instToMatch fallback`.
#[allow(clippy::too_many_arguments)]
pub fn match_d_ite_decidable(
    d: &mut SimpM<'_>,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
    inst_to_match: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    let Some((bool_, hp)) = match_decidable_intro(meta(d), inst_to_match) else {
        return fallback(d);
    };
    let args = [
        alpha.clone(),
        c.clone(),
        inst.clone(),
        a.clone(),
        b.clone(),
        hp.clone(),
    ];
    match match_bool(meta(d), &bool_) {
        Some(true) => {
            let a2 = beta_share(d, a, hp)?;
            Ok(SResult::step(
                a2,
                app_n(cst_at(SYM_DITE_TRUE.get(), f), &args),
                false,
                false,
            ))
        }
        Some(false) => {
            let b2 = beta_share(d, b, hp)?;
            Ok(SResult::step(
                b2,
                app_n(cst_at(SYM_DITE_FALSE.get(), f), &args),
                false,
                false,
            ))
        }
        None => fallback(d),
    }
}

/// `matchDIteDecidableCongr f α c inst a b c' h inst' fallback`.
#[allow(clippy::too_many_arguments)]
pub fn match_d_ite_decidable_congr(
    d: &mut SimpM<'_>,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
    c2: &Expr,
    h: &Expr,
    inst2: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    let Some((bool_, hp)) = match_decidable_intro(meta(d), inst2) else {
        return fallback(d);
    };
    let args = [
        alpha.clone(),
        c.clone(),
        inst.clone(),
        a.clone(),
        b.clone(),
        c2.clone(),
        h.clone(),
        hp.clone(),
    ];
    match match_bool(meta(d), &bool_) {
        Some(true) => {
            let hp2 = app_n(
                EQ_MPR_PROP.get().clone(),
                &[c.clone(), c2.clone(), h.clone(), hp],
            );
            let a2 = beta_share(d, a, hp2)?;
            Ok(SResult::step(
                a2,
                app_n(cst_at(SYM_DITE_TRUE_CONGR.get(), f), &args),
                false,
                false,
            ))
        }
        Some(false) => {
            let hnp2 = app_n(
                EQ_MPR_NOT.get().clone(),
                &[c.clone(), c2.clone(), h.clone(), hp],
            );
            let b2 = beta_share(d, b, hnp2)?;
            Ok(SResult::step(
                b2,
                app_n(cst_at(SYM_DITE_FALSE_CONGR.get(), f), &args),
                false,
                false,
            ))
        }
        None => fallback(d),
    }
}

/// `simpAndMatchDIteDecidable f α c inst a b fallback`.
#[allow(clippy::too_many_arguments)]
pub fn simp_and_match_d_ite_decidable(
    d: &mut SimpM<'_>,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    match reduce_instance(d, inst)? {
        Some(reduced) => {
            let (bool_, hbool, cd) = decide_result(d, c, inst, reduced)?;
            match match_bool(meta(d), &bool_) {
                Some(true) => {
                    let h = app_n(
                        OF_DECIDE_EQ_TRUE.get().clone(),
                        &[c.clone(), inst.clone(), hbool],
                    );
                    let h = share_common(sym(d), h)?;
                    let a2 = beta_share(d, a, h.clone())?;
                    let args = [
                        alpha.clone(),
                        c.clone(),
                        inst.clone(),
                        a.clone(),
                        b.clone(),
                        h,
                    ];
                    Ok(SResult::step(
                        a2,
                        app_n(cst_at(SYM_DITE_TRUE.get(), f), &args),
                        false,
                        cd,
                    ))
                }
                Some(false) => {
                    let h = app_n(
                        OF_DECIDE_EQ_FALSE.get().clone(),
                        &[c.clone(), inst.clone(), hbool],
                    );
                    let h = share_common(sym(d), h)?;
                    let b2 = beta_share(d, b, h.clone())?;
                    let args = [
                        alpha.clone(),
                        c.clone(),
                        inst.clone(),
                        a.clone(),
                        b.clone(),
                        h,
                    ];
                    Ok(SResult::step(
                        b2,
                        app_n(cst_at(SYM_DITE_FALSE.get(), f), &args),
                        false,
                        cd,
                    ))
                }
                None => fallback(d),
            }
        }
        None => {
            let r = simp(d, inst.clone())?;
            let (inst2, cd) = match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => (inst.clone(), context_dependent),
                ResultView::Step {
                    e_prime,
                    context_dependent,
                    ..
                } => (e_prime.clone(), context_dependent),
                ResultView::_Phantom(..) => unreachable!(),
            };
            let r = match_d_ite_decidable(d, f, alpha, c, inst, a, b, &inst2, fallback)?;
            Ok(propagate_cd(cd, r))
        }
    }
}

/// `simpAndMatchDIteDecidableCongr f α c inst a b c' h inst' fallback`.
#[allow(clippy::too_many_arguments)]
pub fn simp_and_match_d_ite_decidable_congr(
    d: &mut SimpM<'_>,
    f: &Expr,
    alpha: &Expr,
    c: &Expr,
    inst: &Expr,
    a: &Expr,
    b: &Expr,
    c2: &Expr,
    h: &Expr,
    inst2: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    match reduce_instance(d, inst2)? {
        Some(reduced) => {
            let (bool_, hbool, cd) = decide_result(d, c2, inst2, reduced)?;
            match match_bool(meta(d), &bool_) {
                Some(true) => {
                    let hc2 = app_n(
                        OF_DECIDE_EQ_TRUE.get().clone(),
                        &[c2.clone(), inst2.clone(), hbool],
                    );
                    let hc2 = share_common(sym(d), hc2)?;
                    let hc = app_n(
                        EQ_MPR_PROP.get().clone(),
                        &[c.clone(), c2.clone(), h.clone(), hc2.clone()],
                    );
                    let a2 = beta_share(d, a, hc)?;
                    let args = [
                        alpha.clone(),
                        c.clone(),
                        inst.clone(),
                        a.clone(),
                        b.clone(),
                        c2.clone(),
                        h.clone(),
                        hc2,
                    ];
                    Ok(SResult::step(
                        a2,
                        app_n(cst_at(SYM_DITE_TRUE_CONGR.get(), f), &args),
                        false,
                        cd,
                    ))
                }
                Some(false) => {
                    let hc2 = app_n(
                        OF_DECIDE_EQ_FALSE.get().clone(),
                        &[c2.clone(), inst2.clone(), hbool],
                    );
                    let hc2 = share_common(sym(d), hc2)?;
                    let hc = app_n(
                        EQ_MPR_NOT.get().clone(),
                        &[c.clone(), c2.clone(), h.clone(), hc2.clone()],
                    );
                    let b2 = beta_share(d, b, hc)?;
                    let args = [
                        alpha.clone(),
                        c.clone(),
                        inst.clone(),
                        a.clone(),
                        b.clone(),
                        c2.clone(),
                        h.clone(),
                        hc2,
                    ];
                    Ok(SResult::step(
                        b2,
                        app_n(cst_at(SYM_DITE_FALSE_CONGR.get(), f), &args),
                        false,
                        cd,
                    ))
                }
                None => fallback(d),
            }
        }
        None => {
            let r = simp(d, inst2.clone())?;
            let (inst3, cd) = match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => (inst2.clone(), context_dependent),
                ResultView::Step {
                    e_prime,
                    context_dependent,
                    ..
                } => (e_prime.clone(), context_dependent),
                ResultView::_Phantom(..) => unreachable!(),
            };
            let r =
                match_d_ite_decidable_congr(d, f, alpha, c, inst, a, b, c2, h, &inst3, fallback)?;
            Ok(propagate_cd(cd, r))
        }
    }
}

/// `simpDIteCbv e`: as [`simp_ite_cbv`] for `dite`.
pub fn simp_d_ite_cbv(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if num_args < 5 {
        return Ok(SResult::rfl(true, false));
    }
    crate::sym::simp::app::propagate_over_applied(d, e, num_args - 5, &mut |d, e| {
        let (head, args) = crate::meta::expr_match::safe::spine(e);
        let Some([alpha, c, inst, a, b]) =
            crate::meta::expr_match::safe::app_of(&head, &args, DITE.get(), 5)
        else {
            return Ok(rfl());
        };
        let f = head.clone();
        let rc = simp(d, c.clone())?;
        match rc.view() {
            ResultView::Rfl {
                context_dependent: cd,
                ..
            } => {
                if is_true_expr(sym(d), c)? {
                    let a2 = beta_share(d, a, TRUE_INTRO.get().clone())?;
                    let h = app_n(
                        cst_at(DITE_TRUE.get(), &f),
                        &[alpha.clone(), inst.clone(), a.clone(), b.clone()],
                    );
                    Ok(SResult::step(a2, h, false, cd))
                } else if is_false_expr(sym(d), c)? {
                    let b2 = beta_share(d, b, NOT_FALSE.get().clone())?;
                    let h = app_n(
                        cst_at(DITE_FALSE.get(), &f),
                        &[alpha.clone(), inst.clone(), a.clone(), b.clone()],
                    );
                    Ok(SResult::step(b2, h, false, cd))
                } else {
                    simp_and_match_d_ite_decidable(d, &f, alpha, c, inst, a, b, &mut |_| {
                        Ok(SResult::rfl(true, cd))
                    })
                }
            }
            ResultView::Step {
                e_prime: c2,
                proof: h,
                context_dependent: cd,
                ..
            } => {
                let (c2, h) = (c2.clone(), h.clone());
                if is_true_expr(sym(d), &c2)? {
                    let h2 = crate::meta::app_builder::mk_of_eq_true_core(c.clone(), h.clone());
                    let h2 = share_common(sym(d), h2)?;
                    let a2 = beta_share(d, a, h2)?;
                    let p = Expr::app(replace_fn(e, DITE_EQ_LEFT_OF_EQ_TRUE.get()), h);
                    Ok(SResult::step(a2, p, false, cd))
                } else if is_false_expr(sym(d), &c2)? {
                    let h2 = crate::meta::app_builder::mk_of_eq_false_core(c.clone(), h.clone());
                    let h2 = share_common(sym(d), h2)?;
                    let b2 = beta_share(d, b, h2)?;
                    let p = Expr::app(replace_fn(e, DITE_EQ_RIGHT_OF_EQ_FALSE.get()), h);
                    Ok(SResult::step(b2, p, false, cd))
                } else {
                    let (cond_res, inst2) = rewrite_decidable_instance(d, inst)?;
                    match cond_res.view() {
                        ResultView::Rfl {
                            context_dependent: cd,
                            ..
                        } => {
                            simp_and_match_d_ite_decidable(d, &f, alpha, c, inst, a, b, &mut |_| {
                                Ok(SResult::rfl(true, cd))
                            })
                        }
                        ResultView::Step {
                            e_prime: c3,
                            proof: h3,
                            context_dependent: cd,
                            ..
                        } => {
                            let (c3, h3) = (c3.clone(), h3.clone());
                            let (cb, c3b, h3b, inst2b) =
                                (c.clone(), c3.clone(), h3.clone(), inst2.clone());
                            let (ab, bb) = (a.clone(), b.clone());
                            simp_and_match_d_ite_decidable_congr(
                                d,
                                &f,
                                alpha,
                                c,
                                inst,
                                a,
                                b,
                                &c3,
                                &h3,
                                &inst2,
                                &mut |d| {
                                    let e2 = get_bounded_app_fn(e, 4);
                                    let h = share_common(sym(d), h3b.clone())?;
                                    let bv0 = Expr::bvar(lean_obj::Nat::small(0));
                                    let ha = app_n(
                                        EQ_MPR_PROP.get().clone(),
                                        &[cb.clone(), c3b.clone(), h.clone(), bv0.clone()],
                                    );
                                    let a_body = crate::data::vocab::expr2::beta_rev(
                                        ab.clone(),
                                        &LArray::from_vec(vec![ha]),
                                        false,
                                        false,
                                    );
                                    let a2 = share(
                                        sym(d),
                                        Expr::lam(
                                            crate::sym::names::make("h"),
                                            c3b.clone(),
                                            a_body,
                                            BinderInfo::Default,
                                        ),
                                    )?;
                                    let hb = app_n(
                                        EQ_MPR_NOT.get().clone(),
                                        &[cb.clone(), c3b.clone(), h.clone(), bv0],
                                    );
                                    let b_body = crate::data::vocab::expr2::beta_rev(
                                        bb.clone(),
                                        &LArray::from_vec(vec![hb]),
                                        false,
                                        false,
                                    );
                                    let b2 = share(
                                        sym(d),
                                        Expr::lam(
                                            crate::sym::names::make("h"),
                                            crate::data::vocab::expr3::mk_not(c3b.clone()),
                                            b_body,
                                            BinderInfo::Default,
                                        ),
                                    )?;
                                    let e2 = crate::sym::alpha_share_builder::mk_apps_s(
                                        sym(d),
                                        e2,
                                        &[c3b.clone(), inst2b.clone(), a2, b2],
                                    )?;
                                    let h2 = app_n(
                                        replace_fn(e, SYM_DITE_COND_CONGR.get()),
                                        &[c3b.clone(), inst2b.clone(), h],
                                    );
                                    Ok(SResult::step(e2, h2, true, cd))
                                },
                            )
                        }
                        ResultView::_Phantom(..) => unreachable!(),
                    }
                }
            }
            ResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `matchDecideDecidable p inst instToMatch fallback`.
pub fn match_decide_decidable(
    d: &mut SimpM<'_>,
    p: &Expr,
    inst: &Expr,
    inst_to_match: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    let Some((bool_, hp)) = match_decidable_intro(meta(d), inst_to_match) else {
        return fallback(d);
    };
    match match_bool(meta(d), &bool_) {
        Some(true) => {
            let t = get_bool_true_expr(sym(d))?;
            let h = app_n(
                SYM_DECIDE_IS_TRUE.get().clone(),
                &[p.clone(), inst.clone(), hp],
            );
            Ok(SResult::step(t, h, false, false))
        }
        Some(false) => {
            let t = get_bool_false_expr(sym(d))?;
            let h = app_n(
                SYM_DECIDE_IS_FALSE.get().clone(),
                &[p.clone(), inst.clone(), hp],
            );
            Ok(SResult::step(t, h, false, false))
        }
        None => fallback(d),
    }
}

/// `matchDecideDecidableCongr p p' h inst inst' fallback`.
pub fn match_decide_decidable_congr(
    d: &mut SimpM<'_>,
    p: &Expr,
    p2: &Expr,
    h: &Expr,
    inst: &Expr,
    inst2: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    let Some((bool_, hp)) = match_decidable_intro(meta(d), inst2) else {
        return fallback(d);
    };
    match match_bool(meta(d), &bool_) {
        Some(true) => {
            let t = get_bool_true_expr(sym(d))?;
            let pf = app_n(
                SYM_DECIDE_IS_TRUE_CONGR.get().clone(),
                &[p.clone(), p2.clone(), h.clone(), inst.clone(), hp],
            );
            Ok(SResult::step(t, pf, false, false))
        }
        Some(false) => {
            let t = get_bool_false_expr(sym(d))?;
            let pf = app_n(
                SYM_DECIDE_IS_FALSE_CONGR.get().clone(),
                &[p.clone(), p2.clone(), h.clone(), inst.clone(), hp],
            );
            Ok(SResult::step(t, pf, false, false))
        }
        None => fallback(d),
    }
}

/// `simpAndMatchDecideDecidable p inst fallback`.
pub fn simp_and_match_decide_decidable(
    d: &mut SimpM<'_>,
    p: &Expr,
    inst: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    match reduce_instance(d, inst)? {
        Some(reduced) => {
            let reduced = share(sym(d), reduced)?;
            let refl = Expr::app(EQ_REFL_BOOL.get().clone(), reduced.clone());
            Ok(SResult::step(reduced, refl, false, false))
        }
        None => {
            let r = simp(d, inst.clone())?;
            let (inst2, cd) = match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => (inst.clone(), context_dependent),
                ResultView::Step {
                    e_prime,
                    context_dependent,
                    ..
                } => (e_prime.clone(), context_dependent),
                ResultView::_Phantom(..) => unreachable!(),
            };
            let r = match_decide_decidable(d, p, inst, &inst2, fallback)?;
            Ok(propagate_cd(cd, r))
        }
    }
}

/// `simpAndMatchDecideDecidableCongr p p' h inst inst' fallback`.
pub fn simp_and_match_decide_decidable_congr(
    d: &mut SimpM<'_>,
    p: &Expr,
    p2: &Expr,
    h: &Expr,
    inst: &Expr,
    inst2: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    match reduce_instance(d, inst2)? {
        Some(reduced) => {
            let reduced = share(sym(d), reduced)?;
            let refl = Expr::app(EQ_REFL_BOOL.get().clone(), reduced.clone());
            let pf = app_n(
                SYM_DECIDE_EQ_CONGR.get().clone(),
                &[
                    p.clone(),
                    p2.clone(),
                    h.clone(),
                    inst.clone(),
                    inst2.clone(),
                    reduced.clone(),
                    refl,
                ],
            );
            Ok(SResult::step(reduced, pf, false, false))
        }
        None => {
            let r = simp(d, inst2.clone())?;
            let (inst3, cd) = match r.view() {
                ResultView::Rfl {
                    context_dependent, ..
                } => (inst2.clone(), context_dependent),
                ResultView::Step {
                    e_prime,
                    context_dependent,
                    ..
                } => (e_prime.clone(), context_dependent),
                ResultView::_Phantom(..) => unreachable!(),
            };
            let r = match_decide_decidable_congr(d, p, p2, h, inst, &inst3, fallback)?;
            Ok(propagate_cd(cd, r))
        }
    }
}

/// `simpDecideCbv e`: `Decidable.decide p`, the proposition simplified first, then the instance.
pub fn simp_decide_cbv(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if num_args < 2 {
        return Ok(SResult::rfl(true, false));
    }
    crate::sym::simp::app::propagate_over_applied(d, e, num_args - 2, &mut |d, e| {
        let Some(args) = app_args(e, DECIDABLE_DECIDE.get(), 2) else {
            return Ok(rfl());
        };
        let (p, inst) = (&args[0], &args[1]);
        let rp = simp(d, p.clone())?;
        match rp.view() {
            ResultView::Rfl {
                context_dependent: cd,
                ..
            } => {
                if is_true_expr(sym(d), p)? {
                    let t = get_bool_true_expr(sym(d))?;
                    Ok(SResult::step(
                        t,
                        Expr::app(DECIDE_TRUE.get().clone(), inst.clone()),
                        false,
                        cd,
                    ))
                } else if is_false_expr(sym(d), p)? {
                    let t = get_bool_false_expr(sym(d))?;
                    Ok(SResult::step(
                        t,
                        Expr::app(DECIDE_FALSE.get().clone(), inst.clone()),
                        false,
                        cd,
                    ))
                } else {
                    simp_and_match_decide_decidable(d, p, inst, &mut |_| Ok(SResult::rfl(true, cd)))
                }
            }
            ResultView::Step {
                e_prime: p2,
                proof: hp,
                context_dependent: cd,
                ..
            } => {
                let (p2, hp) = (p2.clone(), hp.clone());
                if is_true_expr(sym(d), &p2)? {
                    let t = get_bool_true_expr(sym(d))?;
                    let pf = app_n(
                        SYM_DECIDE_PROP_EQ_TRUE.get().clone(),
                        &[p.clone(), inst.clone(), hp],
                    );
                    Ok(SResult::step(t, pf, false, cd))
                } else if is_false_expr(sym(d), &p2)? {
                    let t = get_bool_false_expr(sym(d))?;
                    let pf = app_n(
                        SYM_DECIDE_PROP_EQ_FALSE.get().clone(),
                        &[p.clone(), inst.clone(), hp],
                    );
                    Ok(SResult::step(t, pf, false, cd))
                } else {
                    let (cond_res, inst2) = rewrite_decidable_instance(d, inst)?;
                    match cond_res.view() {
                        ResultView::Rfl {
                            context_dependent: cd,
                            ..
                        } => simp_and_match_decide_decidable(d, p, inst, &mut |_| {
                            Ok(SResult::rfl(true, cd))
                        }),
                        ResultView::Step {
                            e_prime: p3,
                            proof: hp3,
                            context_dependent: cd,
                            ..
                        } => {
                            let (p3, hp3) = (p3.clone(), hp3.clone());
                            let (pb, p3b, hp3b, instb, inst2b) = (
                                p.clone(),
                                p3.clone(),
                                hp3.clone(),
                                inst.clone(),
                                inst2.clone(),
                            );
                            simp_and_match_decide_decidable_congr(
                                d,
                                p,
                                &p3,
                                &hp3,
                                inst,
                                &inst2,
                                &mut |d| {
                                    let res =
                                        share_common(sym(d), DECIDABLE_DECIDE_CONST.get().clone())?;
                                    let res = crate::sym::alpha_share_builder::mk_apps_s(
                                        sym(d),
                                        res,
                                        &[p3b.clone(), inst2b.clone()],
                                    )?;
                                    let pf = app_n(
                                        DECIDABLE_DECIDE_CONGR_SIMP.get().clone(),
                                        &[
                                            pb.clone(),
                                            p3b.clone(),
                                            hp3b.clone(),
                                            instb.clone(),
                                            inst2b.clone(),
                                        ],
                                    );
                                    Ok(SResult::step(res, pf, true, cd))
                                },
                            )
                        }
                        ResultView::_Phantom(..) => unreachable!(),
                    }
                }
            }
            ResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `simpCbvCond`: `Sym.Simp.simpCond`.
pub fn simp_cbv_cond(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    crate::sym::simp::control_flow::simp_cond(d, e.clone())
}

/// `reduceRecMatcher e`: kernel matcher/recursor reduction under the opaque guard.
pub fn reduce_rec_matcher(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    let e1 = e.clone();
    let r = with_cbv_opaque_guard(meta(d), |m| crate::meta::whnf::reduce_rec_matcher_q(m, &e1))?;
    match r {
        Some(e2) => {
            let e2 = crate::sym::sym_m::share(sym(d), e2)?;
            crate::core::rt::trace::trace(d, TRACE_REWRITE.get(), || {
                use crate::core::rt::message::indent_expr;
                m!("recMatcher:", indent_expr(e), "\n==>", indent_expr(&e2))
            })?;
            let h = crate::sym::infer_type::mk_eq_refl(sym(d), e2.clone())?;
            Ok(SResult::step(e2, h, false, false))
        }
        None => Ok(rfl()),
    }
}

/// `Simproc.andThen f g e`.
pub fn and_then(
    d: &mut SimpM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut SimpM<'_>, &Expr) -> Res<SResult>,
    g: impl FnOnce(&mut SimpM<'_>, &Expr) -> Res<SResult>,
) -> Res<SResult> {
    let r = f(d, e)?;
    match r.view() {
        ResultView::Step { done: true, .. } | ResultView::Rfl { done: true, .. } => Ok(r),
        ResultView::Rfl {
            context_dependent: cd1,
            ..
        } => {
            let r2 = g(d, e)?;
            Ok(propagate_cd(cd1, r2))
        }
        ResultView::Step {
            e_prime,
            proof,
            context_dependent: cd1,
            ..
        } => {
            let (e2, h1) = (e_prime.clone(), proof.clone());
            let r2 = g(d, &e2)?;
            crate::sym::simp::result::mk_eq_trans_result(sym(d), e, e2, h1, &r2, cd1)
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `Simproc.orElse f g e`.
pub fn or_else(
    d: &mut SimpM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut SimpM<'_>, &Expr) -> Res<SResult>,
    g: impl FnOnce(&mut SimpM<'_>, &Expr) -> Res<SResult>,
) -> Res<SResult> {
    let r = f(d, e)?;
    match r.view() {
        ResultView::Step { .. } | ResultView::Rfl { done: true, .. } => Ok(r),
        ResultView::Rfl {
            context_dependent: cd1,
            ..
        } => {
            let r2 = g(d, e)?;
            Ok(propagate_cd(cd1, r2))
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

/// `Simproc.tryCatch f e`: an exception (with Lean's catch rule) is `.rfl`.
pub fn simproc_try_catch(
    d: &mut SimpM<'_>,
    e: &Expr,
    f: impl FnOnce(&mut SimpM<'_>, &Expr) -> Res<SResult>,
) -> Res<SResult> {
    lean_obj::except::try_catch(d, |d| f(d, e), |_, _| Ok(rfl()))
}

/// `simpDecidableRec`: `(simpInterlaced · #[false,false,false,true]) >> reduceRecMatcher`.
pub fn simp_decidable_rec(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    and_then(
        d,
        e,
        |d, e| {
            let mask = LArray::from_vec(
                [false, false, false, true]
                    .iter()
                    .map(|&b| Boxed::new(b))
                    .collect(),
            );
            crate::sym::simp::app::simp_interlaced(d, e, &mask)
        },
        reduce_rec_matcher,
    )
}

/// `dischargeOverlap e`: `e` simplified as a telescope of arrows (`mkDischargerFromSimproc
/// simpArrowTelescope`), one discharge level deeper, unless the depth is past
/// `maxDischargeDepth`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Tactic.Cbv.dischargeOverlap",
    boxed
)]
pub fn discharge_overlap(
    d: &mut SimpM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::sym::simp::discharger::DischargeResult> {
    use lean_types::lean::meta::sym::simp::discharger::{DischargeResult, DischargeResultApi as _};
    use lean_types::lean::meta::sym::simp::simp_m::{ConfigApi as _, ContextApi as _};
    let depth = d.inner().ctx().discharge_depth().clone();
    let max = crate::sym::simp::simp_m::get_config(d)?
        .max_discharge_depth()
        .clone();
    if depth > max {
        return Ok(DischargeResult::failed(false));
    }
    let ctx = d
        .inner()
        .ctx()
        .clone()
        .with_discharge_depth(depth.add(&lean_obj::Nat::small(1)));
    let mut d = d.map_inner(|l| l.rebind(&ctx));
    let r = crate::sym::simp::forall::simp_arrow_telescope(
        &mut d,
        &mut |d, e| crate::sym::simp::simp_m::simp(d, e),
        &e,
    )?;
    Ok(crate::sym::simp::discharger::result_to_discharge_result(
        &e, &r,
    ))
}

lean_obj::import! {
    /// `dischargeNone`, as the closure compiled code passes it (`Discharger`, no fixed argument).
    pub pap fn discharge_none_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_dischargeNone___boxed" / 11;
    /// `dischargeOverlap`, as the closure compiled code passes it (`Discharger`, no fixed argument).
    pap fn discharge_overlap_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Cbv_ControlFlow_0__Lean_Meta_Tactic_Cbv_dischargeOverlap___boxed" / 11;
}

/// `thms.rewrite (d := dischargeNone) e`.
pub fn theorems_rewrite_discharge_none(
    d: &mut SimpM<'_>,
    thms: &lean_types::lean::meta::sym::simp::theorems::Theorems,
    e: &Expr,
) -> Res<SResult> {
    crate::sym::simp::rewrite::entry_theorems_rewrite(
        d,
        thms,
        discharge_none_pap().into_obj(),
        e.clone(),
    )
}

/// `tryMatchEquations appFn e`: the match equations of `appFn` rewriting `e`, their side
/// conditions discharged by `dischargeOverlap`.
pub fn try_match_equations(
    d: &mut SimpM<'_>,
    app_fn: &lean_types::init::prelude::Name,
    e: &Expr,
) -> Res<SResult> {
    let thms = crate::sym::simp::theorems_lookup::get_match_theorems(meta(d), app_fn)?;
    crate::sym::simp::rewrite::entry_theorems_rewrite(
        d,
        &thms,
        discharge_overlap_pap().into_obj(),
        e.clone(),
    )
}

/// `tryMatcher e`: the control flow of a matcher application: its discriminants simplified, then
/// its match equations or else kernel reduction. Precondition: `e` is an application.
pub fn try_matcher(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(rfl());
    }
    let Some(app_fn) = e.get_app_fn().const_name().cloned() else {
        return Ok(rfl());
    };
    let env = meta(d).env();
    let Some(info) = crate::meta::imports::get_matcher_info_q(&env, &app_fn) else {
        return Ok(rfl());
    };
    use lean_types::lean::meta::r#match::matcher_info::MatcherInfoApi;
    let start = crate::tactic::calls::nat_to_usize(info.num_params()) + 1;
    let stop = start + crate::tactic::calls::nat_to_usize(info.num_discrs());
    // `(simpAppArgRange · start stop) >> tryMatchEquations appFn <|> reduceRecMatcher`, `>>`
    // binding tighter.
    let result = or_else(
        d,
        e,
        |d, e| {
            and_then(
                d,
                e,
                |d, e| crate::sym::simp::app::simp_app_arg_range(d, e, start, stop),
                |d, e| try_match_equations(d, &app_fn, e),
            )
        },
        reduce_rec_matcher,
    )?;
    if let ResultView::Step { e_prime, .. } = result.view() {
        crate::core::rt::trace::trace(d, TRACE_CONTROL_FLOW.get(), || {
            use crate::core::rt::message::indent_expr;
            m!(
                "match `",
                &app_fn,
                "`:",
                indent_expr(e),
                "\n==>",
                indent_expr(e_prime)
            )
        })?;
    }
    Ok(result)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.withCbvOpaqueGuard", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn with_cbv_opaque_guard(m: &mut MetaM<'_>, x: Obj) -> MetaResult<Obj> {
        crate::tactic_meta::init_ports();
        super::with_cbv_opaque_guard(m, |m| {
            Closure::from_obj(x)
                .call(m, vec![])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Sym.Simp.simpIteCbv",
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:167",
        keys = "c:ite:5 * * * * *",
        phase = "pre"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Sym.Simp.simpIteCbv",
        boxed
    )]
    pub fn simp_ite_cbv(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_ite_cbv(d, &e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Sym.Simp.simpDIteCbv",
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:292",
        keys = "c:dite:5 * * * * *",
        phase = "pre"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Sym.Simp.simpDIteCbv",
        boxed
    )]
    pub fn simp_d_ite_cbv(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_d_ite_cbv(d, &e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Sym.Simp.simpDecideCbv",
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:396",
        keys = "c:Decidable.decide:2 * *",
        phase = "pre"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Sym.Simp.simpDecideCbv",
        boxed
    )]
    pub fn simp_decide_cbv(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_decide_cbv(d, &e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Tactic.Cbv.simpCbvCond",
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:431",
        keys = "c:cond:4 * * * *",
        phase = "pre"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Tactic.Cbv.simpCbvCond",
        boxed
    )]
    pub fn simp_cbv_cond(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_cbv_cond(d, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.reduceRecMatcher", boxed)]
    pub fn reduce_rec_matcher(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::reduce_rec_matcher(d, &e)
    }

    #[lean_obj::builtin_cbv_simproc(
        decl = "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Tactic.Cbv.simpDecidableRec",
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:440",
        keys = "c:Decidable.rec:4 * * * *",
        phase = "pre"
    )]
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Tactic.Cbv.simpDecidableRec",
        boxed
    )]
    pub fn simp_decidable_rec(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::simp_decidable_rec(d, &e)
    }

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Tactic.Cbv.ControlFlow.0.Lean.Meta.Tactic.Cbv.tryMatchEquations",
        boxed
    )]
    pub fn try_match_equations(
        d: &mut SimpM<'_>,
        app_fn: lean_types::init::prelude::Name,
        e: Expr,
    ) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::try_match_equations(d, &app_fn, &e)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.tryMatcher", boxed)]
    pub fn try_matcher(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::try_matcher(d, &e)
    }
}
