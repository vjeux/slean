//! Port of Lean v4.33.1's `Lean/Meta/Tactic/Cbv/ControlFlow.lean` (`Lean.Meta.Tactic.Cbv.ControlFlow`): `cbv`'s simprocs for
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
use lean_types::lean::meta::basic::{Config, ContextApi};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::{CoreFamily, MetaM, SimpM};
use lean_types::prelude::*;
use lean_types::{Boxed, List, Option as LOption};

crate::name! {
    DECIDABLE_IS_TRUE = "Decidable.isTrue",
    DECIDABLE_IS_FALSE = "Decidable.isFalse",
    ITE = "ite",
    DITE = "dite",
    DECIDABLE_DECIDE = "Decidable.decide",
    SYM_ITE_TRUE = "Lean.Sym.ite_true",
    SYM_ITE_FALSE = "Lean.Sym.ite_false",
    SYM_ITE_TRUE_CONGR = "Lean.Sym.ite_true_congr",
    SYM_ITE_FALSE_CONGR = "Lean.Sym.ite_false_congr",
    SYM_ITE_COND_CONGR = "Lean.Sym.ite_cond_congr",
    ITE_TRUE = "ite_true",
    ITE_FALSE = "ite_false",
    ITE_COND_EQ_TRUE = "ite_cond_eq_true",
    ITE_COND_EQ_FALSE = "ite_cond_eq_false",
    SYM_DITE_TRUE = "Lean.Sym.dite_true",
    SYM_DITE_FALSE = "Lean.Sym.dite_false",
    SYM_DITE_TRUE_CONGR = "Lean.Sym.dite_true_congr",
    SYM_DITE_FALSE_CONGR = "Lean.Sym.dite_false_congr",
    SYM_DITE_COND_CONGR = "Lean.Sym.dite_cond_congr",
    DITE_TRUE = "dite_true",
    DITE_FALSE = "dite_false",
    DITE_COND_EQ_TRUE = "dite_cond_eq_true",
    DITE_COND_EQ_FALSE = "dite_cond_eq_false",
    TRACE_REWRITE = "Meta.Tactic.cbv.rewrite",
    TRACE_CONTROL_FLOW = "Meta.Tactic.cbv.controlFlow",
}

crate::const_exprs! {
    DECIDABLE_CONST = "Decidable",
    DECIDABLE_OF_DECIDABLE_OF_EQ = "decidable_of_decidable_of_eq",
    EQ_MPR_PROP = "Eq.mpr_prop",
    EQ_MPR_NOT = "Eq.mpr_not",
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
}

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
                "PANIC at Lean.Expr.constLevels! Lean.Expr:1006:18: constant expected",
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

/// `match_expr inst with | Decidable.isTrue _ hp => .. | Decidable.isFalse _ hnp => ..`, in a `do`
/// block (`instantiateMVarsIfMVarApp` first): which constructor, and its proof.
fn match_decidable(m: &mut MetaM<'_>, inst: &Expr) -> Option<(bool, Expr)> {
    if let Some(args) = app_args_m(m, inst, DECIDABLE_IS_TRUE.get(), 2) {
        return Some((true, args[1].clone()));
    }
    app_args_m(m, inst, DECIDABLE_IS_FALSE.get(), 2).map(|args| (false, args[1].clone()))
}

/// `withCbvOpaqueGuard x`: `x` with `whnf` blocked from unfolding `@[cbv_opaque]` definitions, so
/// that kernel-level reduction (`reduceRecMatcher?`, `reduceProj?`) cannot bypass the attribute.
/// Without an enclosing `canUnfold?`, the default rule is duplicated (`canUnfoldDefault` is private
/// to `Lean.Meta.GetUnfoldableConst`).
pub fn with_cbv_opaque_guard<R>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
) -> MetaResult<R> {
    let ctx = m.context().clone();
    let prev: Option<Obj> = ctx.can_unfold_q().get().cloned();
    let caps: Vec<Obj> = prev.into_iter().collect();
    let p = Closure::from_monadic_fn_with::<CoreFamily>(caps, 2, move |c, caps, mut args| {
        use crate::core::rt::core_m::CoreOps;
        use lean_types::init::meta_types::TransparencyMode;
        use lean_types::lean::meta::basic::ConfigApi;
        use lean_types::lean::reducibility_attrs::ReducibilityStatus;
        let info = ConstantInfo::from_obj(args.pop().expect("two arguments"));
        let cfg = Config::from_obj(args.pop().expect("two arguments"));
        let name = crate::data::vocab::declaration::ci_name(&info);
        if super::opaque::is_cbv_opaque(c, &name).map_err(|e| e.into_obj())? {
            return Ok(Boxed::new(false).into_obj());
        }
        if let Some(f) = caps.first() {
            return Closure::from_obj(f.clone()).call(c, vec![cfg.into_obj(), info.into_obj()]);
        }
        let status =
            || crate::env::reducibility_attrs::get_reducibility_status_core(&c.env(), &name);
        let r = match cfg.transparency() {
            TransparencyMode::None => false,
            TransparencyMode::All => true,
            TransparencyMode::Default => status() != ReducibilityStatus::Irreducible,
            m => match status() {
                ReducibilityStatus::Reducible => true,
                ReducibilityStatus::InstanceReducible => {
                    m == TransparencyMode::Instances || m == TransparencyMode::Implicit
                }
                ReducibilityStatus::ImplicitReducible => m == TransparencyMode::Implicit,
                _ => false,
            },
        };
        Ok(Boxed::new(r).into_obj())
    });
    let ctx2 = ctx.with_can_unfold_q(LOption::some(p.into_obj()));
    m.with_meta_ctx(&ctx2, x)
}

/// `isCbvNoncomputable p`: `p` has no `@[cbv_eval]` rules and is `noncomputable`.
pub fn is_cbv_noncomputable(
    c: &mut lean_types::monad::CoreM<'_>,
    p: &lean_types::init::prelude::Name,
) -> Res<bool> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let eval_lemmas = super::cbv_eval_ext::get_cbv_eval_lemmas(c, p)?;
    if eval_lemmas.is_some() {
        return Ok(false);
    }
    // `isNoncomputable env p` at its default, `noncomputableExt.toEnvExtension.asyncMode`.
    let ext = crate::lean_globals::lean::compiler::noncomputable_attr::NONCOMPUTABLE_EXT
        .get()
        .downcast::<lean_types::lean::environment::kinds::PersistentEnvExtension<Obj, Obj, Obj>>()
        .expect("noncomputableExt is a PersistentEnvExtension");
    let async_mode = ext.to_env_extension().async_mode().clone();
    Ok(
        crate::compiler_ir::compiler::noncomputable_attr::is_noncomputable(
            c.env(),
            p.clone(),
            &async_mode,
        ),
    )
}

/// `trySynthComputableInstance p`: a `Decidable p` instance, unless it uses a `noncomputable`
/// constant with no `@[cbv_eval]` rules.
pub fn try_synth_computable_instance(d: &mut SimpM<'_>, p: &Expr) -> Res<Option<Expr>> {
    use lean_types::lean::data::l_option::LOptionView;
    let ty = Expr::app(DECIDABLE_CONST.get().clone(), p.clone());
    let r = crate::meta::synth_instance::exports::try_synth_instance(
        meta(d),
        ty,
        lean_types::Option::none(),
    )?;
    let LOptionView::Some { a0 } = r.view() else {
        return Ok(None);
    };
    let inst = a0.clone();
    for c in crate::data::util::fold_consts::get_used_constants(inst.clone()).iter() {
        if is_cbv_noncomputable(meta(d).inner_mut(), c)? {
            return Ok(None);
        }
    }
    Ok(Some(share_common(sym(d), inst)?))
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
    let Some((is_true, hp)) = match_decidable(meta(d), inst_to_match) else {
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
    Ok(if is_true {
        SResult::step(
            a.clone(),
            app_n(cst_at(SYM_ITE_TRUE.get(), f), &args),
            false,
            false,
        )
    } else {
        SResult::step(
            b.clone(),
            app_n(cst_at(SYM_ITE_FALSE.get(), f), &args),
            false,
            false,
        )
    })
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
    let Some((is_true, hp)) = match_decidable(meta(d), inst2) else {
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
    Ok(if is_true {
        SResult::step(
            a.clone(),
            app_n(cst_at(SYM_ITE_TRUE_CONGR.get(), f), &args),
            false,
            false,
        )
    } else {
        SResult::step(
            b.clone(),
            app_n(cst_at(SYM_ITE_FALSE_CONGR.get(), f), &args),
            false,
            false,
        )
    })
}

/// `if cd && !r.isContextDependent then r.withContextDependent else r`.
fn propagate_cd(cd: bool, r: SResult) -> SResult {
    if cd && !result_is_context_dependent(&r) {
        result_with_context_dependent(r)
    } else {
        r
    }
}

/// `match (← simp inst) with | .rfl _ cd => (inst, cd) | .step inst' _ _ cd => (inst', cd)`.
fn simp_instance(d: &mut SimpM<'_>, inst: &Expr) -> Res<(Expr, bool)> {
    let r = simp(d, inst.clone())?;
    Ok(match r.view() {
        ResultView::Rfl {
            context_dependent, ..
        } => (inst.clone(), context_dependent),
        ResultView::Step {
            e_prime,
            context_dependent,
            ..
        } => (e_prime.clone(), context_dependent),
        ResultView::_Phantom(..) => unreachable!(),
    })
}

/// `simpAndMatchIteDecidable f α c inst a b fallback`: the instance simplified, then
/// [`match_ite_decidable`] (the context dependency of `simp inst` propagated: in another context
/// the instance might simplify differently).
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
    let (inst2, cd) = simp_instance(d, inst)?;
    let r = match_ite_decidable(d, f, alpha, c, inst, a, b, &inst2, fallback)?;
    Ok(propagate_cd(cd, r))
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
    let (inst3, cd) = simp_instance(d, inst2)?;
    let r = match_ite_decidable_congr(d, f, alpha, c, inst, a, b, c2, h, &inst3, fallback)?;
    Ok(propagate_cd(cd, r))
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

/// `mkApp4 (mkConst ``decidable_of_decidable_of_eq) c c' inst h`.
fn decidable_of_decidable_of_eq(c: &Expr, c2: &Expr, inst: &Expr, h: &Expr) -> Expr {
    app_n(
        DECIDABLE_OF_DECIDABLE_OF_EQ.get().clone(),
        &[c.clone(), c2.clone(), inst.clone(), h.clone()],
    )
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
                        &[alpha.clone(), a.clone(), b.clone()],
                    );
                    Ok(SResult::step(a.clone(), h, false, cd))
                } else if is_false_expr(sym(d), c)? {
                    let h = app_n(
                        cst_at(ITE_FALSE.get(), &f),
                        &[alpha.clone(), a.clone(), b.clone()],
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
                    let p = Expr::app(replace_fn(e, ITE_COND_EQ_TRUE.get()), h);
                    Ok(SResult::step(a.clone(), p, false, cd))
                } else if is_false_expr(sym(d), &c2)? {
                    let p = Expr::app(replace_fn(e, ITE_COND_EQ_FALSE.get()), h);
                    Ok(SResult::step(b.clone(), p, false, cd))
                } else {
                    // Stuck simplifying `c`: the original instance evaluated first, then a
                    // `Decidable c'` instance, else `c` rewritten to `c'`.
                    let (fb, alphab, cb, instb, ab, bb) = (
                        f.clone(),
                        alpha.clone(),
                        c.clone(),
                        inst.clone(),
                        a.clone(),
                        b.clone(),
                    );
                    simp_and_match_ite_decidable(d, &f, alpha, c, inst, a, b, &mut |d| {
                        let inst2 = decidable_of_decidable_of_eq(&cb, &c2, &instb, &h);
                        let (c2b, hb, inst2b, ab2, bb2) =
                            (c2.clone(), h.clone(), inst2.clone(), ab.clone(), bb.clone());
                        simp_and_match_ite_decidable_congr(
                            d,
                            &fb,
                            &alphab,
                            &cb,
                            &instb,
                            &ab,
                            &bb,
                            &c2,
                            &h,
                            &inst2,
                            &mut |d| {
                                let e2 = get_bounded_app_fn(e, 4);
                                let e2 = crate::sym::alpha_share_builder::mk_apps_s(
                                    sym(d),
                                    e2,
                                    &[c2b.clone(), inst2b.clone(), ab2.clone(), bb2.clone()],
                                )?;
                                let h2 = app_n(
                                    replace_fn(e, SYM_ITE_COND_CONGR.get()),
                                    &[c2b.clone(), inst2b.clone(), hb.clone()],
                                );
                                Ok(SResult::step(e2, h2, true, cd))
                            },
                        )
                    })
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
    let Some((is_true, hp)) = match_decidable(meta(d), inst_to_match) else {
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
    if is_true {
        let a2 = beta_share(d, a, hp)?;
        Ok(SResult::step(
            a2,
            app_n(cst_at(SYM_DITE_TRUE.get(), f), &args),
            false,
            false,
        ))
    } else {
        let b2 = beta_share(d, b, hp)?;
        Ok(SResult::step(
            b2,
            app_n(cst_at(SYM_DITE_FALSE.get(), f), &args),
            false,
            false,
        ))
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
    let Some((is_true, hp)) = match_decidable(meta(d), inst2) else {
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
    if is_true {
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
    } else {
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
    let (inst2, cd) = simp_instance(d, inst)?;
    let r = match_d_ite_decidable(d, f, alpha, c, inst, a, b, &inst2, fallback)?;
    Ok(propagate_cd(cd, r))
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
    let (inst3, cd) = simp_instance(d, inst2)?;
    let r = match_d_ite_decidable_congr(d, f, alpha, c, inst, a, b, c2, h, &inst3, fallback)?;
    Ok(propagate_cd(cd, r))
}

/// `simpDIteCbv e`: `dite`, also evaluating `Decidable.decide` when the condition does not reduce
/// to `True`/`False`.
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
                        &[alpha.clone(), a.clone(), b.clone()],
                    );
                    Ok(SResult::step(a2, h, false, cd))
                } else if is_false_expr(sym(d), c)? {
                    let b2 = beta_share(d, b, NOT_FALSE.get().clone())?;
                    let h = app_n(
                        cst_at(DITE_FALSE.get(), &f),
                        &[alpha.clone(), a.clone(), b.clone()],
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
                    let p = Expr::app(replace_fn(e, DITE_COND_EQ_TRUE.get()), h);
                    Ok(SResult::step(a2, p, false, cd))
                } else if is_false_expr(sym(d), &c2)? {
                    let h2 = crate::meta::app_builder::mk_of_eq_false_core(c.clone(), h.clone());
                    let h2 = share_common(sym(d), h2)?;
                    let b2 = beta_share(d, b, h2)?;
                    let p = Expr::app(replace_fn(e, DITE_COND_EQ_FALSE.get()), h);
                    Ok(SResult::step(b2, p, false, cd))
                } else {
                    // Stuck after simplifying `c` to `c'`: the original instance evaluated first,
                    // then a `Decidable c'` instance, else `c` rewritten to `c'`.
                    let (fb, alphab, cb, instb, ab, bb) = (
                        f.clone(),
                        alpha.clone(),
                        c.clone(),
                        inst.clone(),
                        a.clone(),
                        b.clone(),
                    );
                    simp_and_match_d_ite_decidable(d, &f, alpha, c, inst, a, b, &mut |d| {
                        let inst2 = decidable_of_decidable_of_eq(&cb, &c2, &instb, &h);
                        let (cb2, c2b, hb, inst2b, ab2, bb2) = (
                            cb.clone(),
                            c2.clone(),
                            h.clone(),
                            inst2.clone(),
                            ab.clone(),
                            bb.clone(),
                        );
                        simp_and_match_d_ite_decidable_congr(
                            d,
                            &fb,
                            &alphab,
                            &cb,
                            &instb,
                            &ab,
                            &bb,
                            &c2,
                            &h,
                            &inst2,
                            &mut |d| {
                                let e2 = get_bounded_app_fn(e, 4);
                                let h = share_common(sym(d), hb.clone())?;
                                let bv0 = Expr::bvar(lean_obj::Nat::small(0));
                                let ha = app_n(
                                    EQ_MPR_PROP.get().clone(),
                                    &[cb2.clone(), c2b.clone(), h.clone(), bv0.clone()],
                                );
                                let a_body = crate::data::vocab::expr2::beta_rev(
                                    ab2.clone(),
                                    &LArray::from_vec(vec![ha]),
                                    false,
                                    false,
                                );
                                let a2 = share(
                                    sym(d),
                                    Expr::lam(
                                        crate::sym::names::make("h"),
                                        c2b.clone(),
                                        a_body,
                                        BinderInfo::Default,
                                    ),
                                )?;
                                let hnb = app_n(
                                    EQ_MPR_NOT.get().clone(),
                                    &[cb2.clone(), c2b.clone(), h.clone(), bv0],
                                );
                                let b_body = crate::data::vocab::expr2::beta_rev(
                                    bb2.clone(),
                                    &LArray::from_vec(vec![hnb]),
                                    false,
                                    false,
                                );
                                let b2 = share(
                                    sym(d),
                                    Expr::lam(
                                        crate::sym::names::make("h"),
                                        crate::data::vocab::expr3::mk_not(c2b.clone()),
                                        b_body,
                                        BinderInfo::Default,
                                    ),
                                )?;
                                let e2 = crate::sym::alpha_share_builder::mk_apps_s(
                                    sym(d),
                                    e2,
                                    &[c2b.clone(), inst2b.clone(), a2, b2],
                                )?;
                                let h2 = app_n(
                                    replace_fn(e, SYM_DITE_COND_CONGR.get()),
                                    &[c2b.clone(), inst2b.clone(), h],
                                );
                                Ok(SResult::step(e2, h2, true, cd))
                            },
                        )
                    })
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
    let Some((is_true, hp)) = match_decidable(meta(d), inst_to_match) else {
        return fallback(d);
    };
    if is_true {
        let t = get_bool_true_expr(sym(d))?;
        let h = app_n(
            SYM_DECIDE_IS_TRUE.get().clone(),
            &[p.clone(), inst.clone(), hp],
        );
        Ok(SResult::step(t, h, false, false))
    } else {
        let t = get_bool_false_expr(sym(d))?;
        let h = app_n(
            SYM_DECIDE_IS_FALSE.get().clone(),
            &[p.clone(), inst.clone(), hp],
        );
        Ok(SResult::step(t, h, false, false))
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
    let Some((is_true, hp)) = match_decidable(meta(d), inst2) else {
        return fallback(d);
    };
    if is_true {
        let t = get_bool_true_expr(sym(d))?;
        let pf = app_n(
            SYM_DECIDE_IS_TRUE_CONGR.get().clone(),
            &[p.clone(), p2.clone(), h.clone(), inst.clone(), hp],
        );
        Ok(SResult::step(t, pf, false, false))
    } else {
        let t = get_bool_false_expr(sym(d))?;
        let pf = app_n(
            SYM_DECIDE_IS_FALSE_CONGR.get().clone(),
            &[p.clone(), p2.clone(), h.clone(), inst.clone(), hp],
        );
        Ok(SResult::step(t, pf, false, false))
    }
}

/// `simpAndMatchDecideDecidable p inst fallback`.
pub fn simp_and_match_decide_decidable(
    d: &mut SimpM<'_>,
    p: &Expr,
    inst: &Expr,
    fallback: Fallback<'_>,
) -> Res<SResult> {
    let (inst2, cd) = simp_instance(d, inst)?;
    let r = match_decide_decidable(d, p, inst, &inst2, fallback)?;
    Ok(propagate_cd(cd, r))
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
    let (inst3, cd) = simp_instance(d, inst2)?;
    let r = match_decide_decidable_congr(d, p, p2, h, inst, &inst3, fallback)?;
    Ok(propagate_cd(cd, r))
}

/// `simpDecideCbv e`: `Decidable.decide p`, the proposition simplified first, then the instance;
/// when `p` simplified to `p'` but no instance reduces, `decide p'` rebuilt with a congruence
/// proof.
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
                    let inst2 = match try_synth_computable_instance(d, &p2)? {
                        Some(i) => i,
                        None => decidable_of_decidable_of_eq(p, &p2, inst, &hp),
                    };
                    let (pb, p2b, hpb, instb, inst2b) = (
                        p.clone(),
                        p2.clone(),
                        hp.clone(),
                        inst.clone(),
                        inst2.clone(),
                    );
                    simp_and_match_decide_decidable_congr(d, p, &p2, &hp, inst, &inst2, &mut |d| {
                        let res = share_common(sym(d), DECIDABLE_DECIDE_CONST.get().clone())?;
                        let res = crate::sym::alpha_share_builder::mk_apps_s(
                            sym(d),
                            res,
                            &[p2b.clone(), inst2b.clone()],
                        )?;
                        let pf = app_n(
                            DECIDABLE_DECIDE_CONGR_SIMP.get().clone(),
                            &[
                                pb.clone(),
                                p2b.clone(),
                                hpb.clone(),
                                instb.clone(),
                                inst2b.clone(),
                            ],
                        );
                        Ok(SResult::step(res, pf, true, cd))
                    })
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

/// `simpDecidableRec`: `(simpInterlaced · #[false,false,false,false,true]) >> reduceRecMatcher`.
pub fn simp_decidable_rec(d: &mut SimpM<'_>, e: &Expr) -> Res<SResult> {
    and_then(
        d,
        e,
        |d, e| {
            let mask = LArray::from_vec(
                [false, false, false, false, true]
                    .iter()
                    .map(|&b| Boxed::new(b))
                    .collect(),
            );
            crate::sym::simp::app::simp_interlaced(d, e, &mask)
        },
        reduce_rec_matcher,
    )
}

lean_obj::import! {
    /// `dischargeNone`, as the closure compiled code passes it (`Discharger`, no fixed argument).
    pub pap fn discharge_none_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Sym_Simp_dischargeNone___boxed" / 11;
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

/// `tryMatchEquations appFn e`: the match equations of `appFn` rewriting `e`.
pub fn try_match_equations(
    d: &mut SimpM<'_>,
    app_fn: &lean_types::init::prelude::Name,
    e: &Expr,
) -> Res<SResult> {
    let thms = super::theorems_lookup::get_match_theorems(meta(d), app_fn)?;
    theorems_rewrite_discharge_none(d, &thms, e)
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
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:95",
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
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:172",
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
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:255",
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
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:312",
        keys = "c:cond:3 * * *",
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
        lean_src = "Lean/Meta/Tactic/Cbv/ControlFlow.lean:321",
        keys = "c:Decidable.rec:5 * * * * *",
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
