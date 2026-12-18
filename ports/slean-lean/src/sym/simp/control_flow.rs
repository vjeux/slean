//! Port of Lean v4.37.0's `src/Lean/Meta/Sym/Simp/ControlFlow.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): simprocs for `ite`, `dite`, `cond` and `match`
//! (conditions and discriminants simplified, branches taken when decided).
//!
//! Safe code over lean-types handles; its C entries
//! are generated (by its `#[lean_export]` attributes).

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::views::ExprExt;
use crate::name;
use crate::sym::alpha_share_builder::mk_app_s;
use crate::sym::expr_match::safe::{app_of, spine};
use crate::sym::expr_ptr::is_same_expr;
use crate::sym::infer_type::mk_eq_refl;
use crate::sym::reduce::reduce_matcher_app_q;
use crate::sym::simp::app::{propagate_over_applied, simp_app_arg_range};
use crate::sym::simp::result::result_mark_as_not_done;
use crate::sym::simp::simp_m::{Res, meta, mk_app_n, mk_const, mk_rfl_result, simp, sym};
use crate::sym::sym_m::{
    get_bool_false_expr, get_bool_true_expr, is_false_expr, is_true_expr, share, share_common,
};
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::data::l_option::LOptionView;
use lean_types::lean::expr::{BinderInfo, Expr, ExprView};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::monad::SimpM;
use lean_types::prelude::*;

name! {
    ITE = "ite",
    DITE = "dite",
    COND = "cond",
    ITE_TRUE = "ite_true",
    ITE_FALSE = "ite_false",
    ITE_EQ_LEFT_OF_EQ_TRUE = "ite_eq_left_of_eq_true",
    ITE_EQ_RIGHT_OF_EQ_FALSE = "ite_eq_right_of_eq_false",
    DECIDABLE = "Decidable",
    SYM_ITE_COND_CONGR = "Lean.Sym.ite_cond_congr",
    DITE_TRUE = "dite_true",
    DITE_FALSE = "dite_false",
    TRUE_INTRO = "True.intro",
    NOT_FALSE = "not_false",
    DITE_EQ_LEFT_OF_EQ_TRUE = "dite_eq_left_of_eq_true",
    DITE_EQ_RIGHT_OF_EQ_FALSE = "dite_eq_right_of_eq_false",
    EQ_MPR_PROP = "Eq.mpr_prop",
    EQ_MPR_NOT = "Eq.mpr_not",
    SYM_DITE_COND_CONGR = "Lean.Sym.dite_cond_congr",
    SYM_COND_COND_EQ_TRUE = "Lean.Sym.cond_cond_eq_true",
    SYM_COND_COND_EQ_FALSE = "Lean.Sym.cond_cond_eq_false",
    SYM_COND_COND_CONGR = "Lean.Sym.cond_cond_congr",
    N_H = "h",
}

// `cond_true`/`cond_false` are `Bool.cond_true`/`Bool.cond_false` in v4.37 (spec 036 FR4).
static COND_TRUE: lean_obj::statics::LeanLazy<Name> =
    lean_obj::statics::LeanLazy::new(|| crate::sym::names::make("Bool.cond_true"));
static COND_FALSE: lean_obj::statics::LeanLazy<Name> =
    lean_obj::statics::LeanLazy::new(|| crate::sym::names::make("Bool.cond_false"));

/// `f.constLevels!` as a vector.
fn const_levels(f: &Expr) -> Vec<lean_types::lean::level::Level> {
    crate::data::vocab::expr::const_levels_bang(f)
        .iter()
        .cloned()
        .collect()
}

/// `rfl` with its default flags.
fn rfl() -> SResult {
    SResult::rfl(false, false)
}

/// `a.betaRev #[x]`.
fn beta_rev1(a: &Expr, x: Expr) -> Expr {
    crate::data::vocab::expr2::beta_rev(a.clone(), &LArray::from_vec(vec![x]), false, false)
}

/// `mkAppS e' a₁ … aₙ` (`mkAppS₃`, `mkAppS₄`).
fn mk_apps_s(d: &mut SimpM<'_>, f: Expr, args: Vec<Expr>) -> Res<Expr> {
    let mut r = f;
    for a in args {
        r = mk_app_s(sym(d), r, a)?;
    }
    Ok(r)
}

/// `simpIte e` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.ControlFlow.0.Lean.Meta.Sym.Simp.simpIte",
    boxed
)]
pub fn simp_ite(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if num_args < 5 {
        return Ok(mk_rfl_result(true, false));
    }
    propagate_over_applied(d, &e, num_args - 5, &mut |d, e| {
        let (f, args) = spine(e);
        let Some([alpha, c, inst, a, b]) = app_of(&f, &args, ITE.get(), 5) else {
            return Ok(rfl());
        };
        let (alpha, c, inst, a, b) = (alpha.clone(), c.clone(), inst.clone(), a.clone(), b.clone());
        let r = simp(d, c.clone())?;
        match r.view() {
            ResultView::Rfl {
                context_dependent: cd,
                ..
            } => {
                if is_true_expr(sym(d), &c)? {
                    let h = mk_app_n(
                        mk_const(ITE_TRUE.get(), const_levels(&f)),
                        vec![alpha, inst, a.clone(), b],
                    );
                    Ok(SResult::step(a, h, false, cd))
                } else if is_false_expr(sym(d), &c)? {
                    let h = mk_app_n(
                        mk_const(ITE_FALSE.get(), const_levels(&f)),
                        vec![alpha, inst, a, b.clone()],
                    );
                    Ok(SResult::step(b, h, false, cd))
                } else {
                    Ok(mk_rfl_result(true, cd))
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
                    let p = Expr::app(
                        crate::data::vocab::expr3::replace_fn(
                            e.clone(),
                            ITE_EQ_LEFT_OF_EQ_TRUE.get().clone(),
                        ),
                        h,
                    );
                    Ok(SResult::step(a, p, false, cd))
                } else if is_false_expr(sym(d), &c2)? {
                    let p = Expr::app(
                        crate::data::vocab::expr3::replace_fn(
                            e.clone(),
                            ITE_EQ_RIGHT_OF_EQ_FALSE.get().clone(),
                        ),
                        h,
                    );
                    Ok(SResult::step(b, p, false, cd))
                } else {
                    let ty = Expr::app(mk_const(DECIDABLE.get(), vec![]), c2.clone());
                    let r = crate::meta::synth_instance::exports::try_synth_instance(
                        meta(d),
                        ty,
                        lean_types::Option::none(),
                    )?;
                    let LOptionView::Some { a0 } = r.view() else {
                        return Ok(rfl());
                    };
                    let inst2 = share_common(sym(d), a0.clone())?;
                    let f4 = crate::data::vocab::expr::get_bounded_app_fn(Nat::small(4), e);
                    let e2 = mk_apps_s(d, f4, vec![c2.clone(), inst2.clone(), a, b])?;
                    let h2 = mk_app_n(
                        crate::data::vocab::expr3::replace_fn(
                            e.clone(),
                            SYM_ITE_COND_CONGR.get().clone(),
                        ),
                        vec![c2, inst2, h],
                    );
                    Ok(SResult::step(e2, h2, true, cd))
                }
            }
            ResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `simpDIte e` (private).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.ControlFlow.0.Lean.Meta.Sym.Simp.simpDIte",
    boxed
)]
pub fn simp_dite(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if num_args < 5 {
        return Ok(mk_rfl_result(true, false));
    }
    propagate_over_applied(d, &e, num_args - 5, &mut |d, e| {
        let (f, args) = spine(e);
        let Some([alpha, c, inst, a, b]) = app_of(&f, &args, DITE.get(), 5) else {
            return Ok(rfl());
        };
        let (alpha, c, inst, a, b) = (alpha.clone(), c.clone(), inst.clone(), a.clone(), b.clone());
        let r = simp(d, c.clone())?;
        match r.view() {
            ResultView::Rfl {
                context_dependent: cd,
                ..
            } => {
                if is_true_expr(sym(d), &c)? {
                    let a2 = share(sym(d), beta_rev1(&a, mk_const(TRUE_INTRO.get(), vec![])))?;
                    let h = mk_app_n(
                        mk_const(DITE_TRUE.get(), const_levels(&f)),
                        vec![alpha, inst, a, b],
                    );
                    Ok(SResult::step(a2, h, false, cd))
                } else if is_false_expr(sym(d), &c)? {
                    let b2 = share(sym(d), beta_rev1(&b, mk_const(NOT_FALSE.get(), vec![])))?;
                    let h = mk_app_n(
                        mk_const(DITE_FALSE.get(), const_levels(&f)),
                        vec![alpha, inst, a, b],
                    );
                    Ok(SResult::step(b2, h, false, cd))
                } else {
                    Ok(mk_rfl_result(true, cd))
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
                    let hc = crate::meta::app_builder::exports::mk_of_eq_true_core_e(
                        c.clone(),
                        h.clone(),
                    );
                    let h2 = share_common(sym(d), hc)?;
                    let a2 = share(sym(d), beta_rev1(&a, h2))?;
                    let p = Expr::app(
                        crate::data::vocab::expr3::replace_fn(
                            e.clone(),
                            DITE_EQ_LEFT_OF_EQ_TRUE.get().clone(),
                        ),
                        h,
                    );
                    Ok(SResult::step(a2, p, false, cd))
                } else if is_false_expr(sym(d), &c2)? {
                    let hc = crate::meta::app_builder::exports::mk_of_eq_false_core_e(
                        c.clone(),
                        h.clone(),
                    );
                    let h2 = share_common(sym(d), hc)?;
                    let b2 = share(sym(d), beta_rev1(&b, h2))?;
                    let p = Expr::app(
                        crate::data::vocab::expr3::replace_fn(
                            e.clone(),
                            DITE_EQ_RIGHT_OF_EQ_FALSE.get().clone(),
                        ),
                        h,
                    );
                    Ok(SResult::step(b2, p, false, cd))
                } else {
                    let ty = Expr::app(mk_const(DECIDABLE.get(), vec![]), c2.clone());
                    let r = crate::meta::synth_instance::exports::try_synth_instance(
                        meta(d),
                        ty,
                        lean_types::Option::none(),
                    )?;
                    let LOptionView::Some { a0 } = r.view() else {
                        return Ok(rfl());
                    };
                    let inst2 = share_common(sym(d), a0.clone())?;
                    let f4 = crate::data::vocab::expr::get_bounded_app_fn(Nat::small(4), e);
                    let h = share_common(sym(d), h)?;
                    let bv0 = Expr::bvar(Nat::small(0));
                    let a_body = beta_rev1(
                        &a,
                        mk_app_n(
                            mk_const(EQ_MPR_PROP.get(), vec![]),
                            vec![c.clone(), c2.clone(), h.clone(), bv0.clone()],
                        ),
                    );
                    let a2 = share(
                        sym(d),
                        Expr::lam(N_H.get().clone(), c2.clone(), a_body, BinderInfo::Default),
                    )?;
                    let b_body = beta_rev1(
                        &b,
                        mk_app_n(
                            mk_const(EQ_MPR_NOT.get(), vec![]),
                            vec![c.clone(), c2.clone(), h.clone(), bv0],
                        ),
                    );
                    let b2 = share(
                        sym(d),
                        Expr::lam(
                            N_H.get().clone(),
                            crate::data::vocab::expr3::mk_not(c2.clone()),
                            b_body,
                            BinderInfo::Default,
                        ),
                    )?;
                    let e2 = mk_apps_s(d, f4, vec![c2.clone(), inst2.clone(), a2, b2])?;
                    let h2 = mk_app_n(
                        crate::data::vocab::expr3::replace_fn(
                            e.clone(),
                            SYM_DITE_COND_CONGR.get().clone(),
                        ),
                        vec![c2, inst2, h],
                    );
                    Ok(SResult::step(e2, h2, true, cd))
                }
            }
            ResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `simpCond e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpCond", boxed)]
pub fn simp_cond(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    let num_args = e.get_app_num_args();
    if num_args < 4 {
        return Ok(mk_rfl_result(true, false));
    }
    propagate_over_applied(d, &e, num_args - 4, &mut |d, e| {
        let (f, args) = spine(e);
        let Some([alpha, c, a, b]) = app_of(&f, &args, COND.get(), 4) else {
            return Ok(rfl());
        };
        let (alpha, c, a, b) = (alpha.clone(), c.clone(), a.clone(), b.clone());
        let r = simp(d, c.clone())?;
        match r.view() {
            ResultView::Rfl {
                context_dependent: cd,
                ..
            } => {
                let t = get_bool_true_expr(sym(d))?;
                if is_same_expr(&c, &t) {
                    let h = mk_app_n(
                        mk_const(COND_TRUE.get(), const_levels(&f)),
                        vec![alpha, a.clone(), b],
                    );
                    return Ok(SResult::step(a, h, false, cd));
                }
                let fl = get_bool_false_expr(sym(d))?;
                if is_same_expr(&c, &fl) {
                    let h = mk_app_n(
                        mk_const(COND_FALSE.get(), const_levels(&f)),
                        vec![alpha, a, b.clone()],
                    );
                    return Ok(SResult::step(b, h, false, cd));
                }
                Ok(mk_rfl_result(true, cd))
            }
            ResultView::Step {
                e_prime: c2,
                proof: h,
                context_dependent: cd,
                ..
            } => {
                let (c2, h) = (c2.clone(), h.clone());
                let t = get_bool_true_expr(sym(d))?;
                if is_same_expr(&c2, &t) {
                    let p = Expr::app(
                        crate::data::vocab::expr3::replace_fn(
                            e.clone(),
                            SYM_COND_COND_EQ_TRUE.get().clone(),
                        ),
                        h,
                    );
                    return Ok(SResult::step(a, p, false, cd));
                }
                let fl = get_bool_false_expr(sym(d))?;
                if is_same_expr(&c2, &fl) {
                    let p = Expr::app(
                        crate::data::vocab::expr3::replace_fn(
                            e.clone(),
                            SYM_COND_COND_EQ_FALSE.get().clone(),
                        ),
                        h,
                    );
                    return Ok(SResult::step(b, p, false, cd));
                }
                let f3 = crate::data::vocab::expr::get_bounded_app_fn(Nat::small(3), e);
                let e2 = mk_apps_s(d, f3, vec![c2.clone(), a, b])?;
                let h2 = mk_app_n(
                    crate::data::vocab::expr3::replace_fn(
                        e.clone(),
                        SYM_COND_COND_CONGR.get().clone(),
                    ),
                    vec![c2, h],
                );
                Ok(SResult::step(e2, h2, true, cd))
            }
            ResultView::_Phantom(..) => unreachable!(),
        }
    })
}

/// `simpMatch declName e` (private): a reducible `match` reduced, otherwise its discriminants
/// simplified; a `match` on a value discriminant (`"a"`, `5`, which `reduceMatcherApp?` does not
/// decide at reducible transparency) is rewritten with its equations, the overlap hypotheses
/// discharged by the simplifier (v4.37).
pub fn simp_match(d: &mut SimpM<'_>, decl_name: &Name, e: Expr) -> Res<SResult> {
    if let Some(e2) = reduce_matcher_app_q(sym(d), &e)?.get().cloned() {
        let h = mk_eq_refl(sym(d), e2.clone())?;
        return Ok(SResult::step(e2, h, false, false));
    }
    let env = meta(d).inner().env();
    let info = crate::meta_match::match_::matcher_info::env_entries::get_matcher_info_core_q(
        env,
        decl_name.clone(),
    );
    let Some(info) = info.get() else {
        return Ok(rfl());
    };
    let to_usize = |n: &Nat| n.to_u64().map_or(usize::MAX, |v| v as usize);
    let start = to_usize(info.num_params()) + 1;
    let stop = start + to_usize(info.num_discrs());
    let r = simp_app_arg_range(d, &e, start, stop)?;
    match r.view() {
        ResultView::Step { .. } => Ok(r.clone()),
        ResultView::Rfl {
            context_dependent: cd,
            ..
        } => {
            let args = crate::data::vocab::expr::get_app_args(e.clone());
            let mut has_value = false;
            for arg in args.iter().take(stop).skip(start) {
                if crate::meta_match::match_::value::is_match_value(meta(d), arg)? {
                    has_value = true;
                    break;
                }
            }
            if !has_value {
                return Ok(mk_rfl_result(true, cd));
            }
            let thms = crate::sym::simp::theorems_lookup::get_match_theorems(meta(d), decl_name)?;
            let dis = lean_obj::Value::into_obj(discharge_simp_self_pap());
            let r = crate::sym::simp::rewrite::theorems_rewrite(d, &thms, &dis, &e)?;
            match r.view() {
                ResultView::Step {
                    e_prime,
                    proof,
                    done,
                    context_dependent,
                } => Ok(SResult::step(
                    e_prime.clone(),
                    proof.clone(),
                    done,
                    cd || context_dependent,
                )),
                ResultView::Rfl {
                    context_dependent, ..
                } => Ok(mk_rfl_result(true, cd || context_dependent)),
                ResultView::_Phantom(..) => unreachable!(),
            }
        }
        ResultView::_Phantom(..) => unreachable!(),
    }
}

lean_obj::import! {
    /// `dischargeSimpSelf` as a `Discharger` (`_boxed`: Simp's, Sym's, Meta's and Core's context
    /// and state arguments, the expression and the world).
    pap fn discharge_simp_self_pap() -> lean_obj::closure::Closure =
        "l_Lean_Meta_Sym_Simp_dischargeSimpSelf___boxed" / 11;
}

/// `simpControl e`.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.simpControl", boxed)]
pub fn simp_control(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    if !matches!(e.view(), ExprView::App { .. }) {
        return Ok(rfl());
    }
    let ExprView::Const { decl_name, .. } = e.get_app_fn().view() else {
        return Ok(rfl());
    };
    let decl_name = decl_name.clone();
    if &decl_name == ITE.get() {
        simp_ite(d, e)
    } else if &decl_name == COND.get() {
        simp_cond(d, e)
    } else if &decl_name == DITE.get() {
        simp_dite(d, e)
    } else {
        simp_match(d, &decl_name, e)
    }
}

/// `reduceControl e`: `simpControl`, not final.
#[lean_obj::lean_export("Lean.Meta.Sym.Simp.reduceControl", boxed)]
pub fn reduce_control(d: &mut SimpM<'_>, e: Expr) -> Res<SResult> {
    Ok(result_mark_as_not_done(simp_control(d, e)?))
}

/// `simpMatch declName e` (the compiled signature's argument forms).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.ControlFlow.0.Lean.Meta.Sym.Simp.simpMatch",
    boxed
)]
pub fn entry_simp_match(d: &mut SimpM<'_>, decl_name: Name, e: Expr) -> Res<SResult> {
    simp_match(d, &decl_name, e)
}
