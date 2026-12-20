//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/OneFieldStructure.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): constructor/projection bijection chains around fvars
//! for non-recursive one-field non-class structures.

#![forbid(unsafe_code)]

use crate::core::rt::core_m::{CoreM, CoreOps as _};
use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, LString, Nat};
use lean_types::lean::declaration::ConstructorVal;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::meta::tactic::one_field_structure::{
    Bijection, BijectionApi as _, BijectionWrappedFVar, BijectionWrappedFVarApi as _,
};
use lean_types::{List, Option as LOption};

/// `Bijection.inv b`.
#[lean_obj::lean_export("Lean.Meta.OneFieldStructure.Bijection.inv")]
pub fn bijection_inv(b: Bijection) -> Bijection {
    let cur = b.is_ctor();
    b.with_is_ctor(!cur)
}

/// `Bijection.mkApp b e`.
#[lean_obj::lean_export(
    "Lean.Meta.OneFieldStructure.Bijection.mkApp",
    boxed,
    red_arg(x0, x1, x3 borrowed, void),
    red_arg_boxed
)]
pub fn bijection_mk_app(c: &mut CoreM<'_>, b: Bijection, e: Expr) -> MetaResult<Expr> {
    if b.is_ctor() {
        let head = Expr::r#const(
            b.ctor_val().to_constant_val().name().clone(),
            b.us().clone(),
        );
        let app = b.params().iter().fold(head, |f, a| Expr::app(f, a.clone()));
        Ok(Expr::app(app, e))
    } else {
        crate::meta::whnf::exports::mk_proj_fn(
            c,
            b.ctor_val().clone(),
            b.us().clone(),
            b.params(),
            Nat::small(0),
            e,
        )
    }
}

fn bijection_unapply_q(m: &mut MetaM<'_>, b: &Bijection, e: &Expr) -> MetaResult<Option<Expr>> {
    let e = crate::data::vocab::expr::consume_mdata(e);
    match e.view() {
        ExprView::App { arg, .. } => {
            let applied = bijection_mk_app(m.inner_mut(), b.clone(), arg.clone())?;
            if applied == e {
                Ok(Some(arg.clone()))
            } else {
                Ok(None)
            }
        }
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            if !b.is_ctor() && idx.is_zero() && type_name == b.ctor_val().induct() {
                let ty = m.infer_type(r#struct.clone())?;
                let x_type = m.whnf_d(ty)?;
                let expected = b.params().iter().fold(
                    Expr::r#const(b.ctor_val().induct().clone(), b.us().clone()),
                    |f, a| Expr::app(f, a.clone()),
                );
                if x_type == expected {
                    return Ok(Some(r#struct.clone()));
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// `Bijection.mkAppAndSimplify b e`.
#[lean_obj::lean_export("Lean.Meta.OneFieldStructure.Bijection.mkAppAndSimplify", boxed)]
pub fn bijection_mk_app_and_simplify(m: &mut MetaM<'_>, b: Bijection, e: Expr) -> MetaResult<Expr> {
    let inv = bijection_inv(b.clone());
    if let Some(x) = bijection_unapply_q(m, &inv, &e)? {
        return Ok(x);
    }
    bijection_mk_app(m.inner_mut(), b, e)
}

fn one_field_ctor_q(env: &LeanEnvironment, struct_name: &Name) -> Option<ConstructorVal> {
    if crate::env::class::is_class(env.clone(), struct_name) {
        return None;
    }
    let ctor_val =
        crate::env::structure::get_non_rec_structure_ctor_q(env.clone(), struct_name.clone())
            .get()
            .cloned()?;
    if ctor_val.num_fields().to_u64() != Some(1) {
        return None;
    }
    Some(ctor_val)
}

fn build_bijection_q(
    m: &mut MetaM<'_>,
    is_ctor: bool,
    ctor_val: ConstructorVal,
    us: List<Level>,
    params: LArray<Expr>,
) -> MetaResult<Option<Bijection>> {
    if ctor_val.num_params().to_u64() != Some(params.len() as u64) {
        return Ok(None);
    }
    let struct_ty = params.iter().fold(
        Expr::r#const(ctor_val.induct().clone(), us.clone()),
        |f, a| Expr::app(f, a.clone()),
    );
    if crate::meta::infer_type::is_prop(m, &struct_ty)? {
        let ctor_ty = m.infer_type(Expr::r#const(
            ctor_val.to_constant_val().name().clone(),
            us.clone(),
        ))?;
        let inst = crate::meta::basic_misc::exports::instantiate_forall(m, ctor_ty, &params)?;
        let whnf = m.whnf_d(inst)?;
        let ExprView::ForallE { binder_type, .. } = whnf.view() else {
            return Ok(None);
        };
        if !crate::meta::infer_type::is_prop(m, binder_type)? {
            return Ok(None);
        }
    }
    Ok(Some(Bijection::mk(is_ctor, ctor_val, us, params)))
}

fn is_ctor_info(env: &LeanEnvironment, decl_name: &Name) -> Option<ConstructorVal> {
    let ci = crate::env::environment::find_q(env.clone(), decl_name.clone(), true)
        .get()
        .cloned()?;
    match ci.view() {
        lean_types::lean::declaration::ConstantInfoView::CtorInfo { val } => Some(val.clone()),
        _ => None,
    }
}

/// `bijectionWrappedFVar? e outer`.
#[lean_obj::lean_export("Lean.Meta.OneFieldStructure.bijectionWrappedFVar?", boxed)]
pub fn bijection_wrapped_fvar_q(
    m: &mut MetaM<'_>,
    e: Expr,
    outer: List<Bijection>,
) -> MetaResult<LOption<BijectionWrappedFVar>> {
    let e = crate::data::vocab::expr::consume_mdata(&e).clone();
    match e.view() {
        ExprView::Fvar { fvar_id } => Ok(LOption::some(BijectionWrappedFVar::mk(
            fvar_id.clone(),
            outer,
        ))),
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } if idx.is_zero() => {
            let env = m.env().clone();
            let Some(ctor_val) = one_field_ctor_q(&env, type_name) else {
                return Ok(LOption::none());
            };
            let ty = m.infer_type(r#struct.clone())?;
            let x_type = m.whnf_d(ty)?;
            let fn_expr = x_type.get_app_fn();
            let ExprView::Const { decl_name, us } = fn_expr.view() else {
                return Ok(LOption::none());
            };
            if decl_name != type_name {
                return Ok(LOption::none());
            }
            let args = LArray::from_vec(x_type.get_app_args());
            let Some(b) = build_bijection_q(m, false, ctor_val, us.clone(), args)? else {
                return Ok(LOption::none());
            };
            bijection_wrapped_fvar_q(m, r#struct.clone(), List::cons(b, outer))
        }
        ExprView::App { .. } => {
            let fn_expr = e.get_app_fn();
            let ExprView::Const { decl_name, us } = fn_expr.view() else {
                return Ok(LOption::none());
            };
            let args = e.get_app_args();
            let env = m.env().clone();
            let (is_ctor, ctor_val) = if let Some(proj_info) =
                crate::core::proj_fns::get_projection_fn_info_q(env.clone(), decl_name.clone())
                    .get()
                    .cloned()
            {
                let Some(cv) = is_ctor_info(&env, proj_info.ctor_name()) else {
                    return Ok(LOption::none());
                };
                (false, cv)
            } else if let Some(cv) = is_ctor_info(&env, decl_name) {
                (true, cv)
            } else {
                return Ok(LOption::none());
            };
            let nparams = ctor_val.num_params().to_u64().unwrap_or(usize::MAX as u64) as usize;
            if args.len() != nparams + 1 {
                return Ok(LOption::none());
            }
            let Some(ctor_val) = one_field_ctor_q(&env, ctor_val.induct()) else {
                return Ok(LOption::none());
            };
            let params = LArray::from_vec(args[..nparams].to_vec());
            let Some(b) = build_bijection_q(m, is_ctor, ctor_val, us.clone(), params)? else {
                return Ok(LOption::none());
            };
            bijection_wrapped_fvar_q(m, args[nparams].clone(), List::cons(b, outer))
        }
        _ => Ok(LOption::none()),
    }
}
