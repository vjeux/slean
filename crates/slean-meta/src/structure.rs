//! Port of Lean v4.36.0's `src/Lean/Meta/Structure.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `getStructureName`, `etaStruct?` and `etaStructReduce`
//! (every structure instance's value goes through it). `mkProjections` and
//! `instantiateStructDefaultValueFn?` stay compiled.

#![forbid(unsafe_code)]

use crate::basic::{MetaM, MetaOps};
use crate::imports::MetaResult;
use lean_calls::lean as lc;
use lean_obj::{Nat, Value as _};
use slean_core::m;
use slean_core::rt::views::*;

fn nat_usize(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

/// `getStructureName struct`.
pub fn get_structure_name(m: &mut MetaM<'_>, s: &Expr) -> MetaResult<Name> {
    match s.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => {
            if !lc::structure::is_structure(m.env(), decl_name.clone()) {
                let msg = m!(
                    "`",
                    lc::message::of_const_name(decl_name.clone(), false),
                    "` is not a structure"
                );
                return crate::imports::throw_error_meta(m, msg);
            }
            Ok(decl_name.clone())
        }
        _ => crate::imports::throw_error_meta(m, m!("expected structure")),
    }
}

/// `isDefEqGuarded a b`: `try isExprDefEq a b catch _ => return false`.
fn is_def_eq_guarded(m: &mut MetaM<'_>, a: &Expr, b: &Expr) -> MetaResult<bool> {
    match m.is_def_eq(a.clone(), b.clone()) {
        Ok(v) => Ok(v),
        Err(ex) if crate::meta_basic::caught(&ex) => Ok(false),
        Err(ex) => Err(ex),
    }
}

/// `etaStruct?.sameParams params1 params2`.
fn same_params(m: &mut MetaM<'_>, p1: &[Expr], p2: &[Expr]) -> MetaResult<bool> {
    m.with_new_mctx_depth(false, |m| {
        if p1.len() != p2.len() {
            return Ok(false);
        }
        for (a, b) in p1.iter().zip(p2.iter()) {
            if !is_def_eq_guarded(m, a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

/// `etaStruct?.getProjectedExpr ctor induct params idx e x?`.
fn get_projected_expr(
    m: &mut MetaM<'_>,
    ctor: &Name,
    induct: &Name,
    params: &[Expr],
    idx: usize,
    e: &Expr,
    x0: Option<&Expr>,
) -> MetaResult<Option<Expr>> {
    if let ExprView::Proj {
        type_name,
        idx: i,
        r#struct: x,
    } = e.view()
    {
        if nat_usize(i) == idx && induct == type_name && x0.is_none_or(|x0| x0 == x) {
            let ty = m.infer_type(e.clone())?;
            let ety = m.whnf(ty)?;
            let params2 = ety.get_app_args();
            if same_params(m, params, &params2)? {
                return Ok(Some(x.clone()));
            }
        }
        return Ok(None);
    }
    if let ExprView::Const { decl_name: f, .. } = e.get_app_fn().view() {
        let info = lc::proj_fns::environment_get_projection_fn_info_q(m.env(), f.clone());
        if let Some(info) = info.get() {
            use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
            if info.ctor_name() == ctor
                && nat_usize(info.i()) == idx
                && e.get_app_num_args() == nat_usize(info.num_params()) + 1
            {
                let ExprView::App { r#fn: efn, arg: x } = e.view() else {
                    unreachable!("an application")
                };
                if x0.is_none_or(|x0| x0 == x) {
                    let params2 = efn.get_app_args();
                    if same_params(m, params, &params2)? {
                        return Ok(Some(x.clone()));
                    }
                }
            }
        }
    }
    Ok(None)
}

/// `etaStruct? e p`.
pub fn eta_struct_q(
    m: &mut MetaM<'_>,
    e: &Expr,
    p: &dyn Fn(&Name) -> bool,
) -> MetaResult<Option<Expr>> {
    let ExprView::Const {
        decl_name: ctor, ..
    } = e.get_app_fn().view()
    else {
        return Ok(None);
    };
    use lean_types::lean::declaration::{ConstantInfoView, ConstructorValApi as _};
    let Some(ci) = crate::imports::environment_find_q(&m.env(), ctor) else {
        return Ok(None);
    };
    let ConstantInfoView::CtorInfo { val: fval } = ci.view() else {
        return Ok(None);
    };
    let fval = fval.clone();
    if !p(fval.induct()) {
        return Ok(None);
    }
    let num_params = nat_usize(fval.num_params());
    let num_fields = nat_usize(fval.num_fields());
    if !(0 < num_fields && e.get_app_num_args() == num_params + num_fields) {
        return Ok(None);
    }
    let args = e.get_app_args();
    let params = &args[..num_params];
    let induct = fval.induct().clone();
    let Some(x) = get_projected_expr(m, ctor, &induct, params, 0, &args[num_params], None)? else {
        return Ok(None);
    };
    for i in 1..num_fields {
        let arg = &args[num_params + i];
        let Some(x2) = get_projected_expr(m, ctor, &induct, params, i, arg, Some(&x))? else {
            return Ok(None);
        };
        if x2 != x {
            return Ok(None);
        }
    }
    Ok(Some(x))
}

/// `etaStructReduce e p`.
pub fn eta_struct_reduce(
    m: &mut MetaM<'_>,
    e: &Expr,
    p: &dyn Fn(&Name) -> bool,
) -> MetaResult<Expr> {
    let e = m.instantiate_mvars(e.clone());
    let mut post = |m: &mut MetaM<'_>, e: &Expr| -> MetaResult<crate::transform::Step> {
        Ok(match eta_struct_q(m, e, p)? {
            Some(e) => crate::transform::Step::Done(e),
            None => crate::transform::Step::Continue(None),
        })
    };
    crate::transform::transform(
        m,
        &e,
        &mut crate::transform::meta_continue,
        &mut post,
        false,
        false,
    )
}

/// The compiled entries.
pub mod exports {
    use super::*;

    fn pred(p: lean_obj::Obj) -> impl Fn(&Name) -> bool {
        let p = lean_obj::closure::Closure::from_obj(p);
        move |n: &Name| p.apply1(n.clone().into_obj()).unbox() == Some(1)
    }

    /// `Lean.Meta.getStructureName`.
    pub fn get_structure_name(m: &mut MetaM<'_>, s: &Expr) -> MetaResult<Name> {
        super::get_structure_name(m, s)
    }

    /// `Lean.Meta.etaStruct?`.
    pub fn eta_struct_q(
        m: &mut MetaM<'_>,
        e: Expr,
        p: lean_obj::Obj,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let p = pred(p);
        Ok(lean_types::Option::from_option(super::eta_struct_q(
            m, &e, &p,
        )?))
    }

    /// `Lean.Meta.etaStructReduce`.
    pub fn eta_struct_reduce(m: &mut MetaM<'_>, e: Expr, p: lean_obj::Obj) -> MetaResult<Expr> {
        let p = pred(p);
        super::eta_struct_reduce(m, &e, &p)
    }
}
