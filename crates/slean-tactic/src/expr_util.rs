//! Expression helpers several ports share, each a Lean definition over views: the `update*!`
//! functions (`e` itself when nothing changed, as Lean's `ptrEq` checks), `mkAppN`,
//! `getAppFn`/`getAppArgs`, `isAtomic`, and a free-variable replacement (`Expr.replace` with a
//! function that only acts on free variables).

use lean_obj::PtrMap;
use lean_types::lean::expr::{Expr, ExprApi, ExprView, FVarId};
use lean_types::prelude::*;

/// `e.isAtomic`.
pub fn is_atomic(e: &Expr) -> bool {
    matches!(
        e.view(),
        ExprView::Const { .. }
            | ExprView::Sort { .. }
            | ExprView::Bvar { .. }
            | ExprView::Lit { .. }
            | ExprView::Mvar { .. }
            | ExprView::Fvar { .. }
    )
}

/// `mkAppN f args`.
pub fn mk_app_n(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter().fold(f, Expr::app)
}

/// `e.getAppFn` and `e.getAppArgs`.
pub fn app_fn_args(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e;
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        f = r#fn;
    }
    args.reverse();
    (f.clone(), args)
}

/// `e.updateApp! f a`.
pub fn update_app(e: &Expr, f: Expr, a: Expr) -> Expr {
    match e.view() {
        ExprView::App { r#fn, arg } => {
            if r#fn.ptr_eq(&f) && arg.ptr_eq(&a) {
                e.clone()
            } else {
                Expr::app(f, a)
            }
        }
        _ => unreachable!("app expected"),
    }
}

/// `e.updateMData! e'`.
pub fn update_mdata(e: &Expr, new: Expr) -> Expr {
    match e.view() {
        ExprView::Mdata { data_0, expr } => {
            if expr.ptr_eq(&new) {
                e.clone()
            } else {
                Expr::mdata(data_0.clone(), new)
            }
        }
        _ => unreachable!("mdata expected"),
    }
}

/// `e.updateProj! s`.
pub fn update_proj(e: &Expr, new: Expr) -> Expr {
    match e.view() {
        ExprView::Proj {
            type_name,
            idx,
            r#struct,
        } => {
            if r#struct.ptr_eq(&new) {
                e.clone()
            } else {
                Expr::proj(type_name.clone(), idx.clone(), new)
            }
        }
        _ => unreachable!("proj expected"),
    }
}

/// `e.updateLambda! bi t b` / `e.updateForall! bi t b` with `e`'s own binder info.
pub fn update_binder(e: &Expr, t: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if binder_type.ptr_eq(&t) && body.ptr_eq(&b) {
                e.clone()
            } else {
                Expr::lam(binder_name.clone(), t, b, binder_info)
            }
        }
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if binder_type.ptr_eq(&t) && body.ptr_eq(&b) {
                e.clone()
            } else {
                Expr::forall_e(binder_name.clone(), t, b, binder_info)
            }
        }
        _ => unreachable!("a binder expected"),
    }
}

/// `e.updateLetE! t v b`.
pub fn update_let(e: &Expr, t: Expr, v: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::LetE {
            decl_name,
            r#type,
            value,
            body,
            nondep,
        } => {
            if r#type.ptr_eq(&t) && value.ptr_eq(&v) && body.ptr_eq(&b) {
                e.clone()
            } else {
                Expr::let_e(decl_name.clone(), t, v, b, nondep)
            }
        }
        _ => unreachable!("let expected"),
    }
}

/// `e.replace fun e => match e with | .fvar id => f id | _ => none`: every free variable `f` maps
/// replaced (each shared subterm rebuilt once; subterms without free variables kept as they are,
/// which `replace` would also leave unchanged).
pub fn replace_fvars(e: &Expr, f: &impl Fn(&FVarId) -> Option<Expr>) -> Expr {
    fn go(e: &Expr, f: &impl Fn(&FVarId) -> Option<Expr>, cache: &mut PtrMap<Expr, Expr>) -> Expr {
        if !e.has_fvar() {
            return e.clone();
        }
        if let Some(r) = cache.get(e) {
            return r.clone();
        }
        let r = match e.view() {
            ExprView::Fvar { fvar_id } => f(fvar_id).unwrap_or_else(|| e.clone()),
            ExprView::App { r#fn, arg } => {
                let (a, b) = (go(r#fn, f, cache), go(arg, f, cache));
                update_app(e, a, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            }
            | ExprView::ForallE {
                binder_type, body, ..
            } => {
                let (t, b) = (go(binder_type, f, cache), go(body, f, cache));
                update_binder(e, t, b)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (
                    go(r#type, f, cache),
                    go(value, f, cache),
                    go(body, f, cache),
                );
                update_let(e, t, v, b)
            }
            ExprView::Mdata { expr, .. } => {
                let x = go(expr, f, cache);
                update_mdata(e, x)
            }
            ExprView::Proj { r#struct, .. } => {
                let s = go(r#struct, f, cache);
                update_proj(e, s)
            }
            _ => e.clone(),
        };
        cache.insert(e.clone(), r.clone());
        r
    }
    go(e, f, &mut PtrMap::new())
}
