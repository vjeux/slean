//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Eta.lean` (Copyright Amazon.com, Inc. or its
//! affiliates, Apache 2.0): eta-reduction of `Sym` terms (`etaReduce`, and `etaReduceAll` over
//! every subterm, with its address-keyed cache).
//!
//! Safe code over lean-types handles and lean-containers, calling compiled Lean through
//! lean-calls; its C entries are generated (`ports.txt`, `gen/exports.rs`).

use lean_obj::Nat;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::prelude::*;

/// `hasLooseBVarsInRange e n`: a loose bound variable with index below `n`.
pub fn has_loose_bvars_in_range(e: &Expr, n: usize) -> bool {
    e.loose_bvar_range() > 0
        && (0..n)
            .rev()
            .any(|i| slean_leanobj::loose_bvars::has_loose_bvar_at(e, &Nat::small(i)))
}

/// `etaReduceAux body n i default`: `f` when `body` is `f (.bvar (n-1)) ... (.bvar 0)` (after
/// `i` of them) and `f` has no loose bound variable below `n`, lowered by `n`; else `default`.
fn eta_reduce_aux(mut body: &Expr, n: usize, mut i: usize, default: &Expr) -> Expr {
    let mut m = n;
    loop {
        if m == 0 {
            return if has_loose_bvars_in_range(body, n) {
                default.clone()
            } else {
                slean_leanobj::loose_bvars::lower(body, &Nat::small(n), &Nat::small(n))
            };
        }
        // `.app f (.bvar j)` with `j == i`.
        let ExprView::App { r#fn: f, arg } = body.view() else {
            return default.clone();
        };
        let ExprView::Bvar { de_bruijn_index: j } = arg.view() else {
            return default.clone();
        };
        if j.to_small() != Some(i) {
            return default.clone();
        }
        body = f;
        m -= 1;
        i += 1;
    }
}

/// `etaReduce e`: `f` for `fun x₁ ... xₙ => f x₁ ... xₙ` with `f` free of the `xᵢ`, else `e`
/// itself (so pointer equality tells whether it reduced).
#[lean_obj::lean_export("Lean.Meta.Sym.etaReduce", boxed)]
pub fn eta_reduce(e: &Expr) -> Expr {
    if !matches!(e.view(), ExprView::Lam { .. }) {
        return e.clone();
    }
    let mut body = e;
    let mut n = 0;
    while let ExprView::Lam { body: b, .. } = body.view() {
        body = b;
        n += 1;
    }
    eta_reduce_aux(body, n, 0, e)
}

/// `isEtaReducible e`.
#[lean_obj::lean_export("Lean.Meta.Sym.isEtaReducible", boxed)]
pub fn is_eta_reducible(e: &Expr) -> bool {
    !eta_reduce(e).ptr_eq(e)
}

type Cache = lean_types::lean_std::data::hash_map::basic::HashMap<
    lean_types::lean::meta::sym::expr_ptr::ExprPtr,
    Expr,
>;
type Res<T> = Result<T, lean_types::lean::exception::Exception>;

/// `e.updateForallE! d b` and `e.updateLambdaE! d b`: `e` itself when both children are the
/// same objects.
fn update_binder(e: &Expr, d: Expr, b: Expr) -> Expr {
    match e.view() {
        ExprView::ForallE {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if binder_type.ptr_eq(&d) && body.ptr_eq(&b) {
                e.clone()
            } else {
                Expr::forall_e(binder_name.clone(), d, b, binder_info)
            }
        }
        ExprView::Lam {
            binder_name,
            binder_type,
            body,
            binder_info,
        } => {
            if binder_type.ptr_eq(&d) && body.ptr_eq(&b) {
                e.clone()
            } else {
                Expr::lam(binder_name.clone(), d, b, binder_info)
            }
        }
        _ => unreachable!("a binder"),
    }
}

/// `etaReduceWithCache.cache e e'` (with the address key).
fn cache(st: &mut Cache, e: &Expr, r: Expr) -> Expr {
    use lean_containers::HashMapExt;
    use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
    *st = std::mem::replace(st, Cache::empty()).insert(ExprPtr::mk(e.clone()), r.clone());
    r
}

/// `etaReduceWithCache.visit e`.
fn visit(c: &mut lean_types::monad::CoreM<'_>, st: &mut Cache, e: &Expr) -> Res<Expr> {
    use crate::core::rt::core_m::CoreOps;
    use lean_containers::HashMapExt;
    use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
    c.with_inc_rec_depth(|c| {
        if let Some(r) = st.get(&ExprPtr::mk(e.clone())) {
            return Ok(r.clone());
        }
        match e.view() {
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let d = visit(c, st, binder_type)?;
                let b = visit(c, st, body)?;
                let r = update_binder(e, d, b);
                Ok(cache(st, e, r))
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let e2 = eta_reduce(e);
                if e2.ptr_eq(e) {
                    let d = visit(c, st, binder_type)?;
                    let b = visit(c, st, body)?;
                    let r = update_binder(e, d, b);
                    Ok(cache(st, e, r))
                } else {
                    let r = visit(c, st, &e2)?;
                    Ok(cache(st, e, r))
                }
            }
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let t = visit(c, st, r#type)?;
                let v = visit(c, st, value)?;
                let b = visit(c, st, body)?;
                let r = if r#type.ptr_eq(&t) && value.ptr_eq(&v) && body.ptr_eq(&b) {
                    e.clone()
                } else {
                    Expr::let_e(decl_name.clone(), t, v, b, nondep)
                };
                Ok(cache(st, e, r))
            }
            ExprView::App { r#fn, arg } => {
                let f = visit(c, st, r#fn)?;
                let a = visit(c, st, arg)?;
                let r = if r#fn.ptr_eq(&f) && arg.ptr_eq(&a) {
                    e.clone()
                } else {
                    Expr::app(f, a)
                };
                Ok(cache(st, e, r))
            }
            ExprView::Mdata { data_0, expr } => {
                let b = visit(c, st, expr)?;
                let r = if expr.ptr_eq(&b) {
                    e.clone()
                } else {
                    Expr::mdata(data_0.clone(), b)
                };
                Ok(cache(st, e, r))
            }
            ExprView::Proj {
                type_name,
                idx,
                r#struct,
            } => {
                let b = visit(c, st, r#struct)?;
                let r = if r#struct.ptr_eq(&b) {
                    e.clone()
                } else {
                    Expr::proj(type_name.clone(), idx.clone(), b)
                };
                Ok(cache(st, e, r))
            }
            _ => Ok(e.clone()),
        }
    })
}

/// `etaReduceWithCache e c`: `etaReduce` at every subterm, reusing and extending the cache `c`.
#[lean_obj::lean_export("Lean.Meta.Sym.etaReduceWithCache", boxed)]
pub fn eta_reduce_with_cache(
    c: &mut lean_types::monad::CoreM<'_>,
    e: Expr,
    cache: Cache,
) -> Res<lean_types::Prod<Expr, Cache>> {
    use lean_types::ProdApi;
    let mut st = cache;
    let r = visit(c, &mut st, &e)?;
    Ok(lean_types::Prod::new(r, st))
}

/// `etaReduceAll e`: `etaReduce` at every subterm; `e` itself when none is eta-reducible.
#[lean_obj::lean_export("Lean.Meta.Sym.etaReduceAll", boxed)]
pub fn eta_reduce_all(c: &mut lean_types::monad::CoreM<'_>, e: Expr) -> Res<Expr> {
    use lean_containers::HashMapExt;
    if !crate::sym::sym_m::exists_subterm(&e, &mut |e| is_eta_reducible(e)) {
        return Ok(e);
    }
    let mut st = Cache::empty();
    visit(c, &mut st, &e)
}
