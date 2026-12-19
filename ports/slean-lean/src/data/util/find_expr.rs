//! Lean.Util.FindExpr (src/Lean/Util/FindExpr.lean): `find?`, `findExt?` and `occurs` over the
//! traversals of Lean's `src/kernel/for_each_fn.cpp`, ported in [`slean_leanobj::for_each`], and
//! their C exports `lean_find_expr` (`Expr.findImpl?`) and `lean_find_ext_expr`
//! (`Expr.findExtImpl?`), arguments borrowed, which compiled callers reach.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

lean_obj::export! {
    native fn lean_find_expr(p: &Closure, e: &slean_leanobj::obj::Expr) -> lean_types::Option<slean_leanobj::obj::Expr> = slean_leanobj::for_each::find_expr;
    native fn lean_find_ext_expr(p: &Closure, e: &slean_leanobj::obj::Expr) -> lean_types::Option<slean_leanobj::obj::Expr> = slean_leanobj::for_each::find_ext_expr;
}

/// `Expr.find? p e`: `findImpl? p e`.
#[lean_obj::lean_export("Lean.Expr.find?", boxed)]
pub fn find_q(p: &Obj, e: &Expr) -> lean_types::Option<Expr> {
    slean_leanobj::for_each::find_expr(::lean_obj::retype_ref(p), e)
}

/// `Expr.findExt? p e`: `findExtImpl? p e`.
#[lean_obj::lean_export("Lean.Expr.findExt?", boxed)]
pub fn find_ext_q(p: &Obj, e: &Expr) -> lean_types::Option<Expr> {
    slean_leanobj::for_each::find_ext_expr(::lean_obj::retype_ref(p), e)
}

/// `Expr.occurs e t`: `(t.find? fun s => s == e).isSome` (`==` is `Expr.eqv`).
#[lean_obj::lean_export("Lean.Expr.occurs", boxed)]
pub fn occurs(e: Expr, t: &Expr) -> bool {
    // consumed by the traversal: never stored or shared across threads
    let p = Closure::from_fn_local(1, move |a| {
        let s = Expr::from_obj(a[0].clone());
        Obj::boxed(slean_leanobj::expr_eq::expr_eqv(&s, &e) as usize)
    });
    slean_leanobj::for_each::find_expr(::lean_obj::retype_ref(p.as_obj()), t)
        .get()
        .is_some()
}
