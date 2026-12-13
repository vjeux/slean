//! Lean.Util.FindExpr (src/Lean/Util/FindExpr.lean): `find?`, `findExt?` and `occurs` over the
//! runtime's traversals (`lean_find_expr`, `lean_find_ext_expr`).

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

/// `Expr.find? p e`: `findImpl? p e`.
pub fn find_q(p: &Obj, e: &Expr) -> lean_types::Option<Expr> {
    lean_calls::lean::util::find_expr::find_impl_q(p, e)
}

/// `Expr.findExt? p e`: `findExtImpl? p e`.
pub fn find_ext_q(p: &Obj, e: &Expr) -> lean_types::Option<Expr> {
    lean_calls::lean::util::find_expr::find_ext_impl_q(p, e)
}

/// `Expr.occurs e t`: `(t.find? fun s => s == e).isSome` (`==` is `Expr.eqv`).
pub fn occurs(e: Expr, t: &Expr) -> bool {
    // consumed by the traversal: never stored or shared across threads
    let p = Closure::from_fn_local(1, move |a| {
        let s = Expr::from_obj(a[0].clone());
        Obj::boxed(slean_leanobj::expr_eq::expr_eqv(&s, &e) as usize)
    });
    lean_calls::lean::util::find_expr::find_impl_q(p.as_obj(), t)
        .get()
        .is_some()
}
