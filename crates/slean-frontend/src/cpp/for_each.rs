//! C exports of Lean v4.36.0's `src/kernel/for_each_fn.cpp` finders, `lean_find_expr`
//! (`Expr.findImpl?`) and `lean_find_ext_expr` (`Expr.findExtImpl?`), ported in
//! [`slean_leanobj::for_each`] (arguments borrowed).

use lean_obj::closure::Closure;
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_find_expr(p: &Closure, e: &Expr) -> lean_types::Option<Expr> = slean_leanobj::for_each::find_expr;
    native fn lean_find_ext_expr(p: &Closure, e: &Expr) -> lean_types::Option<Expr> = slean_leanobj::for_each::find_ext_expr;
}
