//! C export of Lean v4.36.0's `src/kernel/replace_fn.cpp` entry `lean_replace_expr`
//! (`Expr.replaceImpl`), ported in [`slean_leanobj::replace`] (arguments borrowed).

use lean_obj::closure::Closure;
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_replace_expr(f: &Closure, e: &Expr) -> Expr = crate::cpp::replace::replace_expr;
}

/// `Expr.replaceImpl f e`.
pub fn replace_expr(f: &Closure, e: &Expr) -> Expr {
    slean_leanobj::replace::replace_lean(f, e)
}
