//! C exports of the functions of Lean v4.36.0's `src/library/expr_lt.cpp` ported in
//! [`slean_leanobj::expr_lt`] (arguments borrowed), cross-checked against the C++ originals
//! under `SLEAN_CROSSCHECK`.

use slean_leanobj::crosscheck;
use slean_leanobj::expr_lt::lt_entry;
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_quick_lt(a: &Expr, b: &Expr) -> bool = crate::cpp::expr_lt::quick_lt;
    native fn lean_expr_lt(a: &Expr, b: &Expr) -> bool = crate::cpp::expr_lt::lt;
}

/// `Expr.quickLt` (`lean_expr_quick_lt`): hashes first.
pub fn quick_lt(a: &Expr, b: &Expr) -> bool {
    crosscheck::borrowed_bool_call("lean_expr_quick_lt", a.obj(), b.obj(), || {
        lt_entry(a, b, true)
    })
}

/// `Expr.lt` (`lean_expr_lt`): structural.
pub fn lt(a: &Expr, b: &Expr) -> bool {
    crosscheck::borrowed_bool_call("lean_expr_lt", a.obj(), b.obj(), || lt_entry(a, b, false))
}
