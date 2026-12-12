//! C exports of the functions of Lean v4.36.0's `src/kernel/abstract.cpp` ported in
//! [`slean_leanobj::abstract_`] (arguments borrowed).

use lean_obj::{LArray, Nat, Value};
use slean_leanobj::abstract_::abstract_core;
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_abstract_range(e: &Expr, n: &Nat, subst: &LArray<Expr>) -> Expr = crate::cpp::abstract_::abstract_range;
    native fn lean_expr_abstract(e: &Expr, subst: &LArray<Expr>) -> Expr = crate::cpp::abstract_::abstract_;
}

/// `Expr.abstractRange e n subst`: the first `n` entries of `subst` (all of them for a big `n`).
pub fn abstract_range(e: &Expr, n: &Nat, subst: &LArray<Expr>) -> Expr {
    let s = subst.as_slice();
    let n = n.as_obj().unbox().map_or(s.len(), |n| n.min(s.len()));
    abstract_core(e, n, s)
}

/// `Expr.abstract e subst`.
pub fn abstract_(e: &Expr, subst: &LArray<Expr>) -> Expr {
    let s = subst.as_slice();
    abstract_core(e, s.len(), s)
}
