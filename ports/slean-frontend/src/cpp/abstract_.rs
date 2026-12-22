//! C exports of the functions of Lean v4.36.0's `src/kernel/abstract.cpp` ported in
//! [`slean_leanobj::abstract_`] (arguments borrowed).

use lean_obj::{LArray, Nat};
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_expr_abstract_range(e: &Expr, n: &Nat, subst: &LArray<Expr>) -> Expr = slean_leanobj::abstract_::abstract_range;
    native fn lean_expr_abstract(e: &Expr, subst: &LArray<Expr>) -> Expr = slean_leanobj::abstract_::abstract_;
}
