//! Port of Lean v4.37.0's `src/Lean/Util/ReplaceExpr.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `Expr.replace`, the `@[inline]` front of `replaceImpl`
//! (`@[extern "lean_replace_expr"]`). `src/kernel/replace_fn.cpp`'s traversal is ported in
//! [`slean_leanobj::replace`]; its C export `lean_replace_expr` (arguments borrowed) is here.

#![forbid(unsafe_code)]

use lean_obj::Obj;
use lean_types::lean::expr::Expr;

lean_obj::export! {
    native fn lean_replace_expr(f: &lean_obj::closure::Closure, e: &slean_leanobj::obj::Expr) -> slean_leanobj::obj::Expr = slean_leanobj::replace::replace_expr;
}

/// `e.replace f?` = `replaceImpl f? e`: each subterm `f?` maps to `some e'` replaced by `e'`
/// (not entered), the others rebuilt from their replaced children, shared subterms once.
#[lean_obj::lean_export("Lean.Expr.replace", boxed)]
pub fn expr_replace(f: &Obj, e: &Expr) -> Expr {
    slean_leanobj::replace::replace_expr(::lean_obj::retype_ref(f), e)
}
