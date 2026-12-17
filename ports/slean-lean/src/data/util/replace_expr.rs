//! Port of Lean v4.36.0's `src/Lean/Util/ReplaceExpr.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `Expr.replace`, the `@[inline]` front of `replaceImpl`
//! (`@[extern "lean_replace_expr"]`, the runtime's own traversal in every slean binary).

#![forbid(unsafe_code)]

use lean_obj::Obj;
use lean_types::lean::expr::Expr;

lean_obj::import! {
    /// `Expr.replaceImpl f? e` (`@[extern "lean_replace_expr"]`): `f?` and `e` borrowed.
    fn replace_impl(f: &Obj, e: &Expr) -> Expr = "lean_replace_expr";
}

/// `e.replace f?` = `replaceImpl f? e`: each subterm `f?` maps to `some e'` replaced by `e'`
/// (not entered), the others rebuilt from their replaced children, shared subterms once.
#[lean_obj::lean_export("Lean.Expr.replace", boxed)]
pub fn expr_replace(f: &Obj, e: &Expr) -> Expr {
    replace_impl(f, e)
}
