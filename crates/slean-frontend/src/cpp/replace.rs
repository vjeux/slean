//! C export of Lean v4.36.0's `src/kernel/replace_fn.cpp` entry `lean_replace_expr`
//! (`Expr.replaceImpl`), ported in [`slean_leanobj::replace`] (arguments borrowed),
//! cross-checked against the C++ original under `SLEAN_CROSSCHECK`.

use lean_obj::Value;
use lean_obj::closure::Closure;
use slean_leanobj::crosscheck::{self, ExportShape};
use slean_leanobj::obj::Expr;

lean_obj::export! {
    native fn lean_replace_expr(f: &Closure, e: &Expr) -> Expr = crate::cpp::replace::replace_expr;
}

/// `Expr.replaceImpl f e`.
pub fn replace_expr(f: &Closure, e: &Expr) -> Expr {
    crosscheck::borrowed_object_call(
        "lean_replace_expr",
        ExportShape::DiffFrom(e.obj()),
        &[f.as_obj(), e.obj()],
        || slean_leanobj::replace::replace_lean(f, e),
    )
}
