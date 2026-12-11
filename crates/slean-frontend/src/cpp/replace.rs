//! C exports of the functions of Lean v4.36.0's `src/kernel/replace_fn.cpp` ported in [`slean_leanobj::replace`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::crosscheck;
use slean_leanobj::obj::*;
use slean_leanobj::replace::*;
use slean_rt::lean::*;

/// `Expr.replaceImpl` (`lean_replace_expr`): `f` and `e` borrowed, result owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_replace_expr(
    f: *mut lean_object,
    e: *mut lean_object,
) -> *mut lean_object {
    type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
    crosscheck::object_call_with(
        "lean_replace_expr",
        crosscheck::Shape::DiffFrom(e),
        || {
            // SAFETY: `e` is a borrowed `Expr`.
            let e_ref = unsafe { Expr::borrow(&e) };
            replace_lean(f, e_ref).into_raw()
        },
        // SAFETY: `F` is the C++ signature; both arguments stay borrowed.
        || unsafe { crosscheck::original::<F>("lean_replace_expr").map(|g| g(f, e)) },
    )
}
