//! C exports of the functions of Lean v4.36.0's `src/kernel/abstract.cpp` ported in [`slean_leanobj::abstract_`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::abstract_::*;
use slean_leanobj::crosscheck;
use slean_rt::lean::*;

type F2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;

type F3 =
    unsafe extern "C" fn(*mut lean_object, *mut lean_object, *mut lean_object) -> *mut lean_object;

/// `Expr.abstractRange` (`lean_expr_abstract_range`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_abstract_range(
    e: *mut lean_object,
    n: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_abstract_range",
        crosscheck::Shape::DiffFrom(e),
        || {
            // SAFETY: `subst` is a borrowed `Array Expr`.
            let size = unsafe { lean_array_size(subst) };
            let n_ = if !lean_is_scalar(n) {
                size
            } else {
                lean_unbox(n).min(size)
            };
            unsafe { abstract_core(e, n_, subst) }.into_raw()
        },
        // SAFETY: `F3` is the C++ signature; arguments borrowed.
        || unsafe {
            crosscheck::original::<F3>("lean_expr_abstract_range").map(|f| f(e, n, subst))
        },
    )
}

/// `Expr.abstract` (`lean_expr_abstract`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_abstract(
    e: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_abstract",
        crosscheck::Shape::DiffFrom(e),
        // SAFETY: `subst` is a borrowed `Array Expr`.
        || unsafe { abstract_core(e, lean_array_size(subst), subst) }.into_raw(),
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_expr_abstract").map(|f| f(e, subst)) },
    )
}
