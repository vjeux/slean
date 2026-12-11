//! C exports of the functions of Lean v4.36.0's `src/library/expr_lt.cpp` ported in [`slean_leanobj::expr_lt`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::crosscheck;
use slean_leanobj::expr_lt::*;
use slean_rt::lean::*;

type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;

/// `Expr.quickLt` (`lean_expr_quick_lt`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_quick_lt(a: *mut lean_object, b: *mut lean_object) -> u8 {
    crosscheck::scalar_call(
        "lean_expr_quick_lt",
        || unsafe { lt_entry(a, b, true) },
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_quick_lt").map(|f| f(a, b)) },
    )
}

/// `Expr.lt` (`lean_expr_lt`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_lt(a: *mut lean_object, b: *mut lean_object) -> u8 {
    crosscheck::scalar_call(
        "lean_expr_lt",
        || unsafe { lt_entry(a, b, false) },
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_lt").map(|f| f(a, b)) },
    )
}
