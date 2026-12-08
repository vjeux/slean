//! C exports of the functions of Lean v4.36.0's `src/kernel/expr_eq_fn.cpp` ported in [`slean_leanobj::expr_eq`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::crosscheck;
use slean_leanobj::expr_eq::*;
use slean_leanobj::obj::*;
use slean_rt::lean::*;

type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;

/// `Expr.eqv` (`lean_expr_eqv`): alpha equivalence; arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_eqv(a: *mut lean_object, b: *mut lean_object) -> u8 {
    crosscheck::scalar_call(
        "lean_expr_eqv",
        // SAFETY: borrowed `Expr`s.
        || unsafe { expr_eqv(Expr::borrow(&a), Expr::borrow(&b)) as u8 },
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_eqv").map(|f| f(a, b)) },
    )
}

/// `Expr.equal` (`lean_expr_equal`): also compares binder names and infos; arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_equal(a: *mut lean_object, b: *mut lean_object) -> u8 {
    crosscheck::scalar_call(
        "lean_expr_equal",
        // SAFETY: borrowed `Expr`s.
        || unsafe { expr_equal(Expr::borrow(&a), Expr::borrow(&b)) as u8 },
        // SAFETY: `F` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F>("lean_expr_equal").map(|f| f(a, b)) },
    )
}
