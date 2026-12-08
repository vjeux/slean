//! C exports of the functions of Lean v4.36.0's `src/kernel/expr.cpp` ported in [`slean_leanobj::loose_bvars`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::crosscheck;
use slean_leanobj::loose_bvars::*;
use slean_leanobj::obj::*;
use slean_rt::lean::*;

type F3 =
    unsafe extern "C" fn(*mut lean_object, *mut lean_object, *mut lean_object) -> *mut lean_object;

/// `Expr.hasLooseBVar` (`lean_expr_has_loose_bvar`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_has_loose_bvar(e: *mut lean_object, i: *mut lean_object) -> u8 {
    let r = if !lean_is_scalar(i) {
        0
    } else {
        // SAFETY: a borrowed `Expr`. C++ passes the index as `unsigned`.
        has_loose_bvar(unsafe { Expr::borrow(&e) }, lean_unbox(i) as u32) as u8
    };
    if crosscheck::enabled() {
        type F = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;
        if let Some(f) = unsafe { crosscheck::original::<F>("lean_expr_has_loose_bvar") } {
            let c = unsafe { f(e, i) };
            crosscheck::check(
                "lean_expr_has_loose_bvar",
                format_args!("{e:p}, {i:p}"),
                r,
                c,
            );
        }
    }
    r
}

/// `Expr.lowerLooseBVars` (`lean_expr_lower_loose_bvars`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_lower_loose_bvars(
    e: *mut lean_object,
    s: *mut lean_object,
    d: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_lower_loose_bvars",
        crosscheck::Shape::DiffFrom(e),
        || {
            // SAFETY: a borrowed `Expr`.
            let e_ref = unsafe { Expr::borrow(&e) };
            if !lean_is_scalar(s) || !lean_is_scalar(d) || lean_unbox(s) < lean_unbox(d) {
                e_ref.clone().into_raw()
            } else {
                lower_loose_bvars(e_ref, lean_unbox(s) as u32, lean_unbox(d) as u32).into_raw()
            }
        },
        // SAFETY: `F3` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F3>("lean_expr_lower_loose_bvars").map(|f| f(e, s, d)) },
    )
}

/// `Expr.liftLooseBVars` (`lean_expr_lift_loose_bvars`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_lift_loose_bvars(
    e: *mut lean_object,
    s: *mut lean_object,
    d: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_lift_loose_bvars",
        crosscheck::Shape::DiffFrom(e),
        || {
            // SAFETY: a borrowed `Expr`.
            let e_ref = unsafe { Expr::borrow(&e) };
            if !lean_is_scalar(s) || !lean_is_scalar(d) {
                e_ref.clone().into_raw()
            } else {
                lift_loose_bvars(e_ref, lean_unbox(s) as u32, lean_unbox(d) as u32).into_raw()
            }
        },
        // SAFETY: `F3` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F3>("lean_expr_lift_loose_bvars").map(|f| f(e, s, d)) },
    )
}
