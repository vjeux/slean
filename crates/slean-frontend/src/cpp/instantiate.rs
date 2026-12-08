//! C exports of the functions of Lean v4.36.0's `src/kernel/instantiate.cpp` ported in [`slean_leanobj::instantiate`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::crosscheck;
use slean_leanobj::instantiate::*;
use slean_leanobj::obj::*;
use slean_rt::lean::*;

type F2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;

type F4 = unsafe extern "C" fn(
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
    *mut lean_object,
) -> *mut lean_object;

/// `Expr.instantiate1` (`lean_expr_instantiate1`): `a` and `e` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate1(
    a0: *mut lean_object,
    e0: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_instantiate1",
        crosscheck::Shape::DiffFrom(a0),
        || {
            // SAFETY: borrowed `Expr`s.
            let a = unsafe { Expr::borrow(&a0) };
            if !a.has_loose_bvars() {
                a.clone().into_raw()
            } else {
                let e = unsafe { Expr::borrow(&e0) };
                instantiate(a, 0, &[e]).into_raw()
            }
        },
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_expr_instantiate1").map(|f| f(a0, e0)) },
    )
}

/// `Expr.instantiate` (`lean_expr_instantiate`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate(
    a: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_instantiate",
        crosscheck::Shape::DiffFrom(a),
        // SAFETY: `subst` is a borrowed `Array Expr`.
        || {
            instantiate_core(
                a,
                unsafe { array_slice(subst, 0, lean_array_size(subst)) },
                false,
            )
        },
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_expr_instantiate").map(|f| f(a, subst)) },
    )
}

/// `Expr.instantiateRange` (`lean_expr_instantiate_range`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate_range(
    a: *mut lean_object,
    begin: *mut lean_object,
    end: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_instantiate_range",
        crosscheck::Shape::DiffFrom(a),
        || {
            // SAFETY: `subst` is a borrowed `Array Expr`.
            let size = unsafe { lean_array_size(subst) };
            let (b, e) = check_range(begin, end, size, c"invalid range for Expr.instantiateRange");
            instantiate_core(a, unsafe { array_slice(subst, b, e) }, false)
        },
        // SAFETY: `F4` is the C++ signature; arguments borrowed.
        || unsafe {
            crosscheck::original::<F4>("lean_expr_instantiate_range")
                .map(|f| f(a, begin, end, subst))
        },
    )
}

/// `Expr.instantiateRev` (`lean_expr_instantiate_rev`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate_rev(
    a: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_instantiate_rev",
        crosscheck::Shape::DiffFrom(a),
        // SAFETY: `subst` is a borrowed `Array Expr`.
        || {
            instantiate_core(
                a,
                unsafe { array_slice(subst, 0, lean_array_size(subst)) },
                true,
            )
        },
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_expr_instantiate_rev").map(|f| f(a, subst)) },
    )
}

/// `Expr.instantiateRevRange` (`lean_expr_instantiate_rev_range`): arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_expr_instantiate_rev_range(
    a: *mut lean_object,
    begin: *mut lean_object,
    end: *mut lean_object,
    subst: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_expr_instantiate_rev_range",
        crosscheck::Shape::DiffFrom(a),
        || {
            // SAFETY: `subst` is a borrowed `Array Expr`.
            let size = unsafe { lean_array_size(subst) };
            let (b, e) = check_range(
                begin,
                end,
                size,
                c"invalid range for Expr.instantiateRevRange",
            );
            instantiate_core(a, unsafe { array_slice(subst, b, e) }, true)
        },
        // SAFETY: `F4` is the C++ signature; arguments borrowed.
        || unsafe {
            crosscheck::original::<F4>("lean_expr_instantiate_rev_range")
                .map(|f| f(a, begin, end, subst))
        },
    )
}
