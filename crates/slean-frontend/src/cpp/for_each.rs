//! C exports of the functions of Lean v4.36.0's `src/kernel/for_each_fn.cpp` ported in [`slean_leanobj::for_each`],
//! cross-checked against the C++ originals under `SLEAN_CROSSCHECK`.

use slean_leanobj::crosscheck;
use slean_leanobj::for_each::*;
use slean_leanobj::obj::*;
use slean_rt::lean::*;

type F2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;

/// `Expr.findImpl?` (`lean_find_expr`): the first subterm satisfying `p`, partial
/// applications included. Arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_find_expr(
    p: *mut lean_object,
    e_: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_find_expr",
        crosscheck::Shape::OptionByAddress,
        || {
            // SAFETY: a borrowed `Expr`.
            let e = unsafe { Expr::borrow(&e_) };
            let mut found: *mut lean_object = std::ptr::null_mut();
            ForEach::<_, true>::new(|e: &Expr| {
                if !found.is_null() {
                    return false;
                }
                if unsafe { call(p, e) } != 0 {
                    found = e.raw();
                    return false;
                }
                true
            })
            .apply(e);
            unsafe { mk_option(found) }
        },
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_find_expr").map(|f| f(p, e_)) },
    )
}

/// `Expr.findExtImpl?` (`lean_find_ext_expr`): like `lean_find_expr` with a `FindStep`
/// predicate (found, visit, done), skipping partial applications. Arguments borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_find_ext_expr(
    p: *mut lean_object,
    e_: *mut lean_object,
) -> *mut lean_object {
    crosscheck::object_call_with(
        "lean_find_ext_expr",
        crosscheck::Shape::OptionByAddress,
        || {
            // SAFETY: a borrowed `Expr`.
            let e = unsafe { Expr::borrow(&e_) };
            let mut found: *mut lean_object = std::ptr::null_mut();
            ForEach::<_, false>::new(|e: &Expr| {
                if !found.is_null() {
                    return false;
                }
                match unsafe { call(p, e) } {
                    0 => {
                        found = e.raw();
                        false
                    }
                    1 => true,
                    2 => false,
                    _ => unreachable!("FindStep has three constructors"),
                }
            })
            .apply(e);
            unsafe { mk_option(found) }
        },
        // SAFETY: `F2` is the C++ signature; arguments borrowed.
        || unsafe { crosscheck::original::<F2>("lean_find_ext_expr").map(|f| f(p, e_)) },
    )
}
