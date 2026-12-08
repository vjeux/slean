//! The `_boxed` forms of ported entry points (the entry points themselves are
//! `slean_leanobj::entry!`): Lean's boxed calling convention owns every argument, so a `_boxed`
//! wrapper calls the unboxed function and releases the arguments that function borrows.

/// The `_boxed` form of an object-returning function: releases the borrowed arguments (`dec`).
macro_rules! boxed_obj {
    ($boxed:ident, $name:ident, ($($a:ident),*), dec: [$($d:ident),*]) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: *mut slean_rt::lean::lean_object),*) -> *mut slean_rt::lean::lean_object {
            unsafe {
                let r = $name($($a),*);
                $(slean_rt::lean::lean_dec($d);)*
                r
            }
        }
    };
}

/// The `_boxed` form of a `UInt8`-returning function: releases the borrowed arguments (`dec`) and
/// boxes the result.
macro_rules! boxed_u8 {
    ($boxed:ident, $name:ident, ($($a:ident),*), dec: [$($d:ident),*]) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed($($a: *mut slean_rt::lean::lean_object),*) -> *mut slean_rt::lean::lean_object {
            unsafe {
                let r = $name($($a),*);
                $(slean_rt::lean::lean_dec($d);)*
                slean_rt::lean::lean_box(r as usize)
            }
        }
    };
}

pub(crate) use boxed_obj;
pub(crate) use boxed_u8;
