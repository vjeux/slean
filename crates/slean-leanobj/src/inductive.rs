//! Helpers for the entry points Lean's compiler generates for every inductive type: `T.ctorIdx`
//! and the constructor eliminators `T.ctorElim` / `T.<ctor>.elim` (Lean v4.36.0).

use slean_rt::lean::*;

type O = *mut lean_object;

/// `T.ctorIdx` (`ctorIdx._impl`): the constructor index of `t` (borrowed) as a `Nat`.
///
/// # Safety
/// `t` must be a value of an inductive type.
pub unsafe fn ctor_idx(t: O) -> O {
    unsafe { lean_obj_tag_nat(t) }
}

/// `T.ctorElim` (`ctorElim._redArg`) for an inductive whose constructor `i` has `fields[i]` object
/// fields, all of them passed to the continuation: applies `k` to the fields of `t`, or returns
/// `k` itself for a constructor without fields (stored as a scalar). `t` and `k` are owned.
///
/// # Safety
/// `t` must be a value of the inductive, `fields` its constructors' field counts (constructors
/// with scalar fields are not supported), and `k` a closure taking that many arguments.
pub unsafe fn ctor_elim(t: O, k: O, fields: &[u8]) -> O {
    unsafe {
        let n = fields[lean_obj_tag(t) as usize] as usize;
        if n == 0 {
            lean_dec(t);
            return k;
        }
        let mut args = [std::ptr::null_mut(); 16];
        for (i, a) in args.iter_mut().enumerate().take(n) {
            *a = lean_ctor_get(t, i as u32);
            lean_inc(*a);
        }
        lean_dec_ref(t);
        match n {
            1 => lean_apply_1(k, args[0]),
            2 => lean_apply_2(k, args[0], args[1]),
            3 => lean_apply_3(k, args[0], args[1], args[2]),
            4 => lean_apply_4(k, args[0], args[1], args[2], args[3]),
            _ => lean_apply_n(k, n as u32, args.as_mut_ptr()),
        }
    }
}

/// Defines an inductive type's `ctorIdx._impl` (and its boxed form), `ctorElim` (`_redArg`, the
/// full form and the boxed one) and each `<ctor>.elim` (`_redArg` and full), as compiled.
///
/// ```ignore
/// slean_leanobj::ctor_elims! {
///     fields: [1, 1, 1, 2, 1, 0, 0, 0];
///     ctor_idx: l_Lean_HeadIndex_ctorIdx___impl, l_Lean_HeadIndex_ctorIdx___impl___boxed;
///     ctor_elim: l_Lean_HeadIndex_ctorElim___redArg, l_Lean_HeadIndex_ctorElim, l_Lean_HeadIndex_ctorElim___boxed;
///     elims: [l_Lean_HeadIndex_fvar_elim___redArg, l_Lean_HeadIndex_fvar_elim; ...];
/// }
/// ```
#[macro_export]
macro_rules! ctor_elims {
    (
        fields: [$($n:expr),* $(,)?];
        ctor_idx: $idx:ident, $idx_boxed:ident;
        ctor_elim: $red:ident, $full:ident, $boxed:ident;
        elims: [$($elim_red:ident, $elim:ident);* $(;)?];
    ) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $idx(t: *mut $crate::__lean::lean_object) -> *mut $crate::__lean::lean_object {
            unsafe { $crate::inductive::ctor_idx(t) }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $idx_boxed(t: *mut $crate::__lean::lean_object) -> *mut $crate::__lean::lean_object {
            unsafe {
                let r = $crate::inductive::ctor_idx(t);
                $crate::__lean::lean_dec(t);
                r
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $red(
            t: *mut $crate::__lean::lean_object,
            k: *mut $crate::__lean::lean_object,
        ) -> *mut $crate::__lean::lean_object {
            unsafe { $crate::inductive::ctor_elim(t, k, &[$($n),*]) }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $full(
            _motive: *mut $crate::__lean::lean_object,
            _ctor_idx: *mut $crate::__lean::lean_object,
            t: *mut $crate::__lean::lean_object,
            _h: *mut $crate::__lean::lean_object,
            k: *mut $crate::__lean::lean_object,
        ) -> *mut $crate::__lean::lean_object {
            unsafe { $red(t, k) }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(
            motive: *mut $crate::__lean::lean_object,
            ctor_idx: *mut $crate::__lean::lean_object,
            t: *mut $crate::__lean::lean_object,
            h: *mut $crate::__lean::lean_object,
            k: *mut $crate::__lean::lean_object,
        ) -> *mut $crate::__lean::lean_object {
            unsafe {
                let r = $full(motive, ctor_idx, t, h, k);
                $crate::__lean::lean_dec(ctor_idx);
                r
            }
        }

        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $elim_red(
                t: *mut $crate::__lean::lean_object,
                k: *mut $crate::__lean::lean_object,
            ) -> *mut $crate::__lean::lean_object {
                unsafe { $red(t, k) }
            }

            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $elim(
                _motive: *mut $crate::__lean::lean_object,
                t: *mut $crate::__lean::lean_object,
                _h: *mut $crate::__lean::lean_object,
                k: *mut $crate::__lean::lean_object,
            ) -> *mut $crate::__lean::lean_object {
                unsafe { $red(t, k) }
            }
        )*
    };
}

/// [`ctor_elims!`] for an enumeration (every constructor without fields, so values are passed as
/// unboxed `u8`): `ctorIdx._impl` (and boxed), `ctorElim` (`_redArg`, its boxed form, the full
/// form and its boxed form) and each `<ctor>.elim` (the same four), as compiled. The
/// continuation `k` is borrowed: the eliminator returns it with a new reference.
#[macro_export]
macro_rules! enum_elims {
    (
        ctor_idx: $idx:ident, $idx_boxed:ident;
        ctor_elim: $red:ident, $red_boxed:ident, $full:ident, $boxed:ident;
        elims: [$($er:ident, $erb:ident, $e:ident, $eb:ident);* $(;)?];
    ) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $idx(x: u8) -> *mut $crate::__lean::lean_object {
            unsafe {
                let b = $crate::__lean::lean_box(x as usize);
                let r = $crate::__lean::lean_obj_tag_nat(b);
                $crate::__lean::lean_dec(b);
                r
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $idx_boxed(x: *mut $crate::__lean::lean_object) -> *mut $crate::__lean::lean_object {
            unsafe { $idx($crate::__lean::lean_unbox(x) as u8) }
        }

        $crate::enum_elims!(@elim $red, $red_boxed, $full, $boxed, full);
        $( $crate::enum_elims!(@elim $er, $erb, $e, $eb, ctor); )*
    };
    (@elim $red:ident, $red_boxed:ident, $full:ident, $boxed:ident, $kind:ident) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $red(k: *mut $crate::__lean::lean_object) -> *mut $crate::__lean::lean_object {
            unsafe { $crate::__lean::lean_inc(k) };
            k
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $red_boxed(k: *mut $crate::__lean::lean_object) -> *mut $crate::__lean::lean_object {
            unsafe {
                let r = $red(k);
                $crate::__lean::lean_dec(k);
                r
            }
        }

        $crate::enum_elims!(@full $full, $boxed, $kind);
    };
    (@full $full:ident, $boxed:ident, full) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $full(
            _motive: *mut $crate::__lean::lean_object,
            _ctor_idx: *mut $crate::__lean::lean_object,
            _t: u8,
            _h: *mut $crate::__lean::lean_object,
            k: *mut $crate::__lean::lean_object,
        ) -> *mut $crate::__lean::lean_object {
            unsafe { $crate::__lean::lean_inc(k) };
            k
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(
            motive: *mut $crate::__lean::lean_object,
            ctor_idx: *mut $crate::__lean::lean_object,
            t: *mut $crate::__lean::lean_object,
            h: *mut $crate::__lean::lean_object,
            k: *mut $crate::__lean::lean_object,
        ) -> *mut $crate::__lean::lean_object {
            unsafe {
                let r = $full(motive, ctor_idx, $crate::__lean::lean_unbox(t) as u8, h, k);
                $crate::__lean::lean_dec(k);
                $crate::__lean::lean_dec(ctor_idx);
                r
            }
        }
    };
    (@full $full:ident, $boxed:ident, ctor) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $full(
            _motive: *mut $crate::__lean::lean_object,
            _t: u8,
            _h: *mut $crate::__lean::lean_object,
            k: *mut $crate::__lean::lean_object,
        ) -> *mut $crate::__lean::lean_object {
            unsafe { $crate::__lean::lean_inc(k) };
            k
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(
            motive: *mut $crate::__lean::lean_object,
            t: *mut $crate::__lean::lean_object,
            h: *mut $crate::__lean::lean_object,
            k: *mut $crate::__lean::lean_object,
        ) -> *mut $crate::__lean::lean_object {
            unsafe {
                let r = $full(motive, $crate::__lean::lean_unbox(t) as u8, h, k);
                $crate::__lean::lean_dec(k);
                r
            }
        }
    };
}

#[cfg(test)]
mod tests {
    // `inductive E | a | b` as compiled.
    crate::enum_elims! {
        ctor_idx: l_SleanTest_E_ctorIdx___impl, l_SleanTest_E_ctorIdx___impl___boxed;
        ctor_elim: l_SleanTest_E_ctorElim___redArg, l_SleanTest_E_ctorElim___redArg___boxed, l_SleanTest_E_ctorElim, l_SleanTest_E_ctorElim___boxed;
        elims: [
            l_SleanTest_E_a_elim___redArg, l_SleanTest_E_a_elim___redArg___boxed, l_SleanTest_E_a_elim, l_SleanTest_E_a_elim___boxed;
            l_SleanTest_E_b_elim___redArg, l_SleanTest_E_b_elim___redArg___boxed, l_SleanTest_E_b_elim, l_SleanTest_E_b_elim___boxed;
        ];
    }

    #[test]
    fn enum_eliminators_return_the_continuation() {
        use slean_rt::lean::lean_box;
        unsafe {
            assert_eq!(l_SleanTest_E_ctorIdx___impl(1), lean_box(1));
            assert_eq!(l_SleanTest_E_ctorElim___redArg(lean_box(7)), lean_box(7));
            assert_eq!(
                l_SleanTest_E_b_elim(lean_box(0), 1, lean_box(0), lean_box(9)),
                lean_box(9)
            );
            assert_eq!(
                l_SleanTest_E_a_elim___boxed(lean_box(0), lean_box(0), lean_box(0), lean_box(3)),
                lean_box(3)
            );
        }
    }
}
