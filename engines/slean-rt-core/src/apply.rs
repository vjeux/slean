//! Closure application: `lean_apply_1` .. `lean_apply_16`, `lean_apply_n`, `lean_apply_m`.
//! Same semantics and structure as Lean's generated `src/runtime/apply.cpp` (Lean 4, Apache 2.0):
//! exact, partial (fixing arguments into a new closure) and over-saturated applications; closures
//! whose arity exceeds 16 take their arguments as an array. The per-arity functions are in
//! `apply_n.rs`.

use crate::abi;
use crate::frame::Owned;
use crate::lean::*;
use core::ffi::c_void;

type O = *mut lean_object;

/// The types of a closure's code (arity up to 16: one parameter per argument; above, one array).
/// spec 010 FR60: in builds that abort on a panic (the release profile: slean's static runtime, and
/// a release toolchain's shared library), the code is called as a function that does not unwind
/// (`extern "C"`), as Lean's `apply.cpp` calls it. A call that may unwind (`extern "C-unwind"`)
/// from code that aborts on a panic gets a landing pad that aborts, which keeps the call out of
/// tail position: an exact application then stayed on the stack for as long as the closure ran,
/// and a loop of closures calling each other through `lean_apply_2` (`Async`'s `for`,
/// continuation-passing code) grew the stack by ~190 bytes an iteration until it overflowed, where
/// Lean's tail calls run in constant space. Nothing unwinds through Lean code in such a build (a
/// panic aborts where it happens, spec 010 DEC-3); builds that unwind keep `extern "C-unwind"`,
/// whose calls have no landing pad there.
macro_rules! code_types {
    ($abi:literal) => {
        type F1 = unsafe extern $abi fn(O) -> O;
        type F2 = unsafe extern $abi fn(O, O) -> O;
        type F3 = unsafe extern $abi fn(O, O, O) -> O;
        type F4 = unsafe extern $abi fn(O, O, O, O) -> O;
        type F5 = unsafe extern $abi fn(O, O, O, O, O) -> O;
        type F6 = unsafe extern $abi fn(O, O, O, O, O, O) -> O;
        type F7 = unsafe extern $abi fn(O, O, O, O, O, O, O) -> O;
        type F8 = unsafe extern $abi fn(O, O, O, O, O, O, O, O) -> O;
        type F9 = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O) -> O;
        type F10 = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O) -> O;
        type F11 = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O) -> O;
        type F12 = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        type F13 = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        type F14 = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        type F15 = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        type F16 = unsafe extern $abi fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
        type FN = unsafe extern $abi fn(*const O) -> O;
    };
}
#[cfg(panic = "abort")]
code_types!("C");
#[cfg(not(panic = "abort"))]
code_types!("C-unwind");

/// Calls the code pointer of a closure with `args.len() == arity` arguments.
#[inline(always)]
pub unsafe fn curry(f: *mut c_void, args: &[O]) -> O {
    use core::mem::transmute as t;
    let a = args;
    // SAFETY: `f` is a closure's code pointer of arity `args.len()` (the caller's contract): Lean
    // compiles code of arity up to 16 to take its arguments separately, and above 16 as one array
    // pointer; each owned argument passes on to it.
    unsafe {
        match a.len() {
            1 => t::<*mut c_void, F1>(f)(a[0]),
            2 => t::<*mut c_void, F2>(f)(a[0], a[1]),
            3 => t::<*mut c_void, F3>(f)(a[0], a[1], a[2]),
            4 => t::<*mut c_void, F4>(f)(a[0], a[1], a[2], a[3]),
            5 => t::<*mut c_void, F5>(f)(a[0], a[1], a[2], a[3], a[4]),
            6 => t::<*mut c_void, F6>(f)(a[0], a[1], a[2], a[3], a[4], a[5]),
            7 => t::<*mut c_void, F7>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]),
            8 => t::<*mut c_void, F8>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]),
            9 => t::<*mut c_void, F9>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]),
            10 => {
                t::<*mut c_void, F10>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9])
            }
            11 => t::<*mut c_void, F11>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10],
            ),
            12 => t::<*mut c_void, F12>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
            ),
            13 => t::<*mut c_void, F13>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
            ),
            14 => t::<*mut c_void, F14>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13],
            ),
            15 => t::<*mut c_void, F15>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13], a[14],
            ),
            16 => t::<*mut c_void, F16>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13], a[14], a[15],
            ),
            0 => lean_internal_panic_unreachable(),
            _ => t::<*mut c_void, FN>(f)(a.as_ptr()),
        }
    }
}

/// The fixed arguments of `f` followed by `as_[..arity - fixed]`, owned (moved out of an
/// exclusive `f`, else shared with `inc`). Returns the code pointer; `f` is released.
#[inline(always)]
unsafe fn take_args(f: O, as_: &[O], buf: &mut [O]) -> *mut c_void {
    // SAFETY: `f` is an owned closure of arity `buf.len()` missing exactly `as_` arguments (the
    // caller's contract); its `fixed` arguments are moved out of an exclusive `f` (freed after) or
    // retained from a shared one (released after).
    unsafe {
        let fun = lean_closure_fun(f);
        let src = lean_closure_arg_cptr(f);
        let fixed = lean_closure_num_fixed(f) as usize;
        let arity = buf.len();
        buf[fixed..arity].copy_from_slice(&as_[..arity - fixed]);
        if lean_is_exclusive(f) {
            core::ptr::copy_nonoverlapping(src, buf.as_mut_ptr(), fixed);
            lean_free_object(f);
        } else {
            for (i, d) in buf[..fixed].iter_mut().enumerate() {
                let x = *src.add(i);
                lean_inc(x);
                *d = x;
            }
            lean_dec_ref(f);
        }
        fun
    }
}

/// `f` (arity above 16, code taking an argument array) applied to exactly the arguments it is
/// missing.
#[inline(never)]
unsafe fn apply_exact_big(f: O, as_: &[O]) -> O {
    // SAFETY: `f` is an owned closure of arity above 16 missing exactly `as_` (the caller's
    // contract): its arguments fill an array of its arity, passed to its code.
    unsafe {
        let mut buf = vec![core::ptr::null_mut(); lean_closure_arity(f) as usize];
        let fun = take_args(f, as_, &mut buf);
        curry(fun, &buf)
    }
}

/// `f` applied to more arguments than it is missing: the result is applied to the rest.
#[inline(never)]
unsafe fn apply_oversat(f: O, as_: &[O]) -> O {
    // SAFETY: `f` is an owned closure missing fewer than `as_.len()` arguments (the caller's
    // contract): the first `m` saturate it, and its result (owned) takes the rest.
    unsafe {
        let arity = lean_closure_arity(f) as usize;
        let m = arity - lean_closure_num_fixed(f) as usize;
        let new_f = if arity <= 16 {
            let mut buf = [core::ptr::null_mut(); 16];
            let fun = take_args(f, as_, &mut buf[..arity]);
            curry(fun, &buf[..arity])
        } else {
            apply_exact_big(f, &as_[..m])
        };
        // fits: the arguments of one application, whose count came as a `u32`
        lean_apply_n(new_f, (as_.len() - m) as u32, as_[m..].as_ptr() as *mut O)
    }
}

/// `f` applied to fewer arguments than it is missing: a closure with more fixed arguments.
#[inline(never)]
unsafe fn fix_args(f: O, as_: &[O]) -> O {
    // SAFETY: `f` is an owned closure missing more than `as_.len()` arguments (the caller's
    // contract): the new closure has room for `fixed + as_.len()` arguments; `f`'s are moved
    // (exclusive `f`, freed) or retained (shared `f`, released), then the owned `as_` follow.
    unsafe {
        let arity = lean_closure_arity(f);
        let fixed = lean_closure_num_fixed(f) as usize;
        // fits: fewer than the closure's arity, a `u16`
        let r = lean_alloc_closure(lean_closure_fun(f), arity, (fixed + as_.len()) as u32);
        let dst = core::slice::from_raw_parts_mut(lean_closure_arg_cptr(r), fixed + as_.len());
        let src = lean_closure_arg_cptr(f);
        if !lean_is_exclusive(f) {
            for (i, d) in dst[..fixed].iter_mut().enumerate() {
                let x = *src.add(i);
                lean_inc(x);
                *d = x;
            }
            lean_dec_ref(f);
        } else {
            core::ptr::copy_nonoverlapping(src, dst.as_mut_ptr(), fixed);
            lean_free_object(f);
        }
        dst[fixed..].copy_from_slice(as_);
        r
    }
}

include!("apply_n.rs");

/// Pre: `n > 16`.
#[abi]
pub unsafe extern "C-unwind" fn lean_apply_m(f: O, n: u32, as_: *mut O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and `as_` holds `n` owned
    // arguments (`lean_apply_m`'s contract); each path consumes all of them.
    unsafe {
        let a = core::slice::from_raw_parts(as_, n as usize);
        if lean_is_scalar(f) {
            // `f` is an erased proof
            for &x in a {
                lean_dec(x);
            }
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        let n = n as usize;
        if arity == fixed + n {
            apply_exact_big(f, a)
        } else if arity < fixed + n {
            let m = arity - fixed;
            // `f`'s code takes `arity` separate arguments when `arity <= 16`: go through
            // `lean_apply_n`, which dispatches on `m` and consumes `f`.
            let new_f = if arity > 16 {
                apply_exact_big(f, &a[..m])
            } else {
                // fits: at most `n`, a `u32`
                lean_apply_n(f, m as u32, as_)
            };
            // fits: at most `n`, a `u32`
            lean_apply_n(new_f, (n - m) as u32, as_.add(m))
        } else {
            fix_args(f, a)
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_apply_n(f: O, n: u32, as_: *mut O) -> O {
    // SAFETY: as `lean_apply_m`: `f` owned, `as_` holding `n` owned arguments.
    unsafe {
        let a = |i: usize| *as_.add(i);
        match n {
            0 => lean_internal_panic_unreachable(),
            1 => lean_apply_1(f, a(0)),
            2 => lean_apply_2(f, a(0), a(1)),
            3 => lean_apply_3(f, a(0), a(1), a(2)),
            4 => lean_apply_4(f, a(0), a(1), a(2), a(3)),
            5 => lean_apply_5(f, a(0), a(1), a(2), a(3), a(4)),
            6 => lean_apply_6(f, a(0), a(1), a(2), a(3), a(4), a(5)),
            7 => lean_apply_7(f, a(0), a(1), a(2), a(3), a(4), a(5), a(6)),
            8 => lean_apply_8(f, a(0), a(1), a(2), a(3), a(4), a(5), a(6), a(7)),
            9 => lean_apply_9(f, a(0), a(1), a(2), a(3), a(4), a(5), a(6), a(7), a(8)),
            10 => lean_apply_10(
                f,
                a(0),
                a(1),
                a(2),
                a(3),
                a(4),
                a(5),
                a(6),
                a(7),
                a(8),
                a(9),
            ),
            11 => lean_apply_11(
                f,
                a(0),
                a(1),
                a(2),
                a(3),
                a(4),
                a(5),
                a(6),
                a(7),
                a(8),
                a(9),
                a(10),
            ),
            12 => lean_apply_12(
                f,
                a(0),
                a(1),
                a(2),
                a(3),
                a(4),
                a(5),
                a(6),
                a(7),
                a(8),
                a(9),
                a(10),
                a(11),
            ),
            13 => lean_apply_13(
                f,
                a(0),
                a(1),
                a(2),
                a(3),
                a(4),
                a(5),
                a(6),
                a(7),
                a(8),
                a(9),
                a(10),
                a(11),
                a(12),
            ),
            14 => lean_apply_14(
                f,
                a(0),
                a(1),
                a(2),
                a(3),
                a(4),
                a(5),
                a(6),
                a(7),
                a(8),
                a(9),
                a(10),
                a(11),
                a(12),
                a(13),
            ),
            15 => lean_apply_15(
                f,
                a(0),
                a(1),
                a(2),
                a(3),
                a(4),
                a(5),
                a(6),
                a(7),
                a(8),
                a(9),
                a(10),
                a(11),
                a(12),
                a(13),
                a(14),
            ),
            16 => lean_apply_16(
                f,
                a(0),
                a(1),
                a(2),
                a(3),
                a(4),
                a(5),
                a(6),
                a(7),
                a(8),
                a(9),
                a(10),
                a(11),
                a(12),
                a(13),
                a(14),
                a(15),
            ),
            _ => lean_apply_m(f, n, as_),
        }
    }
}

#[cfg(all(test, feature = "abi"))]
mod tests {
    use super::*;

    fn n(o: O) -> usize {
        assert!(lean_is_scalar(o));
        lean_unbox(o)
    }

    /// Weighted sum, so argument order matters: sum of (i+1) * a_i.
    fn wsum(a: &[O]) -> O {
        lean_box(a.iter().enumerate().map(|(i, &x)| (i + 1) * n(x)).sum())
    }

    unsafe extern "C-unwind" fn w3(a: O, b: O, c: O) -> O {
        wsum(&[a, b, c])
    }
    unsafe extern "C-unwind" fn w5(a: O, b: O, c: O, d: O, e: O) -> O {
        wsum(&[a, b, c, d, e])
    }
    unsafe extern "C-unwind" fn w17(a: *const O) -> O {
        // SAFETY: the apply path passes a 17-element argument array to arity-17 code.
        wsum(unsafe { core::slice::from_raw_parts(a, 17) })
    }
    /// `adder a` is the closure `w3 a 0` missing one argument.
    unsafe extern "C-unwind" fn adder(a: O) -> O {
        // SAFETY: a fresh closure of arity 3 with room for its 2 fixed arguments, both set.
        unsafe {
            let c = lean_alloc_closure(w3 as *mut c_void, 3, 2);
            lean_closure_set(c, 0, a);
            lean_closure_set(c, 1, lean_box(0));
            c
        }
    }

    unsafe fn clo(f: *mut c_void, arity: u32, fixed: &[usize]) -> O {
        // SAFETY: a fresh closure of `arity` with room for `fixed.len()` arguments, all set.
        unsafe {
            let c = lean_alloc_closure(f, arity, fixed.len() as u32);
            for (i, &x) in fixed.iter().enumerate() {
                lean_closure_set(c, i as u32, lean_box(x));
            }
            c
        }
    }

    /// spec 010 FR5: closure application as Lean's lean_apply_*.
    #[test]
    fn exact_partial_oversaturated() {
        // SAFETY: closures built by `clo`/`adder` applied with as many boxed arguments as each
        // call states; every result is a boxed scalar or a closure applied again.
        unsafe {
            let b = lean_box;
            // exact, exclusive and shared
            assert_eq!(
                n(lean_apply_3(clo(w3 as _, 3, &[]), b(1), b(2), b(3))),
                1 + 4 + 9
            );
            let c = clo(w5 as _, 5, &[1, 2]);
            lean_inc(c);
            assert_eq!(n(lean_apply_3(c, b(3), b(4), b(5))), 1 + 4 + 9 + 16 + 25);
            assert_eq!(n(lean_apply_3(c, b(3), b(4), b(5))), 1 + 4 + 9 + 16 + 25);
            // partial, then exact
            let p = lean_apply_2(clo(w5 as _, 5, &[1]), b(2), b(3));
            assert_eq!(lean_closure_num_fixed(p), 3);
            assert_eq!(n(lean_apply_2(p, b(4), b(5))), 1 + 4 + 9 + 16 + 25);
            // over-saturated: `adder 5` gets 2 more
            assert_eq!(
                n(lean_apply_2(clo(adder as _, 1, &[]), b(5), b(7))),
                5 + 3 * 7
            );
            // more than 16 arguments: lean_apply_m (exact) and lean_apply_n
            let mut args: Vec<O> = (1..=17).map(b).collect();
            let want: usize = (1..=17).map(|i| i * i).sum();
            assert_eq!(
                n(lean_apply_m(clo(w17 as _, 17, &[]), 17, args.as_mut_ptr())),
                want
            );
            assert_eq!(
                n(lean_apply_n(
                    clo(w17 as _, 17, &[1, 2, 3]),
                    14,
                    args[3..].as_mut_ptr()
                )),
                want
            );
            // a 17-ary closure filled in two steps
            let p = lean_apply_n(clo(w17 as _, 17, &[]), 10, args.as_mut_ptr());
            assert_eq!(n(lean_apply_n(p, 7, args[10..].as_mut_ptr())), want);
            // erased proof: a scalar "function"
            assert_eq!(n(lean_apply_2(b(0), b(1), b(2))), 0);
        }
    }

    /// spec 010 FR5: closure application as Lean's lean_apply_*.
    #[test]
    fn every_arity_and_split() {
        unsafe extern "C-unwind" fn w16(
            a0: O,
            a1: O,
            a2: O,
            a3: O,
            a4: O,
            a5: O,
            a6: O,
            a7: O,
            a8: O,
            a9: O,
            a10: O,
            a11: O,
            a12: O,
            a13: O,
            a14: O,
            a15: O,
        ) -> O {
            wsum(&[
                a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
            ])
        }
        let want: usize = (1..=16).map(|i| i * i).sum();
        // SAFETY: each closure has 16 - fixed missing arguments, applied once shared (after an
        // inc) and once exclusive, with that many boxed arguments.
        unsafe {
            for fixed in 0..16 {
                let fx: Vec<usize> = (1..=fixed).collect();
                let mut rest: Vec<O> = (fixed + 1..=16).map(lean_box).collect();
                let c = clo(w16 as _, 16, &fx);
                lean_inc(c);
                assert_eq!(
                    n(lean_apply_n(c, rest.len() as u32, rest.as_mut_ptr())),
                    want,
                    "exclusive=false fixed={fixed}"
                );
                assert_eq!(
                    n(lean_apply_n(c, rest.len() as u32, rest.as_mut_ptr())),
                    want,
                    "exclusive=true fixed={fixed}"
                );
            }
        }
    }
}
