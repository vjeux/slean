//! Closure application: `lean_apply_1` .. `lean_apply_16`, `lean_apply_n`, `lean_apply_m`.
//! Same semantics as Lean's generated `src/runtime/apply.cpp` (Lean 4, Apache 2.0): exact,
//! partial (fixing arguments into a new closure) and over-saturated applications; closures whose
//! arity exceeds 16 take their arguments as an array.

use crate::lean::*;
use core::ffi::c_void;

type O = *mut lean_object;

/// Calls the code pointer of a closure with `args.len() == arity` arguments.
#[inline(always)]
pub unsafe fn curry(f: *mut c_void, args: &[O]) -> O {
    use core::mem::transmute as t;
    type F1 = unsafe extern "C-unwind" fn(O) -> O;
    type F2 = unsafe extern "C-unwind" fn(O, O) -> O;
    type F3 = unsafe extern "C-unwind" fn(O, O, O) -> O;
    type F4 = unsafe extern "C-unwind" fn(O, O, O, O) -> O;
    type F5 = unsafe extern "C-unwind" fn(O, O, O, O, O) -> O;
    type F6 = unsafe extern "C-unwind" fn(O, O, O, O, O, O) -> O;
    type F7 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O) -> O;
    type F8 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O) -> O;
    type F9 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O, O) -> O;
    type F10 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O, O, O) -> O;
    type F11 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O, O, O, O) -> O;
    type F12 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O, O, O, O, O) -> O;
    type F13 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
    type F14 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
    type F15 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
    type F16 = unsafe extern "C-unwind" fn(O, O, O, O, O, O, O, O, O, O, O, O, O, O, O, O) -> O;
    type FN = unsafe extern "C-unwind" fn(*const O) -> O;
    let a = args;
    unsafe {
        match a.len() {
            1 => t::<_, F1>(f)(a[0]),
            2 => t::<_, F2>(f)(a[0], a[1]),
            3 => t::<_, F3>(f)(a[0], a[1], a[2]),
            4 => t::<_, F4>(f)(a[0], a[1], a[2], a[3]),
            5 => t::<_, F5>(f)(a[0], a[1], a[2], a[3], a[4]),
            6 => t::<_, F6>(f)(a[0], a[1], a[2], a[3], a[4], a[5]),
            7 => t::<_, F7>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6]),
            8 => t::<_, F8>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]),
            9 => t::<_, F9>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8]),
            10 => t::<_, F10>(f)(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]),
            11 => t::<_, F11>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10],
            ),
            12 => t::<_, F12>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11],
            ),
            13 => t::<_, F13>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
            ),
            14 => t::<_, F14>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13],
            ),
            15 => t::<_, F15>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13], a[14],
            ),
            16 => t::<_, F16>(f)(
                a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11], a[12],
                a[13], a[14], a[15],
            ),
            0 => lean_internal_panic_unreachable(),
            _ => t::<_, FN>(f)(a.as_ptr()),
        }
    }
}

/// Moves (if `f` is exclusive) or copies with `inc` the fixed arguments of `f` into `dst`, then
/// releases `f`. Returns the code pointer.
#[inline(always)]
unsafe fn take_fixed(f: O, dst: &mut [O]) -> *mut c_void {
    unsafe {
        let fun = lean_closure_fun(f);
        let src = lean_closure_arg_cptr(f);
        let fixed = dst.len();
        if lean_is_exclusive(f) {
            core::ptr::copy_nonoverlapping(src, dst.as_mut_ptr(), fixed);
            lean_free_object(f);
        } else {
            for (i, d) in dst.iter_mut().enumerate() {
                let x = *src.add(i);
                lean_inc(x);
                *d = x;
            }
            lean_dec_ref(f);
        }
        fun
    }
}

/// `f` applied to exactly the arguments it is missing.
#[inline(always)]
unsafe fn apply_exact(f: O, as_: &[O]) -> O {
    unsafe {
        let arity = lean_closure_arity(f) as usize;
        let fixed = arity - as_.len();
        if arity <= 16 {
            let mut buf = [core::ptr::null_mut(); 16];
            buf[fixed..arity].copy_from_slice(as_);
            let fun = take_fixed(f, &mut buf[..fixed]);
            curry(fun, &buf[..arity])
        } else {
            let mut buf = vec![core::ptr::null_mut(); arity];
            buf[fixed..].copy_from_slice(as_);
            let fun = take_fixed(f, &mut buf[..fixed]);
            curry(fun, &buf)
        }
    }
}

#[inline(never)]
unsafe fn fix_args(f: O, as_: &[O]) -> O {
    unsafe {
        let arity = lean_closure_arity(f);
        let fixed = lean_closure_num_fixed(f) as usize;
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

#[inline(never)]
unsafe fn apply_oversat(f: O, as_: &[O]) -> O {
    unsafe {
        let m = (lean_closure_arity(f) - lean_closure_num_fixed(f)) as usize;
        let new_f = apply_exact(f, &as_[..m]);
        lean_apply_n(new_f, (as_.len() - m) as u32, as_[m..].as_ptr() as *mut O)
    }
}

#[inline(always)]
unsafe fn apply_k(f: O, as_: &[O]) -> O {
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            for &a in as_ {
                lean_dec(a);
            }
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        let n = as_.len();
        if arity == fixed + n {
            apply_exact(f, as_)
        } else if arity < fixed + n {
            apply_oversat(f, as_)
        } else {
            fix_args(f, as_)
        }
    }
}

macro_rules! apply_fns {
    ($($name:ident($($a:ident),*)),* $(,)?) => {$(
        #[unsafe(no_mangle)]
        pub unsafe extern "C-unwind" fn $name(f: O, $($a: O),*) -> O {
            unsafe { apply_k(f, &[$($a),*]) }
        }
    )*};
}
apply_fns! {
    lean_apply_1(a1),
    lean_apply_2(a1, a2),
    lean_apply_3(a1, a2, a3),
    lean_apply_4(a1, a2, a3, a4),
    lean_apply_5(a1, a2, a3, a4, a5),
    lean_apply_6(a1, a2, a3, a4, a5, a6),
    lean_apply_7(a1, a2, a3, a4, a5, a6, a7),
    lean_apply_8(a1, a2, a3, a4, a5, a6, a7, a8),
    lean_apply_9(a1, a2, a3, a4, a5, a6, a7, a8, a9),
    lean_apply_10(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10),
    lean_apply_11(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11),
    lean_apply_12(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12),
    lean_apply_13(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13),
    lean_apply_14(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14),
    lean_apply_15(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15),
    lean_apply_16(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16),
}

/// Pre: `n > 16`.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_apply_m(f: O, n: u32, as_: *mut O) -> O {
    unsafe { apply_k(f, core::slice::from_raw_parts(as_, n as usize)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_apply_n(f: O, n: u32, as_: *mut O) -> O {
    unsafe {
        if n == 0 {
            lean_internal_panic_unreachable();
        }
        apply_k(f, core::slice::from_raw_parts(as_, n as usize))
    }
}
