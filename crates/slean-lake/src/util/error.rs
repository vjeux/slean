//! Port of Lake's `Lake.Util.Error` (`src/lake/Lake/Util/Error.lean`): `MonadError` through a
//! lift and for `IO`, `EIO String` and `Except String`, and `MonadError.runEIO`/`runIO`.
//!
//! Single-method classes are their method (a closure), `Monad` its structure (`toApplicative`
//! holds `toPure` as field 1; `toBind` is field 1), type arguments `box(0)`; closures hold their
//! captured instances in the order the compiled module does. The results are closures and
//! monadic actions, so nothing is cross-checked; the instances that are static objects in Lean
//! are the original's. Lake code is not under a heartbeat budget.

use slean_leanobj::port;
use slean_leanobj::statics::SyncPtr;
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lake.Util.Error";

type Obj = *mut lean_object;

unsafe extern "C" {
    fn l_EIO_toBaseIO___boxed(e: Obj, a: Obj, x: Obj, w: Obj) -> Obj;
    fn lean_io_error_to_string(e: Obj) -> Obj;
}

unsafe fn closure(f: *const c_void, arity: u32, fixed: &[Obj]) -> Obj {
    unsafe {
        let c = lean_alloc_closure(f as *mut c_void, arity, fixed.len() as u32);
        for (i, &v) in fixed.iter().enumerate() {
            lean_closure_set(c, i as u32, v);
        }
        c
    }
}

/// `error msg := liftM (m := m) <| error msg`.
unsafe extern "C" fn lift_error(error: Obj, lift: Obj, _ty: Obj, msg: Obj) -> Obj {
    unsafe { lean_apply_2(lift, lean_box(0), lean_apply_2(error, lean_box(0), msg)) }
}

/// `instance [MonadLift m n] [MonadError m] : MonadError n` (the closure holds the error first).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instMonadErrorOfMonadLift___redArg(lift: Obj, error: Obj) -> Obj {
    unsafe { closure(lift_error as *const c_void, 4, &[error, lift]) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instMonadErrorOfMonadLift(
    _m: Obj,
    _n: Obj,
    lift: Obj,
    error: Obj,
) -> Obj {
    unsafe { l_Lake_instMonadErrorOfMonadLift___redArg(lift, error) }
}

/// `toBaseIO x`, lifted to `m` by `lift` (`MonadLiftT BaseIO m`), then bound to `k`.
unsafe fn bind_to_base_io(monad: Obj, lift: Obj, x: Obj, k: impl FnOnce(Obj) -> Obj) -> Obj {
    unsafe {
        let applicative = lean_ctor_get(monad, 0);
        let bind = lean_ctor_get(monad, 1);
        let pure = lean_ctor_get(applicative, 1);
        lean_inc(bind);
        lean_inc(pure);
        lean_dec(monad);
        let action = closure(
            l_EIO_toBaseIO___boxed as *const c_void,
            4,
            &[lean_box(0), lean_box(0), x],
        );
        let lifted = lean_apply_2(lift, lean_box(0), action);
        lean_apply_4(bind, lean_box(0), lean_box(0), lifted, k(pure))
    }
}

/// `runEIO`'s continuation: `pure a`, or `error (toString e)`.
unsafe extern "C" fn run_eio_k(to_string: Obj, error: Obj, pure: Obj, r: Obj) -> Obj {
    unsafe {
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        let is_error = lean_obj_tag(r) == 0;
        lean_dec(r);
        if is_error {
            lean_dec(pure);
            lean_apply_2(error, lean_box(0), lean_apply_1(to_string, v))
        } else {
            lean_dec(error);
            lean_dec(to_string);
            lean_apply_2(pure, lean_box(0), v)
        }
    }
}

/// `MonadError.runEIO [Monad m] [MonadError m] [MonadLiftT BaseIO m] [ToString ε] (x : EIO ε α)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MonadError_runEIO___redArg(
    monad: Obj,
    error: Obj,
    lift: Obj,
    to_string: Obj,
    x: Obj,
) -> Obj {
    unsafe {
        bind_to_base_io(monad, lift, x, |pure| {
            closure(run_eio_k as *const c_void, 4, &[to_string, error, pure])
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MonadError_runEIO(
    _m: Obj,
    _e: Obj,
    _a: Obj,
    monad: Obj,
    error: Obj,
    lift: Obj,
    to_string: Obj,
    x: Obj,
) -> Obj {
    unsafe { l_Lake_MonadError_runEIO___redArg(monad, error, lift, to_string, x) }
}

/// `runIO`'s continuation: `pure a`, or `error (toString e)` of an `IO.Error`.
unsafe extern "C" fn run_io_k(error: Obj, pure: Obj, r: Obj) -> Obj {
    unsafe {
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        let is_error = lean_obj_tag(r) == 0;
        lean_dec(r);
        if is_error {
            lean_dec(pure);
            lean_apply_2(error, lean_box(0), lean_io_error_to_string(v))
        } else {
            lean_dec(error);
            lean_apply_2(pure, lean_box(0), v)
        }
    }
}

/// `MonadError.runIO [Monad m] [MonadError m] [MonadLiftT BaseIO m] (x : IO α) : m α`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MonadError_runIO___redArg(
    monad: Obj,
    error: Obj,
    lift: Obj,
    x: Obj,
) -> Obj {
    unsafe {
        bind_to_base_io(monad, lift, x, |pure| {
            closure(run_io_k as *const c_void, 3, &[error, pure])
        })
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_MonadError_runIO(
    _m: Obj,
    _a: Obj,
    monad: Obj,
    error: Obj,
    lift: Obj,
    x: Obj,
) -> Obj {
    unsafe { l_Lake_MonadError_runIO___redArg(monad, error, lift, x) }
}

// The `IO`, `EIO String` and `Except String` instances: static objects, shared with the original.
#[unsafe(no_mangle)]
pub static mut l_Lake_instMonadErrorIO: SyncPtr = SyncPtr::boxed(0);
#[unsafe(no_mangle)]
pub static mut l_Lake_instMonadErrorEIOString: SyncPtr = SyncPtr::boxed(0);
#[unsafe(no_mangle)]
pub static mut l_Lake_instMonadErrorExceptString: SyncPtr = SyncPtr::boxed(0);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lake_Util_Error, meta_initialize_Lake_Util_Error, initialize_Lake_Util_Error;
    imports: [Init_System_IO: runtime_initialize_Init_System_IO, initialize_Init_System_IO];
    globals: [];
    aliases: [l_Lake_instMonadErrorIO, l_Lake_instMonadErrorEIOString, l_Lake_instMonadErrorExceptString];
    runtime: |_| {
        port::without_heartbeat_budget(MODULE);
        None
    };
    meta: |_| None;
}

/// Every entry point of the port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lake_instMonadErrorOfMonadLift___redArg as *const (),
        l_Lake_instMonadErrorOfMonadLift as *const (),
        l_Lake_MonadError_runEIO___redArg as *const (),
        l_Lake_MonadError_runEIO as *const (),
        l_Lake_MonadError_runIO___redArg as *const (),
        l_Lake_MonadError_runIO as *const (),
        &raw const l_Lake_instMonadErrorIO as *const (),
        &raw const l_Lake_instMonadErrorEIOString as *const (),
        &raw const l_Lake_instMonadErrorExceptString as *const (),
        runtime_initialize_Lake_Util_Error as *const (),
        meta_initialize_Lake_Util_Error as *const (),
        initialize_Lake_Util_Error as *const (),
    ]
}
