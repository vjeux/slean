//! Port of Lake's `Lake.Util.Exit` (`src/lake/Lake/Util/Exit.lean`): `MonadExit` through a
//! lift, and `exitIfErrorCode`.
//!
//! Single-method classes are their method (a closure); type arguments are `box(0)`. Lake code
//! is not under a heartbeat budget. The results are closures or monadic actions, so they are not
//! cross-checked.

use slean_leanobj::port;
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lake.Util.Exit";

type Obj = *mut lean_object;

/// `exit rc := liftM (m := m) <| exit rc`: the exit of `m`, then the lift to `n`.
unsafe extern "C" fn lift_exit(exit: Obj, lift: Obj, _ty: Obj, rc: Obj) -> Obj {
    unsafe { lean_apply_2(lift, lean_box(0), lean_apply_2(exit, lean_box(0), rc)) }
}

/// `instance [MonadLift m n] [MonadExit m] : MonadExit n` (the closure holds the exit first).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instMonadExitOfMonadLift___redArg(lift: Obj, exit: Obj) -> Obj {
    unsafe {
        let c = lean_alloc_closure(lift_exit as *mut c_void, 4, 2);
        lean_closure_set(c, 0, exit);
        lean_closure_set(c, 1, lift);
        c
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instMonadExitOfMonadLift(
    _m: Obj,
    _n: Obj,
    lift: Obj,
    exit: Obj,
) -> Obj {
    unsafe { l_Lake_instMonadExitOfMonadLift___redArg(lift, exit) }
}

/// `exitIfErrorCode [Pure m] [MonadExit m] (rc : ExitCode) : m Unit`:
/// `if rc != 0 then exit rc else pure ()`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_exitIfErrorCode___redArg(pure: Obj, exit: Obj, rc: u32) -> Obj {
    unsafe {
        if rc != 0 {
            lean_dec(pure);
            lean_apply_2(exit, lean_box(0), lean_box_uint32(rc))
        } else {
            lean_dec(exit);
            lean_apply_2(pure, lean_box(0), lean_box(0))
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_exitIfErrorCode(_m: Obj, pure: Obj, exit: Obj, rc: u32) -> Obj {
    unsafe { l_Lake_exitIfErrorCode___redArg(pure, exit, rc) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_exitIfErrorCode___redArg___boxed(
    pure: Obj,
    exit: Obj,
    rc: Obj,
) -> Obj {
    unsafe { l_Lake_exitIfErrorCode___redArg(pure, exit, lean_unbox_uint32(rc)) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_exitIfErrorCode___boxed(
    m: Obj,
    pure: Obj,
    exit: Obj,
    rc: Obj,
) -> Obj {
    unsafe { l_Lake_exitIfErrorCode(m, pure, exit, lean_unbox_uint32(rc)) }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lake_Util_Exit, meta_initialize_Lake_Util_Exit, initialize_Lake_Util_Exit;
    imports: [
        Init_Notation: runtime_initialize_Init_Notation, initialize_Init_Notation,
        Init_Data_UInt_BasicAux: runtime_initialize_Init_Data_UInt_BasicAux, initialize_Init_Data_UInt_BasicAux,
    ];
    globals: [];
    aliases: [];
    runtime: |_| {
        port::without_heartbeat_budget(MODULE);
        None
    };
    meta: |_| None;
}

/// Every entry point of the port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lake_instMonadExitOfMonadLift___redArg as *const (),
        l_Lake_instMonadExitOfMonadLift as *const (),
        l_Lake_exitIfErrorCode___redArg as *const (),
        l_Lake_exitIfErrorCode as *const (),
        l_Lake_exitIfErrorCode___redArg___boxed as *const (),
        l_Lake_exitIfErrorCode___boxed as *const (),
        runtime_initialize_Lake_Util_Exit as *const (),
        meta_initialize_Lake_Util_Exit as *const (),
        initialize_Lake_Util_Exit as *const (),
    ]
}
