//! The dependency-recording state of `Lean.Environment` (Lean.Environment: `constAddedGen`,
//! `logDeclChange`, `checkDeclChangeLog`, `markRecordingStart`, `raiseRecordingConstGen`,
//! `setRecordingDeps`), on elaboration paths (type class resolution): allocations are Lean's.

use super::MODULE;
use super::basic::{l_Lean_DeclChangeLog_allSince, l_Lean_DeclChangeLog_push};
use crate::lean::data::{Obj, phashmap_find};
use slean_rt::lean::*;

/// `Environment` has 13 object fields, then the bytes isExporting, isRecordingDeps.
pub(super) const ENV_OBJS: u32 = 13;
const DECL_CHANGE_LOG: u32 = 9;
const RECORDING_CONST_GEN: u32 = 10;
const CONST_ADDED_GENS: u32 = 11;
const CONST_GEN: u32 = 12;

/// `{ env with field i := v }` (`env` and `v` owned), as compiled: `env`'s cell is reused when
/// exclusive, else copied.
pub(super) unsafe fn with_field(env: Obj, i: u32, v: Obj) -> Obj {
    unsafe {
        if lean_is_exclusive(env) {
            lean_dec(lean_ctor_get(env, i));
            lean_ctor_set(env, i, v);
            return env;
        }
        let r = lean_alloc_ctor(0, ENV_OBJS, 2);
        for j in 0..ENV_OBJS {
            if j == i {
                lean_ctor_set(r, j, v);
            } else {
                let f = lean_ctor_get(env, j);
                lean_inc(f);
                lean_ctor_set(r, j, f);
            }
        }
        let (from, to) = (lean_ctor_scalar_cptr(env), lean_ctor_scalar_cptr(r));
        *to = *from;
        *to.add(1) = *from.add(1);
        lean_dec(env);
        r
    }
}

/// `env.constAddedGen n` with `env` and `n` borrowed, and whether Lean allocated the `some` of
/// its lookup.
unsafe fn const_added_gen(env: Obj, n: Obj) -> Obj {
    unsafe {
        match phashmap_find(lean_ctor_get(env, CONST_ADDED_GENS), n) {
            Some(g) => {
                // The lookup's `some`, built and dropped by Lean.
                slean_leanobj::abi::add_heartbeats(1);
                lean_inc(g);
                g
            }
            None => lean_unsigned_to_nat(0),
        }
    }
}

entry!(obj "Lean.Environment.constAddedGen"; fn l_Lean_Environment_constAddedGen(env: Obj, n: Obj) owned [] {
    const_added_gen(env, n)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_constAddedGen___boxed(env: Obj, n: Obj) -> Obj {
    unsafe {
        let r = l_Lean_Environment_constAddedGen(env, n);
        lean_dec(n);
        lean_dec_ref(env);
        r
    }
}

entry!(diff "Lean.Environment.logDeclChange", env; fn l_Lean_Environment_logDeclChange(env: Obj, decl_name: Obj) owned [env, decl_name] {
    let g = const_added_gen(env, decl_name);
    let log = lean_nat_dec_le(g, lean_ctor_get(env, RECORDING_CONST_GEN)) != 0;
    lean_dec(g);
    if !log {
        lean_dec(decl_name);
        return env;
    }
    // `{ env with declChangeLog := env.declChangeLog.push declName }`: an exclusive `env` hands its
    // log to `push` (which then reuses the log's cell too), as the compiled code does.
    if lean_is_exclusive(env) {
        let change_log = lean_ctor_get(env, DECL_CHANGE_LOG);
        lean_ctor_set(env, DECL_CHANGE_LOG, lean_box(0));
        let pushed = l_Lean_DeclChangeLog_push(change_log, decl_name);
        lean_ctor_set(env, DECL_CHANGE_LOG, pushed);
        env
    } else {
        let change_log = lean_ctor_get(env, DECL_CHANGE_LOG);
        lean_inc(change_log);
        let pushed = l_Lean_DeclChangeLog_push(change_log, decl_name);
        with_field(env, DECL_CHANGE_LOG, pushed)
    }
});

/// `fun d => env.constAddedGen d > baseConstGen` (`checkDeclChangeLog`'s predicate): the boxed
/// code of a closure over `env` and `baseConstGen`.
unsafe extern "C" fn added_after(env: Obj, base_const_gen: Obj, d: Obj) -> Obj {
    unsafe {
        let g = const_added_gen(env, d);
        let r = lean_nat_dec_lt(base_const_gen, g);
        lean_dec(g);
        lean_dec(d);
        lean_dec(base_const_gen);
        lean_dec_ref(env);
        lean_box(r as usize)
    }
}

entry!(scalar "Lean.Environment.checkDeclChangeLog"; fn l_Lean_Environment_checkDeclChangeLog(env: Obj, from_pos: Obj, base_const_gen: Obj) -> u8; owned [env, base_const_gen] {
    let change_log = lean_ctor_get(env, DECL_CHANGE_LOG);
    lean_inc_ref(change_log);
    if lean_nat_dec_le(from_pos, lean_ctor_get(change_log, 0)) == 0 {
        lean_dec_ref(change_log);
        lean_dec(base_const_gen);
        lean_dec_ref(env);
        return 0;
    }
    let p = lean_alloc_closure(added_after as *mut std::ffi::c_void, 3, 2);
    lean_closure_set(p, 0, env);
    lean_closure_set(p, 1, base_const_gen);
    l_Lean_DeclChangeLog_allSince(change_log, from_pos, p)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_checkDeclChangeLog___boxed(
    env: Obj,
    from_pos: Obj,
    base_const_gen: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_Environment_checkDeclChangeLog(env, from_pos, base_const_gen);
        lean_dec(from_pos);
        lean_box(r as usize)
    }
}

entry!(diff "Lean.Environment.markRecordingStart", env; fn l_Lean_Environment_markRecordingStart(env: Obj) owned [env] {
    // Never lowers `recordingConstGen`.
    let gen_ = lean_ctor_get(env, CONST_GEN);
    if lean_nat_dec_le(gen_, lean_ctor_get(env, RECORDING_CONST_GEN)) != 0 {
        return env;
    }
    lean_inc(gen_);
    with_field(env, RECORDING_CONST_GEN, gen_)
});

entry!(diff "Lean.Environment.raiseRecordingConstGen", env; fn l_Lean_Environment_raiseRecordingConstGen(env: Obj, gen_: Obj) owned [env, gen_] {
    if lean_nat_dec_le(gen_, lean_ctor_get(env, RECORDING_CONST_GEN)) != 0 {
        lean_dec(gen_);
        return env;
    }
    with_field(env, RECORDING_CONST_GEN, gen_)
});

entry!(diff "Lean.Environment.setRecordingDeps", env; fn l_Lean_Environment_setRecordingDeps(env: Obj, recording: u8) owned [env] {
    let flag = lean_ctor_scalar_cptr(env).add(1);
    if (*flag != 0) == (recording != 0) {
        return env;
    }
    // `{ env with isRecordingDeps := recording }`
    let r = if lean_is_exclusive(env) {
        env
    } else {
        let r = lean_alloc_ctor(0, ENV_OBJS, 2);
        for j in 0..ENV_OBJS {
            let f = lean_ctor_get(env, j);
            lean_inc(f);
            lean_ctor_set(r, j, f);
        }
        *lean_ctor_scalar_cptr(r) = *lean_ctor_scalar_cptr(env);
        lean_dec(env);
        r
    };
    *lean_ctor_scalar_cptr(r).add(1) = recording;
    r
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_setRecordingDeps___boxed(
    env: Obj,
    recording: Obj,
) -> Obj {
    unsafe { l_Lean_Environment_setRecordingDeps(env, lean_unbox(recording) as u8) }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Environment_constAddedGen___boxed as *const (),
        l_Lean_Environment_logDeclChange as *const (),
        l_Lean_Environment_checkDeclChangeLog___boxed as *const (),
        l_Lean_Environment_markRecordingStart as *const (),
        l_Lean_Environment_raiseRecordingConstGen as *const (),
        l_Lean_Environment_setRecordingDeps___boxed as *const (),
    ]
}
