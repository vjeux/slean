//! `EnvExtension.getState` (Lean.Environment: the `@[implemented_by]` `getStateUnsafe`) and
//! `PersistentEnvExtension.getState`, for the synchronous and local modes; reads of `async`
//! extensions and the panics of forbidden reads still run Lean's code.

use super::MODULE;
use super::persistent::{get_state_impl, l_Lean_instInhabitedPersistentEnvExtensionState___redArg};
use crate::lean::data::Obj;
use slean_rt::lean::*;

/// `EnvExtension` fields: idx, mkInitial, asyncMode, replay?, name, genIdx?; then `logWrites`.
const GEN_IDX: u32 = 5;
const NAME: u32 = 4;

/// Records a read of the `EnvExtension`'s state for incremental elaboration (INCREMENTAL.md 11),
/// keyed by the extension's name: a single branch when no frame is current.
#[inline]
pub(super) unsafe fn record_read(env_ext: Obj) {
    if slean_record::active() {
        slean_record::record_ext(unsafe {
            slean_leanobj::fingerprint::name_fp(lean_ctor_get(env_ext, NAME))
        });
    }
}

/// Records a write of the `EnvExtension`'s state (every write path, delegated ones included). For
/// an extension whose state the environment keeps locally (`base.private.extensions`, the
/// `local` and main-thread `mainOnly` modes), slean_record also gets the state before the write,
/// to tell a command's net no-op writes (a scope pushed and popped) at its end.
#[inline]
pub(super) unsafe fn record_write(env_ext: Obj, env: Obj) {
    if slean_record::recording_enabled() {
        let fp = unsafe { slean_leanobj::fingerprint::name_fp(lean_ctor_get(env_ext, NAME)) };
        if ENTRY_WRITE.with(|e| e.take()) == Some(fp) {
            return;
        }
        match unsafe { local_state(env_ext, env) } {
            Some((idx, before)) => unsafe {
                STATE_FNS.call_once(|| {
                    slean_record::set_state_fns(slean_record::StateFns {
                        ext_state: |env, idx| state_at(env as Obj, idx) as *mut c_void,
                        dec: |o| lean_dec(o as Obj),
                    })
                });
                lean_inc(before);
                slean_record::write_ext_state(fp, idx, before as *mut c_void);
            },
            None => slean_record::write_ext(fp),
        }
    }
}

use std::ffi::c_void;

/// Records an entry added to a `PersistentEnvExtension` (its `toEnvExtension` is `env_ext`):
/// the extension's version then moves by the entry's content ([`slean_record::write_ext_entry`]).
/// When the write is `delegated` to Lean's compiled `addEntry`, the state write it makes next
/// (through the ported `modifyStateCore`) is that same entry, so it is not recorded again.
#[inline]
pub(super) unsafe fn record_entry(env_ext: Obj, entry: Obj, delegated: bool) {
    if slean_record::recording_enabled() {
        let fp = unsafe { slean_leanobj::fingerprint::name_fp(lean_ctor_get(env_ext, NAME)) };
        let efp = unsafe { slean_record::entry_fp(entry as *const u8) };
        slean_record::write_ext_entry(fp, efp);
        if delegated && efp.is_some() {
            ENTRY_WRITE.with(|e| e.set(Some(fp)));
        }
    }
}

thread_local! {
    /// The extension whose delegated `addEntry` is about to write its state (see
    /// [`record_entry`]); any next write on the thread clears it.
    static ENTRY_WRITE: std::cell::Cell<Option<u128>> = const { std::cell::Cell::new(None) };
}

static STATE_FNS: std::sync::Once = std::sync::Once::new();

/// Where `state_at` reads a state from: `env.checked.get.extensions` (the `sync` mode) rather
/// than `env.base.private.extensions`, flagged in the index passed to slean_record.
const CHECKED: usize = 1 << 40;

/// The state at `idx` (see [`CHECKED`]), borrowed; null out of range.
unsafe fn state_at(env: Obj, idx: usize) -> Obj {
    unsafe {
        let exts = if idx & CHECKED != 0 {
            lean_ctor_get(lean_task_get(lean_ctor_get(env, 2)), 3)
        } else {
            lean_ctor_get(lean_ctor_get(lean_ctor_get(env, 0), 0), 3)
        };
        let i = idx & !CHECKED;
        if i < lean_array_size(exts) {
            lean_array_get_core(exts, i)
        } else {
            std::ptr::null_mut()
        }
    }
}

/// The index (see [`CHECKED`]) and current state of an extension whose state the environment
/// keeps in its own extension states: `env.base.private.extensions` for the `local` and
/// main-thread `mainOnly` modes, `env.checked.get.extensions` for `sync` and `async` (both
/// write through `modifyCheckedAsync`; reading the checked environment waits for its task, as
/// `sync` reads do).
unsafe fn local_state(env_ext: Obj, env: Obj) -> Option<(usize, Obj)> {
    unsafe {
        // `AsyncMode`: sync (0), local (1), mainOnly (2), async (3).
        let mode = lean_obj_tag(lean_ctor_get(env_ext, 2));
        let local = mode == 1 || (mode == 2 && lean_is_scalar(lean_ctor_get(env, 4)));
        let checked = mode == 0 || mode == 3;
        let idx = lean_ctor_get(env_ext, 0);
        if !(local || checked) || !lean_is_scalar(idx) {
            return None;
        }
        let idx = lean_unbox(idx) | if checked { CHECKED } else { 0 };
        let s = state_at(env, idx);
        (!s.is_null()).then_some((idx, s))
    }
}

type GetStateUnsafe = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj, u8) -> Obj;

entry!(addr "Lean.EnvExtension.getState"; fn l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(
    inst: Obj,
    ext: Obj,
    env: Obj,
    async_mode: Obj,
    async_decl: Obj,
    gen_recorded: u8,
) owned [env, async_decl] {
    record_read(ext);
    let scalars = lean_ctor_scalar_cptr(env);
    let recording = *scalars.add(1) != 0;
    let forbidden = recording && if lean_is_scalar(lean_ctor_get(ext, GEN_IDX)) {
        *lean_ctor_scalar_cptr(ext) == 0 // `!ext.logWrites`
    } else {
        gen_recorded == 0
    };
    // `AsyncMode`: sync (0), local (1), mainOnly (2), async branch (3).
    let tag = lean_obj_tag(async_mode);
    if forbidden || tag == 3 {
        return slean_leanobj::original!(GetStateUnsafe, "l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg")(
            inst, ext, env, async_mode, async_decl, gen_recorded,
        );
    }
    lean_dec(async_decl);
    if tag == 0 {
        // `ext.getStateImpl env.checked.get.extensions`
        let checked = lean_ctor_get(env, 2);
        lean_inc_ref(checked);
        lean_dec_ref(env);
        let k = lean_task_get_own(checked);
        let exts = lean_ctor_get(k, 3);
        lean_inc_ref(exts);
        lean_dec(k);
        let r = get_state_impl(inst, ext, exts);
        lean_dec_ref(exts);
        r
    } else {
        // `ext.getStateImpl env.base.private.extensions`
        let exts = lean_ctor_get(lean_ctor_get(lean_ctor_get(env, 0), 0), 3);
        lean_inc_ref(exts);
        lean_dec_ref(env);
        let r = get_state_impl(inst, ext, exts);
        lean_dec_ref(exts);
        r
    }
});

entry!(addr "Lean.PersistentEnvExtension.getState"; fn l_Lean_PersistentEnvExtension_getState___redArg(
    inst: Obj,
    ext: Obj,
    env: Obj,
    async_mode: Obj,
    async_decl: Obj,
    gen_recorded: u8,
) owned [inst, env, async_decl] {
    record_read(lean_ctor_get(ext, 0));
    // `(ext.toEnvExtension.getState env).state`
    let default = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(inst);
    let s = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(
        default,
        lean_ctor_get(ext, 0),
        env,
        async_mode,
        async_decl,
        gen_recorded,
    );
    lean_dec_ref(default);
    let state = lean_ctor_get(s, 1);
    lean_inc(state);
    lean_dec(s);
    state
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_PersistentEnvExtension_getState(
    _alpha: Obj,
    _beta: Obj,
    _sigma: Obj,
    inst: Obj,
    ext: Obj,
    env: Obj,
    async_mode: Obj,
    async_decl: Obj,
    gen_recorded: u8,
) -> Obj {
    unsafe {
        l_Lean_PersistentEnvExtension_getState___redArg(
            inst,
            ext,
            env,
            async_mode,
            async_decl,
            gen_recorded,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_PersistentEnvExtension_getState___boxed(
    alpha: Obj,
    beta: Obj,
    sigma: Obj,
    inst: Obj,
    ext: Obj,
    env: Obj,
    async_mode: Obj,
    async_decl: Obj,
    gen_recorded: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_PersistentEnvExtension_getState(
            alpha,
            beta,
            sigma,
            inst,
            ext,
            env,
            async_mode,
            async_decl,
            lean_unbox(gen_recorded) as u8,
        );
        lean_dec(async_mode);
        lean_dec_ref(ext);
        r
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg as *const (),
        l_Lean_PersistentEnvExtension_getState___boxed as *const (),
    ]
}
