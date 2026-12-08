//! Writes to environment extensions (Lean.Environment: `EnvExtension.modifyState`, `setState`,
//! the out-of-line `modifyStateCore`, and `PersistentEnvExtension.addEntry`, `setState`,
//! `modifyState`) for the local and main-only modes; the synchronous and asynchronous modes
//! (`modifyCheckedAsync`) and the panics still run Lean's code.

use super::MODULE;
use super::recording::l_Lean_Environment_logDeclChange;
use crate::lean::data::Obj;
use slean_rt::lean::*;

/// `EnvExtension` fields: idx, mkInitial, asyncMode, replay?, name, genIdx?; then `logWrites`.
const IDX: u32 = 0;
const GEN_IDX: u32 = 5;

type ModifyStateCore = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj, Obj, u8) -> Obj;

/// `{ o with field i := f old }` on a constructor `o` (owned) with `objs` object fields and
/// `scalars` scalar bytes, as compiled: an exclusive `o` is updated in place (`f` receives the
/// old field), a shared one is copied with new references to its fields.
unsafe fn update_field(o: Obj, objs: u32, scalars: u32, i: u32, f: impl FnOnce(Obj) -> Obj) -> Obj {
    unsafe {
        let old = lean_ctor_get(o, i);
        if lean_is_exclusive(o) {
            lean_ctor_set(o, i, lean_box(0));
            lean_ctor_set(o, i, f(old));
            return o;
        }
        let r = lean_alloc_ctor(lean_ptr_tag(o) as u32, objs, scalars);
        for j in 0..objs {
            let x = lean_ctor_get(o, j);
            lean_inc(x);
            lean_ctor_set(r, j, x);
        }
        std::ptr::copy_nonoverlapping(
            lean_ctor_scalar_cptr(o),
            lean_ctor_scalar_cptr(r),
            scalars as usize,
        );
        lean_dec(o);
        lean_ctor_set(r, i, f(old));
        r
    }
}

/// `{ env with base.private := f env.base.private }`.
unsafe fn update_private(env: Obj, f: impl FnOnce(Obj) -> Obj) -> Obj {
    unsafe { update_field(env, 13, 2, 0, |base| update_field(base, 2, 0, 0, f)) }
}

/// `a.modify i f` (`a` owned, `i` in bounds): the element is taken out first, so an exclusive
/// array and an exclusive element are updated in place.
unsafe fn array_modify(a: Obj, i: usize, f: impl FnOnce(Obj) -> Obj) -> Obj {
    unsafe {
        let v = lean_array_get_core(a, i);
        lean_inc(v);
        let a = lean_array_uset(a, i, lean_box(0));
        lean_array_uset(a, i, f(v))
    }
}

/// Whether `modifyStateCore ext env _ asyncMode _ bumpGen` (all borrowed) runs in Rust: in the
/// local modes (`mainOnly` outside asynchronous contexts) when no panic is due. Otherwise the port
/// calls Lean's (`modifyCheckedAsync` for the synchronous and asynchronous modes).
unsafe fn local_write(ext: Obj, env: Obj, async_mode: Obj, bump_gen: u8) -> bool {
    unsafe { write_plan(ext, env, async_mode, bump_gen).is_some() }
}

/// For a local write, the generation to bump (`Some(None)`: none).
unsafe fn write_plan(ext: Obj, env: Obj, async_mode: Obj, bump_gen: u8) -> Option<Option<usize>> {
    unsafe {
        let private = lean_ctor_get(lean_ctor_get(env, 0), 0);
        let idx = lean_ctor_get(ext, IDX);
        let gen_idx = lean_ctor_get(ext, GEN_IDX);
        // `AsyncMode`: sync (0), local (1), mainOnly (2), async (3).
        let mode = lean_obj_tag(async_mode);
        let local = mode == 1 || (mode == 2 && lean_is_scalar(lean_ctor_get(env, 4)));
        let idx_ok =
            lean_is_scalar(idx) && lean_unbox(idx) < lean_array_size(lean_ctor_get(private, 3));
        if !(local && idx_ok) {
            return None;
        }
        if lean_is_scalar(gen_idx) || bump_gen == 0 {
            return Some(None);
        }
        let g = lean_ctor_get(gen_idx, 0);
        (lean_is_scalar(g) && lean_unbox(g) < lean_array_size(lean_ctor_get(private, 5)))
            .then(|| Some(lean_unbox(g)))
    }
}

/// `modifyStateCore ext env f asyncMode asyncDecl bumpGen` (owned but `asyncMode`): Rust for a
/// local write, Lean's otherwise.
unsafe fn modify_state_core(
    ext: Obj,
    env: Obj,
    f: Obj,
    async_mode: Obj,
    async_decl: Obj,
    bump_gen: u8,
) -> Obj {
    unsafe {
        let idx = lean_ctor_get(ext, IDX);
        let Some(bump) = write_plan(ext, env, async_mode, bump_gen) else {
            return slean_leanobj::original!(
                ModifyStateCore,
                "l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore"
            )(lean_box(0), ext, env, f, async_mode, async_decl, bump_gen);
        };
        lean_dec(async_decl);
        let mut env = env;
        if let Some(g) = bump {
            // `{ env with base.private.extGens := extGens.modify g (· + 1),
            //   base.private.trackedGen := trackedGen + 1 }`
            // Lean's compiled update allocates a new environment cell and holds a second reference
            // to `base` and `private` while it checks them, so it copies all three even when they
            // are exclusive (`extGens` only when shared, as Rust): charge the copies Rust skips.
            let base = lean_ctor_get(env, 0);
            let private = lean_ctor_get(base, 0);
            let env_excl = lean_is_exclusive(env);
            let base_excl = env_excl && lean_is_exclusive(base);
            let private_excl = base_excl && lean_is_exclusive(private);
            let skipped = u64::from(env_excl) + u64::from(base_excl) + u64::from(private_excl);
            if skipped > 0 {
                slean_leanobj::abi::add_heartbeats(skipped);
            }
            env = update_private(env, |private| {
                let private = update_field(private, 8, 1, 5, |gens| {
                    array_modify(gens, g, |n| {
                        let n1 = lean_nat_add(n, lean_unsigned_to_nat(1));
                        lean_dec(n);
                        n1
                    })
                });
                update_field(private, 8, 1, 6, |t| {
                    let t1 = lean_nat_add(t, lean_unsigned_to_nat(1));
                    lean_dec(t);
                    t1
                })
            });
        }
        // `{ env with base.private.extensions := ext.modifyStateImpl extensions f }`
        let i = lean_unbox(idx);
        let r = update_private(env, |private| {
            update_field(private, 8, 1, 3, |exts| {
                array_modify(exts, i, |s| lean_apply_1(f, s))
            })
        });
        lean_dec_ref(ext);
        r
    }
}

entry!(diff_if "Lean.EnvExtension.modifyStateCore", env, { super::getstate::record_write(ext, env); local_write(ext, env, async_mode, bump_gen) }; fn l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
    _sigma: Obj,
    ext: Obj,
    env: Obj,
    f: Obj,
    async_mode: Obj,
    async_decl: Obj,
    bump_gen: u8,
) owned [ext, env, f, async_decl] {
    modify_state_core(ext, env, f, async_mode, async_decl, bump_gen)
});

/// Whether a write with `log` to the `EnvExtension` `ext` (both borrowed) panics (an extension with
/// `logWrites` written without naming a declaration).
unsafe fn write_panics(ext: Obj, log: Obj) -> bool {
    unsafe { lean_obj_tag(log) == 0 && *lean_ctor_scalar_cptr(ext) != 0 }
}

/// The `log` argument of a write (owned) applied to `env` (owned), for `ext` (borrowed); `None`
/// when Lean panics (an extension with `logWrites` written without `log`).
unsafe fn log_write(ext: Obj, env: Obj, log: Obj) -> Option<Obj> {
    unsafe {
        let log_writes = *lean_ctor_scalar_cptr(ext) != 0;
        // `WriteLog`: missing (0), decl declName (1), unlogged (2).
        match lean_obj_tag(log) {
            0 if log_writes => None,
            1 if log_writes => {
                let d = lean_ctor_get(log, 0);
                lean_inc(d);
                lean_dec_ref(log);
                Some(l_Lean_Environment_logDeclChange(env, d))
            }
            _ => {
                lean_dec(log);
                Some(env)
            }
        }
    }
}

type ModifyState = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj, Obj, u8, Obj) -> Obj;

entry!(diff_if "Lean.EnvExtension.modifyState", env, { super::getstate::record_write(ext, env); !write_panics(ext, log) && local_write(ext, env, async_mode, bump_gen) }; fn l_Lean_EnvExtension_modifyState(
    sigma: Obj,
    ext: Obj,
    env: Obj,
    f: Obj,
    async_mode: Obj,
    async_decl: Obj,
    bump_gen: u8,
    log: Obj,
) owned [ext, env, f, async_decl, log] {
    if lean_obj_tag(log) == 0 && *lean_ctor_scalar_cptr(ext) != 0 {
        return slean_leanobj::original!(ModifyState, "l_Lean_EnvExtension_modifyState")(
            sigma, ext, env, f, async_mode, async_decl, bump_gen, log,
        );
    }
    let env = log_write(ext, env, log).unwrap();
    modify_state_core(ext, env, f, async_mode, async_decl, bump_gen)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_modifyState___boxed(
    sigma: Obj,
    ext: Obj,
    env: Obj,
    f: Obj,
    async_mode: Obj,
    async_decl: Obj,
    bump_gen: Obj,
    log: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_EnvExtension_modifyState(
            sigma,
            ext,
            env,
            f,
            async_mode,
            async_decl,
            lean_unbox(bump_gen) as u8,
            log,
        );
        lean_dec(async_mode);
        r
    }
}

/// `fun _ => s`: the boxed code of a closure over `s`.
unsafe extern "C" fn const_state(s: Obj, old: Obj) -> Obj {
    unsafe {
        lean_dec(old);
        s
    }
}

type SetState = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj, Obj) -> Obj;

entry!(diff_if "Lean.EnvExtension.setState", env, { super::getstate::record_write(ext, env); !write_panics(ext, log) && local_write(ext, env, async_mode, 1) }; fn l_Lean_EnvExtension_setState(
    sigma: Obj,
    ext: Obj,
    env: Obj,
    s: Obj,
    async_mode: Obj,
    log: Obj,
) owned [ext, env, s, log] {
    if lean_obj_tag(log) == 0 && *lean_ctor_scalar_cptr(ext) != 0 {
        return slean_leanobj::original!(SetState, "l_Lean_EnvExtension_setState")(sigma, ext, env, s, async_mode, log);
    }
    let f = lean_alloc_closure(const_state as *mut std::ffi::c_void, 2, 1);
    lean_closure_set(f, 0, s);
    let env = log_write(ext, env, log).unwrap();
    modify_state_core(ext, env, f, async_mode, lean_box(0), 1)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_setState___boxed(
    sigma: Obj,
    ext: Obj,
    env: Obj,
    s: Obj,
    async_mode: Obj,
    log: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_EnvExtension_setState(sigma, ext, env, s, async_mode, log);
        lean_dec(async_mode);
        r
    }
}

// `PersistentEnvExtension` (toEnvExtension, name, addImportedFn, addEntryFn, exportEntriesFn,
// statsFn) writes go through its `EnvExtension` with a function on the
// `PersistentEnvExtensionState` (importedEntries, state).

/// `{ ps with state := g ps.state }` (`ps` owned), reusing an exclusive cell.
unsafe fn with_state(ps: Obj, g: impl FnOnce(Obj) -> Obj) -> Obj {
    unsafe {
        let state = lean_ctor_get(ps, 1);
        if lean_is_exclusive(ps) {
            lean_ctor_set(ps, 1, lean_box(0));
            lean_ctor_set(ps, 1, g(state));
            return ps;
        }
        let entries = lean_ctor_get(ps, 0);
        lean_inc(state);
        lean_inc(entries);
        lean_dec(ps);
        let r = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(r, 0, entries);
        lean_ctor_set(r, 1, g(state));
        r
    }
}

/// `fun s => { s with state := addEntryFn s.state b }` (boxed code, closure over `addEntryFn`, `b`).
unsafe extern "C" fn add_entry_lam(add_entry_fn: Obj, b: Obj, ps: Obj) -> Obj {
    unsafe { with_state(ps, |state| lean_apply_2(add_entry_fn, state, b)) }
}

/// `fun ps => { ps with state := s }` (boxed code, closure over `s`).
unsafe extern "C" fn set_pstate_lam(s: Obj, ps: Obj) -> Obj {
    unsafe {
        with_state(ps, |old| {
            lean_dec(old);
            s
        })
    }
}

/// `fun ps => { ps with state := f ps.state }` (boxed code, closure over `f`).
unsafe extern "C" fn modify_pstate_lam(f: Obj, ps: Obj) -> Obj {
    unsafe { with_state(ps, |state| lean_apply_1(f, state)) }
}

/// Whether a write with `log` (borrowed) to the `PersistentEnvExtension` `ext` (borrowed) panics.
unsafe fn unlogged_write_panics(ext: Obj, log: Obj) -> bool {
    unsafe { lean_obj_tag(log) == 0 && *lean_ctor_scalar_cptr(lean_ctor_get(ext, 0)) != 0 }
}

/// `ext.toEnvExtension` (new reference) with `ext` released.
unsafe fn to_env_extension(ext: Obj) -> Obj {
    unsafe {
        let e = lean_ctor_get(ext, 0);
        lean_inc_ref(e);
        lean_dec_ref(ext);
        e
    }
}

type AddEntry = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj) -> Obj;

entry!(diff_if "Lean.PersistentEnvExtension.addEntry", env, { let port = !unlogged_write_panics(ext, log) && local_write(lean_ctor_get(ext, 0), env, async_mode, 1); super::getstate::record_entry(lean_ctor_get(ext, 0), b, !port); port }; fn l_Lean_PersistentEnvExtension_addEntry(
    alpha: Obj,
    beta: Obj,
    sigma: Obj,
    ext: Obj,
    env: Obj,
    b: Obj,
    async_mode: Obj,
    async_decl: Obj,
    log: Obj,
) owned [ext, env, b, async_decl, log] {
    if unlogged_write_panics(ext, log) {
        return slean_leanobj::original!(AddEntry, "l_Lean_PersistentEnvExtension_addEntry")(
            alpha, beta, sigma, ext, env, b, async_mode, async_decl, log,
        );
    }
    let add_entry_fn = lean_ctor_get(ext, 3);
    lean_inc(add_entry_fn);
    let e = to_env_extension(ext);
    let f = lean_alloc_closure(add_entry_lam as *mut std::ffi::c_void, 3, 2);
    lean_closure_set(f, 0, add_entry_fn);
    lean_closure_set(f, 1, b);
    let env = log_write(e, env, log).unwrap();
    modify_state_core(e, env, f, async_mode, async_decl, 1)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_PersistentEnvExtension_addEntry___boxed(
    alpha: Obj,
    beta: Obj,
    sigma: Obj,
    ext: Obj,
    env: Obj,
    b: Obj,
    async_mode: Obj,
    async_decl: Obj,
    log: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_PersistentEnvExtension_addEntry(
            alpha, beta, sigma, ext, env, b, async_mode, async_decl, log,
        );
        lean_dec(async_mode);
        r
    }
}

type PSetState = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj, Obj, Obj) -> Obj;

entry!(diff_if "Lean.PersistentEnvExtension.setState", env, { super::getstate::record_write(lean_ctor_get(ext, 0), env); !unlogged_write_panics(ext, log) && local_write(lean_ctor_get(ext, 0), env, lean_ctor_get(lean_ctor_get(ext, 0), 2), 1) }; fn l_Lean_PersistentEnvExtension_setState(
    alpha: Obj,
    beta: Obj,
    sigma: Obj,
    ext: Obj,
    env: Obj,
    s: Obj,
    log: Obj,
) owned [ext, env, s, log] {
    if unlogged_write_panics(ext, log) {
        return slean_leanobj::original!(PSetState, "l_Lean_PersistentEnvExtension_setState")(alpha, beta, sigma, ext, env, s, log);
    }
    let e = to_env_extension(ext);
    let async_mode = lean_ctor_get(e, 2);
    lean_inc(async_mode);
    let f = lean_alloc_closure(set_pstate_lam as *mut std::ffi::c_void, 2, 1);
    lean_closure_set(f, 0, s);
    let env = log_write(e, env, log).unwrap();
    let r = modify_state_core(e, env, f, async_mode, lean_box(0), 1);
    lean_dec(async_mode);
    r
});

type PModifyState = unsafe extern "C" fn(Obj, Obj, Obj, Obj, Obj, Obj, Obj, Obj, u8, Obj) -> Obj;

entry!(diff_if "Lean.PersistentEnvExtension.modifyState", env, { super::getstate::record_write(lean_ctor_get(ext, 0), env); !unlogged_write_panics(ext, log) && local_write(lean_ctor_get(ext, 0), env, async_mode, bump_gen) }; fn l_Lean_PersistentEnvExtension_modifyState(
    alpha: Obj,
    beta: Obj,
    sigma: Obj,
    ext: Obj,
    env: Obj,
    f: Obj,
    async_mode: Obj,
    async_decl: Obj,
    bump_gen: u8,
    log: Obj,
) owned [ext, env, f, async_decl, log] {
    if unlogged_write_panics(ext, log) {
        return slean_leanobj::original!(PModifyState, "l_Lean_PersistentEnvExtension_modifyState")(
            alpha, beta, sigma, ext, env, f, async_mode, async_decl, bump_gen, log,
        );
    }
    let e = to_env_extension(ext);
    let g = lean_alloc_closure(modify_pstate_lam as *mut std::ffi::c_void, 2, 1);
    lean_closure_set(g, 0, f);
    let env = log_write(e, env, log).unwrap();
    modify_state_core(e, env, g, async_mode, async_decl, bump_gen)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_PersistentEnvExtension_modifyState___boxed(
    alpha: Obj,
    beta: Obj,
    sigma: Obj,
    ext: Obj,
    env: Obj,
    f: Obj,
    async_mode: Obj,
    async_decl: Obj,
    bump_gen: Obj,
    log: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_PersistentEnvExtension_modifyState(
            alpha,
            beta,
            sigma,
            ext,
            env,
            f,
            async_mode,
            async_decl,
            lean_unbox(bump_gen) as u8,
            log,
        );
        lean_dec(async_mode);
        r
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore as *const (),
        l_Lean_EnvExtension_modifyState___boxed as *const (),
        l_Lean_EnvExtension_setState___boxed as *const (),
        l_Lean_PersistentEnvExtension_addEntry___boxed as *const (),
        l_Lean_PersistentEnvExtension_setState as *const (),
        l_Lean_PersistentEnvExtension_modifyState___boxed as *const (),
    ]
}
