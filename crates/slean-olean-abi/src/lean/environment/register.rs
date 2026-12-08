//! Registration of environment extensions (Lean.Environment: `registerEnvExtension`), during
//! initialization.

use super::MODULE;
use crate::lean::data::Obj;
use slean_rt::lean::*;

unsafe extern "C" {
    // Still Lean's (set by the original module's initializer).
    static l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef: Obj;
    static l___private_Lean_Environment_0__Lean_EnvExtension_numTrackedExtsRef: Obj;
    // `Lean.ImportingFlag`.
    fn l_Lean_initializing() -> u8;
}

type Register = unsafe extern "C" fn(Obj, Obj, Obj, Obj, u8, u8) -> Obj;

entry!(unchecked "Lean.registerEnvExtension"; fn l_Lean_registerEnvExtension___redArg(
    mk_initial: Obj,
    replay: Obj,
    async_mode: Obj,
    name: Obj,
    track_gen: u8,
    log_writes: u8,
) owned [mk_initial, replay, async_mode, name] {
    // Outside initialization, or a generation-tracked extension that is not local (`AsyncMode`:
    // local 1, mainOnly 2): Lean's error.
    let mode = lean_obj_tag(async_mode);
    if l_Lean_initializing() == 0 || (track_gen != 0 && mode != 1 && mode != 2) {
        return slean_leanobj::original!(Register, "l_Lean_registerEnvExtension___redArg")(
            mk_initial, replay, async_mode, name, track_gen, log_writes,
        );
    }
    let exts_ref = l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef;
    let exts = lean_st_ref_get(exts_ref);
    let idx = lean_usize_to_nat(lean_array_size(exts));
    lean_dec(exts);
    let gen_idx = if track_gen == 0 {
        lean_box(0)
    } else {
        let tracked = l___private_Lean_Environment_0__Lean_EnvExtension_numTrackedExtsRef;
        let n = lean_st_ref_take(tracked);
        lean_st_ref_put(tracked, lean_nat_add(n, lean_unsigned_to_nat(1)));
        let some = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(some, 0, n);
        some
    };
    // `{ idx, mkInitial, asyncMode, replay?, name, genIdx?, logWrites }`
    let ext = lean_alloc_ctor(0, 6, 1);
    lean_ctor_set(ext, 0, idx);
    lean_ctor_set(ext, 1, mk_initial);
    lean_ctor_set(ext, 2, async_mode);
    lean_ctor_set(ext, 3, replay);
    lean_ctor_set(ext, 4, name);
    lean_ctor_set(ext, 5, gen_idx);
    *lean_ctor_scalar_cptr(ext) = log_writes;
    let exts = lean_st_ref_take(exts_ref);
    lean_inc_ref(ext);
    lean_st_ref_put(exts_ref, lean_array_push(exts, ext));
    let ok = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(ok, 0, ext);
    ok
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerEnvExtension(
    _sigma: Obj,
    mk_initial: Obj,
    replay: Obj,
    async_mode: Obj,
    name: Obj,
    track_gen: u8,
    log_writes: u8,
) -> Obj {
    unsafe {
        l_Lean_registerEnvExtension___redArg(
            mk_initial, replay, async_mode, name, track_gen, log_writes,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_registerEnvExtension___boxed(
    sigma: Obj,
    mk_initial: Obj,
    replay: Obj,
    async_mode: Obj,
    name: Obj,
    track_gen: Obj,
    log_writes: Obj,
    _w: Obj,
) -> Obj {
    unsafe {
        l_Lean_registerEnvExtension(
            sigma,
            mk_initial,
            replay,
            async_mode,
            name,
            lean_unbox(track_gen) as u8,
            lean_unbox(log_writes) as u8,
        )
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![l_Lean_registerEnvExtension___boxed as *const ()]
}
