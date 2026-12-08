//! `Lean.EnvExtension` basics (Lean.Environment): generation tracking and the initial extension
//! states.
//!
//! `EnvExtension`: idx, mkInitial, asyncMode, replay?, name, genIdx?; then the `logWrites` byte.
//! IO actions return `Except ε α` cells without the world: `ok` (tag 0) or `error` (tag 1).

use super::MODULE;
use crate::lean::data::Obj;
use slean_rt::lean::*;

unsafe extern "C" {
    // Still Lean's (initialized by the original module's initializer).
    static l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef: Obj;
}

/// `EnvExtension.genIdx?`.
const GEN_IDX: u32 = 5;

/// An IO action's successful result.
unsafe fn io_ok(v: Obj) -> Obj {
    unsafe {
        let r = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(r, 0, v);
        r
    }
}

entry!(scalar "Lean.EnvExtension.isGenTracked"; fn l_Lean_EnvExtension_isGenTracked(_sigma: Obj, ext: Obj) -> u8; owned [] {
    u8::from(!lean_is_scalar(lean_ctor_get(ext, GEN_IDX)))
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_isGenTracked___boxed(sigma: Obj, ext: Obj) -> Obj {
    unsafe {
        let r = l_Lean_EnvExtension_isGenTracked(sigma, ext);
        lean_dec_ref(ext);
        lean_box(r as usize)
    }
}

entry!(obj "Lean.EnvExtension.getGenAt"; fn l_Lean_EnvExtension_getGenAt(env: Obj, gen_idx: Obj) owned [] {
    // `env.base.private.extGens[genIdx]!`
    let gens = lean_ctor_get(lean_ctor_get(lean_ctor_get(env, 0), 0), 5);
    let g = lean_array_get_borrowed(lean_unsigned_to_nat(0), gens, gen_idx);
    lean_inc(g);
    g
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_getGenAt___boxed(env: Obj, gen_idx: Obj) -> Obj {
    unsafe {
        let r = l_Lean_EnvExtension_getGenAt(env, gen_idx);
        lean_dec(gen_idx);
        lean_dec_ref(env);
        r
    }
}

entry!(obj "Lean.EnvExtension.getGen"; fn l_Lean_EnvExtension_getGen(sigma: Obj, ext: Obj, env: Obj) owned [ext] {
    let gen_idx = lean_ctor_get(ext, GEN_IDX);
    if lean_is_scalar(gen_idx) {
        // Not generation-tracked: Lean's panic (its message names the source position).
        type F = unsafe extern "C" fn(Obj, Obj, Obj) -> Obj;
        return slean_leanobj::original!(F, "l_Lean_EnvExtension_getGen")(sigma, ext, env);
    }
    let i = lean_ctor_get(gen_idx, 0);
    lean_inc(i);
    lean_dec_ref(ext);
    let r = l_Lean_EnvExtension_getGenAt(env, i);
    lean_dec(i);
    r
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_getGen___boxed(sigma: Obj, ext: Obj, env: Obj) -> Obj {
    unsafe {
        let r = l_Lean_EnvExtension_getGen(sigma, ext, env);
        lean_dec_ref(env);
        r
    }
}

/// Runs the `mkInitial` action of `ext` (borrowed): its result, or `Err` with the action's
/// failed result cell.
unsafe fn mk_initial(ext: Obj) -> Result<Obj, Obj> {
    unsafe {
        let mk = lean_ctor_get(ext, 1);
        lean_inc_ref(mk);
        let r = lean_apply_1(mk, lean_box(0));
        if lean_obj_tag(r) != 0 {
            return Err(r);
        }
        let s = lean_ctor_get(r, 0);
        lean_inc(s);
        lean_dec_ref(r);
        Ok(s)
    }
}

entry!(obj "Lean.EnvExtension.ensureExtensionsArraySize"; fn l_Lean_EnvExtension_ensureExtensionsArraySize(exts: Obj) owned [exts] {
    // Appends the initial states of the extensions registered since `exts` was made.
    let mut exts = exts;
    let mut i = lean_array_size(exts);
    loop {
        let registered = lean_st_ref_get(l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef);
        if i >= lean_array_size(registered) {
            lean_dec(registered);
            return io_ok(exts);
        }
        let ext = lean_array_get_core(registered, i);
        lean_inc(ext);
        lean_dec(registered);
        let s = mk_initial(ext);
        lean_dec(ext);
        match s {
            Ok(s) => exts = lean_array_push(exts, s),
            Err(e) => {
                lean_dec_ref(exts);
                return e;
            }
        }
        i += 1;
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_ensureExtensionsArraySize___boxed(
    exts: Obj,
    _w: Obj,
) -> Obj {
    unsafe { l_Lean_EnvExtension_ensureExtensionsArraySize(exts) }
}

entry!(obj "Lean.EnvExtension.mkInitialExtStates"; fn l_Lean_EnvExtension_mkInitialExtStates() owned [] {
    // `(← envExtensionsRef.get).mapM (·.mkInitial)`
    let registered = lean_st_ref_get(l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef);
    let n = lean_array_size(registered);
    let mut states = lean_alloc_array(0, n);
    for i in 0..n {
        match mk_initial(lean_array_get_core(registered, i)) {
            Ok(s) => states = lean_array_push(states, s),
            Err(e) => {
                lean_dec_ref(states);
                lean_dec(registered);
                return e;
            }
        }
    }
    lean_dec(registered);
    io_ok(states)
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_EnvExtension_mkInitialExtStates___boxed(_w: Obj) -> Obj {
    unsafe { l_Lean_EnvExtension_mkInitialExtStates() }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_EnvExtension_isGenTracked as *const (),
        l_Lean_EnvExtension_getGenAt as *const (),
        l_Lean_EnvExtension_getGen as *const (),
        l_Lean_EnvExtension_ensureExtensionsArraySize as *const (),
        l_Lean_EnvExtension_mkInitialExtStates as *const (),
    ]
}
