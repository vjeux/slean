//! `Lean.PersistentEnvExtension`'s readers of imported entries (Lean.Environment:
//! `getModuleEntries`, `getModuleIREntries`) and `PersistentEnvExtensionState`'s `Inhabited`
//! instance.
//!
//! `PersistentEnvExtension`: toEnvExtension, name, addImportedFn, addEntryFn, exportEntriesFn,
//! statsFn. `PersistentEnvExtensionState`: importedEntries (per imported module), state.

use super::MODULE;
use crate::lean::data::Obj;
use slean_rt::lean::*;
use std::sync::OnceLock;

unsafe extern "C" {
    // Still Lean's: `EnvExtension.getStateImpl` (its panic names the source position).
    fn l___private_Lean_Environment_0__Lean_EnvExtension_getStateImpl___redArg(
        inst: Obj,
        ext: Obj,
        exts: Obj,
    ) -> Obj;
}

/// A persistent `#[]`, as Lean's closed term.
fn empty_array() -> Obj {
    static EMPTY: OnceLock<usize> = OnceLock::new();
    *EMPTY.get_or_init(|| unsafe {
        let a = lean_alloc_array(0, 0);
        lean_mark_persistent(a);
        a as usize
    }) as Obj
}

entry!(obj "Lean.instInhabitedPersistentEnvExtensionState"; fn l_Lean_instInhabitedPersistentEnvExtensionState___redArg(inst: Obj) owned [inst] {
    // `{ importedEntries := #[], state := default }`
    let r = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(r, 0, empty_array());
    lean_ctor_set(r, 1, inst);
    r
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instInhabitedPersistentEnvExtensionState(
    _alpha: Obj,
    _sigma: Obj,
    inst: Obj,
) -> Obj {
    unsafe { l_Lean_instInhabitedPersistentEnvExtensionState___redArg(inst) }
}

/// `ext.getStateImpl exts` (`EnvExtension`) with `default` for the panic of an out-of-range
/// index, all borrowed: the state, owned.
pub(super) unsafe fn get_state_impl(default: Obj, ext: Obj, exts: Obj) -> Obj {
    unsafe {
        let idx = lean_ctor_get(ext, 0);
        if !lean_is_scalar(idx) || lean_unbox(idx) >= lean_array_size(exts) {
            return l___private_Lean_Environment_0__Lean_EnvExtension_getStateImpl___redArg(
                default, ext, exts,
            );
        }
        let s = lean_array_get_core(exts, lean_unbox(idx));
        lean_inc(s);
        s
    }
}

/// The imported entries of `ext` in the extension array `exts` (both borrowed), with `inst`
/// (owned) for the state's default.
unsafe fn imported_entries(inst: Obj, ext: Obj, exts: Obj) -> Obj {
    unsafe {
        let default = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(inst);
        let s = get_state_impl(default, lean_ctor_get(ext, 0), exts);
        lean_dec_ref(default);
        let entries = lean_ctor_get(s, 0);
        lean_inc_ref(entries);
        lean_dec(s);
        entries
    }
}

entry!(addr "Lean.PersistentEnvExtension.getModuleEntries"; fn l_Lean_PersistentEnvExtension_getModuleEntries___redArg(inst: Obj, ext: Obj, env: Obj, m: Obj, level: u8) owned [inst] {
    // `exported` reads the private base's extensions, other levels the server's.
    let exts = if level == 0 {
        lean_ctor_get(lean_ctor_get(lean_ctor_get(env, 0), 0), 3)
    } else {
        lean_ctor_get(env, 1)
    };
    let entries = imported_entries(inst, ext, exts);
    // `importedEntries[m]!`
    let r = lean_array_get(empty_array(), entries, m);
    lean_dec_ref(entries);
    r
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_PersistentEnvExtension_getModuleEntries(
    _alpha: Obj,
    _beta: Obj,
    _sigma: Obj,
    inst: Obj,
    ext: Obj,
    env: Obj,
    m: Obj,
    level: u8,
) -> Obj {
    unsafe { l_Lean_PersistentEnvExtension_getModuleEntries___redArg(inst, ext, env, m, level) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_PersistentEnvExtension_getModuleEntries___boxed(
    alpha: Obj,
    beta: Obj,
    sigma: Obj,
    inst: Obj,
    ext: Obj,
    env: Obj,
    m: Obj,
    level: Obj,
) -> Obj {
    unsafe {
        let r = l_Lean_PersistentEnvExtension_getModuleEntries(
            alpha,
            beta,
            sigma,
            inst,
            ext,
            env,
            m,
            lean_unbox(level) as u8,
        );
        lean_dec(m);
        lean_dec_ref(env);
        lean_dec_ref(ext);
        r
    }
}

entry!(addr "Lean.PersistentEnvExtension.getModuleIREntries"; fn l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(inst: Obj, ext: Obj, env: Obj, m: Obj) owned [inst] {
    let ir_exts = lean_ctor_get(lean_ctor_get(lean_ctor_get(env, 0), 0), 4);
    let entries = imported_entries(inst, ext, ir_exts);
    // `importedEntries[m]?.getD #[]`
    if lean_is_scalar(m) && lean_unbox(m) < lean_array_size(entries) {
        let r = lean_array_get_core(entries, lean_unbox(m));
        lean_inc(r);
        lean_dec_ref(entries);
        r
    } else {
        lean_dec_ref(entries);
        empty_array()
    }
});

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_PersistentEnvExtension_getModuleIREntries(
    _alpha: Obj,
    _beta: Obj,
    _sigma: Obj,
    inst: Obj,
    ext: Obj,
    env: Obj,
    m: Obj,
) -> Obj {
    unsafe { l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(inst, ext, env, m) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_PersistentEnvExtension_getModuleIREntries___boxed(
    alpha: Obj,
    beta: Obj,
    sigma: Obj,
    inst: Obj,
    ext: Obj,
    env: Obj,
    m: Obj,
) -> Obj {
    unsafe {
        let r =
            l_Lean_PersistentEnvExtension_getModuleIREntries(alpha, beta, sigma, inst, ext, env, m);
        lean_dec(m);
        lean_dec_ref(env);
        lean_dec_ref(ext);
        r
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_instInhabitedPersistentEnvExtensionState as *const (),
        l_Lean_PersistentEnvExtension_getModuleEntries___boxed as *const (),
        l_Lean_PersistentEnvExtension_getModuleIREntries___boxed as *const (),
    ]
}
