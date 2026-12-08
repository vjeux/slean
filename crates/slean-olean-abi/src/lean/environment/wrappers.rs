//! Boxed entry points of `Lean.Environment`'s `@[extern]` declarations (Lean.Environment), whose
//! implementations live elsewhere (Lean's C++ kernel and runtime, slean's Rust): they unbox their
//! arguments and release the borrowed ones.

use crate::lean::data::Obj;
use slean_rt::lean::*;

unsafe extern "C" {
    fn lean_kernel_check(env: Obj, lctx: Obj, e: Obj) -> Obj;
    fn lean_kernel_is_def_eq(env: Obj, lctx: Obj, a: Obj, b: Obj) -> Obj;
    fn lean_kernel_whnf(env: Obj, lctx: Obj, e: Obj) -> Obj;
    fn lean_environment_free_regions(env: Obj) -> Obj;
    fn lean_get_num_attributes() -> Obj;
    fn lean_update_env_attributes(env: Obj) -> Obj;
    fn lean_add_decl_without_checking(env: Obj, decl: Obj) -> Obj;
    fn slean_import_const_maps(module_data: Obj, extra: Obj, public_data: Obj, leak_env: u8)
    -> Obj;
}

/// `Kernel.check env lctx e`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_check___boxed(env: Obj, lctx: Obj, e: Obj) -> Obj {
    unsafe { lean_kernel_check(env, lctx, e) }
}

/// `Kernel.isDefEq env lctx a b`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_isDefEq___boxed(env: Obj, lctx: Obj, a: Obj, b: Obj) -> Obj {
    unsafe { lean_kernel_is_def_eq(env, lctx, a, b) }
}

/// `Kernel.whnf env lctx e`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_whnf___boxed(env: Obj, lctx: Obj, e: Obj) -> Obj {
    unsafe { lean_kernel_whnf(env, lctx, e) }
}

/// `Environment.freeRegions env : IO Unit`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_freeRegions___boxed(env: Obj, _w: Obj) -> Obj {
    unsafe { lean_environment_free_regions(env) }
}

/// `getNumBuiltinAttributes : IO Nat`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getNumBuiltinAttributes___boxed(_w: Obj) -> Obj {
    unsafe { lean_get_num_attributes() }
}

/// `updateEnvAttributes env : IO Environment`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_updateEnvAttributes___boxed(env: Obj, _w: Obj) -> Obj {
    unsafe { lean_update_env_attributes(env) }
}

/// `Kernel.Environment.addDeclWithoutChecking env decl` (`decl` borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_Environment_addDeclWithoutChecking___boxed(
    env: Obj,
    decl: Obj,
) -> Obj {
    unsafe {
        let r = lean_add_decl_without_checking(env, decl);
        lean_dec(decl);
        r
    }
}

/// `importConstMaps moduleData extraConstNames publicData leakEnv` (lean-patches 0002; the arrays
/// borrowed).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_importConstMaps___boxed(
    module_data: Obj,
    extra: Obj,
    public_data: Obj,
    leak_env: Obj,
) -> Obj {
    unsafe {
        let r =
            slean_import_const_maps(module_data, extra, public_data, lean_unbox(leak_env) as u8);
        lean_dec_ref(public_data);
        lean_dec_ref(extra);
        lean_dec_ref(module_data);
        r
    }
}

/// The entry points defined here, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        l_Lean_Kernel_check___boxed as *const (),
        l_Lean_Kernel_isDefEq___boxed as *const (),
        l_Lean_Kernel_whnf___boxed as *const (),
        l_Lean_Environment_freeRegions___boxed as *const (),
        l_Lean_getNumBuiltinAttributes___boxed as *const (),
        l_Lean_updateEnvAttributes___boxed as *const (),
        l_Lean_Kernel_Environment_addDeclWithoutChecking___boxed as *const (),
        l_Lean_importConstMaps___boxed as *const (),
        l_Lean_Kernel_isDefEqGuarded___boxed as *const (),
    ]
}

/// `Kernel.isDefEqGuarded env lctx a b`: `false` when the kernel throws (arguments owned).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_isDefEqGuarded(env: Obj, lctx: Obj, a: Obj, b: Obj) -> u8 {
    type F = unsafe extern "C" fn(Obj, Obj, Obj, Obj) -> u8;
    unsafe {
        if !slean_leanobj::port::enabled(super::MODULE) {
            return slean_leanobj::original!(F, "l_Lean_Kernel_isDefEqGuarded")(env, lctx, a, b);
        }
        // `Except Kernel.Exception Bool`: error (0), ok (1).
        let r = lean_kernel_is_def_eq(env, lctx, a, b);
        let ok = lean_obj_tag(r) == 1 && lean_unbox(lean_ctor_get(r, 0)) != 0;
        lean_dec_ref(r);
        u8::from(ok)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Kernel_isDefEqGuarded___boxed(
    env: Obj,
    lctx: Obj,
    a: Obj,
    b: Obj,
) -> Obj {
    unsafe { lean_box(l_Lean_Kernel_isDefEqGuarded(env, lctx, a, b) as usize) }
}
