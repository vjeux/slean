//! Port of Lean v4.36.0's `src/Lean/ToLevel.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the `ToLevel` instances, which build universe levels.

use slean_rt::lean::*;

unsafe extern "C" {
    // `Lean.Level` (stays compiled Lean until ported); arguments owned.
    fn l_Lean_Level_succ___override(l: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Level_max___override(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object;
    fn l_Lean_Level_imax___override(a: *mut lean_object, b: *mut lean_object) -> *mut lean_object;
}

/// `instToLevel : ToLevel.{0}` (`⟨.zero⟩`; the structure is a single `Level` at runtime).
#[unsafe(no_mangle)]
pub static mut l_Lean_instToLevel: *mut lean_object = std::ptr::null_mut();

/// `instToLevel_1 [ToLevel.{u}] : ToLevel.{u+1}`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_instToLevel__1(inst: *mut lean_object) -> *mut lean_object {
    unsafe { l_Lean_Level_succ___override(inst) }
}

/// `ToLevel.max`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ToLevel_max(
    a: *mut lean_object,
    b: *mut lean_object,
) -> *mut lean_object {
    unsafe { l_Lean_Level_max___override(a, b) }
}

/// `ToLevel.imax`: owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_ToLevel_imax(
    a: *mut lean_object,
    b: *mut lean_object,
) -> *mut lean_object {
    unsafe { l_Lean_Level_imax___override(a, b) }
}

slean_leanobj::module_init! {
    module: "Lean.ToLevel",
    names: runtime_initialize_Lean_ToLevel, meta_initialize_Lean_ToLevel, initialize_Lean_ToLevel;
    imports: [Lean_Expr: runtime_initialize_Lean_Expr, initialize_Lean_Expr];
    globals: [l_Lean_instToLevel];
    aliases: [];
    runtime: |_| unsafe {
        l_Lean_instToLevel = lean_box(0);
        lean_mark_persistent(l_Lean_instToLevel);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> [*const (); 7] {
    [
        &raw const l_Lean_instToLevel as *const (),
        l_Lean_instToLevel__1 as *const (),
        l_Lean_ToLevel_max as *const (),
        l_Lean_ToLevel_imax as *const (),
        runtime_initialize_Lean_ToLevel as *const (),
        meta_initialize_Lean_ToLevel as *const (),
        initialize_Lean_ToLevel as *const (),
    ]
}
