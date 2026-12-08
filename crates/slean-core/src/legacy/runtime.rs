//! Port of Lean v4.36.0's `src/Lean/Runtime.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! runtime limits and library versions, as Lean constants. The compiled module's globals are
//! computed by its runtime initializer and marked persistent; a disabled port runs the
//! original's initializer and takes its values.

use slean_rt::lean::*;

const MODULE: &str = "Lean.Runtime";

// The `@[extern]` declarations: their boxed entry points call the runtime directly.

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_closureMaxArgsFn___boxed(a: *mut lean_object) -> *mut lean_object {
    unsafe { lean_closure_max_args(a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_maxSmallNatFn___boxed(a: *mut lean_object) -> *mut lean_object {
    unsafe { lean_max_small_nat(a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getMaxCtorNumObjs___boxed(a: *mut lean_object) -> *mut lean_object {
    lean_get_max_ctor_num_objs(a)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getMaxCtorScalarsSize___boxed(
    a: *mut lean_object,
) -> *mut lean_object {
    lean_get_max_ctor_scalars_size(a)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getMaxCtorTag___boxed(a: *mut lean_object) -> *mut lean_object {
    lean_get_max_ctor_tag(a)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_getUSizeSize___boxed(a: *mut lean_object) -> *mut lean_object {
    lean_get_usize_size(a)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_libUVVersionFn___boxed(a: *mut lean_object) -> *mut lean_object {
    unsafe { lean_libuv_version(a) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_openSSLVersionFn___boxed(a: *mut lean_object) -> *mut lean_object {
    unsafe { lean_openssl_version(a) }
}

// The constants (`def maxCtorNumObjs := getMaxCtorNumObjs ()`, ...), set by the runtime
// initializer.

#[unsafe(no_mangle)]
pub static mut l_Lean_maxCtorNumObjs: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_maxCtorScalarsSize: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_maxCtorTag: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_usizeSize: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_closureMaxArgs: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_maxSmallNat: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_libUVVersion: *mut lean_object = std::ptr::null_mut();
#[unsafe(no_mangle)]
pub static mut l_Lean_openSSLVersion: *mut lean_object = std::ptr::null_mut();

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Runtime, meta_initialize_Lean_Runtime, initialize_Lean_Runtime;
    imports: [Init_Prelude: runtime_initialize_Init_Prelude, initialize_Init_Prelude];
    globals: [
        l_Lean_maxCtorNumObjs,
        l_Lean_maxCtorScalarsSize,
        l_Lean_maxCtorTag,
        l_Lean_usizeSize,
        l_Lean_closureMaxArgs,
        l_Lean_maxSmallNat,
        l_Lean_libUVVersion,
        l_Lean_openSSLVersion,
    ];
    aliases: [];
    runtime: |_| {
        // The compiled module's `_init_` functions, in its order, each value marked persistent.
        unsafe {
            for (global, value) in [
                (&raw mut l_Lean_maxCtorNumObjs, lean_get_max_ctor_num_objs(lean_box(0))),
                (&raw mut l_Lean_maxCtorScalarsSize, lean_get_max_ctor_scalars_size(lean_box(0))),
                (&raw mut l_Lean_maxCtorTag, lean_get_max_ctor_tag(lean_box(0))),
                (&raw mut l_Lean_usizeSize, lean_get_usize_size(lean_box(0))),
                (&raw mut l_Lean_closureMaxArgs, lean_closure_max_args(lean_box(0))),
                (&raw mut l_Lean_maxSmallNat, lean_max_small_nat(lean_box(0))),
                (&raw mut l_Lean_libUVVersion, lean_libuv_version(lean_box(0))),
                (&raw mut l_Lean_openSSLVersion, lean_openssl_version(lean_box(0))),
            ] {
                *global = value;
                lean_mark_persistent(value);
            }
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> [*const (); 19] {
    [
        l_Lean_closureMaxArgsFn___boxed as *const (),
        l_Lean_maxSmallNatFn___boxed as *const (),
        l_Lean_getMaxCtorNumObjs___boxed as *const (),
        l_Lean_getMaxCtorScalarsSize___boxed as *const (),
        l_Lean_getMaxCtorTag___boxed as *const (),
        l_Lean_getUSizeSize___boxed as *const (),
        l_Lean_libUVVersionFn___boxed as *const (),
        l_Lean_openSSLVersionFn___boxed as *const (),
        &raw const l_Lean_maxCtorNumObjs as *const (),
        &raw const l_Lean_maxCtorScalarsSize as *const (),
        &raw const l_Lean_maxCtorTag as *const (),
        &raw const l_Lean_usizeSize as *const (),
        &raw const l_Lean_closureMaxArgs as *const (),
        &raw const l_Lean_maxSmallNat as *const (),
        &raw const l_Lean_libUVVersion as *const (),
        &raw const l_Lean_openSSLVersion as *const (),
        runtime_initialize_Lean_Runtime as *const (),
        meta_initialize_Lean_Runtime as *const (),
        initialize_Lean_Runtime as *const (),
    ]
}
