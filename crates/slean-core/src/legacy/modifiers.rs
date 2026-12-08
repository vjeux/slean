//! Port of Lean v4.36.0's `src/Lean/Modifiers.lean` (Copyright Microsoft Corporation, Apache 2.0):
//! the `protected` tag (`protectedExt`, an environment extension created by the module's runtime
//! initializer) and `mkPrivateName`.

use slean_leanobj::port;
use slean_leanobj::statics::{StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;

const MODULE: &str = "Lean.Modifiers";

unsafe extern "C" {
    // Compiled Lean (not ported yet).
    fn l_Lean_mkTagDeclarationExtension(
        name: *mut lean_object,
        async_mode: *mut lean_object,
        b: u8,
    ) -> *mut lean_object;
    fn l_Lean_TagDeclarationExtension_tag(
        ext: *mut lean_object,
        env: *mut lean_object,
        n: *mut lean_object,
    ) -> *mut lean_object;
    fn l_Lean_TagDeclarationExtension_isTagged(
        ext: *mut lean_object,
        env: *mut lean_object,
        n: *mut lean_object,
        async_mode: *mut lean_object,
    ) -> u8;
    fn l_Lean_Environment_mainModule(env: *mut lean_object) -> *mut lean_object;
}

static LEAN_STR: StaticString<5> = slean_leanobj::static_string!("Lean");
static PROTECTED_EXT_STR: StaticString<13> = slean_leanobj::static_string!("protectedExt");
static LEAN: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [
        SyncPtr::boxed(0),
        SyncPtr(&LEAN_STR as *const StaticString<5> as *const lean_object),
    ],
    [70, 193, 83, 126, 233, 67, 208, 165],
);
/// `` `Lean.protectedExt ``, the extension's name.
static PROTECTED_EXT_NAME: StaticCtor<2, 8> = StaticCtor::new(
    1,
    [
        SyncPtr(&LEAN as *const StaticCtor<2, 8> as *const lean_object),
        SyncPtr(&PROTECTED_EXT_STR as *const StaticString<13> as *const lean_object),
    ],
    [19, 46, 162, 33, 14, 69, 149, 205],
);

/// `builtin_initialize protectedExt : TagDeclarationExtension ← mkTagDeclarationExtension`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Modifiers_0__Lean_initFn_00___x40_Lean_Modifiers_2938752216____hygCtx___hyg_2_()
-> *mut lean_object {
    // `asyncMode := .async .mainEnv` (boxed 2), `skipImports := false`.
    unsafe { l_Lean_mkTagDeclarationExtension(PROTECTED_EXT_NAME.get(), lean_box(2), 0) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_Modifiers_0__Lean_initFn_00___x40_Lean_Modifiers_2938752216____hygCtx___hyg_2____boxed(
    _world: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        l___private_Lean_Modifiers_0__Lean_initFn_00___x40_Lean_Modifiers_2938752216____hygCtx___hyg_2_()
    }
}

/// `protectedExt`.
#[unsafe(no_mangle)]
pub static mut l_Lean_protectedExt: *mut lean_object = std::ptr::null_mut();

type FnObj2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> *mut lean_object;
type FnBool2 = unsafe extern "C" fn(*mut lean_object, *mut lean_object) -> u8;

/// `addProtected (env : Environment) (n : Name) : Environment`: both owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_addProtected(
    env: *mut lean_object,
    n: *mut lean_object,
) -> *mut lean_object {
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>("l_Lean_addProtected")(env, n) };
    }
    // Not cross-checked: an `Environment` result (the C++-free kernel environment and its
    // tasks) is compared by the environment ports.
    unsafe { l_Lean_TagDeclarationExtension_tag(l_Lean_protectedExt, env, n) }
}

/// `isProtected (env : Environment) (n : Name) : Bool`: both owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isProtected(env: *mut lean_object, n: *mut lean_object) -> u8 {
    let rust = || unsafe {
        let ext = l_Lean_protectedExt;
        let async_mode = lean_ctor_get(lean_ctor_get(ext, 0), 2);
        l_Lean_TagDeclarationExtension_isTagged(ext, env, n, async_mode)
    };
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnBool2>("l_Lean_isProtected")(env, n) };
    }
    port::scalar(MODULE, "Lean.isProtected", &[env, n], rust, || unsafe {
        port::original::<FnBool2>("l_Lean_isProtected")(env, n)
    })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_isProtected___boxed(
    env: *mut lean_object,
    n: *mut lean_object,
) -> *mut lean_object {
    lean_box(unsafe { l_Lean_isProtected(env, n) } as usize)
}

unsafe extern "C" {
    fn l_Lean_privateToUserName(n: *mut lean_object) -> *mut lean_object;
    fn l_Lean_mkPrivateNameCore(m: *mut lean_object, n: *mut lean_object) -> *mut lean_object;
}

/// `mkPrivateName (env : Environment) (n : Name) : Name`: `env` borrowed, `n` owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkPrivateName(
    env: *mut lean_object,
    n: *mut lean_object,
) -> *mut lean_object {
    let rust = || unsafe {
        let main_module = l_Lean_Environment_mainModule(env);
        let user = l_Lean_privateToUserName(n);
        l_Lean_mkPrivateNameCore(main_module, user)
    };
    if !port::enabled(MODULE) {
        return unsafe { port::original::<FnObj2>("l_Lean_mkPrivateName")(env, n) };
    }
    port::object(
        MODULE,
        "Lean.mkPrivateName",
        slean_leanobj::crosscheck::Shape::Full,
        &[n],
        rust,
        || unsafe { port::original::<FnObj2>("l_Lean_mkPrivateName")(env, n) },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_mkPrivateName___boxed(
    env: *mut lean_object,
    n: *mut lean_object,
) -> *mut lean_object {
    unsafe {
        let r = l_Lean_mkPrivateName(env, n);
        lean_dec_ref(env);
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_Modifiers, meta_initialize_Lean_Modifiers, initialize_Lean_Modifiers;
    imports: [Lean_EnvExtension: runtime_initialize_Lean_EnvExtension, initialize_Lean_EnvExtension];
    globals: [l_Lean_protectedExt];
    aliases: [];
    runtime: |_| unsafe {
        let res = l___private_Lean_Modifiers_0__Lean_initFn_00___x40_Lean_Modifiers_2938752216____hygCtx___hyg_2_();
        if lean_io_result_is_error(res) {
            return Some(res);
        }
        l_Lean_protectedExt = lean_io_result_get_value(res);
        lean_mark_persistent(l_Lean_protectedExt);
        lean_dec_ref(res);
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> [*const (); 11] {
    [
        l___private_Lean_Modifiers_0__Lean_initFn_00___x40_Lean_Modifiers_2938752216____hygCtx___hyg_2_ as *const (),
        l___private_Lean_Modifiers_0__Lean_initFn_00___x40_Lean_Modifiers_2938752216____hygCtx___hyg_2____boxed as *const (),
        &raw const l_Lean_protectedExt as *const (),
        l_Lean_addProtected as *const (),
        l_Lean_isProtected as *const (),
        l_Lean_isProtected___boxed as *const (),
        l_Lean_mkPrivateName as *const (),
        l_Lean_mkPrivateName___boxed as *const (),
        runtime_initialize_Lean_Modifiers as *const (),
        meta_initialize_Lean_Modifiers as *const (),
        initialize_Lean_Modifiers as *const (),
    ]
}
