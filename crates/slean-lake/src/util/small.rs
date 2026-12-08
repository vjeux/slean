//! Ports of Lake's `Lake.Util.Opaque` and `Lake.Util.NativeLib`
//! (`src/lake/Lake/Util/{Opaque,NativeLib}.lean`): opaque values (an identity at runtime) and
//! native library names and search paths (the Linux rules slean targets).
//! Lake code is not under a heartbeat budget.

use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_rt::lean::*;

type Obj = *mut lean_object;

// ---- Lake.Util.Opaque --------------------------------------------------------------------------

pub mod opaque {
    use super::*;

    const MODULE: &str = "Lake.Util.Opaque";

    // `POpaque.mk`, `Opaque.mk`, `POpaque.cast`, `castTo`: `unsafeCast`, the value itself. The
    // full and reduced forms borrow it; the boxed forms own it.
    macro_rules! identities {
        ($(($full:ident, $full_boxed:ident, $red:ident, $red_boxed:ident)),* $(,)?) => {
            $(
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $full(_ty: Obj, a: Obj) -> Obj {
                    unsafe { lean_inc(a) };
                    a
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $full_boxed(_ty: Obj, a: Obj) -> Obj {
                    a
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $red(a: Obj) -> Obj {
                    unsafe { lean_inc(a) };
                    a
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $red_boxed(a: Obj) -> Obj {
                    a
                }
            )*
            fn identity_entry_points() -> Vec<*const ()> {
                vec![$($full as *const (), $full_boxed as *const (), $red as *const (), $red_boxed as *const ()),*]
            }
        };
    }

    identities!(
        (
            l_Lake_POpaque_mk,
            l_Lake_POpaque_mk___boxed,
            l_Lake_POpaque_mk___redArg,
            l_Lake_POpaque_mk___redArg___boxed
        ),
        (
            l_Lake_Opaque_mk,
            l_Lake_Opaque_mk___boxed,
            l_Lake_Opaque_mk___redArg,
            l_Lake_Opaque_mk___redArg___boxed
        ),
        (
            l_Lake_POpaque_cast,
            l_Lake_POpaque_cast___boxed,
            l_Lake_POpaque_cast___redArg,
            l_Lake_POpaque_cast___redArg___boxed
        ),
        (
            l_Lake_POpaque_castTo,
            l_Lake_POpaque_castTo___boxed,
            l_Lake_POpaque_castTo___redArg,
            l_Lake_POpaque_castTo___redArg___boxed
        ),
    );

    /// `POpaque.nonemptyType` (private, `opaque`): Lean's runtime initializer sets it to
    /// `lean_box(0)`, the value of every erased proof or type, so it starts as that scalar here.
    #[unsafe(no_mangle)]
    pub static mut l___private_Lake_Util_Opaque_0__Lake_POpaque_nonemptyType: Obj =
        std::ptr::without_provenance_mut(1);

    slean_leanobj::module_init! {
        module: MODULE,
        names: runtime_initialize_Lake_Util_Opaque, meta_initialize_Lake_Util_Opaque, initialize_Lake_Util_Opaque;
        imports: [
            Init_Prelude: runtime_initialize_Init_Prelude, initialize_Init_Prelude,
            Init_Tactics: runtime_initialize_Init_Tactics, initialize_Init_Tactics,
        ];
        globals: [l___private_Lake_Util_Opaque_0__Lake_POpaque_nonemptyType];
        aliases: [];
        runtime: |_| {
            port::without_heartbeat_budget(MODULE);
            None
        };
        meta: |_| None;
    }

    pub fn entry_points() -> Vec<*const ()> {
        let mut v = identity_entry_points();
        v.extend([
            &raw const l___private_Lake_Util_Opaque_0__Lake_POpaque_nonemptyType as *const (),
            runtime_initialize_Lake_Util_Opaque as *const (),
            meta_initialize_Lake_Util_Opaque as *const (),
            initialize_Lake_Util_Opaque as *const (),
        ]);
        v
    }
}

// ---- Lake.Util.NativeLib -----------------------------------------------------------------------

pub mod native_lib {
    use super::*;

    const MODULE: &str = "Lake.Util.NativeLib";

    #[cfg(any(windows, target_os = "macos"))]
    compile_error!("Lake.Util.NativeLib's port implements the Linux rules only");

    unsafe extern "C" {
        fn lean_io_getenv(name: Obj) -> Obj;
        fn l_System_SearchPath_parse(s: Obj) -> Obj;
    }

    unsafe fn bytes<'a>(s: Obj) -> &'a [u8] {
        unsafe { std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1) }
    }

    unsafe fn mk(b: &[u8]) -> Obj {
        unsafe { lean_mk_string_from_bytes(b.as_ptr().cast(), b.len()) }
    }

    /// `sharedLibExt` ("so") and `sharedLibPathEnvVar` ("LD_LIBRARY_PATH"), set at
    /// initialization as in Lean.
    #[unsafe(no_mangle)]
    pub static mut l_Lake_sharedLibExt: Obj = std::ptr::null_mut();
    #[unsafe(no_mangle)]
    pub static mut l_Lake_sharedLibPathEnvVar: Obj = std::ptr::null_mut();

    /// `nameToStaticLib (name : String) (libPrefixOnWindows := false)`: `lib<name>.a`.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_nameToStaticLib(name: Obj, prefix: u8) -> Obj {
        type F = unsafe extern "C" fn(Obj, u8) -> Obj;
        const SYM: &str = "l_Lake_nameToStaticLib";
        if !port::enabled(MODULE) {
            return unsafe { port::original::<F>(SYM)(name, prefix) };
        }
        port::object(
            MODULE,
            "Lake.nameToStaticLib",
            Shape::Full,
            &[name],
            || unsafe {
                let r = mk(&[b"lib".as_slice(), bytes(name), b".a"].concat());
                lean_dec(name);
                r
            },
            || unsafe { port::original::<F>(SYM)(name, prefix) },
        )
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_nameToStaticLib___boxed(name: Obj, prefix: Obj) -> Obj {
        unsafe { l_Lake_nameToStaticLib(name, lean_unbox(prefix) as u8) }
    }

    /// `nameToSharedLib (name : @& String) (libPrefixOnWindows := false)`: `lib<name>.so`.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_nameToSharedLib(name: Obj, prefix: u8) -> Obj {
        type F = unsafe extern "C" fn(Obj, u8) -> Obj;
        const SYM: &str = "l_Lake_nameToSharedLib";
        if !port::enabled(MODULE) {
            return unsafe { port::original::<F>(SYM)(name, prefix) };
        }
        port::object(
            MODULE,
            "Lake.nameToSharedLib",
            Shape::Full,
            &[],
            || unsafe { mk(&[b"lib".as_slice(), bytes(name), b".so"].concat()) },
            || unsafe { port::original::<F>(SYM)(name, prefix) },
        )
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_nameToSharedLib___boxed(name: Obj, prefix: Obj) -> Obj {
        unsafe {
            let r = l_Lake_nameToSharedLib(name, lean_unbox(prefix) as u8);
            lean_dec(name);
            r
        }
    }

    /// `getSearchPath (envVar : @& String) : BaseIO SearchPath`: the variable's value parsed by
    /// `SearchPath.parse`, or `[]` when it is unset.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_getSearchPath(var: Obj) -> Obj {
        type F = unsafe extern "C" fn(Obj) -> Obj;
        const SYM: &str = "l_Lake_getSearchPath";
        if !port::enabled(MODULE) {
            return unsafe { port::original::<F>(SYM)(var) };
        }
        port::object(
            MODULE,
            "Lake.getSearchPath",
            Shape::Full,
            &[],
            || unsafe {
                let v = lean_io_getenv(var);
                if lean_is_scalar(v) {
                    return lean_box(0);
                }
                let s = lean_ctor_get(v, 0);
                lean_inc(s);
                lean_dec(v);
                l_System_SearchPath_parse(s)
            },
            || unsafe { port::original::<F>(SYM)(var) },
        )
    }

    /// # Safety
    /// The boxed calling convention (the world is erased).
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_getSearchPath___boxed(var: Obj, _w: Obj) -> Obj {
        unsafe {
            let r = l_Lake_getSearchPath(var);
            lean_dec(var);
            r
        }
    }

    slean_leanobj::module_init! {
        module: MODULE,
        names: runtime_initialize_Lake_Util_NativeLib, meta_initialize_Lake_Util_NativeLib, initialize_Lake_Util_NativeLib;
        imports: [
            Init_System_IO: runtime_initialize_Init_System_IO, initialize_Init_System_IO,
            Init_Data_ToString_Macro: runtime_initialize_Init_Data_ToString_Macro, initialize_Init_Data_ToString_Macro,
            Init_System_Platform: runtime_initialize_Init_System_Platform, initialize_Init_System_Platform,
        ];
        globals: [l_Lake_sharedLibExt, l_Lake_sharedLibPathEnvVar];
        aliases: [];
        runtime: |_| unsafe {
            port::without_heartbeat_budget(MODULE);
            l_Lake_sharedLibExt = mk(b"so");
            lean_mark_persistent(l_Lake_sharedLibExt);
            l_Lake_sharedLibPathEnvVar = mk(b"LD_LIBRARY_PATH");
            lean_mark_persistent(l_Lake_sharedLibPathEnvVar);
            None
        };
        meta: |_| None;
    }

    pub fn entry_points() -> Vec<*const ()> {
        vec![
            l_Lake_nameToStaticLib as *const (),
            l_Lake_nameToStaticLib___boxed as *const (),
            l_Lake_nameToSharedLib as *const (),
            l_Lake_nameToSharedLib___boxed as *const (),
            l_Lake_getSearchPath as *const (),
            l_Lake_getSearchPath___boxed as *const (),
            &raw const l_Lake_sharedLibExt as *const (),
            &raw const l_Lake_sharedLibPathEnvVar as *const (),
            runtime_initialize_Lake_Util_NativeLib as *const (),
            meta_initialize_Lake_Util_NativeLib as *const (),
            initialize_Lake_Util_NativeLib as *const (),
        ]
    }
}

/// Every entry point of the two ports.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = opaque::entry_points();
    v.extend(native_lib::entry_points());
    v
}
