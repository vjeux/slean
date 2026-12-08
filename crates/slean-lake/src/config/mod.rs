//! Ports of Lake's `Lake.Config.Defaults`, `Lake.Config.Kinds` and `Lake.Config.Lang`
//! (`src/lake/Lake/Config/{Defaults,Kinds,Lang}.lean`): the default paths, the target kind
//! names, and the configuration language.
//!
//! Constants that are static objects in Lean are the original's (aliases); those Lean computes
//! at initialization are computed here. Lake code is not under a heartbeat budget.

use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_leanobj::statics::SyncPtr;
use slean_rt::lean::*;

type Obj = *mut lean_object;

unsafe fn mk(s: &str) -> Obj {
    unsafe { lean_mk_string_from_bytes(s.as_ptr().cast(), s.len()) }
}

macro_rules! aliases {
    ($fn_name:ident: $($name:ident),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub static mut $name: SyncPtr = SyncPtr::boxed(0);
        )*
        fn $fn_name() -> Vec<*const ()> {
            vec![$(&raw const $name as *const ()),*]
        }
    };
}

// ---- Lake.Config.Defaults ----------------------------------------------------------------------

pub mod defaults {
    use super::*;

    const MODULE: &str = "Lake.Config.Defaults";

    aliases!(alias_addresses:
        l_Lake_defaultLakeDir,
        l_Lake_defaultConfigFile,
        l_Lake_defaultManifestFile,
        l_Lake_defaultNativeLibDir,
        l_Lake_defaultBinDir,
        l_Lake_defaultIrDir,
    );

    /// The defaults Lean computes at initialization (`/` and `addExtension` on `FilePath`).
    #[unsafe(no_mangle)]
    pub static mut l_Lake_defaultPackagesDir: Obj = std::ptr::null_mut();
    #[unsafe(no_mangle)]
    pub static mut l_Lake_defaultLeanConfigFile: Obj = std::ptr::null_mut();
    #[unsafe(no_mangle)]
    pub static mut l_Lake_defaultTomlConfigFile: Obj = std::ptr::null_mut();
    #[unsafe(no_mangle)]
    pub static mut l_Lake_defaultBuildDir: Obj = std::ptr::null_mut();
    #[unsafe(no_mangle)]
    pub static mut l_Lake_defaultLeanLibDir: Obj = std::ptr::null_mut();

    unsafe fn persistent(s: &str) -> Obj {
        unsafe {
            let o = mk(s);
            lean_mark_persistent(o);
            o
        }
    }

    slean_leanobj::module_init! {
        module: MODULE,
        names: runtime_initialize_Lake_Config_Defaults, meta_initialize_Lake_Config_Defaults, initialize_Lake_Config_Defaults;
        imports: [Init_System_FilePath: runtime_initialize_Init_System_FilePath, initialize_Init_System_FilePath];
        globals: [
            l_Lake_defaultPackagesDir,
            l_Lake_defaultLeanConfigFile,
            l_Lake_defaultTomlConfigFile,
            l_Lake_defaultBuildDir,
            l_Lake_defaultLeanLibDir,
        ];
        aliases: [
            l_Lake_defaultLakeDir,
            l_Lake_defaultConfigFile,
            l_Lake_defaultManifestFile,
            l_Lake_defaultNativeLibDir,
            l_Lake_defaultBinDir,
            l_Lake_defaultIrDir,
        ];
        runtime: |_| unsafe {
            port::without_heartbeat_budget(MODULE);
            // `defaultLakeDir / "packages"`, `defaultConfigFile |>.addExtension "lean"`, ...
            l_Lake_defaultPackagesDir = persistent(".lake/packages");
            l_Lake_defaultLeanConfigFile = persistent("lakefile.lean");
            l_Lake_defaultTomlConfigFile = persistent("lakefile.toml");
            l_Lake_defaultBuildDir = persistent(".lake/build");
            l_Lake_defaultLeanLibDir = persistent("lib/lean");
            None
        };
        meta: |_| None;
    }

    pub fn entry_points() -> Vec<*const ()> {
        let mut v = alias_addresses();
        v.extend([
            &raw const l_Lake_defaultPackagesDir as *const (),
            &raw const l_Lake_defaultLeanConfigFile as *const (),
            &raw const l_Lake_defaultTomlConfigFile as *const (),
            &raw const l_Lake_defaultBuildDir as *const (),
            &raw const l_Lake_defaultLeanLibDir as *const (),
            runtime_initialize_Lake_Config_Defaults as *const (),
            meta_initialize_Lake_Config_Defaults as *const (),
            initialize_Lake_Config_Defaults as *const (),
        ]);
        v
    }
}

// ---- Lake.Config.Kinds -------------------------------------------------------------------------

pub mod kinds {
    use super::*;

    const MODULE: &str = "Lake.Config.Kinds";

    // Every public definition of the module is a name constant, a static object in Lean.
    aliases!(alias_addresses:
        l_Lake_Package_keyword,
        l_Lake_Package_facetKind,
        l_Lake_Module_keyword,
        l_Lake_Module_facetKind,
        l_Lake_LeanLib_keyword,
        l_Lake_LeanLib_facetKind,
        l_Lake_LeanLib_configKind,
        l_Lake_LeanExe_keyword,
        l_Lake_LeanExe_facetKind,
        l_Lake_LeanExe_configKind,
        l_Lake_ExternLib_keyword,
        l_Lake_ExternLib_facetKind,
        l_Lake_ExternLib_configKind,
        l_Lake_InputFile_keyword,
        l_Lake_InputFile_facetKind,
        l_Lake_InputFile_configKind,
        l_Lake_InputDir_keyword,
        l_Lake_InputDir_facetKind,
        l_Lake_InputDir_configKind,
    );

    /// `facetKindForNamespace (ns : @& Name) : Name` (private; used by the `builtin_facet`
    /// macro): the facet kind of a Lake target namespace, else `anonymous`.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l___private_Lake_Config_Kinds_0__Lake_facetKindForNamespace(
        ns: Obj,
    ) -> Obj {
        unsafe {
            let s =
                |o: Obj| std::slice::from_raw_parts(lean_string_cstr(o), lean_string_size(o) - 1);
            // `Lake.<kind>`: `.str (.str .anonymous "Lake") kind`.
            if lean_is_scalar(ns) || lean_obj_tag(ns) != 1 {
                return lean_box(0);
            }
            let p = lean_ctor_get(ns, 0);
            if lean_is_scalar(p)
                || lean_obj_tag(p) != 1
                || !lean_is_scalar(lean_ctor_get(p, 0))
                || s(lean_ctor_get(p, 1)) != b"Lake"
            {
                return lean_box(0);
            }
            let r = match s(lean_ctor_get(ns, 1)) {
                b"Package" => l_Lake_Package_facetKind.0,
                b"Module" => l_Lake_Module_facetKind.0,
                b"LeanLib" => l_Lake_LeanLib_facetKind.0,
                b"LeanExe" => l_Lake_LeanExe_facetKind.0,
                b"ExternLib" => l_Lake_ExternLib_facetKind.0,
                b"InputFile" => l_Lake_InputFile_facetKind.0,
                b"InputDir" => l_Lake_InputDir_facetKind.0,
                _ => return lean_box(0),
            } as Obj;
            lean_inc(r);
            r
        }
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l___private_Lake_Config_Kinds_0__Lake_facetKindForNamespace___boxed(
        ns: Obj,
    ) -> Obj {
        unsafe {
            let r = l___private_Lake_Config_Kinds_0__Lake_facetKindForNamespace(ns);
            lean_dec(ns);
            r
        }
    }

    slean_leanobj::module_init! {
        module: MODULE,
        names: runtime_initialize_Lake_Config_Kinds, meta_initialize_Lake_Config_Kinds, initialize_Lake_Config_Kinds;
        imports: [Init_Prelude: runtime_initialize_Init_Prelude, initialize_Init_Prelude];
        globals: [];
        aliases: [
            l_Lake_Package_keyword,
            l_Lake_Package_facetKind,
            l_Lake_Module_keyword,
            l_Lake_Module_facetKind,
            l_Lake_LeanLib_keyword,
            l_Lake_LeanLib_facetKind,
            l_Lake_LeanLib_configKind,
            l_Lake_LeanExe_keyword,
            l_Lake_LeanExe_facetKind,
            l_Lake_LeanExe_configKind,
            l_Lake_ExternLib_keyword,
            l_Lake_ExternLib_facetKind,
            l_Lake_ExternLib_configKind,
            l_Lake_InputFile_keyword,
            l_Lake_InputFile_facetKind,
            l_Lake_InputFile_configKind,
            l_Lake_InputDir_keyword,
            l_Lake_InputDir_facetKind,
            l_Lake_InputDir_configKind,
        ];
        runtime: |_| {
            port::without_heartbeat_budget(MODULE);
            None
        };
        meta: |_| None;
    }

    pub fn entry_points() -> Vec<*const ()> {
        let mut v = alias_addresses();
        v.extend([
            l___private_Lake_Config_Kinds_0__Lake_facetKindForNamespace as *const (),
            l___private_Lake_Config_Kinds_0__Lake_facetKindForNamespace___boxed as *const (),
            runtime_initialize_Lake_Config_Kinds as *const (),
            meta_initialize_Lake_Config_Kinds as *const (),
            initialize_Lake_Config_Kinds as *const (),
        ]);
        v
    }
}

// ---- Lake.Config.Lang --------------------------------------------------------------------------

pub mod lang {
    use super::*;

    const MODULE: &str = "Lake.Config.Lang";

    unsafe extern "C" {
        fn l_Repr_addAppParen(f: Obj, prec: Obj) -> Obj;
    }

    /// `ConfigLang`: 0 `lean`, 1 `toml` (an enumeration: a `UInt8`).
    const NAMES: [&str; 2] = ["lean", "toml"];

    /// `ConfigLang.ofString?`.
    pub fn of_string(s: &[u8]) -> Option<u8> {
        NAMES
            .iter()
            .position(|n| n.as_bytes() == s)
            .map(|i| i as u8)
    }

    /// # Safety
    /// Called by Lean with a borrowed string.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ofString_x3f(s: Obj) -> Obj {
        type F = unsafe extern "C" fn(Obj) -> Obj;
        const SYM: &str = "l_Lake_ConfigLang_ofString_x3f";
        if !port::enabled(MODULE) {
            return unsafe { port::original::<F>(SYM)(s) };
        }
        port::object(
            MODULE,
            "Lake.ConfigLang.ofString?",
            Shape::Full,
            &[],
            || unsafe {
                let b = std::slice::from_raw_parts(lean_string_cstr(s), lean_string_size(s) - 1);
                match of_string(b) {
                    None => lean_box(0),
                    Some(i) => {
                        let r = lean_alloc_ctor(1, 1, 0);
                        lean_ctor_set(r, 0, lean_box(i as usize));
                        r
                    }
                }
            },
            || unsafe { port::original::<F>(SYM)(s) },
        )
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ofString_x3f___boxed(s: Obj) -> Obj {
        unsafe {
            let r = l_Lake_ConfigLang_ofString_x3f(s);
            lean_dec(s);
            r
        }
    }

    /// `ConfigLang.fileExtension` (also its `ToString`).
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_fileExtension(l: u8) -> Obj {
        unsafe { mk(NAMES[(l as usize).min(1)]) }
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_fileExtension___boxed(l: Obj) -> Obj {
        unsafe { l_Lake_ConfigLang_fileExtension(lean_unbox(l) as u8) }
    }

    /// The derived `ofNat`: `lean` for 0, `toml` above.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ofNat(n: Obj) -> u8 {
        u8::from(!(lean_is_scalar(n) && lean_unbox(n) == 0))
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ofNat___boxed(n: Obj) -> Obj {
        unsafe {
            let r = l_Lake_ConfigLang_ofNat(n);
            lean_dec(n);
            lean_box(r as usize)
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ctorIdx___impl(l: u8) -> Obj {
        lean_box(l as usize)
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ctorIdx___impl___boxed(l: Obj) -> Obj {
        l
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_instDecidableEqConfigLang(a: u8, b: u8) -> u8 {
        u8::from(a == b)
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_instDecidableEqConfigLang___boxed(a: Obj, b: Obj) -> Obj {
        lean_box(usize::from(a == b))
    }

    /// The derived `Repr`: `Repr.addAppParen (group (nest 2 "Lake.ConfigLang.<ctor>")) prec`.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_instReprConfigLang_repr(l: u8, prec: Obj) -> Obj {
        unsafe {
            let name = format!("Lake.ConfigLang.{}", NAMES[(l as usize).min(1)]);
            let text = lean_alloc_ctor(3, 1, 0);
            lean_ctor_set(text, 0, mk(&name));
            l_Repr_addAppParen(crate::build::trace::nest_group(2, text), prec)
        }
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_instReprConfigLang_repr___boxed(l: Obj, prec: Obj) -> Obj {
        unsafe {
            let r = l_Lake_instReprConfigLang_repr(lean_unbox(l) as u8, prec);
            lean_dec(prec);
            r
        }
    }

    // The eliminators: the minor premise of a constructor without fields is its value.
    macro_rules! elims {
        ($(($red:ident, $red_boxed:ident, $full:ident, $full_boxed:ident)),* $(,)?) => {
            $(
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $red(minor: Obj) -> Obj {
                    unsafe { lean_inc(minor) };
                    minor
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $red_boxed(minor: Obj) -> Obj {
                    minor
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $full(_motive: Obj, _l: u8, _h: Obj, minor: Obj) -> Obj {
                    unsafe { lean_inc(minor) };
                    minor
                }
                #[unsafe(no_mangle)]
                pub unsafe extern "C" fn $full_boxed(_motive: Obj, _l: Obj, _h: Obj, minor: Obj) -> Obj {
                    minor
                }
            )*
            fn elim_entry_points() -> Vec<*const ()> {
                vec![$($red as *const (), $red_boxed as *const (), $full as *const (), $full_boxed as *const ()),*]
            }
        };
    }

    elims!(
        (
            l_Lake_ConfigLang_lean_elim___redArg,
            l_Lake_ConfigLang_lean_elim___redArg___boxed,
            l_Lake_ConfigLang_lean_elim,
            l_Lake_ConfigLang_lean_elim___boxed
        ),
        (
            l_Lake_ConfigLang_toml_elim___redArg,
            l_Lake_ConfigLang_toml_elim___redArg___boxed,
            l_Lake_ConfigLang_toml_elim,
            l_Lake_ConfigLang_toml_elim___boxed
        ),
    );

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ctorElim___redArg(minor: Obj) -> Obj {
        unsafe { lean_inc(minor) };
        minor
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ctorElim___redArg___boxed(minor: Obj) -> Obj {
        minor
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ctorElim(
        _m: Obj,
        _idx: Obj,
        _l: u8,
        _h: Obj,
        minor: Obj,
    ) -> Obj {
        unsafe { lean_inc(minor) };
        minor
    }

    /// # Safety
    /// The boxed calling convention.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn l_Lake_ConfigLang_ctorElim___boxed(
        _m: Obj,
        idx: Obj,
        _l: Obj,
        _h: Obj,
        minor: Obj,
    ) -> Obj {
        unsafe { lean_dec(idx) };
        minor
    }

    /// `ConfigLang.default` and the `Inhabited` instance: `toml`.
    #[unsafe(no_mangle)]
    pub static mut l_Lake_ConfigLang_default: u8 = 1;
    #[unsafe(no_mangle)]
    pub static mut l_Lake_instInhabitedConfigLang: u8 = 1;

    aliases!(alias_addresses: l_Lake_instReprConfigLang, l_Lake_instToStringConfigLang);

    slean_leanobj::module_init! {
        module: MODULE,
        names: runtime_initialize_Lake_Config_Lang, meta_initialize_Lake_Config_Lang, initialize_Lake_Config_Lang;
        imports: [Init_Data_ToString_Basic: runtime_initialize_Init_Data_ToString_Basic, initialize_Init_Data_ToString_Basic];
        globals: [];
        aliases: [l_Lake_instReprConfigLang, l_Lake_instToStringConfigLang];
        runtime: |_| {
            port::without_heartbeat_budget(MODULE);
            None
        };
        meta: |_| None;
    }

    pub fn entry_points() -> Vec<*const ()> {
        let mut v = alias_addresses();
        v.extend(elim_entry_points());
        v.extend([
            l_Lake_ConfigLang_ofString_x3f as *const (),
            l_Lake_ConfigLang_ofString_x3f___boxed as *const (),
            l_Lake_ConfigLang_fileExtension as *const (),
            l_Lake_ConfigLang_fileExtension___boxed as *const (),
            l_Lake_ConfigLang_ofNat as *const (),
            l_Lake_ConfigLang_ofNat___boxed as *const (),
            l_Lake_ConfigLang_ctorIdx___impl as *const (),
            l_Lake_ConfigLang_ctorIdx___impl___boxed as *const (),
            l_Lake_instDecidableEqConfigLang as *const (),
            l_Lake_instDecidableEqConfigLang___boxed as *const (),
            l_Lake_instReprConfigLang_repr as *const (),
            l_Lake_instReprConfigLang_repr___boxed as *const (),
            l_Lake_ConfigLang_ctorElim___redArg as *const (),
            l_Lake_ConfigLang_ctorElim___redArg___boxed as *const (),
            l_Lake_ConfigLang_ctorElim as *const (),
            l_Lake_ConfigLang_ctorElim___boxed as *const (),
            &raw const l_Lake_ConfigLang_default as *const (),
            &raw const l_Lake_instInhabitedConfigLang as *const (),
            runtime_initialize_Lake_Config_Lang as *const (),
            meta_initialize_Lake_Config_Lang as *const (),
            initialize_Lake_Config_Lang as *const (),
        ]);
        v
    }
}

/// Every entry point of the three ports.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = defaults::entry_points();
    v.extend(kinds::entry_points());
    v.extend(lang::entry_points());
    v
}
