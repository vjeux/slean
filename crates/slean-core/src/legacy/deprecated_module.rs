//! Port of Lean v4.36.0's `src/Lean/DeprecatedModule.lean` (Copyright Lean FRO, Apache 2.0):
//! deprecated modules (`deprecatedModuleExt`, a module environment extension), the
//! `linter.deprecated.module` option, and the warning text.

use slean_leanobj::compiled::{O, alloc, build, take_some};
use slean_leanobj::entry;
use slean_leanobj::statics::{StaticArray, StaticClosure, StaticCtor, StaticString, SyncPtr};
use slean_rt::lean::*;
use std::ffi::c_void;

const MODULE: &str = "Lean.DeprecatedModule";

unsafe extern "C" {
    // `Lean.Environment` / `Lean.EnvExtension` / `Init` (not ported / stays Lean).
    fn l_Lean_registerModuleEnvExtension___redArg(mk_initial: O, name: O) -> O;
    fn l_Lean_ModuleEnvExtension_getStateByIdx_x3f___redArg(inh: O, ext: O, env: O, idx: O) -> O;
    fn l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
        sigma: O,
        ext: O,
        env: O,
        f: O,
        async_mode: O,
        async_decl: O,
        bump_gen: u8,
    ) -> O;
    fn l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(
        sigma: O,
        ext: O,
        env: O,
    ) -> O;
    fn l_Lean_Environment_header(env: O) -> O;
    fn l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(n: O, escape: u8) -> O;
    static l_Lean_instInhabitedModuleData_default: O;
}

const B0: SyncPtr = SyncPtr::boxed(0);

/// `default : DeprecatedModuleEntry` (`{ message? := none, since? := none }`).
static ENTRY_DEFAULT: StaticCtor<2, 0> = StaticCtor::new(0, [B0, B0], []);

#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedDeprecatedModuleEntry_default: SyncPtr =
    SyncPtr::of(&ENTRY_DEFAULT);
#[unsafe(no_mangle)]
pub static mut l_Lean_instInhabitedDeprecatedModuleEntry: SyncPtr = SyncPtr::of(&ENTRY_DEFAULT);

slean_leanobj::static_name!(OPTION_NAME = "linter.deprecated.module");
slean_leanobj::static_name!(OPTION_DECL = "Lean.linter.deprecated.module");
static DESCR: StaticString<61> =
    slean_leanobj::static_string!("if true, generate warnings when importing deprecated modules");
/// `{ defValue := true, descr, deprecation? := none }`.
static OPTION_DECL_VALUE: StaticCtor<3, 0> =
    StaticCtor::new(0, [SyncPtr::boxed(1), SyncPtr::of(&DESCR), B0], []);

/// `Option.register` specialized here: `name` and `decl_ref` owned, `decl` borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0(
    name: O,
    decl: O,
    decl_ref: O,
) -> O {
    unsafe { super::options::register_bool_option(name, decl, decl_ref) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0___boxed(
    name: O,
    decl: O,
    decl_ref: O,
    _world: O,
) -> O {
    unsafe {
        let r = super::options::register_bool_option(name, decl, decl_ref);
        lean_dec_ref(decl);
        r
    }
}

/// `register_builtin_option linter.deprecated.module : Bool`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_()
-> O {
    unsafe {
        super::options::register_bool_option(
            OPTION_NAME.get(),
            OPTION_DECL_VALUE.get(),
            OPTION_DECL.get(),
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4____boxed(
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_()
    }
}

#[unsafe(no_mangle)]
pub static mut l_Lean_linter_deprecated_module: O = std::ptr::null_mut();

/// The extension's `mkInitial` (`pure none`): `x` (the fixed `none`) owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_(
    x: O,
) -> O {
    unsafe { alloc(0, &[x]) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed(
    x: O,
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_(x)
    }
}

static MK_INITIAL: StaticClosure<1> = StaticClosure::with_fixed(
    l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed as *const c_void,
    2,
    [B0],
);
slean_leanobj::static_name!(EXT_NAME = "Lean.deprecatedModuleExt");

/// `builtin_initialize deprecatedModuleExt ← registerModuleEnvExtension <| pure none`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_()
-> O {
    unsafe { l_Lean_registerModuleEnvExtension___redArg(MK_INITIAL.get(), EXT_NAME.get()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed(
    _world: O,
) -> O {
    unsafe {
        l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_()
    }
}

#[unsafe(no_mangle)]
pub static mut l_Lean_deprecatedModuleExt: O = std::ptr::null_mut();

/// `env.getDeprecatedModuleByIdx? idx` (`(getStateByIdx? env idx).join`): both borrowed.
fn get_deprecated_module_by_idx(env: O, idx: O) -> O {
    unsafe {
        let r = l_Lean_ModuleEnvExtension_getStateByIdx_x3f___redArg(
            lean_box(0),
            l_Lean_deprecatedModuleExt,
            env,
            idx,
        );
        if lean_obj_tag(r) == 0 {
            return lean_box(0);
        }
        let v = lean_ctor_get(r, 0);
        lean_inc(v);
        lean_dec_ref(r);
        v
    }
}

entry!(MODULE, "Lean.Environment.getDeprecatedModuleByIdx?",
    fn l_Lean_Environment_getDeprecatedModuleByIdx_x3f(env: O, idx: O) -> O, owned [],
    get_deprecated_module_by_idx(env, idx));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_getDeprecatedModuleByIdx_x3f___boxed(
    env: O,
    idx: O,
) -> O {
    unsafe {
        let r = l_Lean_Environment_getDeprecatedModuleByIdx_x3f(env, idx);
        lean_dec(idx);
        lean_dec_ref(env);
        r
    }
}

/// `setState`'s update of the persistent extension state `{ importedEntries, state }`: the
/// state becomes `entry`. Both owned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_Environment_setDeprecatedModule___lam__0(entry: O, ps: O) -> O {
    unsafe {
        let (cell, [imported, _]) = take_some::<2>(ps, [true, false]);
        build(cell, 0, &[imported, entry])
    }
}

/// `env.setDeprecatedModule entry` (`deprecatedModuleExt.setState env entry`): both owned.
fn set_deprecated_module(entry: O, env: O) -> O {
    unsafe {
        let ext = l_Lean_deprecatedModuleExt;
        let to_env_ext = lean_ctor_get(ext, 0);
        let async_mode = lean_ctor_get(to_env_ext, 2);
        let log_writes =
            lean_ctor_get_uint8(to_env_ext, (size_of::<*const lean_object>() * 6) as u32);
        let f = slean_leanobj::compiled::closure(
            l_Lean_Environment_setDeprecatedModule___lam__0 as *const c_void,
            2,
            &[entry],
        );
        if log_writes == 0 {
            lean_inc_ref(to_env_ext);
            l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
                lean_box(0),
                to_env_ext,
                env,
                f,
                async_mode,
                lean_box(0),
                1,
            )
        } else {
            lean_inc_ref_n(to_env_ext, 2);
            let env2 = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(
                lean_box(0),
                to_env_ext,
                env,
            );
            lean_dec_ref(env);
            l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(
                lean_box(0),
                to_env_ext,
                env2,
                f,
                async_mode,
                lean_box(0),
                1,
            )
        }
    }
}

entry!(MODULE, "Lean.Environment.setDeprecatedModule",
    fn l_Lean_Environment_setDeprecatedModule(entry: O, env: O) -> O, owned [entry, env],
    shape: slean_leanobj::crosscheck::Shape::DiffFrom(env),
    set_deprecated_module(entry, env));

static IMPORT: StaticString<8> = slean_leanobj::static_string!("import ");
static NEWLINE: StaticString<2> = slean_leanobj::static_string!("\n");
slean_leanobj::static_name!(INIT = "Init");
static NL_QUOTE: StaticString<3> = slean_leanobj::static_string!("\n'");
static DEPRECATED: StaticString<55> =
    slean_leanobj::static_string!("' has been deprecated: please replace this import by\n\n");
static EMPTY_STRING: StaticString<1> = slean_leanobj::static_string!("");
static EMPTY_ARRAY: StaticArray<0> = StaticArray::new([]);

/// `acc ++ s!"import {imp.module}\n"` for `as[i:stop]` (borrowed); `acc` owned.
fn import_lines(as_: O, i: usize, stop: usize, mut acc: O) -> O {
    unsafe {
        for k in i..stop {
            let module = lean_ctor_get(lean_array_get_core(as_, k), 0);
            lean_inc(module);
            let s = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(module, 1);
            let line = lean_string_append(IMPORT.get(), s);
            lean_dec_ref(s);
            let line = lean_string_append(line, NEWLINE.get());
            acc = lean_string_append(acc, line);
            lean_dec_ref(line);
        }
        acc
    }
}

/// The imports of `as[i:stop]` (borrowed) other than `Init`, pushed onto `acc` (owned).
fn non_init_imports(as_: O, i: usize, stop: usize, mut acc: O) -> O {
    unsafe {
        for k in i..stop {
            let imp = lean_array_get_core(as_, k);
            if lean_name_eq(lean_ctor_get(imp, 0), INIT.get()) == 0 {
                lean_inc(imp);
                acc = lean_array_push(acc, imp);
            }
        }
        acc
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0(
    as_: O,
    i: usize,
    stop: usize,
    acc: O,
) -> O {
    import_lines(as_, i, stop, acc)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___boxed(
    as_: O,
    i: O,
    stop: O,
    acc: O,
) -> O {
    unsafe {
        let (i_, stop_) = (lean_unbox_usize(i), lean_unbox_usize(stop));
        lean_dec(i);
        lean_dec(stop);
        let r = import_lines(as_, i_, stop_, acc);
        lean_dec_ref(as_);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1(
    as_: O,
    i: usize,
    stop: usize,
    acc: O,
) -> O {
    non_init_imports(as_, i, stop, acc)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___boxed(
    as_: O,
    i: O,
    stop: O,
    acc: O,
) -> O {
    unsafe {
        let (i_, stop_) = (lean_unbox_usize(i), lean_unbox_usize(stop));
        lean_dec(i);
        lean_dec(stop);
        let r = non_init_imports(as_, i_, stop_, acc);
        lean_dec_ref(as_);
        r
    }
}

/// `formatDeprecatedModuleWarning env idx modName entry`: `env` and `idx` borrowed, `modName`
/// and `entry` owned.
fn format_deprecated_module_warning(env: O, idx: O, mod_name: O, entry: O) -> O {
    unsafe {
        let message = lean_ctor_get(entry, 0);
        lean_inc(message);
        lean_dec_ref(entry);
        let msg = if lean_obj_tag(message) == 0 {
            EMPTY_STRING.get()
        } else {
            let v = lean_ctor_get(message, 0);
            lean_inc(v);
            lean_dec_ref(message);
            v
        };
        // `env.header.moduleData[idx]!.imports.filter (·.module != `Init)`.
        let header = l_Lean_Environment_header(env);
        let module_data = lean_ctor_get(header, 7);
        lean_inc_ref(module_data);
        lean_dec_ref(header);
        let data = lean_array_get(l_Lean_instInhabitedModuleData_default, module_data, idx);
        lean_dec_ref(module_data);
        let imports = lean_ctor_get(data, 0);
        lean_inc_ref(imports);
        lean_dec(data);
        let n = lean_array_size(imports);
        let filtered = if n == 0 {
            lean_dec_ref(imports);
            EMPTY_ARRAY.get()
        } else {
            let r = non_init_imports(imports, 0, n, EMPTY_ARRAY.get());
            lean_dec_ref(imports);
            r
        };
        let m = lean_array_size(filtered);
        let lines = if m == 0 {
            lean_dec_ref(filtered);
            EMPTY_STRING.get()
        } else {
            let r = import_lines(filtered, 0, m, EMPTY_STRING.get());
            lean_dec_ref(filtered);
            r
        };
        let s = lean_string_append(msg, NL_QUOTE.get());
        let name = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(mod_name, 1);
        let s = lean_string_append(s, name);
        lean_dec_ref(name);
        let s = lean_string_append(s, DEPRECATED.get());
        let s = lean_string_append(s, lines);
        lean_dec_ref(lines);
        s
    }
}

entry!(MODULE, "Lean.formatDeprecatedModuleWarning",
    fn l_Lean_formatDeprecatedModuleWarning(env: O, idx: O, mod_name: O, entry: O) -> O, owned [mod_name, entry],
    format_deprecated_module_warning(env, idx, mod_name, entry));

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lean_formatDeprecatedModuleWarning___boxed(
    env: O,
    idx: O,
    mod_name: O,
    entry: O,
) -> O {
    unsafe {
        let r = l_Lean_formatDeprecatedModuleWarning(env, idx, mod_name, entry);
        lean_dec(idx);
        lean_dec_ref(env);
        r
    }
}

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lean_DeprecatedModule, meta_initialize_Lean_DeprecatedModule, initialize_Lean_DeprecatedModule;
    imports: [Lean_Compiler_ModPkgExt: runtime_initialize_Lean_Compiler_ModPkgExt, initialize_Lean_Compiler_ModPkgExt];
    globals: [l_Lean_linter_deprecated_module, l_Lean_deprecatedModuleExt];
    aliases: [l_Lean_instInhabitedDeprecatedModuleEntry_default, l_Lean_instInhabitedDeprecatedModuleEntry];
    runtime: |_| unsafe {
        type Init = unsafe extern "C" fn() -> O;
        let steps: [(Init, *mut O); 2] = [
            (
                l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_,
                &raw mut l_Lean_linter_deprecated_module,
            ),
            (
                l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_,
                &raw mut l_Lean_deprecatedModuleExt,
            ),
        ];
        for (init, global) in steps {
            let res = init();
            if lean_io_result_is_error(res) {
                return Some(res);
            }
            *global = lean_io_result_get_value(res);
            lean_mark_persistent(*global);
            lean_dec_ref(res);
        }
        None
    };
    meta: |_| None;
}

/// Every entry point, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    vec![
        &raw const l_Lean_instInhabitedDeprecatedModuleEntry_default as *const (),
        &raw const l_Lean_instInhabitedDeprecatedModuleEntry as *const (),
        l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0 as *const (),
        l_Lean_Option_register___at___00__private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4__spec__0___boxed as *const (),
        l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4_ as *const (),
        l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_2653774227____hygCtx___hyg_4____boxed as *const (),
        &raw const l_Lean_linter_deprecated_module as *const (),
        l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_ as *const (),
        l___private_Lean_DeprecatedModule_0__Lean_initFn___lam__0_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed as *const (),
        l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2_ as *const (),
        l___private_Lean_DeprecatedModule_0__Lean_initFn_00___x40_Lean_DeprecatedModule_3390955509____hygCtx___hyg_2____boxed as *const (),
        &raw const l_Lean_deprecatedModuleExt as *const (),
        l_Lean_Environment_getDeprecatedModuleByIdx_x3f as *const (),
        l_Lean_Environment_getDeprecatedModuleByIdx_x3f___boxed as *const (),
        l_Lean_Environment_setDeprecatedModule___lam__0 as *const (),
        l_Lean_Environment_setDeprecatedModule as *const (),
        l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0 as *const (),
        l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__0___boxed as *const (),
        l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1 as *const (),
        l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_formatDeprecatedModuleWarning_spec__1___boxed as *const (),
        l_Lean_formatDeprecatedModuleWarning as *const (),
        l_Lean_formatDeprecatedModuleWarning___boxed as *const (),
        runtime_initialize_Lean_DeprecatedModule as *const (),
        meta_initialize_Lean_DeprecatedModule as *const (),
        initialize_Lean_DeprecatedModule as *const (),
    ]
}
