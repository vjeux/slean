//! Startup code of `Lake.DSL.AttributesCore` (`src/lake/Lake/DSL/AttributesCore.lean`, Copyright
//! (c) 2021 Mac Malone, Apache 2.0): the `initFn`s of its eighteen `builtin_initialize`
//! declarations, each `registerOrderedTagAttribute name descr validate` with `ref := decl_name%`
//! (the module's compiled initializer stores each result in its `Lake.<x>Attr` global), and the
//! lambdas they register: the default `validate` (`fun _ => pure ()`), `getEnv`, and the four
//! validators (`default_script`, `default_target`, `test_driver`, `lint_driver`) with their tag
//! tests. Ported per Space slean/startup-code-recipe.md: the lambdas are passed as paps of their
//! `___boxed` symbols, and everything a registration keeps goes through `Shared`.

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::exception::Exception;
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use slean_lean::core::rt::core_m::CoreOps as _;

/// `Lake.<s>`: an attribute's `decl_name%`.
fn lake_name(s: &str) -> Name {
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lake")),
        LString::new(s),
    )
}

/// `registerOrderedTagAttribute name descr validate (ref := decl_name%)`.
fn register(name: &str, descr: &str, validate: Closure, decl: &str) -> Result<Obj, IoError> {
    crate::util::ordered_tag_attribute::register_ordered_tag_attribute(
        Shared::new(Name::str(Name::anonymous(), LString::new(name))).into_inner(),
        Shared::new(LString::new(descr)).into_inner(),
        Shared::new(validate.into_obj()).into_inner(),
        Shared::new(lake_name(decl)).into_inner(),
    )
}

/// An attribute registered with the default `validate`, `fun _ => pure ()`.
fn plain(name: &str, descr: &str, decl: &str) -> Result<Obj, IoError> {
    register(name, descr, default_validate_pap(), decl)
}

/// `getEnv`, as the validators receive it.
fn get_env_closure() -> Obj {
    get_env_pap().into_obj()
}

/// `packageAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.3272526623._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_package() -> Result<Obj, IoError> {
    plain(
        "package",
        "mark a definition as a Lake package configuration",
        "packageAttr",
    )
}

/// `packageDepAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.2767938986._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_package_dep() -> Result<Obj, IoError> {
    plain(
        "package_dep",
        "mark a definition as a Lake package dependency",
        "packageDepAttr",
    )
}

/// `postUpdateAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.1620868245._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_post_update() -> Result<Obj, IoError> {
    plain(
        "post_update",
        "mark a definition as a Lake package post-update hook",
        "postUpdateAttr",
    )
}

/// `cacheServiceAttr`'s `initFn` (v4.37).
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.4165920059._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_cache_service() -> Result<Obj, IoError> {
    plain(
        "cache_service",
        "mark a definition as a Lake cache service",
        "cacheServiceAttr",
    )
}

/// `scriptAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.3623187058._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_script() -> Result<Obj, IoError> {
    plain("script", "mark a definition as a Lake script", "scriptAttr")
}

/// `defaultScriptAttr`'s `initFn`: validated by [`validate_default_script`].
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.2501670873._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_default_script() -> Result<Obj, IoError> {
    register(
        "default_script",
        "mark a Lake script as the package's default",
        default_script_validate_pap(get_env_closure()),
        "defaultScriptAttr",
    )
}

/// `leanLibAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.1207319905._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_lean_lib() -> Result<Obj, IoError> {
    plain(
        "lean_lib",
        "mark a definition as a Lake Lean library target configuration",
        "leanLibAttr",
    )
}

/// `leanExeAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.3537518125._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_lean_exe() -> Result<Obj, IoError> {
    plain(
        "lean_exe",
        "mark a definition as a Lake Lean executable target configuration",
        "leanExeAttr",
    )
}

/// `externLibAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.914944953._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_extern_lib() -> Result<Obj, IoError> {
    plain(
        "extern_lib",
        "mark a definition as a Lake external library target",
        "externLibAttr",
    )
}

/// `inputFileAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.2342384104._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_input_file() -> Result<Obj, IoError> {
    plain(
        "input_file",
        "mark a definition as a Lake input file target",
        "inputFileAttr",
    )
}

/// `inputDirAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.2316908844._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_input_dir() -> Result<Obj, IoError> {
    plain(
        "input_dir",
        "mark a definition as a Lake input directory target",
        "inputDirAttr",
    )
}

/// `targetAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.2750287618._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_target() -> Result<Obj, IoError> {
    plain("target", "mark a definition as a Lake target", "targetAttr")
}

/// `defaultTargetAttr`'s `initFn`: validated by [`validate_default_target`].
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.736500823._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_default_target() -> Result<Obj, IoError> {
    register(
        "default_target",
        "mark a Lake target as the package's default",
        default_target_validate_pap(get_env_closure()),
        "defaultTargetAttr",
    )
}

/// `testDriverAttr`'s `initFn`: validated by [`validate_test_driver`].
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.3062214538._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_test_driver() -> Result<Obj, IoError> {
    register(
        "test_driver",
        "mark a Lake script, executable, or library as package's test driver",
        test_driver_validate_pap(get_env_closure()),
        "testDriverAttr",
    )
}

/// `lintDriverAttr`'s `initFn`: validated by [`validate_lint_driver`].
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.587736814._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_lint_driver() -> Result<Obj, IoError> {
    register(
        "lint_driver",
        "mark a Lake script or executable as package's linter",
        lint_driver_validate_pap(get_env_closure()),
        "lintDriverAttr",
    )
}

/// `moduleFacetAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.3793002438._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_module_facet() -> Result<Obj, IoError> {
    plain(
        "module_facet",
        "mark a definition as a Lake module facet",
        "moduleFacetAttr",
    )
}

/// `packageFacetAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.1817870049._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_package_facet() -> Result<Obj, IoError> {
    plain(
        "package_facet",
        "mark a definition as a Lake package facet",
        "packageFacetAttr",
    )
}

/// `libraryFacetAttr`'s `initFn`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._@.Lake.DSL.AttributesCore.1787873690._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_library_facet() -> Result<Obj, IoError> {
    plain(
        "library_facet",
        "mark a definition as a Lake library facet",
        "libraryFacetAttr",
    )
}

/// The default `validate`: `fun _ => pure ()`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_0._@.Lake.DSL.AttributesCore.3272526623._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn default_validate(_m: &mut CoreM<'_>, _name: &Obj) -> Result<Obj, Exception> {
    Ok(Obj::boxed(0))
}

/// `getEnv`, the action the validators map over.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_0._@.Lake.DSL.AttributesCore.2501670873._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn get_env_action(m: &mut CoreM<'_>) -> Result<Obj, Exception> {
    Ok(m.env().into_obj())
}

/// Whether `attr` (a `Lake.<x>Attr` global) tags `name` in `env`.
fn tagged(attr: &Obj, env: &Obj, name: &Obj) -> bool {
    crate::util::ordered_tag_attribute::has_tag(
        attr,
        Value::from_obj(env.clone()),
        Name::cast_ref(name),
    )
}

/// `scriptAttr.hasTag env name` (a `Bool`, as the compiled lambda returns it).
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_1._@.Lake.DSL.AttributesCore.2501670873._hygCtx._hyg.2",
    boxed
)]
pub fn is_script(name: &Obj, env: Obj) -> u8 {
    tagged(SCRIPT_ATTR.get(), &env, name) as u8
}

/// `targetAttr.hasTag env name`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_1._@.Lake.DSL.AttributesCore.736500823._hygCtx._hyg.2",
    boxed
)]
pub fn is_target(name: &Obj, env: Obj) -> u8 {
    tagged(TARGET_ATTR.get(), &env, name) as u8
}

/// `scriptAttr.hasTag env name || leanExeAttr.hasTag env name || leanLibAttr.hasTag env name`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_1._@.Lake.DSL.AttributesCore.3062214538._hygCtx._hyg.2",
    boxed
)]
pub fn is_test_driver_target(name: &Obj, env: Obj) -> u8 {
    (tagged(SCRIPT_ATTR.get(), &env, name)
        || tagged(LEAN_EXE_ATTR.get(), &env, name)
        || tagged(LEAN_LIB_ATTR.get(), &env, name)) as u8
}

/// `scriptAttr.hasTag env name || leanExeAttr.hasTag env name`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_1._@.Lake.DSL.AttributesCore.587736814._hygCtx._hyg.2",
    boxed
)]
pub fn is_lint_driver_target(name: &Obj, env: Obj) -> u8 {
    (tagged(SCRIPT_ATTR.get(), &env, name) || tagged(LEAN_EXE_ATTR.get(), &env, name)) as u8
}

/// `unless (← getEnv <&> valid) do throwError msg`.
fn validate(
    m: &mut CoreM<'_>,
    name: &Obj,
    valid: fn(&Obj, Obj) -> u8,
    msg: &str,
) -> Result<Obj, Exception> {
    let env = m.env().into_obj();
    if valid(name, env) != 0 {
        return Ok(Obj::boxed(0));
    }
    slean_lean::core::rt::monad_env::throw_error(m, slean_lean::core::rt::message::of_text(msg))
}

/// `default_script`'s `validate`: only on a `script`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_2._@.Lake.DSL.AttributesCore.2501670873._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn validate_default_script(
    m: &mut CoreM<'_>,
    _get_env: Obj,
    name: Obj,
) -> Result<Obj, Exception> {
    validate(
        m,
        &name,
        is_script,
        "attribute `default_script` can only be used on a `script`",
    )
}

/// `default_target`'s `validate`: only on a target.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_0._@.Lake.DSL.AttributesCore.736500823._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn validate_default_target(
    m: &mut CoreM<'_>,
    _get_env: Obj,
    name: Obj,
) -> Result<Obj, Exception> {
    validate(
        m,
        &name,
        is_target,
        "attribute `default_target` can only be used on a target (e.g., `lean_lib`, `lean_exe`)",
    )
}

/// `test_driver`'s `validate`: only on a `script`, `lean_exe` or `lean_lib`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_0._@.Lake.DSL.AttributesCore.3062214538._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn validate_test_driver(m: &mut CoreM<'_>, _get_env: Obj, name: Obj) -> Result<Obj, Exception> {
    validate(
        m,
        &name,
        is_test_driver_target,
        "attribute `test_driver` can only be used on a `script`, `lean_exe`, or `lean_lib`",
    )
}

/// `lint_driver`'s `validate`: only on a `script` or `lean_exe`.
#[lean_obj::lean_export(
    "_private.Lake.DSL.AttributesCore.0.Lake.initFn._lam_0._@.Lake.DSL.AttributesCore.587736814._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn validate_lint_driver(m: &mut CoreM<'_>, _get_env: Obj, name: Obj) -> Result<Obj, Exception> {
    validate(
        m,
        &name,
        is_lint_driver_target,
        "attribute `lint_driver` can only be used on a `script` or `lean_exe`",
    )
}

lean_obj::global! {
    pub static SCRIPT_ATTR: Obj = "l_Lake_scriptAttr";
    pub static TARGET_ATTR: Obj = "l_Lake_targetAttr";
    pub static LEAN_EXE_ATTR: Obj = "l_Lake_leanExeAttr";
    pub static LEAN_LIB_ATTR: Obj = "l_Lake_leanLibAttr";
}

lean_obj::import! {
    pap fn default_validate_pap() -> Closure = "l___private_Lake_DSL_AttributesCore_0__Lake_initFn___lam__0_00___x40_Lake_DSL_AttributesCore_3272526623____hygCtx___hyg_2____boxed" / 4;
    pap fn get_env_pap() -> Closure = "l___private_Lake_DSL_AttributesCore_0__Lake_initFn___lam__0_00___x40_Lake_DSL_AttributesCore_2501670873____hygCtx___hyg_2____boxed" / 3;
    pap fn default_script_validate_pap(get_env: Obj) -> Closure = "l___private_Lake_DSL_AttributesCore_0__Lake_initFn___lam__2_00___x40_Lake_DSL_AttributesCore_2501670873____hygCtx___hyg_2____boxed" / 5;
    pap fn default_target_validate_pap(get_env: Obj) -> Closure = "l___private_Lake_DSL_AttributesCore_0__Lake_initFn___lam__0_00___x40_Lake_DSL_AttributesCore_736500823____hygCtx___hyg_2____boxed" / 5;
    pap fn test_driver_validate_pap(get_env: Obj) -> Closure = "l___private_Lake_DSL_AttributesCore_0__Lake_initFn___lam__0_00___x40_Lake_DSL_AttributesCore_3062214538____hygCtx___hyg_2____boxed" / 5;
    pap fn lint_driver_validate_pap(get_env: Obj) -> Closure = "l___private_Lake_DSL_AttributesCore_0__Lake_initFn___lam__0_00___x40_Lake_DSL_AttributesCore_587736814____hygCtx___hyg_2____boxed" / 5;
}
