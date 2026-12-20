//! Port of `Lean.Compiler.ModPkgExt` (`src/Lean/Compiler/ModPkgExt.lean`): the package of each
//! module, and the symbol stem of a compiled constant, with the per-module extension
//! (`registerModuleEnvExtension`, `ModuleEnvExtension.getStateByIdx?`) and its registration.

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, OLeanLevel, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

type Ext = PersistentEnvExtension<Obj, Obj, Obj>;

fn ext() -> &'static Ext {
    Ext::cast_ref(crate::lean_globals::lean::compiler::mod_pkg_ext::MOD_PKG_EXT.get())
}

/// `Option PkgId`'s `Inhabited` default, `none`.
fn none_inhabited() -> Inhabited<Obj> {
    Inhabited::mk(LOption::<LString>::none().into_obj())
}

/// `Lean.ModuleEnvExtension.getStateByIdx? ext env idx`: `(ext.getModuleEntries env idx)[0]?`, the
/// one value module `idx` stored.
#[lean_obj::lean_export("Lean.ModuleEnvExtension.getStateByIdx?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed), red_arg_boxed)]
pub fn module_env_extension_get_state_by_idx_q(
    inst: Inhabited<Obj>,
    ext: &Obj,
    env: &LeanEnvironment,
    idx: &Nat,
) -> LOption<Obj> {
    let es = crate::env::environment::get_module_entries(
        inst,
        Ext::cast_ref(ext),
        env,
        idx,
        OLeanLevel::Exported,
    );
    match es.get(0) {
        Some(s) => LOption::some(s.clone()),
        None => LOption::none(),
    }
}
/// `Lean.Environment.getModulePackageByIdx?`: `modPkgExt.getStateByIdx? env idx |>.join`.
#[lean_obj::lean_export("Lean.Environment.getModulePackageByIdx?", boxed)]
pub fn environment_get_module_package_by_idx_q(
    env: &LeanEnvironment,
    idx: &Nat,
) -> LOption<LString> {
    match module_env_extension_get_state_by_idx_q(none_inhabited(), ext().as_obj(), env, idx).get()
    {
        Some(s) => LOption::<LString>::cast_ref(s).clone(),
        None => LOption::none(),
    }
}

/// `Lean.Environment.getModulePackage?`: `modPkgExt.getState env`.
#[lean_obj::lean_export("Lean.Environment.getModulePackage?")]
pub fn environment_get_module_package_q(env: LeanEnvironment) -> LOption<LString> {
    let e = ext();
    let mode = e.to_env_extension().async_mode().clone();
    let s = crate::env::environment::persistent_get_state(
        none_inhabited(),
        e,
        env,
        &mode,
        Name::anonymous(),
        false,
    );
    LOption::from_obj(s)
}

/// `Lean.getSymbolStem` on a borrowed environment, as a Rust string.
pub fn symbol_stem(env: &LeanEnvironment, decl_name: &Name) -> String {
    let pkg_q = match crate::env::environment::get_module_idx_for_q(env, decl_name).get() {
        Some(idx) => environment_get_module_package_by_idx_q(env, idx),
        None => environment_get_module_package_q(env.clone()),
    };
    crate::compiler_ir::compiler::name_mangling::name_mangle_str(
        decl_name,
        &crate::compiler_ir::compiler::name_mangling::package_symbol_prefix(&pkg_q),
    )
}

/// `Lean.getSymbolStem`: the base of the native symbol of `declName` (`l_` or its package's
/// `lp_<pkg>_` prefix and the mangled name).
pub fn get_symbol_stem(env: LeanEnvironment, decl_name: Name) -> LString {
    LString::new(&symbol_stem(&env, &decl_name))
}

/// Exported `Lean.getSymbolStem` (v4.38: `l_Lean_getSymbolStem`, borrowed `declName`, `modIdx?`).
#[lean_obj::lean_export("Lean.getSymbolStem", symbol = "l_Lean_getSymbolStem", boxed)]
pub fn get_symbol_stem_export(
    env: LeanEnvironment,
    decl_name: &Name,
    _mod_idx_q: &lean_types::Option<lean_obj::Nat>,
) -> LString {
    LString::new(&symbol_stem(&env, decl_name))
}

// Startup code: `registerModuleEnvExtension` and the module's `initialize` block.

/// `registerModuleEnvExtension mkInitial name` (its `_redArg`, as compiled callers call it: the
/// `Inhabited σ` instance is unused): a persistent extension storing one value per module,
/// `addImportedFn := fun _ _ => mkInitial`, `addEntryFn := fun s _ => s`, `exportEntriesFn := fun s
/// => #[s]`, the other fields defaulted.
pub fn register_module_env_extension_red_arg(
    mk_initial: Obj,
    name: Name,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        name,
        mk_initial.clone(),
        module_ext_add_imported(mk_initial).into_obj(),
        module_ext_add_entry().into_obj(),
        module_ext_export_entries_ex().into_obj(),
        module_ext_stats().into_obj(),
        AsyncMode::main_only(),
        LOption::none(),
        false,
        false,
    );
    let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(
        core,
        module_ext_export_entries().into_obj(),
    );
    register_persistent_env_extension_red_arg(crate::compiler_ir::shared(descr).into_obj())
}

/// `registerModuleEnvExtension`'s `addImportedFn := fun _ _ => mkInitial`: `mkInitial` run (an
/// `IO` action applied to the world).
#[lean_obj::lean_export("Lean.registerModuleEnvExtension._redArg._lam_0", world, boxed)]
pub fn register_module_env_extension_lam_0(mk_initial: Obj, _env: &Obj, _entries: &Obj) -> Obj {
    lean_obj::closure::Closure::from_obj(mk_initial).apply1(Obj::boxed(0))
}

/// `registerModuleEnvExtension`'s `addEntryFn := fun s _ => s`.
#[lean_obj::lean_export("Lean.registerModuleEnvExtension._redArg._lam_1", boxed)]
pub fn register_module_env_extension_lam_1(s: &Obj, _entry: &Obj) -> Obj {
    s.clone()
}

/// `registerModuleEnvExtension`'s `exportEntriesFnEx`, the default from `exportEntriesFn := fun s =>
/// #[s]`: the same entries at every level.
#[lean_obj::lean_export("Lean.registerModuleEnvExtension._redArg._lam_2", boxed)]
pub fn register_module_env_extension_lam_2(_env: &Obj, s: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let a = lean_obj::LArray::<Obj>::from_vec(vec![s]);
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(a.clone(), a.clone(), a).into_obj()
}

/// `registerModuleEnvExtension`'s `statsFn`, the default `fun _ => .nil`.
#[lean_obj::lean_export("Lean.registerModuleEnvExtension._redArg._lam_3", boxed)]
pub fn register_module_env_extension_lam_3(_s: &Obj) -> Obj {
    Obj::boxed(0)
}

/// `registerModuleEnvExtension`'s `exportEntriesFn := fun s => #[s]`.
#[lean_obj::lean_export("Lean.registerModuleEnvExtension._redArg._lam_4")]
pub fn register_module_env_extension_lam_4(s: Obj) -> Obj {
    lean_obj::LArray::<Obj>::from_vec(vec![s]).into_obj()
}

/// The private name `_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt`.
fn mod_pkg_ext_name() -> Name {
    use lean_types::init::prelude::NameApi as _;
    let n = crate::core::rt::names::name(&["_private", "Lean", "Compiler", "ModPkgExt"]);
    let n = Name::num(n, Nat::from_u64(0));
    let n = Name::str(n, LString::new("Lean"));
    Name::str(n, LString::new("modPkgExt"))
}

/// `initialize modPkgExt : ModuleEnvExtension (Option PkgId) ← registerModuleEnvExtension (pure
/// none)` (`name := decl_name%`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ModPkgExt.0.Lean.initFn._@.Lean.Compiler.ModPkgExt.2096304058._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn() -> Result<Obj, lean_types::init::system::io_error::Error> {
    register_module_env_extension_red_arg(
        crate::compiler_ir::shared(
            mod_pkg_ext_mk_initial(LOption::<LString>::none().into_obj()).into_obj(),
        ),
        crate::compiler_ir::shared(mod_pkg_ext_name()),
    )
}

/// `initFn`'s `pure none`, the value passed in.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.ModPkgExt.0.Lean.initFn._lam_0._@.Lean.Compiler.ModPkgExt.2096304058._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_lam_0(v: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(v))
}

/// `registerModuleEnvExtension`'s `name := by exact decl_name%`: the auto-parameter's tactic
/// block, a compiled constant (own constant, spec 002 FR16).
#[lean_obj::lean_export(
    "Lean.registerModuleEnvExtension._auto_1",
    module = "Lean.Compiler.ModPkgExt"
)]
pub fn register_module_env_extension_auto_1() -> lean_types::init::prelude::Syntax {
    crate::compiler_ir::decl_name_auto_param()
}

lean_obj::import! {
    fn register_persistent_env_extension_red_arg(descr: Obj) -> Result<Obj, lean_types::init::system::io_error::Error> =
        "l_Lean_registerPersistentEnvExtensionUnsafe___redArg"(descr);
    pap fn module_ext_add_imported(mk_initial: Obj) -> lean_obj::closure::Closure = "l_Lean_registerModuleEnvExtension___redArg___lam__0___boxed" / 4;
    pap fn module_ext_add_entry() -> lean_obj::closure::Closure = "l_Lean_registerModuleEnvExtension___redArg___lam__1___boxed" / 2;
    pap fn module_ext_export_entries_ex() -> lean_obj::closure::Closure = "l_Lean_registerModuleEnvExtension___redArg___lam__2___boxed" / 2;
    pap fn module_ext_stats() -> lean_obj::closure::Closure = "l_Lean_registerModuleEnvExtension___redArg___lam__3___boxed" / 1;
    pap fn module_ext_export_entries() -> lean_obj::closure::Closure = "l_Lean_registerModuleEnvExtension___redArg___lam__4" / 1;
    pap fn mod_pkg_ext_mk_initial(v: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_ModPkgExt_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ModPkgExt_2096304058____hygCtx___hyg_2____boxed" / 2;
}

/// [`register_module_env_extension_red_arg`] at the untyped `IO` ABI of its export (`EST.Out`).
#[lean_obj::lean_export("Lean.registerModuleEnvExtension._redArg", world, boxed)]
pub fn register_module_env_extension_red_arg_entry(mk_initial: Obj, name: Obj) -> Obj {
    lean_obj::closure::est_out(
        register_module_env_extension_red_arg(mk_initial, Name::from_obj(name))
            .map_err(Value::into_obj),
    )
}

/// `registerModuleEnvExtension mkInitial name`: its `_redArg` (the `Inhabited σ` instance is
/// unused).
#[lean_obj::lean_export("Lean.registerModuleEnvExtension", erased = [0], io, boxed)]
pub fn register_module_env_extension(
    _inst: &lean_types::init::prelude::Inhabited<Obj>,
    mk_initial: Obj,
    name: Name,
) -> Result<Obj, lean_types::init::system::io_error::Error> {
    register_module_env_extension_red_arg(mk_initial, name).map(Value::into_obj)
}

/// `Lean.Environment.setModulePackage pkg? env`: `modPkgExt.setState env pkg?` (its write log the
/// default, `.missing`).
#[lean_obj::lean_export("Lean.Environment.setModulePackage")]
pub fn environment_set_module_package(
    pkg_q: LOption<LString>,
    env: LeanEnvironment,
) -> LeanEnvironment {
    crate::env::environment::persistent_set_state(
        ext().clone(),
        env,
        pkg_q.into_obj(),
        lean_types::lean::environment::WriteLog::missing(),
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "mod_pkg_ext/derived.rs"]
pub mod derived;
