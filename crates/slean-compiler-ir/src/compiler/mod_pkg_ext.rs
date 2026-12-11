//! Port of `Lean.Compiler.ModPkgExt` (`src/Lean/Compiler/ModPkgExt.lean`): the package of each
//! module, and the symbol stem of a compiled constant. The monad-generic extension
//! (`registerModuleEnvExtension`, `ModuleEnvExtension.getStateByIdx?`), the extension's
//! registration and `Environment.setModulePackage` stay Lean's.

use lean_calls::lean::compiler::mod_pkg_ext::MOD_PKG_EXT;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, OLeanLevel, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi};

type Ext = PersistentEnvExtension<Obj, Obj, Obj>;

fn ext() -> &'static Ext {
    Ext::cast_ref(MOD_PKG_EXT.get())
}

/// `Option PkgId`'s `Inhabited` default, `none`.
fn none_inhabited() -> Inhabited<Obj> {
    Inhabited::mk(LOption::<LString>::none().into_obj())
}

/// `Lean.Environment.getModulePackageByIdx?`: `modPkgExt.getStateByIdx? env idx |>.join`.
pub fn environment_get_module_package_by_idx_q(
    env: &LeanEnvironment,
    idx: &Nat,
) -> LOption<LString> {
    let es = slean_env::environment::get_module_entries(
        none_inhabited(),
        ext(),
        env,
        idx,
        OLeanLevel::Exported,
    );
    match es.get(0) {
        Some(s) => LOption::<LString>::cast_ref(s).clone(),
        None => LOption::none(),
    }
}

/// `Lean.Environment.getModulePackage?`: `modPkgExt.getState env`.
pub fn environment_get_module_package_q(env: LeanEnvironment) -> LOption<LString> {
    let e = ext();
    let mode = e.to_env_extension().async_mode().clone();
    let s = slean_env::environment::persistent_get_state(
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
    let pkg_q = match slean_env::environment::get_module_idx_for_q(env, decl_name).get() {
        Some(idx) => environment_get_module_package_by_idx_q(env, idx),
        None => environment_get_module_package_q(env.clone()),
    };
    crate::compiler::name_mangling::name_mangle_str(
        decl_name,
        &crate::compiler::name_mangling::package_symbol_prefix(&pkg_q),
    )
}

/// `Lean.getSymbolStem`: the base of the native symbol of `declName` (`l_` or its package's
/// `lp_<pkg>_` prefix and the mangled name).
pub fn get_symbol_stem(env: LeanEnvironment, decl_name: Name) -> LString {
    LString::new(&symbol_stem(&env, &decl_name))
}
