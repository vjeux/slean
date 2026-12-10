//! Port of Lean v4.36.0's `src/Lean/Linter/EnvLinter/Frontend.lean` (Copyright Lean FRO,
//! Apache 2.0) on lean-obj's safe API: which declarations an environment linter runs on.

#![forbid(unsafe_code)]

use lean_containers::PersistentHashMapExt;
use lean_containers::hash_map::HashMapExt;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::s_map::SMapApi as _;
use lean_types::lean::declaration::ConstantInfo;
use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironment};
use lean_types::lean::exception::Exception;
use lean_types::lean::linter::env_linter::basic::{NamedEnvLinter, NamedEnvLinterApi as _};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

/// `isLinterEnabledFor env linter decl`: the linter's snapshot entry for `decl`, `false` if none.
pub fn is_linter_enabled_for(env: LeanEnvironment, linter: &NamedEnvLinter, decl: Name) -> bool {
    lean_calls::lean::linter::init::get_env_linter_snapshot_entry_q(env, decl, linter.opt_name())
        .get()
        .map(|b| b.get())
        .unwrap_or(false)
}

fn env(m: &mut CoreM<'_>) -> LeanEnvironment {
    m.with_state(|s| s.env().clone())
}

/// The declarations of the current module, in `map₂`'s fold order.
fn decls_in_curr_module(env: &LeanEnvironment) -> Vec<Name> {
    let consts = lean_calls::lean::environment::constants(env.clone());
    let map2 = PersistentHashMap::<Name, ConstantInfo>::from_obj(consts.map2().clone());
    map2.foldl(Vec::new(), |mut r, k, _| {
        r.push(k.clone());
        r
    })
}

/// `getDeclsInCurrModule`.
pub fn get_decls_in_curr_module(m: &mut CoreM<'_>) -> Vec<Name> {
    decls_in_curr_module(&env(m))
}

/// `getAllDecls`: the current module's declarations, then the imported ones in `map₁`'s order.
pub fn get_all_decls(m: &mut CoreM<'_>) -> Vec<Name> {
    let env = env(m);
    let init = decls_in_curr_module(&env);
    let consts = lean_calls::lean::environment::constants(env);
    consts.map1().fold(init, |mut r, k, _| {
        r.push(k.clone());
        r
    })
}

/// `getDeclsInPackage pkg`: the current module's declarations, then the imported ones from
/// modules under `pkg`.
pub fn get_decls_in_package(m: &mut CoreM<'_>, pkg: &Name) -> Vec<Name> {
    let env = env(m);
    let init = decls_in_curr_module(&env);
    let header = lean_calls::lean::environment::header(&env);
    let modules: Vec<bool> = header
        .module_names()
        .iter()
        .map(|n| lean_calls::lean::data::name::is_prefix_of(pkg, n))
        .collect();
    let c2m = lean_calls::lean::environment::const2_mod_idx(env.clone());
    let consts = lean_calls::lean::environment::constants(env);
    consts.map1().fold(init, |mut decls, k, _| {
        // `modules[env.const2ModIdx[declName]?.get!]!`.
        let idx = c2m.get(k).cloned().unwrap_or_else(|| Nat::small(0));
        let inside = idx
            .to_u64()
            .and_then(|i| modules.get(i as usize).copied())
            .unwrap_or(false);
        if inside {
            decls.push(k.clone());
        }
        decls
    })
}

/// Port entries of `Lean.Linter.EnvLinter.Frontend`.
pub mod entries {
    use super::*;

    /// `isLinterEnabledFor`.
    pub fn is_linter_enabled_for(
        env: LeanEnvironment,
        linter: &NamedEnvLinter,
        decl: Name,
    ) -> bool {
        super::is_linter_enabled_for(env, linter, decl)
    }
    /// `getDeclsInCurrModule`.
    pub fn get_decls_in_curr_module(m: &mut CoreM<'_>) -> Result<LArray<Name>, Exception> {
        Ok(LArray::from_vec(super::get_decls_in_curr_module(m)))
    }
    /// `getAllDecls`.
    pub fn get_all_decls(m: &mut CoreM<'_>) -> Result<LArray<Name>, Exception> {
        Ok(LArray::from_vec(super::get_all_decls(m)))
    }
    /// `getDeclsInPackage`.
    pub fn get_decls_in_package(m: &mut CoreM<'_>, pkg: &Name) -> Result<LArray<Name>, Exception> {
        Ok(LArray::from_vec(super::get_decls_in_package(m, pkg)))
    }
}
