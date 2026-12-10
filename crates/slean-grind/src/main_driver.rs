//! Port of Lean v4.36.0's `Lean.Meta.Tactic.Grind.Main` (Lean/Meta/Tactic/Grind/Main.lean), the
//! `grind` driver: its extension states and parameters.
//!
//! Not ported yet (the compiled originals run): `mkMethods`, `GrindM.run`/`runAtGoal`,
//! `mkGoalCore`, `mkResult`, `checkUnusedActivations`, `traceEMatchDiagsCompact` and `main`.

use lean_containers::persistent_array::PersistentArrayExt as _;
use lean_obj::{LArray, Obj};
use lean_types::OptionApi as _;
use lean_types::init::grind::config::Config;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::grind::extension::{ExtensionState, ExtensionStateApi as _};
use lean_types::lean::meta::tactic::grind::main::{Params, ParamsApi as _};
use lean_types::monad::MetaM;
use slean_core::rt::core_m::CoreOps as _;

type Res<T> = Result<T, Exception>;

/// `ext.getState env` for one of the `grind` attributes' extensions.
pub(crate) fn ext_state(
    ext: &Obj,
    env: lean_types::lean::environment::LeanEnvironment,
) -> ExtensionState {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_types::lean::meta::tactic::grind::extension::Entry,
        lean_types::lean::meta::tactic::grind::extension::Entry,
        ExtensionState,
    >::from_obj(ext.clone());
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    lean_calls::lean::scoped_env_extension::get_state(
        lean_calls::lean::meta::tactic::grind::extension::INST_INHABITED_EXTENSION_STATE.get(),
        &ext,
        env,
        &async_mode,
        false,
    )
}

/// `getDefaultExtensionState`: the default `[grind]` attribute's state.
pub fn get_default_extension_state(m: &mut MetaM<'_>) -> Res<ExtensionState> {
    Ok(ext_state(
        lean_calls::lean::meta::tactic::grind::attr::GRIND_EXT.get(),
        m.inner().env(),
    ))
}

/// `getOnlyExtensionState`: the default state's cases types, `funCC` and extensionality
/// theorems, without E-matching or injectivity theorems (`grind only`).
pub fn get_only_extension_state(m: &mut MetaM<'_>) -> Res<ExtensionState> {
    let s = get_default_extension_state(m)?;
    Ok(ExtensionState::mk(
        s.cases_types().clone(),
        s.ext_thms().clone(),
        s.fun_cc().clone(),
        lean_types::lean::meta::tactic::grind::theorems::Theorems::from_obj(
            crate::theorems::mk_empty().into_obj(),
        ),
        lean_types::lean::meta::tactic::grind::theorems::Theorems::from_obj(
            crate::theorems::mk_empty().into_obj(),
        ),
    ))
}

/// `getLiaExtensions`: the `grind only` state and the `[lia]` attribute's.
pub fn get_lia_extensions(m: &mut MetaM<'_>) -> Res<LArray<ExtensionState>> {
    let only = get_only_extension_state(m)?;
    let lia = ext_state(
        lean_calls::lean::meta::tactic::grind::attr::LIA_EXT.get(),
        m.inner().env(),
    );
    Ok(LArray::from_vec(vec![only, lia]))
}

/// `mkParams config extensions`.
pub fn mk_params(
    m: &mut MetaM<'_>,
    config: &Config,
    extensions: LArray<ExtensionState>,
) -> Res<Params> {
    let norm = lean_calls::lean::meta::tactic::grind::simp_util::get_simp_context(m, config)?;
    let norm_procs = lean_calls::lean::meta::tactic::grind::simp_util::get_simprocs(m)?;
    let sym_prios =
        lean_calls::lean::meta::tactic::grind::e_match_theorem::get_global_symbol_priorities(
            m.inner_mut(),
        )?;
    let empty = || PersistentArray::<Obj>::empty().into_obj();
    Ok(Params::mk(
        config.clone(),
        extensions,
        empty(),
        empty(),
        empty(),
        sym_prios,
        norm,
        norm_procs,
        lean_types::Option::none(),
    ))
}

/// `mkDefaultParams config`.
pub fn mk_default_params(m: &mut MetaM<'_>, config: &Config) -> Res<Params> {
    let s = get_default_extension_state(m)?;
    mk_params(m, config, LArray::from_vec(vec![s]))
}

/// `mkOnlyParams config`.
pub fn mk_only_params(m: &mut MetaM<'_>, config: &Config) -> Res<Params> {
    let s = get_only_extension_state(m)?;
    mk_params(m, config, LArray::from_vec(vec![s]))
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn get_default_extension_state(m: &mut MetaM<'_>) -> Res<ExtensionState> {
        super::get_default_extension_state(m)
    }

    pub fn get_only_extension_state(m: &mut MetaM<'_>) -> Res<ExtensionState> {
        super::get_only_extension_state(m)
    }

    pub fn get_lia_extensions(m: &mut MetaM<'_>) -> Res<LArray<ExtensionState>> {
        super::get_lia_extensions(m)
    }

    pub fn mk_params(
        m: &mut MetaM<'_>,
        config: Config,
        extensions: LArray<ExtensionState>,
    ) -> Res<Params> {
        super::mk_params(m, &config, extensions)
    }

    pub fn mk_default_params(m: &mut MetaM<'_>, config: Config) -> Res<Params> {
        super::mk_default_params(m, &config)
    }

    pub fn mk_only_params(m: &mut MetaM<'_>, config: Config) -> Res<Params> {
        super::mk_only_params(m, &config)
    }
}
