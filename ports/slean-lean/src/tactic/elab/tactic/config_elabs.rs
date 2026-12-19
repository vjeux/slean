//! The `declare_config_elab` elaborators of Lean v4.36.0's `src/Lean/Elab/Tactic/Rewrite.lean`,
//! `Lets.lean`, `LibrarySearch.lean` and `Omega/Frontend.lean` (Copyright (c) Microsoft
//! Corporation and Lean FRO, LLC, Apache 2.0), through the shared configuration elaborator
//! (`crate::elab::config_eval::engine`, spec 002 FR20).

use crate::tactic::runtime::TacticResult;
use lean_obj::Value;
use lean_types::derive_config::LeanConfigTy;
use lean_types::init::prelude::Syntax;
use lean_types::monad::TacticM;

/// `declare_config_elab elab T` (no `where` clause): `elab cfg init logExceptions` elaborates the
/// configuration syntax over `init`, logging its exceptions when `logExceptions && recover`.
/// Shared by every crate's `declare_config_elab` ports (FR15).
pub fn config_elab<T: LeanConfigTy + Value>(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: T,
    log: bool,
) -> TacticResult<T> {
    use crate::tactic::runtime::TacticOps as _;
    let log = log && t.recover();
    let c = t.inner_mut().inner_mut().inner_mut();
    crate::elab::config_eval::engine::elab_config(
        c,
        &<T as LeanConfigTy>::TY,
        &crate::elab::config_eval::engine::View::default(),
        cfg,
        init.into_obj(),
        log,
    )
    .map(T::from_obj)
}

/// `elabRewriteConfig` (`declare_config_elab elabRewriteConfig Rewrite.Config`).
#[lean_obj::lean_export("Lean.Elab.Tactic.elabRewriteConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_rewrite_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: lean_types::init::meta::defs::Config,
    log: bool,
) -> TacticResult<lean_types::init::meta::defs::Config> {
    config_elab(t, cfg, init, log)
}

/// `elabLiftLetsConfig` (`declare_config_elab elabLiftLetsConfig LiftLetsConfig`).
#[lean_obj::lean_export("Lean.Elab.Tactic.elabLiftLetsConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_lift_lets_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: lean_types::init::meta_types::LiftLetsConfig,
    log: bool,
) -> TacticResult<lean_types::init::meta_types::LiftLetsConfig> {
    config_elab(t, cfg, init, log)
}

/// `elabLibrarySearchConfig` (`declare_config_elab elabLibrarySearchConfig
/// Parser.Tactic.LibrarySearchConfig`).
#[lean_obj::lean_export("Lean.Elab.LibrarySearch.elabLibrarySearchConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_library_search_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: lean_types::init::tactics::LibrarySearchConfig,
    log: bool,
) -> TacticResult<lean_types::init::tactics::LibrarySearchConfig> {
    config_elab(t, cfg, init, log)
}

/// `elabOmegaConfig` (`declare_config_elab elabOmegaConfig Lean.Meta.Omega.OmegaConfig`).
#[lean_obj::lean_export("Lean.Elab.Tactic.Omega.elabOmegaConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_omega_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: lean_types::init::meta::defs::OmegaConfig,
    log: bool,
) -> TacticResult<lean_types::init::meta::defs::OmegaConfig> {
    config_elab(t, cfg, init, log)
}

/// `elabExtractLetsConfig` (`declare_config_elab elabExtractLetsConfig ExtractLetsConfig`,
/// Lets.lean).
#[lean_obj::lean_export("Lean.Elab.Tactic.elabExtractLetsConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_extract_lets_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: lean_types::init::meta_types::ExtractLetsConfig,
    log: bool,
) -> TacticResult<lean_types::init::meta_types::ExtractLetsConfig> {
    config_elab(t, cfg, init, log)
}

/// `elabNormCastConfig` (`declare_config_elab elabNormCastConfig NormCastConfig`,
/// NormCast.lean).
#[lean_obj::lean_export("Lean.Elab.Tactic.NormCast.elabNormCastConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_norm_cast_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: lean_types::init::meta_types::NormCastConfig,
    log: bool,
) -> TacticResult<lean_types::init::meta_types::NormCastConfig> {
    config_elab(t, cfg, init, log)
}

/// Entries for the generated exports (`ports.txt`).
/// `elabConstructorConfig` (`declare_config_elab elabConstructorConfig
/// Parser.Tactic.ConstructorConfig`, src/Lean/Elab/Tactic/ElabTerm.lean): the configuration is a
/// one-`Bool` structure (its object the boxed `first`), elaborated through lean-types'
/// `ConstructorConfigCfg` descriptor.
#[lean_obj::lean_export("Lean.Elab.Tactic.elabConstructorConfig", boxed, red_arg(x0, x1, x2, x3 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn elab_constructor_config(
    t: &mut TacticM<'_>,
    cfg: Syntax,
    init: bool,
    log: bool,
) -> TacticResult<bool> {
    // `Parser.Tactic.ConstructorConfig` is v4.35+ (evalConstructor is held on v4.33/v4.34, spec 036).
    {
        let init = lean_types::init::tactics::ConstructorConfigCfg::from_obj(lean_obj::Obj::boxed(
            init as usize,
        ));
        let r = config_elab(t, cfg, init, log)?;
        Ok(r.into_obj().unbox() == Some(1))
    }
}

pub mod exports {
    pub use super::{
        elab_constructor_config, elab_extract_lets_config, elab_library_search_config,
        elab_lift_lets_config, elab_norm_cast_config, elab_omega_config, elab_rewrite_config,
    };
}
