//! The closed terms of Lean v4.36.0's Meta modules (Copyright Microsoft Corporation and Lean FRO,
//! Apache 2.0), built from their sources (spec 002 FR16): the configurations, suffixes and
//! placeholder terms that `Lean/Meta/{ACLt,UnificationHint,Basic,CongrTheorems,Eqns,WHNF}.lean`,
//! `Lean/Meta/DiscrTree/Main.lean` and `Lean/Meta/LazyDiscrTree.lean` define as constants. Each is
//! a `global` port: the generated module initializer builds it once per process, in place of the
//! compiled original's global.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};
use lean_types::init::meta_types::{EtaStructMode, TransparencyMode};
use lean_types::lean::expr::MVarIdApi as _;
use lean_types::lean::meta::basic::{
    Config, ConfigApi as _, ConfigWithKey, ConfigWithKeyApi as _, ProjReductionKind,
};
use slean_core::rt::views::*;

/// `{ : Meta.Config }` with `transparency`, `iota` and `proj` given and every other field at its
/// declared default (Lean/Meta/Basic.lean's `structure Config`).
fn meta_config(transparency: TransparencyMode, iota: bool, proj: ProjReductionKind) -> Config {
    slean_version::if_else_ge_4_34!({
        Config::mk(
            false, // foApprox
            false, // ctxApprox
            false, // quasiPatternApprox
            false, // constApprox
            false, // isDefEqStuckEx
            true,  // unificationHints
            true,  // proofIrrelevance
            false, // assignSyntheticOpaque
            true,  // offsetCnstrs
            transparency,
            EtaStructMode::All,
            true, // univApprox
            iota,
            true, // beta
            proj,
            true,  // zeta
            true,  // zetaDelta
            true,  // zetaUnused
            true,  // zetaHave
            false, // canUnfoldPredicateConfig := .default
        )
    } else {
        Config::mk(
            false,
            false,
            false,
            false,
            false,
            true,
            true,
            false,
            true,
            transparency,
            EtaStructMode::All,
            true,
            iota,
            true,
            proj,
            true,
            true,
            true,
            true,
        )
    })
}

/// `cfg.toConfigWithKey`.
fn with_key(cfg: Config) -> ConfigWithKey {
    let key = crate::basic_state::config_to_key(&cfg);
    ConfigWithKey::mk(cfg, key)
}

/// `ACLt.config`: `{ transparency := .reducible, iota := false, proj := .no : Config }.toConfigWithKey`.
pub fn ac_lt_config() -> ConfigWithKey {
    with_key(meta_config(
        TransparencyMode::Reducible,
        false,
        ProjReductionKind::No,
    ))
}

/// `UnificationHint.config`: `{ iota := false, proj := .no : Config }.toConfigWithKey`.
pub fn unification_hint_config() -> ConfigWithKey {
    with_key(meta_config(
        TransparencyMode::Default,
        false,
        ProjReductionKind::No,
    ))
}

/// `hcongrThmSuffixBase`.
pub fn hcongr_thm_suffix_base() -> LString {
    LString::new("hcongr")
}

/// `hcongrThmSuffixBasePrefix`: `hcongrThmSuffixBase ++ "_"`.
pub fn hcongr_thm_suffix_base_prefix() -> LString {
    LString::new("hcongr_")
}

/// `congrSimpSuffix`.
pub fn congr_simp_suffix() -> LString {
    LString::new("congr_simp")
}

/// `eqnThmSuffixBase`.
pub fn eqn_thm_suffix_base() -> LString {
    LString::new("eq")
}

/// `eqnThmSuffixBasePrefix`: `eqnThmSuffixBase ++ "_"`.
pub fn eqn_thm_suffix_base_prefix() -> LString {
    LString::new("eq_")
}

/// `eqn1ThmSuffix`: `eqnThmSuffixBasePrefix ++ "1"`.
pub fn eqn1_thm_suffix() -> LString {
    LString::new("eq_1")
}

/// `unfoldThmSuffix`.
pub fn unfold_thm_suffix() -> LString {
    LString::new("eq_def")
}

/// `eqUnfoldThmSuffix`.
pub fn eq_unfold_thm_suffix() -> LString {
    LString::new("eq_unfold")
}

/// `smartUnfoldingSuffix`.
pub fn smart_unfolding_suffix() -> LString {
    LString::new("_sunfold")
}

/// `{ name := `_discr_tree_tmp }`, the placeholder metavariable of both discrimination trees.
fn discr_tree_tmp_mvar_id() -> MVarId {
    MVarId::mk(Name::str(
        Name::anonymous(),
        LString::new("_discr_tree_tmp"),
    ))
}

/// `DiscrTree.tmpStar`: `mkMVar tmpMVarId`.
pub fn discr_tree_tmp_star() -> Expr {
    Expr::mvar(discr_tree_tmp_mvar_id())
}

/// `DiscrTree.initCapacity` and `LazyDiscrTree.initCapacity`: `8`.
pub fn discr_tree_init_capacity() -> Nat {
    Nat::small(8)
}

/// `LazyDiscrTree.MatchClone.tmpMVarId`.
pub fn lazy_discr_tree_tmp_mvar_id() -> MVarId {
    discr_tree_tmp_mvar_id()
}

/// `LazyDiscrTree.MatchClone.tmpStar`: `mkMVar tmpMVarId`.
pub fn lazy_discr_tree_tmp_star() -> Expr {
    Expr::mvar(discr_tree_tmp_mvar_id())
}

/// `eqnAffectingOptions`: `#[backward.eqns.nonrecursive, backward.eqns.deepRecursiveSplit,
/// backward.defeqAttrib.useBackward]`, the option objects themselves.
pub fn eqn_affecting_options()
-> lean_obj::LArray<lean_types::lean::data::options::Option<lean_types::Boxed<bool>>> {
    lean_obj::LArray::from_vec(vec![
        crate::lean_globals::lean::meta::eqns::NONRECURSIVE
            .get()
            .clone(),
        crate::lean_globals::lean::meta::eqns::DEEP_RECURSIVE_SPLIT
            .get()
            .clone(),
        crate::lean_globals::lean::def_eq_attrib::USE_BACKWARD
            .get()
            .clone(),
    ])
}
