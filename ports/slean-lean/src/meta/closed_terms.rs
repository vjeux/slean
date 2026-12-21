//! The closed terms of Lean v4.37.0's Meta modules (Copyright Microsoft Corporation and Lean FRO,
//! Apache 2.0), built from their sources (spec 002 FR16): the configurations, suffixes and
//! placeholder terms that `Lean/Meta/{ACLt,UnificationHint,Basic,CongrTheorems,Eqns,WHNF}.lean`,
//! `Lean/Meta/DiscrTree/Main.lean` and `Lean/Meta/LazyDiscrTree.lean` define as constants. Each is
//! a `global` port: the generated module initializer builds it once per process, in place of the
//! compiled original's global.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use lean_obj::{LString, Nat};
use lean_types::init::meta_types::{EtaStructMode, TransparencyMode};
use lean_types::lean::meta::basic::{Config, ConfigWithKey, ProjReductionKind};

/// `{ : Meta.Config }` with `transparency`, `iota` and `proj` given and every other field at its
/// declared default (Lean/Meta/Basic.lean's `structure Config`).
fn meta_config(transparency: TransparencyMode, iota: bool, proj: ProjReductionKind) -> Config {
    lean_types::lean::meta::basic::Config::mk(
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
        true,  // stringLitToCtor
    )
}

/// `cfg.toConfigWithKey`.
fn with_key(cfg: Config) -> ConfigWithKey {
    let key = crate::meta::basic_state::config_to_key(&cfg);
    ConfigWithKey::mk(cfg, key)
}

/// `ACLt.config`: `{ transparency := .reducible, iota := false, proj := .no : Config }.toConfigWithKey`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.ACLt.0.Lean.Meta.ACLt.config",
    module = "Lean.Meta.ACLt"
)]
pub fn ac_lt_config() -> ConfigWithKey {
    with_key(meta_config(
        TransparencyMode::Reducible,
        false,
        ProjReductionKind::No,
    ))
}

/// `UnificationHint.config`: `{ iota := false, proj := .no : Config }.toConfigWithKey`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.UnificationHint.0.Lean.Meta.config",
    module = "Lean.Meta.UnificationHint"
)]
pub fn unification_hint_config() -> ConfigWithKey {
    with_key(meta_config(
        TransparencyMode::Default,
        false,
        ProjReductionKind::No,
    ))
}

/// `hcongrThmSuffixBase`.
#[lean_obj::lean_export("Lean.Meta.hcongrThmSuffixBase", module = "Lean.Meta.CongrTheorems")]
pub fn hcongr_thm_suffix_base() -> LString {
    LString::new("hcongr")
}

/// `hcongrThmSuffixBasePrefix`: `hcongrThmSuffixBase ++ "_"`.
#[lean_obj::lean_export(
    "Lean.Meta.hcongrThmSuffixBasePrefix",
    module = "Lean.Meta.CongrTheorems"
)]
pub fn hcongr_thm_suffix_base_prefix() -> LString {
    LString::new("hcongr_")
}

/// `congrSimpSuffix`.
#[lean_obj::lean_export("Lean.Meta.congrSimpSuffix", module = "Lean.Meta.CongrTheorems")]
pub fn congr_simp_suffix() -> LString {
    LString::new("congr_simp")
}

/// `eqnThmSuffixBase`.
#[lean_obj::lean_export("Lean.Meta.eqnThmSuffixBase", module = "Lean.Meta.Eqns")]
pub fn eqn_thm_suffix_base() -> LString {
    LString::new("eq")
}

/// `eqnThmSuffixBasePrefix`: `eqnThmSuffixBase ++ "_"`.
#[lean_obj::lean_export("Lean.Meta.eqnThmSuffixBasePrefix", module = "Lean.Meta.Eqns")]
pub fn eqn_thm_suffix_base_prefix() -> LString {
    LString::new("eq_")
}

/// `eqn1ThmSuffix`: `eqnThmSuffixBasePrefix ++ "1"`.
#[lean_obj::lean_export("Lean.Meta.eqn1ThmSuffix", module = "Lean.Meta.Eqns")]
pub fn eqn1_thm_suffix() -> LString {
    LString::new("eq_1")
}

/// `unfoldThmSuffix`.
#[lean_obj::lean_export("Lean.Meta.unfoldThmSuffix", module = "Lean.Meta.Eqns")]
pub fn unfold_thm_suffix() -> LString {
    LString::new("eq_def")
}

/// `eqUnfoldThmSuffix`.
#[lean_obj::lean_export("Lean.Meta.eqUnfoldThmSuffix", module = "Lean.Meta.Eqns")]
pub fn eq_unfold_thm_suffix() -> LString {
    LString::new("eq_unfold")
}

/// `smartUnfoldingSuffix`.
#[lean_obj::lean_export("Lean.Meta.smartUnfoldingSuffix", module = "Lean.Meta.WHNF")]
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
#[lean_obj::lean_export(
    "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.tmpStar",
    module = "Lean.Meta.DiscrTree.Main"
)]
pub fn discr_tree_tmp_star() -> Expr {
    Expr::mvar(discr_tree_tmp_mvar_id())
}

/// `DiscrTree.initCapacity` and `LazyDiscrTree.initCapacity`: `8`.
#[lean_obj::lean_export(
    "Lean.Meta.LazyDiscrTree.initCapacity",
    module = "Lean.Meta.LazyDiscrTree"
)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.DiscrTree.Main.0.Lean.Meta.DiscrTree.initCapacity",
    module = "Lean.Meta.DiscrTree.Main"
)]
pub fn discr_tree_init_capacity() -> Nat {
    Nat::small(8)
}

/// `LazyDiscrTree.MatchClone.tmpMVarId`.
#[lean_obj::lean_export(
    "Lean.Meta.LazyDiscrTree.MatchClone.tmpMVarId",
    module = "Lean.Meta.LazyDiscrTree"
)]
pub fn lazy_discr_tree_tmp_mvar_id() -> MVarId {
    discr_tree_tmp_mvar_id()
}

/// `LazyDiscrTree.MatchClone.tmpStar`: `mkMVar tmpMVarId`.
#[lean_obj::lean_export(
    "Lean.Meta.LazyDiscrTree.MatchClone.tmpStar",
    module = "Lean.Meta.LazyDiscrTree"
)]
pub fn lazy_discr_tree_tmp_star() -> Expr {
    Expr::mvar(discr_tree_tmp_mvar_id())
}

lean_obj::global! {
    pub static BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> =
        "l_Lean_Meta_backward_isDefEq_respectTransparency";
    pub static BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> =
        "l_Lean_Meta_backward_isDefEq_respectTransparency_types";
}

/// `eqnAffectingOptions` (Lean v4.38 `Lean/Meta/Eqns.lean`): the 7 equation-affecting option objects.
#[lean_obj::lean_export("Lean.Meta.eqnAffectingOptions", module = "Lean.Meta.Eqns")]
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
        BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY.get().clone(),
        BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY_TYPES.get().clone(),
        crate::lean_globals::lean::meta::whnf::REDUCIBLE_CLASS_FIELD
            .get()
            .clone(),
        crate::lean_globals::lean::meta::whnf::SMART_UNFOLDING
            .get()
            .clone(),
    ])
}
