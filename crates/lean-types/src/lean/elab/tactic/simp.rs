//! Lean module `Lean.Elab.Tactic.Simp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.ElabSimpArgResult")]
pub enum ElabSimpArgResult {
    AddEntries {
        entries: lean_obj::LArray<crate::lean::meta::tactic::simp::simp_theorems::SimpEntry>,
    },
    AddSimproc {
        simproc: crate::init::prelude::Name,
        post: bool,
    },
    AddLetToUnfold {
        fvar_id: crate::lean::expr::FVarId,
    },
    Ext {
        #[lean("ext₁?")]
        ext1_q: crate::Option<lean_obj::Obj>,
        #[lean("ext₂?")]
        ext2_q: crate::Option<
            crate::lean::scoped_env_extension::ScopedEnvExtension<
                crate::lean::meta::tactic::simp::types::SimprocOLeanEntry,
                crate::lean::meta::tactic::simp::types::SimprocEntry,
                crate::lean::meta::tactic::simp::types::Simprocs,
            >,
        >,
    },
    Erase {
        to_erase: crate::lean::meta::tactic::simp::simp_theorems::Origin,
    },
    EraseSimproc {
        to_erase: crate::init::prelude::Name,
    },
    Star,
    None,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.ElabSimpArgsResult")]
pub struct ElabSimpArgsResult {
    ctx: crate::lean::meta::tactic::simp::types::Context,
    simprocs: lean_obj::LArray<crate::lean::meta::tactic::simp::types::Simprocs>,
    simp_args: lean_obj::LArray<crate::Prod<crate::init::prelude::Syntax, ElabSimpArgResult>>,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.MkSimpContextResult")]
pub struct MkSimpContextResult {
    ctx: crate::lean::meta::tactic::simp::types::Context,
    simprocs: lean_obj::LArray<crate::lean::meta::tactic::simp::types::Simprocs>,
    discharge_wrapper: DischargeWrapper,
    simp_args: lean_obj::LArray<crate::Prod<crate::init::prelude::Syntax, ElabSimpArgResult>>,
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.ResolveSimpIdResult")]
pub enum ResolveSimpIdResult {
    None,
    Expr {
        e: crate::lean::expr::Expr,
    },
    Simproc {
        decl_name: crate::init::prelude::Name,
    },
    Ext {
        #[lean("ext₁?")]
        ext1_q: crate::Option<lean_obj::Obj>,
        #[lean("ext₂?")]
        ext2_q: crate::Option<
            crate::lean::scoped_env_extension::ScopedEnvExtension<
                crate::lean::meta::tactic::simp::types::SimprocOLeanEntry,
                crate::lean::meta::tactic::simp::types::SimprocEntry,
                crate::lean::meta::tactic::simp::types::Simprocs,
            >,
        >,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.Simp.DischargeWrapper")]
pub enum DischargeWrapper {
    Default,
    Custom {
        r#ref: lean_obj::Obj,
        discharge: lean_obj::Obj,
    },
}

#[lean_obj::lean_enum("Lean.Elab.Tactic.SimpKind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::elab::tactic::simp::SimpKind::Simp)]
pub enum SimpKind {
    Simp,
    SimpAll,
    Dsimp,
}

#[lean_obj::lean_struct("Lean.Meta.DSimp.ConfigWithOptions")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Meta.DSimp.Config.zeta", of = "zeta")]
#[lean(proj = "Lean.Meta.DSimp.Config.beta", of = "beta")]
#[lean(proj = "Lean.Meta.DSimp.Config.eta", of = "eta")]
#[lean(proj = "Lean.Meta.DSimp.Config.etaStruct", of = "etaStruct")]
#[lean(proj = "Lean.Meta.DSimp.Config.iota", of = "iota")]
#[lean(proj = "Lean.Meta.DSimp.Config.proj", of = "proj")]
#[lean(proj = "Lean.Meta.DSimp.Config.decide", of = "decide")]
#[lean(proj = "Lean.Meta.DSimp.Config.autoUnfold", of = "autoUnfold")]
#[lean(
    proj = "Lean.Meta.DSimp.Config.failIfUnchanged",
    of = "failIfUnchanged"
)]
#[lean(
    proj = "Lean.Meta.DSimp.Config.unfoldPartialApp",
    of = "unfoldPartialApp"
)]
#[lean(proj = "Lean.Meta.DSimp.Config.zetaDelta", of = "zetaDelta")]
#[lean(proj = "Lean.Meta.DSimp.Config.index", of = "index")]
#[lean(proj = "Lean.Meta.DSimp.Config.zetaUnused", of = "zetaUnused")]
#[lean(proj = "Lean.Meta.DSimp.Config.zetaHave", of = "zetaHave")]
#[lean(proj = "Lean.Meta.DSimp.Config.locals", of = "locals")]
#[lean(proj = "Lean.Meta.DSimp.Config.instances", of = "instances")]
#[lean(
    proj = "Lean.Meta.DSimp.ConfigWithOptions.userConfig",
    of = "userConfig"
)]
#[lean(arg = config, ty = crate::init::meta_types::DSimpConfig)]
#[lean(arg = user_config, ty = crate::lean::data::options::Options)]
#[lean(struct_ctor = "Lean.Meta.DSimp.ConfigWithOptions.mk")]
#[lean(field = "zeta", get = config.zeta, ty = bool)]
#[lean(field = "beta", get = config.beta, ty = bool)]
#[lean(field = "eta", get = config.eta, ty = bool)]
#[lean(field = "etaStruct", get = config.eta_struct, ty = crate::init::meta_types::EtaStructMode)]
#[lean(field = "iota", get = config.iota, ty = bool)]
#[lean(field = "proj", get = config.proj, ty = bool)]
#[lean(field = "decide", get = config.decide, ty = bool)]
#[lean(field = "autoUnfold", get = config.auto_unfold, ty = bool)]
#[lean(field = "failIfUnchanged", get = config.fail_if_unchanged, ty = bool)]
#[lean(field = "unfoldPartialApp", get = config.unfold_partial_app, ty = bool)]
#[lean(field = "zetaDelta", get = config.zeta_delta, ty = bool)]
#[lean(field = "index", get = config.index, ty = bool)]
#[lean(field = "zetaUnused", get = config.zeta_unused, ty = bool)]
#[lean(field = "zetaHave", get = config.zeta_have, ty = bool)]
#[lean(field = "locals", get = config.locals, ty = bool)]
#[lean(field = "instances", get = config.instances, ty = bool)]
#[lean(field = "userConfig", get = user_config, ty = crate::lean::data::options::Options)]
pub struct DSimpConfigWithOptions {
    config: crate::init::meta_types::DSimpConfig,
    user_config: crate::lean::data::options::Options,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.ConfigWithOptions")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Meta.Simp.Config.maxSteps", of = "maxSteps")]
#[lean(
    proj = "Lean.Meta.Simp.Config.maxDischargeDepth",
    of = "maxDischargeDepth"
)]
#[lean(proj = "Lean.Meta.Simp.Config.contextual", of = "contextual")]
#[lean(proj = "Lean.Meta.Simp.Config.memoize", of = "memoize")]
#[lean(proj = "Lean.Meta.Simp.Config.singlePass", of = "singlePass")]
#[lean(proj = "Lean.Meta.Simp.Config.zeta", of = "zeta")]
#[lean(proj = "Lean.Meta.Simp.Config.beta", of = "beta")]
#[lean(proj = "Lean.Meta.Simp.Config.eta", of = "eta")]
#[lean(proj = "Lean.Meta.Simp.Config.etaStruct", of = "etaStruct")]
#[lean(proj = "Lean.Meta.Simp.Config.iota", of = "iota")]
#[lean(proj = "Lean.Meta.Simp.Config.proj", of = "proj")]
#[lean(proj = "Lean.Meta.Simp.Config.decide", of = "decide")]
#[lean(proj = "Lean.Meta.Simp.Config.arith", of = "arith")]
#[lean(proj = "Lean.Meta.Simp.Config.autoUnfold", of = "autoUnfold")]
#[lean(proj = "Lean.Meta.Simp.Config.dsimp", of = "dsimp")]
#[lean(proj = "Lean.Meta.Simp.Config.failIfUnchanged", of = "failIfUnchanged")]
#[lean(proj = "Lean.Meta.Simp.Config.ground", of = "ground")]
#[lean(
    proj = "Lean.Meta.Simp.Config.unfoldPartialApp",
    of = "unfoldPartialApp"
)]
#[lean(proj = "Lean.Meta.Simp.Config.zetaDelta", of = "zetaDelta")]
#[lean(proj = "Lean.Meta.Simp.Config.index", of = "index")]
#[lean(
    proj = "Lean.Meta.Simp.Config.implicitDefEqProofs",
    of = "implicitDefEqProofs"
)]
#[lean(proj = "Lean.Meta.Simp.Config.zetaUnused", of = "zetaUnused")]
#[lean(proj = "Lean.Meta.Simp.Config.catchRuntime", of = "catchRuntime")]
#[lean(proj = "Lean.Meta.Simp.Config.zetaHave", of = "zetaHave")]
#[lean(proj = "Lean.Meta.Simp.Config.letToHave", of = "letToHave")]
#[lean(proj = "Lean.Meta.Simp.Config.congrConsts", of = "congrConsts")]
#[lean(proj = "Lean.Meta.Simp.Config.bitVecOfNat", of = "bitVecOfNat")]
#[lean(proj = "Lean.Meta.Simp.Config.warnExponents", of = "warnExponents")]
#[lean(proj = "Lean.Meta.Simp.Config.suggestions", of = "suggestions")]
#[lean(proj = "Lean.Meta.Simp.Config.maxSuggestions", of = "maxSuggestions")]
#[lean(proj = "Lean.Meta.Simp.Config.locals", of = "locals")]
#[lean(proj = "Lean.Meta.Simp.Config.instances", of = "instances")]
#[lean(
    proj = "Lean.Meta.Simp.ConfigWithOptions.userConfig",
    of = "userConfig"
)]
#[lean(arg = config, ty = crate::init::meta_types::SimpConfig)]
#[lean(arg = user_config, ty = crate::lean::data::options::Options)]
#[lean(struct_ctor = "Lean.Meta.Simp.ConfigWithOptions.mk")]
#[lean(field = "maxSteps", get = config.max_steps, ty = lean_obj::Nat)]
#[lean(field = "maxDischargeDepth", get = config.max_discharge_depth, ty = lean_obj::Nat)]
#[lean(field = "contextual", get = config.contextual, ty = bool)]
#[lean(field = "memoize", get = config.memoize, ty = bool)]
#[lean(field = "singlePass", get = config.single_pass, ty = bool)]
#[lean(field = "zeta", get = config.zeta, ty = bool)]
#[lean(field = "beta", get = config.beta, ty = bool)]
#[lean(field = "eta", get = config.eta, ty = bool)]
#[lean(field = "etaStruct", get = config.eta_struct, ty = crate::init::meta_types::EtaStructMode)]
#[lean(field = "iota", get = config.iota, ty = bool)]
#[lean(field = "proj", get = config.proj, ty = bool)]
#[lean(field = "decide", get = config.decide, ty = bool)]
#[lean(field = "arith", get = config.arith, ty = bool)]
#[lean(field = "autoUnfold", get = config.auto_unfold, ty = bool)]
#[lean(field = "dsimp", get = config.dsimp, ty = bool)]
#[lean(field = "failIfUnchanged", get = config.fail_if_unchanged, ty = bool)]
#[lean(field = "ground", get = config.ground, ty = bool)]
#[lean(field = "unfoldPartialApp", get = config.unfold_partial_app, ty = bool)]
#[lean(field = "zetaDelta", get = config.zeta_delta, ty = bool)]
#[lean(field = "index", get = config.index, ty = bool)]
#[lean(field = "implicitDefEqProofs", get = config.implicit_def_eq_proofs, ty = bool)]
#[lean(field = "zetaUnused", get = config.zeta_unused, ty = bool)]
#[lean(field = "catchRuntime", get = config.catch_runtime, ty = bool)]
#[lean(field = "zetaHave", get = config.zeta_have, ty = bool)]
#[lean(field = "letToHave", get = config.let_to_have, ty = bool)]
#[lean(field = "congrConsts", get = config.congr_consts, ty = bool)]
#[lean(field = "bitVecOfNat", get = config.bit_vec_of_nat, ty = bool)]
#[lean(field = "warnExponents", get = config.warn_exponents, ty = bool)]
#[lean(field = "suggestions", get = config.suggestions, ty = bool)]
#[lean(field = "maxSuggestions", get = config.max_suggestions, ty = crate::Option<lean_obj::Nat>)]
#[lean(field = "locals", get = config.locals, ty = bool)]
#[lean(field = "instances", get = config.instances, ty = bool)]
#[lean(field = "userConfig", get = user_config, ty = crate::lean::data::options::Options)]
pub struct SimpConfigWithOptions {
    config: crate::init::meta_types::SimpConfig,
    user_config: crate::lean::data::options::Options,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ElabSimpArgResult;
    pub struct ElabSimpArgsResult;
    pub struct MkSimpContextResult;
    pub struct ResolveSimpIdResult;
    pub struct DischargeWrapper;
    pub struct DSimpConfigWithOptions;
    pub struct SimpConfigWithOptions;
}
