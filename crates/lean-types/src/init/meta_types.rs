//! Lean module `Init.MetaTypes`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Command.ReduceConfig")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Meta.Command.ReduceConfig.types", of = "types")]
#[lean(proj = "Lean.Meta.Command.ReduceConfig.proofs", of = "proofs")]
#[lean(proj = "Lean.Meta.Command.ReduceConfig.implicits", of = "implicits")]
#[lean(
    proj = "Lean.Meta.Command.ReduceConfig.transparency",
    of = "transparency"
)]
#[lean(
    proj = "Lean.Meta.Command.ReduceConfig.smartUnfolding",
    of = "smartUnfolding"
)]
#[lean(proj = "Lean.Meta.Command.ReduceConfig.check", of = "check")]
#[lean(
    proj = "Lean.Meta.Command.ReduceConfig.ignoreStuckTC",
    of = "ignoreStuckTC"
)]
#[lean(arg = types, ty = bool)]
#[lean(arg = proofs, ty = bool)]
#[lean(arg = implicits, ty = bool)]
#[lean(arg = transparency, ty = TransparencyMode)]
#[lean(arg = smart_unfolding, ty = bool)]
#[lean(arg = check, ty = bool)]
#[lean(arg = ignore_stuck_tc, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.Command.ReduceConfig.mk")]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = crate::init::meta_types::TransparencyMode::All)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
pub struct ReduceConfig {
    types: bool,
    proofs: bool,
    implicits: bool,
    #[lean(scalar = u8)]
    transparency: TransparencyMode,
    smart_unfolding: bool,
    check: bool,
    #[lean("ignoreStuckTC")]
    ignore_stuck_tc: bool,
}

#[lean_obj::lean_struct("Lean.Meta.DSimp.Config")]
#[derive(LeanBEq, LeanRepr, LeanInhabited, LeanConfig)]
#[lean(skip(Repr))]
#[lean(default = <DSimpConfig as DSimpConfigApi>::mk(true, true, true, crate::init::meta_types::EtaStructMode::All, true, true, false, false, true, false, false, true, true, true, false, false))]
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
#[lean(arg = zeta, ty = bool)]
#[lean(arg = beta, ty = bool)]
#[lean(arg = eta, ty = bool)]
#[lean(arg = eta_struct, ty = EtaStructMode)]
#[lean(arg = iota, ty = bool)]
#[lean(arg = proj, ty = bool)]
#[lean(arg = decide, ty = bool)]
#[lean(arg = auto_unfold, ty = bool)]
#[lean(arg = fail_if_unchanged, ty = bool)]
#[lean(arg = unfold_partial_app, ty = bool)]
#[lean(arg = zeta_delta, ty = bool)]
#[lean(arg = index, ty = bool)]
#[lean(arg = zeta_unused, ty = bool)]
#[lean(arg = zeta_have, ty = bool)]
#[lean(arg = locals, ty = bool)]
#[lean(arg = instances, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.DSimp.Config.mk")]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = crate::init::meta_types::EtaStructMode::All)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
pub struct DSimpConfig {
    zeta: bool,
    beta: bool,
    eta: bool,
    #[lean(scalar = u8)]
    eta_struct: EtaStructMode,
    iota: bool,
    proj: bool,
    decide: bool,
    auto_unfold: bool,
    fail_if_unchanged: bool,
    unfold_partial_app: bool,
    zeta_delta: bool,
    index: bool,
    zeta_unused: bool,
    zeta_have: bool,
    locals: bool,
    instances: bool,
}

#[lean_obj::lean_enum("Lean.Meta.EtaStructMode")]
#[derive(LeanBEq, LeanRepr, LeanInhabited, LeanConfig)]
#[lean(skip(Repr), skip(Elim))]
#[lean(default = crate::init::meta_types::EtaStructMode::All)]
pub enum EtaStructMode {
    All,
    NotClasses,
    None,
}

#[lean_obj::lean_struct("Lean.Meta.ExtractLetsConfig")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.proofs", of = "proofs")]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.types", of = "types")]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.implicits", of = "implicits")]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.descend", of = "descend")]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.underBinder", of = "underBinder")]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.usedOnly", of = "usedOnly")]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.merge", of = "merge")]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.useContext", of = "useContext")]
#[lean(
    proj = "Lean.Meta.ExtractLetsConfig.onlyGivenNames",
    of = "onlyGivenNames"
)]
#[lean(
    proj = "Lean.Meta.ExtractLetsConfig.preserveBinderNames",
    of = "preserveBinderNames"
)]
#[lean(proj = "Lean.Meta.ExtractLetsConfig.lift", of = "lift")]
#[lean(arg = proofs, ty = bool)]
#[lean(arg = types, ty = bool)]
#[lean(arg = implicits, ty = bool)]
#[lean(arg = descend, ty = bool)]
#[lean(arg = under_binder, ty = bool)]
#[lean(arg = used_only, ty = bool)]
#[lean(arg = merge, ty = bool)]
#[lean(arg = use_context, ty = bool)]
#[lean(arg = only_given_names, ty = bool)]
#[lean(arg = preserve_binder_names, ty = bool)]
#[lean(arg = lift, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.ExtractLetsConfig.mk")]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
pub struct ExtractLetsConfig {
    proofs: bool,
    types: bool,
    implicits: bool,
    descend: bool,
    under_binder: bool,
    used_only: bool,
    merge: bool,
    use_context: bool,
    only_given_names: bool,
    preserve_binder_names: bool,
    lift: bool,
}

#[lean_obj::lean_struct("Lean.Meta.LiftLetsConfig", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_extract_lets_config, ty = ExtractLetsConfig)]
#[lean(struct_ctor = "Lean.Meta.LiftLetsConfig.mk")]
#[lean(dflt_arg = <ExtractLetsConfig as crate::derive_config::LeanDefault>::lean_default())]
#[lean(dflt_set = "preserveBinderNames", value = true)]
#[lean(dflt_set = "lift", value = true)]
pub struct LiftLetsConfig {
    to_extract_lets_config: ExtractLetsConfig,
}

#[lean_obj::lean_enum("Lean.Meta.Occurrences")]
#[derive(LeanBEq, LeanInhabited, LeanConfig)]
#[lean(owned(BEq), skip(Elim))]
#[lean(default = <Occurrences as OccurrencesApi>::all())]
pub enum Occurrences {
    All,
    Pos { idxs: crate::List<lean_obj::Nat> },
    Neg { idxs: crate::List<lean_obj::Nat> },
}

#[lean_obj::lean_struct("Lean.Meta.Simp.Config")]
#[derive(LeanBEq, LeanRepr, LeanInhabited, LeanConfig)]
#[lean(skip(Repr))]
#[lean(default = <SimpConfig as SimpConfigApi>::mk(lean_obj::Nat::from_u64(100000), lean_obj::Nat::from_u64(2), false, true, false, true, true, true, crate::init::meta_types::EtaStructMode::All, true, true, false, false, false, true, true, false, false, false, true, true, true, true, true, true, true, true, true, false, <crate::Option<lean_obj::Nat> as crate::OptionApi<_>>::none(), false, false))]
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
#[lean(arg = max_steps, ty = lean_obj::Nat)]
#[lean(arg = max_discharge_depth, ty = lean_obj::Nat)]
#[lean(arg = contextual, ty = bool)]
#[lean(arg = memoize, ty = bool)]
#[lean(arg = single_pass, ty = bool)]
#[lean(arg = zeta, ty = bool)]
#[lean(arg = beta, ty = bool)]
#[lean(arg = eta, ty = bool)]
#[lean(arg = eta_struct, ty = EtaStructMode)]
#[lean(arg = iota, ty = bool)]
#[lean(arg = proj, ty = bool)]
#[lean(arg = decide, ty = bool)]
#[lean(arg = arith, ty = bool)]
#[lean(arg = auto_unfold, ty = bool)]
#[lean(arg = dsimp, ty = bool)]
#[lean(arg = fail_if_unchanged, ty = bool)]
#[lean(arg = ground, ty = bool)]
#[lean(arg = unfold_partial_app, ty = bool)]
#[lean(arg = zeta_delta, ty = bool)]
#[lean(arg = index, ty = bool)]
#[lean(arg = implicit_def_eq_proofs, ty = bool)]
#[lean(arg = zeta_unused, ty = bool)]
#[lean(arg = catch_runtime, ty = bool)]
#[lean(arg = zeta_have, ty = bool)]
#[lean(arg = let_to_have, ty = bool)]
#[lean(arg = congr_consts, ty = bool)]
#[lean(arg = bit_vec_of_nat, ty = bool)]
#[lean(arg = warn_exponents, ty = bool)]
#[lean(arg = suggestions, ty = bool)]
#[lean(arg = max_suggestions, ty = crate::Option<lean_obj::Nat>)]
#[lean(arg = locals, ty = bool)]
#[lean(arg = instances, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.Simp.Config.mk")]
#[lean(dflt_arg = lean_obj::Nat::from_u64(100000))]
#[lean(dflt_arg = lean_obj::Nat::from_u64(2))]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = crate::init::meta_types::EtaStructMode::All)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = crate::Option::none())]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = false)]
pub struct SimpConfig {
    max_steps: lean_obj::Nat,
    max_discharge_depth: lean_obj::Nat,
    contextual: bool,
    memoize: bool,
    single_pass: bool,
    zeta: bool,
    beta: bool,
    eta: bool,
    #[lean(scalar = u8)]
    eta_struct: EtaStructMode,
    iota: bool,
    proj: bool,
    decide: bool,
    arith: bool,
    auto_unfold: bool,
    dsimp: bool,
    fail_if_unchanged: bool,
    ground: bool,
    unfold_partial_app: bool,
    zeta_delta: bool,
    index: bool,
    implicit_def_eq_proofs: bool,
    zeta_unused: bool,
    catch_runtime: bool,
    zeta_have: bool,
    let_to_have: bool,
    congr_consts: bool,
    bit_vec_of_nat: bool,
    warn_exponents: bool,
    suggestions: bool,
    max_suggestions: crate::Option<lean_obj::Nat>,
    locals: bool,
    instances: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.ConfigCtx", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_config, ty = SimpConfig)]
#[lean(struct_ctor = "Lean.Meta.Simp.ConfigCtx.mk")]
#[lean(dflt_arg = <SimpConfig as crate::derive_config::LeanDefault>::lean_default())]
#[lean(dflt_set = "contextual", value = true)]
pub struct ConfigCtx {
    to_config: SimpConfig,
}

#[lean_obj::lean_struct("Lean.Meta.Simp.NormCastConfig", trivial)]
#[derive(LeanConfig)]
#[lean(arg = to_config, ty = SimpConfig)]
#[lean(struct_ctor = "Lean.Meta.Simp.NormCastConfig.mk")]
#[lean(dflt_arg = <SimpConfig as crate::derive_config::LeanDefault>::lean_default())]
#[lean(dflt_set = "zeta", value = false)]
#[lean(dflt_set = "beta", value = false)]
#[lean(dflt_set = "eta", value = false)]
#[lean(dflt_set = "iota", value = false)]
#[lean(dflt_set = "proj", value = false)]
pub struct NormCastConfig {
    to_config: SimpConfig,
}

#[lean_obj::lean_enum("Lean.Meta.TransparencyMode")]
#[derive(LeanBEq, LeanRepr, LeanInhabited, LeanConfig)]
#[lean(skip(Repr), skip(Elim))]
#[lean(default = crate::init::meta_types::TransparencyMode::All)]
pub enum TransparencyMode {
    All,
    Default,
    Reducible,
    Instances,
    None,
    Implicit,
}

#[lean_obj::lean_struct("Lean.NameGenerator")]
#[derive(LeanInhabited)]
#[lean(default = <NameGenerator as NameGeneratorApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::str(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::LString::new("_uniq")), lean_obj::Nat::from_u64(1)))]
pub struct NameGenerator {
    name_prefix: crate::init::prelude::Name,
    idx: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ReduceConfig;
    pub struct DSimpConfig;
    pub struct ExtractLetsConfig;
    pub struct LiftLetsConfig;
    pub struct Occurrences;
    pub struct SimpConfig;
    pub struct ConfigCtx;
    pub struct NormCastConfig;
    pub struct NameGenerator;
}
