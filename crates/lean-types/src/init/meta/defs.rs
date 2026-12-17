//! Lean module `Init.Meta.Defs`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.ApplyConfig")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Meta.ApplyConfig.newGoals", of = "newGoals")]
#[lean(
    proj = "Lean.Meta.ApplyConfig.synthAssignedInstances",
    of = "synthAssignedInstances"
)]
#[lean(
    proj = "Lean.Meta.ApplyConfig.allowSynthFailures",
    of = "allowSynthFailures"
)]
#[lean(proj = "Lean.Meta.ApplyConfig.approx", of = "approx")]
#[lean(arg = new_goals, ty = ApplyNewGoals)]
#[lean(arg = synth_assigned_instances, ty = bool)]
#[lean(arg = allow_synth_failures, ty = bool)]
#[lean(arg = approx, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.ApplyConfig.mk")]
#[lean(dflt_arg = crate::init::meta::defs::ApplyNewGoals::NonDependentFirst)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = false)]
#[lean(dflt_arg = true)]
pub struct ApplyConfig {
    #[lean(scalar = u8)]
    new_goals: ApplyNewGoals,
    synth_assigned_instances: bool,
    allow_synth_failures: bool,
    approx: bool,
}

#[lean_obj::lean_enum("Lean.Meta.ApplyNewGoals")]
#[derive(LeanConfig)]
#[lean(skip(Elim))]
pub enum ApplyNewGoals {
    NonDependentFirst,
    NonDependentOnly,
    All,
}

#[lean_obj::lean_struct("Lean.Meta.Omega.OmegaConfig")]
#[derive(LeanConfig)]
#[lean(
    proj = "Lean.Meta.Omega.OmegaConfig.splitDisjunctions",
    of = "splitDisjunctions"
)]
#[lean(proj = "Lean.Meta.Omega.OmegaConfig.splitNatSub", of = "splitNatSub")]
#[lean(proj = "Lean.Meta.Omega.OmegaConfig.splitNatAbs", of = "splitNatAbs")]
#[lean(proj = "Lean.Meta.Omega.OmegaConfig.splitMinMax", of = "splitMinMax")]
#[lean(arg = split_disjunctions, ty = bool)]
#[lean(arg = split_nat_sub, ty = bool)]
#[lean(arg = split_nat_abs, ty = bool)]
#[lean(arg = split_min_max, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.Omega.OmegaConfig.mk")]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
#[lean(dflt_arg = true)]
pub struct OmegaConfig {
    split_disjunctions: bool,
    split_nat_sub: bool,
    split_nat_abs: bool,
    split_min_max: bool,
}

#[lean_obj::lean_struct("Lean.Meta.Rewrite.Config")]
#[derive(LeanConfig)]
#[lean(proj = "Lean.Meta.Rewrite.Config.transparency", of = "transparency")]
#[lean(proj = "Lean.Meta.Rewrite.Config.offsetCnstrs", of = "offsetCnstrs")]
#[lean(proj = "Lean.Meta.Rewrite.Config.occs", of = "occs")]
#[lean(proj = "Lean.Meta.Rewrite.Config.newGoals", of = "newGoals")]
#[lean(arg = transparency, ty = crate::init::meta_types::TransparencyMode)]
#[lean(arg = offset_cnstrs, ty = bool)]
#[lean(arg = occs, ty = crate::init::meta_types::Occurrences)]
#[lean(arg = new_goals, ty = ApplyNewGoals)]
#[lean(struct_ctor = "Lean.Meta.Rewrite.Config.mk")]
pub struct Config {
    #[lean(scalar = u8)]
    transparency: crate::init::meta_types::TransparencyMode,
    offset_cnstrs: bool,
    occs: crate::init::meta_types::Occurrences,
    #[lean(scalar = u8)]
    new_goals: ApplyNewGoals,
}

#[lean_obj::lean_struct("Lean.MonadNameGenerator")]
pub struct MonadNameGenerator<T0> {
    get_n_gen: T0,
    set_n_gen: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Quote", trivial)]
pub struct Quote<T0> {
    quote: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ApplyConfig;
    pub struct OmegaConfig;
    pub struct Config;
    pub struct MonadNameGenerator<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Quote<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
