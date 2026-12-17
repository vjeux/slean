//! Lean module `Lean.Meta.Tactic.SolveByElim`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.SolveByElim.ApplyRulesConfig")]
#[derive(LeanConfig)]
#[lean(
    proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.maxDepth",
    of = "maxDepth"
)]
#[lean(proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.proc", of = "proc")]
#[lean(
    proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.suspend",
    of = "suspend"
)]
#[lean(
    proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.discharge",
    of = "discharge"
)]
#[lean(
    proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.commitIndependentGoals",
    of = "commitIndependentGoals"
)]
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
#[lean(
    proj = "Lean.Meta.SolveByElim.ApplyRulesConfig.transparency",
    of = "transparency"
)]
#[lean(proj = "Lean.Meta.SolveByElim.ApplyRulesConfig.symm", of = "symm")]
#[lean(
    proj = "Lean.Meta.SolveByElim.ApplyRulesConfig.exfalso",
    of = "exfalso"
)]
#[lean(arg = to_backtrack_config, ty = crate::lean::meta::tactic::backtrack::BacktrackConfig)]
#[lean(arg = to_apply_config, ty = crate::init::meta::defs::ApplyConfig)]
#[lean(arg = transparency, ty = crate::init::meta_types::TransparencyMode)]
#[lean(arg = symm, ty = bool)]
#[lean(arg = exfalso, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.SolveByElim.ApplyRulesConfig.mk")]
#[lean(field = "maxDepth", get = to_backtrack_config.max_depth, ty = lean_obj::Nat)]
#[lean(field = "proc", get = to_backtrack_config.proc, ty = lean_obj::Obj)]
#[lean(field = "suspend", get = to_backtrack_config.suspend, ty = lean_obj::Obj)]
#[lean(field = "discharge", get = to_backtrack_config.discharge, ty = lean_obj::Obj)]
#[lean(field = "commitIndependentGoals", get = to_backtrack_config.commit_independent_goals, ty = bool)]
#[lean(field = "newGoals", get = to_apply_config.new_goals, ty = crate::init::meta::defs::ApplyNewGoals)]
#[lean(field = "synthAssignedInstances", get = to_apply_config.synth_assigned_instances, ty = bool)]
#[lean(field = "allowSynthFailures", get = to_apply_config.allow_synth_failures, ty = bool)]
#[lean(field = "approx", get = to_apply_config.approx, ty = bool)]
#[lean(field = "transparency", get = transparency, ty = crate::init::meta_types::TransparencyMode)]
#[lean(field = "symm", get = symm, ty = bool)]
#[lean(field = "exfalso", get = exfalso, ty = bool)]
pub struct ApplyRulesConfig {
    to_backtrack_config: crate::lean::meta::tactic::backtrack::BacktrackConfig,
    to_apply_config: crate::init::meta::defs::ApplyConfig,
    #[lean(scalar = u8)]
    transparency: crate::init::meta_types::TransparencyMode,
    symm: bool,
    exfalso: bool,
}

#[lean_obj::lean_struct("Lean.Meta.SolveByElim.SolveByElimConfig")]
#[derive(LeanConfig)]
#[lean(
    proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.maxDepth",
    of = "maxDepth"
)]
#[lean(proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.proc", of = "proc")]
#[lean(
    proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.suspend",
    of = "suspend"
)]
#[lean(
    proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.discharge",
    of = "discharge"
)]
#[lean(
    proj = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.commitIndependentGoals",
    of = "commitIndependentGoals"
)]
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
#[lean(
    proj = "Lean.Meta.SolveByElim.ApplyRulesConfig.transparency",
    of = "transparency"
)]
#[lean(proj = "Lean.Meta.SolveByElim.ApplyRulesConfig.symm", of = "symm")]
#[lean(
    proj = "Lean.Meta.SolveByElim.ApplyRulesConfig.exfalso",
    of = "exfalso"
)]
#[lean(
    proj = "Lean.Meta.SolveByElim.SolveByElimConfig.backtracking",
    of = "backtracking"
)]
#[lean(proj = "Lean.Meta.SolveByElim.SolveByElimConfig.intro", of = "intro")]
#[lean(
    proj = "Lean.Meta.SolveByElim.SolveByElimConfig.constructor",
    of = "constructor"
)]
#[lean(
    proj = "Lean.Meta.SolveByElim.SolveByElimConfig.suggestions",
    of = "suggestions"
)]
#[lean(arg = to_apply_rules_config, ty = ApplyRulesConfig)]
#[lean(arg = backtracking, ty = bool)]
#[lean(arg = intro, ty = bool)]
#[lean(arg = constructor, ty = bool)]
#[lean(arg = suggestions, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.SolveByElim.SolveByElimConfig.mk")]
#[lean(field = "maxDepth", get = to_apply_rules_config.to_backtrack_config.max_depth, ty = lean_obj::Nat)]
#[lean(field = "proc", get = to_apply_rules_config.to_backtrack_config.proc, ty = lean_obj::Obj)]
#[lean(field = "suspend", get = to_apply_rules_config.to_backtrack_config.suspend, ty = lean_obj::Obj)]
#[lean(field = "discharge", get = to_apply_rules_config.to_backtrack_config.discharge, ty = lean_obj::Obj)]
#[lean(field = "commitIndependentGoals", get = to_apply_rules_config.to_backtrack_config.commit_independent_goals, ty = bool)]
#[lean(field = "newGoals", get = to_apply_rules_config.to_apply_config.new_goals, ty = crate::init::meta::defs::ApplyNewGoals)]
#[lean(field = "synthAssignedInstances", get = to_apply_rules_config.to_apply_config.synth_assigned_instances, ty = bool)]
#[lean(field = "allowSynthFailures", get = to_apply_rules_config.to_apply_config.allow_synth_failures, ty = bool)]
#[lean(field = "approx", get = to_apply_rules_config.to_apply_config.approx, ty = bool)]
#[lean(field = "transparency", get = to_apply_rules_config.transparency, ty = crate::init::meta_types::TransparencyMode)]
#[lean(field = "symm", get = to_apply_rules_config.symm, ty = bool)]
#[lean(field = "exfalso", get = to_apply_rules_config.exfalso, ty = bool)]
#[lean(field = "backtracking", get = backtracking, ty = bool)]
#[lean(field = "intro", get = intro, ty = bool)]
#[lean(field = "constructor", get = constructor, ty = bool)]
#[lean(field = "suggestions", get = suggestions, ty = bool)]
pub struct SolveByElimConfig {
    to_apply_rules_config: ApplyRulesConfig,
    backtracking: bool,
    intro: bool,
    constructor: bool,
    suggestions: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ApplyRulesConfig;
    pub struct SolveByElimConfig;
}
