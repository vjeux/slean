//! Lean module `Lean.Meta.Tactic.Backtrack`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Tactic.Backtrack.BacktrackConfig")]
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
#[lean(arg = max_depth, ty = lean_obj::Nat)]
#[lean(arg = proc, ty = lean_obj::Obj)]
#[lean(arg = suspend, ty = lean_obj::Obj)]
#[lean(arg = discharge, ty = lean_obj::Obj)]
#[lean(arg = commit_independent_goals, ty = bool)]
#[lean(struct_ctor = "Lean.Meta.Tactic.Backtrack.BacktrackConfig.mk")]
pub struct BacktrackConfig {
    max_depth: lean_obj::Nat,
    proc: lean_obj::Obj,
    suspend: lean_obj::Obj,
    discharge: lean_obj::Obj,
    commit_independent_goals: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct BacktrackConfig;
}
