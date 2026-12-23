//! Lean module `Lean.Meta.Sym.Grind`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Meta.Grind.ApplyResult", carries)]
pub enum ApplyResult {
    Failed,
    Goals {
        subgoals: crate::List<crate::lean::meta::tactic::grind::types::Goal>,
    },
}

#[lean_obj::lean_enum("Lean.Meta.Grind.GrindResult", carries)]
pub enum GrindResult {
    Failed {
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
    Closed,
}

#[lean_obj::lean_enum("Lean.Meta.Grind.IntrosResult", carries)]
pub enum IntrosResult {
    Failed,
    Goal {
        new_decls: lean_obj::LArray<crate::lean::expr::FVarId>,
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
}

#[lean_obj::lean_enum("Lean.Meta.Grind.SimpGoalResult", carries)]
pub enum SimpGoalResult {
    NoProgress,
    Closed,
    Goal {
        goal: crate::lean::meta::tactic::grind::types::Goal,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ApplyResult;
    pub struct GrindResult;
    pub struct IntrosResult;
    pub struct SimpGoalResult;
}
