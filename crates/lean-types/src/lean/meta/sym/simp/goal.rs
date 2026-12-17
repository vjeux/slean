//! Lean module `Lean.Meta.Sym.Simp.Goal`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Meta.Sym.SimpGoalResult")]
pub enum SimpGoalResult {
    NoProgress,
    Closed,
    Goal { mvar_id: crate::lean::expr::MVarId },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SimpGoalResult;
}
