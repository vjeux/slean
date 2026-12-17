//! Lean module `Lean.Util.CollectLevelMVars`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.CollectLevelMVars.State")]
pub struct State {
    visited_level: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::level::Level>,
    visited_expr: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    result: lean_obj::LArray<crate::lean::level::LevelMVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
