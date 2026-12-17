//! Lean module `Lean.Meta.Tactic.Grind.Arith.Util`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.Arith.CollectDecVars.State")]
pub struct State {
    visited: crate::lean_std::data::hash_set::basic::HashSet<crate::Boxed<u64>>,
    found: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
