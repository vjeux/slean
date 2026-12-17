//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.IntToBitVec`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.IntToBitVec.0.Lean.Meta.Tactic.BVDecide.Normalize.SizeState"
)]
pub struct SizeState {
    relevant_terms: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    relevant_hyps: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct SizeState;
}
