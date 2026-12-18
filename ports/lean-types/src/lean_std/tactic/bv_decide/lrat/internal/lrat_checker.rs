//! Lean module `Std.Tactic.BVDecide.LRAT.Internal.LRATChecker`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Std.Tactic.BVDecide.LRAT.Internal.Result")]
pub enum Result {
    Success,
    OutOfProof,
    RupFailure,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Result;
}
