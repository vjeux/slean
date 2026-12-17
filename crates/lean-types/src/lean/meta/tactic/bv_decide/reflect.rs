//! Lean module `Lean.Meta.Tactic.BVDecide.Reflect`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod reified_bv_expr;
pub mod reified_bv_logical;
pub mod reified_bv_pred;
pub mod reified_lemmas;
pub mod reify;
pub mod sat_at_bv_logical;
