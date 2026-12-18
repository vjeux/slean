//! Lean module `Lean.Meta.Tactic.BVDecide`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod attr;
pub mod counterexample;
pub mod epr;
pub mod external;
pub mod lrat;
pub mod main;
pub mod normalize;
pub mod prover;
pub mod reflect;
pub mod tactic_context;
