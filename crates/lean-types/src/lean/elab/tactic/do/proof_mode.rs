//! Lean module `Lean.Elab.Tactic.Do.ProofMode`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod assumption;
pub mod basic;
pub mod cases;
pub mod clear;
pub mod constructor;
pub mod delab;
pub mod exact;
pub mod exfalso;
pub mod focus;
pub mod frame;
pub mod have;
pub mod intro;
pub mod left_right;
pub mod m_goal;
pub mod pure;
pub mod refine;
pub mod rename_i;
pub mod revert;
pub mod specialize;
