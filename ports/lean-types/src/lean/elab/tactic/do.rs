//! Lean module `Lean.Elab.Tactic.Do`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod attr;
pub mod conjunctive_pre;
pub mod contract;
pub mod internal;
pub mod let_elim;
pub mod proof_mode;
pub mod spec;
pub mod syntax;
pub mod vc_gen;
