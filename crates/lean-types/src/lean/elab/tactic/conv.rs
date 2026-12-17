//! Lean module `Lean.Elab.Tactic.Conv`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod cbv;
pub mod change;
pub mod congr;
pub mod delta;
pub mod lets;
pub mod pattern;
pub mod rewrite;
pub mod simp;
pub mod unfold;
