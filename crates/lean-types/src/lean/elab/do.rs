//! Lean module `Lean.Elab.Do`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod control;
pub mod forward_syntax;
pub mod infer_control_info;
pub mod legacy;
pub mod pattern_var;
pub mod switch;
