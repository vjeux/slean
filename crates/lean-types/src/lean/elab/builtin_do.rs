//! Lean module `Lean.Elab.BuiltinDo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod r#for;
pub mod forward;
pub mod r#if;
pub mod jump;
pub mod r#let;
pub mod r#match;
pub mod match_expr;
pub mod misc;
pub mod repeat;
pub mod try_catch;
