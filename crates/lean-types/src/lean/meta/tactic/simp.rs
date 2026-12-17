//! Lean module `Lean.Meta.Tactic.Simp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod arith;
pub mod attr;
pub mod builtin_simprocs;
pub mod diagnostics;
pub mod loop_protection;
pub mod main;
pub mod register_command;
pub mod rewrite;
pub mod simp_all;
pub mod simp_congr_theorems;
pub mod simp_theorems;
pub mod simproc;
pub mod types;
