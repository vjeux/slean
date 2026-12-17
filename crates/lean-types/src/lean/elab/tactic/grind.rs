//! Lean module `Lean.Elab.Tactic.Grind`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod anchor;
pub mod annotated;
pub mod basic;
pub mod builtin_tactic;
pub mod bv_decide;
pub mod cbv;
pub mod config;
pub mod d_simp;
pub mod d_simproc_dsl;
pub mod d_simproc_dsl_builtin;
pub mod filter;
pub mod have;
pub mod let_to_have;
pub mod lift_let;
pub mod lint;
pub mod lint_exceptions;
pub mod main;
pub mod norm;
pub mod param;
pub mod register_sym_d_simp;
pub mod register_sym_simp;
pub mod rewrite;
pub mod show_state;
pub mod simproc_dsl;
pub mod simproc_dsl_builtin;
pub mod sym;
pub mod trace;
pub mod with_grind_tactic_m;
