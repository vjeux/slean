//! Lean module `Lean.Compiler.LCNF.Simp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod config;
pub mod constant_fold;
pub mod default_alt;
pub mod discr_m;
pub mod fun_decl_info;
pub mod inline_candidate;
pub mod inline_proj;
pub mod jp_cases;
pub mod main;
pub mod simp_m;
pub mod simp_value;
pub mod used;
