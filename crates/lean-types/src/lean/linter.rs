//! Lean module `Lean.Linter`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod ambiguous_open;
pub mod basic;
pub mod builtin;
pub mod check_univs;
pub mod code_quality;
pub mod coe;
pub mod constructor_as_variable;
pub mod core_internal;
pub mod def_prop;
pub mod deprecated;
pub mod docs_on_alt;
pub mod env_linter;
pub mod extra;
pub mod global_attribute_in;
pub mod init;
pub mod internal_module;
pub mod list;
pub mod missing_docs;
pub mod omit;
pub mod persistent_lint_log;
pub mod sets;
pub mod tactic_type_check;
pub mod unused_simp_args;
pub mod unused_variables;
pub mod util;
