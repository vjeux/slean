//! Lean module `Lean.Elab.ConfigEval`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod builtins;
pub mod commands;
pub mod derive_eval_config_item;
pub mod derive_eval_expr;
pub mod derive_eval_term;
pub mod extra;
pub mod instances;
pub mod meta_instances;
pub mod types;
pub mod util;
