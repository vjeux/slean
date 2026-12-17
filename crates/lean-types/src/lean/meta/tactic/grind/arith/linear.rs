//! Lean module `Lean.Meta.Tactic.Grind.Arith.Linear`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod action;
pub mod den;
pub mod denote_expr;
pub mod ineq_cnstr;
pub mod internalize;
pub mod inv;
pub mod linear_m;
pub mod mbtc;
pub mod model;
pub mod of_nat_module;
pub mod pp;
pub mod proof;
pub mod propagate_eq;
pub mod reify;
pub mod search;
pub mod search_m;
pub mod struct_id;
pub mod to_expr;
pub mod types;
pub mod util;
pub mod var;
pub mod var_rename;
