//! Lean module `Lean.Meta.Tactic.Grind.Arith.Cutsat`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod action;
pub mod comm_ring;
pub mod dvd_cnstr;
pub mod eq_cnstr;
pub mod inv;
pub mod kinds {}
pub mod le_cnstr;
pub mod mbtc;
pub mod model;
pub mod nat;
pub mod norm;
pub mod proof;
pub mod reorder_vars;
pub mod search;
pub mod search_m;
pub mod to_int_info;
pub mod types;
pub mod util;
pub mod var;
pub mod var_rename;
