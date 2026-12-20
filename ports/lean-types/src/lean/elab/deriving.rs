//! Lean module `Lean.Elab.Deriving`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod b_eq;
pub mod basic;
pub mod dec_eq;
pub mod from_to_json;
pub mod hashable;
pub mod inhabited;
pub mod lawful_b_eq;
pub mod meta;
pub mod nonempty;
pub mod ord;
pub mod refl_b_eq;
pub mod repr;
pub mod size_of;
pub mod to_expr;
pub mod type_name;
pub mod util;
