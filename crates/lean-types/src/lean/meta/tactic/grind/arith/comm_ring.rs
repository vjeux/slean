//! Lean module `Lean.Meta.Tactic.Grind.Arith.CommRing`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod action;
pub mod denote_expr;
pub mod eq_cnstr;
pub mod internalize;
pub mod inv;
pub mod non_comm_ring_m;
pub mod non_comm_semiring_m;
pub mod power;
pub mod pp;
pub mod proof;
pub mod reify;
pub mod ring_id;
pub mod ring_m;
pub mod safe_poly;
pub mod semiring_m;
pub mod types;
