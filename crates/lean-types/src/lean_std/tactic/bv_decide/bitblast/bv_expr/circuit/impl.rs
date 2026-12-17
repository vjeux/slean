//! Lean module `Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod carry;
pub mod r#const;
pub mod expr;
pub mod operations;
pub mod pred;
pub mod substructure;
pub mod var;
