//! Lean module `Std.Sat.CNF`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod dimacs;
pub mod entails;
pub mod literal;
pub mod negation;
pub mod redundancy;
pub mod relabel;
pub mod relabel_fin;
pub mod sat;
pub mod spec_lemmas;
pub mod unit;
