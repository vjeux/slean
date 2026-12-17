//! Lean module `Std.Sat.AIG`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod cached;
pub mod cached_gates;
pub mod cached_gates_lemmas;
pub mod cached_lemmas;
pub mod cnf;
pub mod r#if;
pub mod lawful_operator;
pub mod lawful_vec_operator;
pub mod lemmas;
pub mod ref_vec;
pub mod ref_vec_operator;
pub mod relabel;
pub mod relabel_nat;
