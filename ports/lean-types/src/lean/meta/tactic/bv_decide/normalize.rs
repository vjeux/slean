//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod ac;
pub mod and_flatten;
pub mod apply_control_flow;
pub mod basic;
pub mod collect_hyps;
pub mod embedded_constraint;
pub mod enums;
pub mod hyp;
pub mod int_to_bit_vec;
pub mod reduction;
pub mod rewrite;
pub mod short_circuit;
pub mod simproc;
pub mod structures;
pub mod type_analysis;
