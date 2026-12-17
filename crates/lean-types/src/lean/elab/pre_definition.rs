//! Lean module `Lean.Elab.PreDefinition`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod basic;
pub mod eq_unfold;
pub mod eqns;
pub mod eqns_utils;
pub mod fixed_params;
pub mod main;
pub mod mk_inhabitant;
pub mod mutual;
pub mod partial_fixpoint;
pub mod structural;
pub mod termination_hint;
pub mod termination_measure;
pub mod wf;
