//! Lean module `Lean.Meta.Constructions`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod b_rec_on;
pub mod cases_on;
pub mod cases_on_same_ctor;
pub mod ctor_elim;
pub mod ctor_idx;
pub mod no_confusion;
pub mod rec_on;
pub mod sparse_cases_on;
pub mod sparse_cases_on_eq;
