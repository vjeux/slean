//! Lean module `Lean.Elab.PreDefinition.Structural`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod b_rec_on;
pub mod basic;
pub mod eqns;
pub mod find_rec_arg;
pub mod ind_group_info;
pub mod ind_pred;
pub mod main;
pub mod preprocess;
pub mod rec_arg_info;
pub mod smart_unfolding;
