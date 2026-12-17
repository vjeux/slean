//! Lean module `Lean.Meta.Tactic.Cbv`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod builtin_cbv_simprocs;
pub mod cbv_eval_ext;
pub mod cbv_simproc;
pub mod control_flow;
pub mod main;
pub mod opaque;
pub mod theorems_lookup;
pub mod util;
