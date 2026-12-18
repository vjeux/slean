//! Lean module `Lean.Elab.Tactic.VCGen`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod binder_name;
pub mod context;
pub mod driver;
pub mod entails;
pub mod excess_args_frame;
pub mod frame_proc;
pub mod frame_proc_attr;
pub mod frontend;
pub mod lattice_op;
pub mod r_intro_attr;
pub mod reduce;
pub mod rule_cache;
pub mod rule_construction;
pub mod solve;
pub mod spec_db;
pub mod util;
pub mod wp_app;
