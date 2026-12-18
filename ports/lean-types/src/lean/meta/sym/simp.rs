//! Lean module `Lean.Meta.Sym.Simp`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod app;
pub mod arith;
pub mod attr;
pub mod congr_info;
pub mod control_flow;
pub mod debug;
pub mod discharger;
pub mod discr_tree;
pub mod eval_ground;
pub mod forall;
pub mod goal;
pub mod have;
pub mod lambda;
pub mod main;
pub mod reduce;
pub mod register_command;
pub mod result;
pub mod rewrite;
pub mod simp_m;
pub mod simproc;
pub mod telescope;
pub mod theorems;
pub mod theorems_lookup;
pub mod variant;
