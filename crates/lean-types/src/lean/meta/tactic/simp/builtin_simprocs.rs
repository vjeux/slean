//! Lean module `Lean.Meta.Tactic.Simp.BuiltinSimprocs`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod array;
pub mod bit_vec;
pub mod char;
pub mod core;
pub mod ctor_idx;
pub mod fin;
pub mod int;
pub mod list;
pub mod method_specs;
pub mod nat;
pub mod s_int;
pub mod string;
pub mod u_int;
pub mod util;
