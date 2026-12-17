//! Lean module `Init.Grind.Homo`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod bit_vec;
pub mod extra;
pub mod fin;
pub mod i_size;
pub mod int16;
pub mod int32;
pub mod int64;
pub mod int8;
pub mod u_int16;
pub mod u_int32;
pub mod u_int64;
pub mod u_int8;
pub mod u_size;
