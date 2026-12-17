//! Lean module `Init.Grind`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod ac;
pub mod annotated;
pub mod attr;
pub mod cases;
pub mod config;
pub mod ext;
pub mod field_norm_num;
pub mod homo;
pub mod injective;
pub mod interactive;
pub mod lemmas;
pub mod lint;
pub mod module;
pub mod norm;
pub mod offset;
pub mod order;
pub mod ordered;
pub mod pp;
pub mod propagator;
pub mod ring;
pub mod tactics;
pub mod to_int;
pub mod util;
