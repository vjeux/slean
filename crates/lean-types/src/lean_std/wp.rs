//! Lean module `Std.WP`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}

pub mod assertion;
pub mod basic;
pub mod conjunctive;
pub mod e_post_slot;
pub mod e_stack;
pub mod frame;
pub mod gadget;
pub mod monad;
pub mod tactic;
pub mod triple;
