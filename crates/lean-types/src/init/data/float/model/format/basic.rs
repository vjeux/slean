//! Lean module `Init.Data.Float.Model.Format.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Float.Model.Format")]
pub struct Format {
    mantissa_bits_without_implicit: lean_obj::Nat,
    exponent_bits: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Format;
}
