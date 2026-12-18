//! Lean module `Init.Data.Float.Model.Unpacked.Sign`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Float.Model.UnpackedFloat.Sign")]
#[derive(LeanRepr, LeanBEq)]
#[lean(skip(Elim))]
pub enum Sign {
    Negative,
    Positive,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
