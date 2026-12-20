//! Lean module `Lean.Fmt.Formatters.Init.Notation`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("_private.Lean.Fmt.Formatters.Init.Notation.0.Lean.Fmt.EndsInIdent")]
#[derive(LeanInhabited)]
#[lean(default = EndsInIdent::Empty)]
pub enum EndsInIdent {
    Empty,
    EndsInNonIdent,
    EndsInIdent,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
