//! Lean module `Lean.DocString.Formatter`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.ListKind")]
#[derive(LeanBEq)]
pub enum ListKind {
    Ordered,
    Unordered,
}

#[lean_obj::lean_struct("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.MarkerChoice")]
pub struct MarkerChoice {
    #[lean(scalar = u8)]
    kind: ListKind,
    alternate: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MarkerChoice;
}
