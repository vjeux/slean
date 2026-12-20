//! Lean module `Lean.Fmt.Formatters.Lean.Parser.Term.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Fmt.StructInstFieldDecl", trivial)]
pub struct StructInstFieldDecl {
    format: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct StructInstFieldDecl;
}
