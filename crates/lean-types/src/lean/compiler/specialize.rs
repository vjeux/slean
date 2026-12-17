//! Lean module `Lean.Compiler.Specialize`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Compiler.SpecializeAttributeKind")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::compiler::specialize::SpecializeAttributeKind::Specialize)]
pub enum SpecializeAttributeKind {
    Specialize,
    Nospecialize,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
