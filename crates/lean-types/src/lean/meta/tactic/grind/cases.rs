//! Lean module `Lean.Meta.Tactic.Grind.Cases`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.CasesEntry")]
#[derive(LeanInhabited)]
#[lean(default = <CasesEntry as CasesEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), false))]
pub struct CasesEntry {
    decl_name: crate::init::prelude::Name,
    eager: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CasesEntry;
}
