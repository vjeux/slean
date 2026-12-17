//! Lean module `Lean.Linter.PersistentLintLog`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Linter.CodeQualityLogEntry")]
pub struct CodeQualityLogEntry {
    #[lean("linter?")]
    linter_q: crate::Option<crate::init::prelude::Name>,
    entry: crate::lean::linter::code_quality::basic::Entry,
}

#[lean_obj::lean_struct("Lean.Linter.LintEntry")]
pub struct LintEntry {
    linter: crate::init::prelude::Name,
    message: crate::lean::message::SerialMessage,
    #[lean("position?")]
    position_q: crate::Option<crate::lean::data::position::Position>,
    file: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CodeQualityLogEntry;
    pub struct LintEntry;
}
