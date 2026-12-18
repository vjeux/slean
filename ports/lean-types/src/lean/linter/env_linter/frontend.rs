//! Lean module `Lean.Linter.EnvLinter.Frontend`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Linter.EnvLinter.LintVerbosity")]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::linter::env_linter::frontend::LintVerbosity::Low)]
pub enum LintVerbosity {
    Low,
    Medium,
    High,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LintVerbosity;
}
