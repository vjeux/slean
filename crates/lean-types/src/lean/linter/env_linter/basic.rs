//! Lean module `Lean.Linter.EnvLinter.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Linter.EnvLinter.EnvLinter")]
pub struct EnvLinter {
    test: lean_obj::Obj,
    no_errors_found: crate::lean::message::MessageData,
    errors_found: crate::lean::message::MessageData,
    is_default: bool,
}

#[lean_obj::lean_struct("Lean.Linter.EnvLinter.NamedEnvLinter")]
pub struct NamedEnvLinter {
    to_env_linter: EnvLinter,
    opt_name: crate::init::prelude::Name,
    decl_name: crate::init::prelude::Name,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EnvLinter;
    pub struct NamedEnvLinter;
}
