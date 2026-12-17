//! Lean module `Lake.CLI.BuiltinLint`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lake.BuiltinLint.Mode")]
#[derive(LeanBEq)]
pub enum Mode {
    Report,
    RecordExceptions,
    CodeQuality,
}

#[lean_obj::lean_struct("_private.Lake.CLI.BuiltinLint.0.Lake.BuiltinLint.ExceptionRecord")]
#[derive(LeanInhabited)]
#[lean(inst(Inhabited = "Lake.BuiltinLint.instInhabitedExceptionRecord"))]
#[lean(default = <ExceptionRecord as ExceptionRecordApi>::mk(<crate::init::system::file_path::FilePath as crate::derive::Inhabited>::default_value(), <crate::lean::data::position::Position as crate::derive::Inhabited>::default_value(), <crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous()))]
pub struct ExceptionRecord {
    file: crate::init::system::file_path::FilePath,
    pos: crate::lean::data::position::Position,
    option: crate::init::prelude::Name,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExceptionRecord;
}
