//! Lean module `Lean.Compiler.IR.CompilerM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.IR.LogEntry")]
pub enum LogEntry {
    Step {
        cls: crate::init::prelude::Name,
        decls: lean_obj::LArray<crate::lean::compiler::ir::basic::Decl>,
    },
    Message {
        msg: crate::init::data::format::basic::Format,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LogEntry;
}
