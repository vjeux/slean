//! Lean module `Lean.Server.Snapshots`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.Snapshots.Snapshot")]
pub struct Snapshot {
    stx: crate::init::prelude::Syntax,
    mp_state: crate::lean::parser::module::ModuleParserState,
    cmd_state: crate::lean::elab::command::State,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Snapshot;
}
