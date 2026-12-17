//! Lean module `Lean.Elab.Frontend`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Frontend.Context", trivial)]
pub struct Context {
    input_ctx: crate::lean::parser::types::InputContext,
}

#[lean_obj::lean_struct("Lean.Elab.Frontend.State")]
pub struct State {
    command_state: crate::lean::elab::command::State,
    parser_state: crate::lean::parser::module::ModuleParserState,
    cmd_pos: crate::init::prelude::PosRaw,
    commands: lean_obj::LArray<crate::init::prelude::Syntax>,
}

#[lean_obj::lean_struct("Lean.Elab.IncrementalState")]
pub struct IncrementalState {
    to_state: State,
    input_ctx: crate::lean::parser::types::InputContext,
    initial_snap: crate::lean::language::lean::types::CommandParsedSnapshot,
}

#[lean_obj::lean_struct("_private.Lean.Elab.Frontend.0.Lean.Elab.IncrSnapshot")]
pub struct IncrSnapshot {
    snap: crate::lean::language::lean::types::HeaderParsedSnapshot,
    init_mod_idxs: lean_obj::LArray<lean_obj::Nat>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
    pub struct IncrementalState;
    pub struct IncrSnapshot;
}
