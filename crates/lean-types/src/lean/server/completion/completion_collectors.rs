//! Lean module `Lean.Server.Completion.CompletionCollectors`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.Context"
)]
pub struct Context {
    uri: lean_obj::LString,
    pos: crate::lean::data::lsp::basic_aux::Position,
    completion_info_pos: lean_obj::Nat,
}

#[lean_obj::lean_struct(
    "_private.Lean.Server.Completion.CompletionCollectors.0.Lean.Server.Completion.State",
    trivial
)]
pub struct State {
    items: lean_obj::LArray<crate::lean::data::lsp::language_features::ResolvableCompletionItem>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}
