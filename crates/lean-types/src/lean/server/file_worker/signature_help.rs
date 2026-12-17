//! Lean module `Lean.Server.FileWorker.SignatureHelp`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Server.FileWorker.SignatureHelp.CandidateKind")]
pub enum CandidateKind {
    PipeArg,
    TermArg,
    AppArg,
}

#[lean_obj::lean_enum("Lean.Server.FileWorker.SignatureHelp.SearchControl")]
pub enum SearchControl {
    Continue,
    Stop,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
