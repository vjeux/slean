//! Lean module `Lean.Elab.Tactic.Try`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Try.Ctx")]
pub struct Ctx {
    root: crate::init::prelude::TSyntax,
    terminal: bool,
    config: crate::init::r#try::Config,
    original_max_heartbeats: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.Try.TrySuggestionEntry")]
#[derive(LeanInhabited)]
#[lean(default = <TrySuggestionEntry as TrySuggestionEntryApi>::mk(<crate::init::prelude::Name as crate::init::prelude::NameApi>::anonymous(), lean_obj::Nat::from_u64(0)))]
pub struct TrySuggestionEntry {
    name: crate::init::prelude::Name,
    prio: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Ctx;
    pub struct TrySuggestionEntry;
}
