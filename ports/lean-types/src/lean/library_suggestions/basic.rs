//! Lean module `Lean.LibrarySuggestions.Basic`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.LibrarySuggestions.Config")]
pub struct Config {
    max_suggestions: lean_obj::Nat,
    caller: crate::Option<lean_obj::LString>,
    filter: lean_obj::Obj,
    hint: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.LibrarySuggestions.Suggestion")]
pub struct Suggestion {
    name: crate::init::prelude::Name,
    score: f64,
    flag: crate::Option<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Config;
    pub struct Suggestion;
}
