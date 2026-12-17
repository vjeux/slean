//! Lean module `Lean.Elab.Tactic.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.Context")]
pub struct Context {
    elaborator: crate::init::prelude::Name,
    recover: bool,
}

#[lean_obj::lean_struct("Lean.Elab.Tactic.EvalTacticFailure")]
pub struct EvalTacticFailure {
    exception: crate::lean::exception::Exception,
    state: crate::lean::elab::term::term_elab_m::TacticSavedState,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct EvalTacticFailure;
}
