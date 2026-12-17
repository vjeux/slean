//! Lean module `Lean.Elab.Do.ForwardSyntax`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Do.ForwardArg")]
pub struct ForwardArg {
    binders: lean_obj::LArray<crate::init::prelude::TSyntax>,
    body: crate::init::prelude::TSyntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ForwardArg;
}
