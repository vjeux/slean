//! Lean module `Lean.Elab.Tactic.Location`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.Tactic.Location")]
pub enum Location {
    Wildcard,
    Targets {
        hypotheses: lean_obj::LArray<crate::init::prelude::Syntax>,
        r#type: bool,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Location;
}
