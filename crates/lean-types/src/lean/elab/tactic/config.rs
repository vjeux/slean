//! Lean module `Lean.Elab.Tactic.Config`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Tactic.ConfigItemView")]
pub struct ConfigItemView {
    r#ref: crate::init::prelude::Syntax,
    option: crate::init::prelude::TSyntax,
    value: crate::init::prelude::TSyntax,
    bool: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ConfigItemView;
}
