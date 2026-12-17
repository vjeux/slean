//! Lean module `Lean.Elab.InfoTree.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Elab.LinterInfoGroup", inductive)]
pub enum LinterInfoGroup {
    #[lean(fn = mk_)]
    Mk,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LinterInfoGroup;
}
