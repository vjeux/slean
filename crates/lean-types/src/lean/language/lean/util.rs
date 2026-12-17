//! Lean module `Lean.Language.Lean.Util`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Language.SnapshotTree.foldSnaps.Control")]
#[lean(borrowed(Elim))]
pub enum Control {
    Done,
    Proceed { fold_children: bool },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Control;
}
