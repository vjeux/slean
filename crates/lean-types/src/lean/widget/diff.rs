//! Lean module `Lean.Widget.Diff`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiff")]
pub struct ExprDiff {
    changes_before: lean_obj::Obj,
    changes_after: lean_obj::Obj,
}

#[lean_obj::lean_enum("_private.Lean.Widget.Diff.0.Lean.Widget.ExprDiffTag")]
pub enum ExprDiffTag {
    Change,
    Delete,
    Insert,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExprDiff;
}
