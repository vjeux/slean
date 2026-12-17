//! Lean module `Lean.Meta.GeneralizeTelescope`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.GeneralizeTelescope.Entry")]
pub struct Entry {
    expr: crate::lean::expr::Expr,
    r#type: crate::lean::expr::Expr,
    modified: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Entry;
}
