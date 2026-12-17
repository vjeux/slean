//! Lean module `Lean.Data.Html.Printer`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.Data.Html.Printer.0.Lean.Html.RenderWorkItemKind")]
pub enum RenderWorkItemKind {
    Html,
    Attr,
    EndAttrs,
    EndElement,
    EndVoidElement,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {}
