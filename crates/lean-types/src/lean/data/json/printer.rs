//! Lean module `Lean.Data.Json.Printer`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemKind")]
pub enum CompressWorkItemKind {
    Json,
    ArrayElem,
    ArrayEnd,
    ObjectField,
    ObjectEnd,
    Comma,
}

#[lean_obj::lean_struct("_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemQueue")]
pub struct CompressWorkItemQueue {
    kinds: lean_obj::LArray<crate::Boxed<CompressWorkItemKind>>,
    values: lean_obj::LArray<crate::lean::data::json::basic::Json>,
    object_field_keys: lean_obj::LArray<lean_obj::LString>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CompressWorkItemQueue;
}
