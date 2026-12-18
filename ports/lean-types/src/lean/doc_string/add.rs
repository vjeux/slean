//! Lean module `Lean.DocString.Add`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.VersoDocResult")]
pub struct VersoDocResult {
    to_verso_doc_string: crate::lean::doc_string::extension::VersoDocString,
    deferred_checks: lean_obj::LArray<crate::lean::doc_string::deferred_check::DeferredCheck>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct VersoDocResult;
}
