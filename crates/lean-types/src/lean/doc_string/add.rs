//! Lean module `Lean.DocString.Add`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.VersoDocResult")]
pub struct VersoDocResult {
    to_verso_doc_string: crate::lean::doc_string::extension::VersoDocString,
    deferred_checks: lean_obj::LArray<crate::lean::doc_string::deferred_check::DeferredCheck>,
}

#[lean_obj::lean_enum("Lean.VersoDocstringMarkup")]
pub enum VersoDocstringMarkup {
    Document { doc: crate::init::prelude::TSyntax },
    ParseFailure { text: crate::init::prelude::Syntax },
}

#[lean_obj::lean_struct("Lean.VersoDocstringView")]
pub struct VersoDocstringView {
    opener: crate::init::prelude::Syntax,
    markup: VersoDocstringMarkup,
    closer: crate::init::prelude::Syntax,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct VersoDocResult;
    pub struct VersoDocstringMarkup;
    pub struct VersoDocstringView;
}
