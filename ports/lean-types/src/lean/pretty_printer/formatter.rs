//! Lean module `Lean.PrettyPrinter.Formatter`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.PrettyPrinter.Formatter.Context")]
pub struct Context {
    options: crate::lean::data::options::Options,
    table: crate::lean::data::trie::Trie<lean_obj::LString>,
    cat: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.PrettyPrinter.Formatter.State")]
pub struct FormatterState {
    stx_trav: crate::lean::syntax::Traverser,
    lead_word: lean_obj::LString,
    lead_word_ident: bool,
    is_ungrouped: bool,
    must_be_grouped: bool,
    stack: lean_obj::LArray<crate::init::data::format::basic::Format>,
}

#[lean_obj::lean_struct("Lean.PrettyPrinter.OneLine.State")]
pub struct OneLineState {
    line: crate::init::data::format::basic::Format,
    column: lean_obj::Nat,
    tags: crate::List<crate::Prod<lean_obj::Nat, crate::init::data::format::basic::Format>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct FormatterState;
    pub struct OneLineState;
}
