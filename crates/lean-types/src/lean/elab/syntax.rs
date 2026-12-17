//! Lean module `Lean.Elab.Syntax`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.ToParserDescrContext")]
pub struct ToParserDescrContext {
    cat_name: crate::init::prelude::Name,
    first: bool,
    left_rec: bool,
    #[lean(scalar = u8)]
    behavior: crate::lean::parser::basic::LeadingIdentBehavior,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ToParserDescrContext;
}
