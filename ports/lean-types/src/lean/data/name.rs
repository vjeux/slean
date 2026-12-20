//! Lean module `Lean.Data.Name`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Name.RevComponentIterator", trivial)]
#[derive(LeanInhabited)]
#[lean(default =<RevComponentIterator as RevComponentIteratorApi>:: mk (< crate::init::prelude::Name as crate::init::prelude::NameApi>:: anonymous ()))]
pub struct RevComponentIterator {
    rest: crate::init::prelude::Name,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RevComponentIterator;
}
