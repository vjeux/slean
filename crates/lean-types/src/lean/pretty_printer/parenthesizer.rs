//! Lean module `Lean.PrettyPrinter.Parenthesizer`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.PrettyPrinter.Parenthesizer.Context")]
pub struct Context {
    cat: crate::init::prelude::Name,
    force_parens: bool,
}

#[lean_obj::lean_struct("Lean.PrettyPrinter.Parenthesizer.State")]
pub struct State {
    stx_trav: crate::lean::syntax::Traverser,
    cont_prec: crate::Option<lean_obj::Nat>,
    cont_cat: crate::init::prelude::Name,
    min_prec: crate::Option<lean_obj::Nat>,
    trail_prec: crate::Option<lean_obj::Nat>,
    trail_cat: crate::init::prelude::Name,
    visited_token: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct State;
}
