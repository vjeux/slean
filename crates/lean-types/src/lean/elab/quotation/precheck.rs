//! Lean module `Lean.Elab.Quotation.Precheck`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.Term.Quotation.Precheck.Context", trivial)]
pub struct Context {
    quot_l_ctx: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
}
