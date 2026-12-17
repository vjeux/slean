//! Lean module `Lean.Elab.DeclNameGen`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("_private.Lean.Elab.DeclNameGen.0.Lean.Elab.Command.NameGen.MkNameState")]
pub struct MkNameState {
    seen: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
    consts: crate::lean_std::data::tree_set::basic::TreeSet<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MkNameState;
}
