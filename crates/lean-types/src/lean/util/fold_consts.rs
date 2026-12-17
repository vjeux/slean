//! Lean module `Lean.Util.FoldConsts`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Expr.FoldConstsImpl.State")]
pub struct State {
    visited: lean_obj::Obj,
    visited_consts: crate::lean_std::data::hash_set::basic::HashSet<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
