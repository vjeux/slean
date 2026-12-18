//! Lean module `Lean.Util.CollectMVars`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "Lean.CollectMVars.State",
    ctor = "_private.Lean.Util.CollectMVars.0.Lean.CollectMVars.State.mk"
)]
pub struct State {
    visited:
        crate::lean_std::data::hash_set::basic::HashSet<crate::lean::meta::sym::expr_ptr::ExprPtr>,
    mvar_set: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::MVarId>,
    result: lean_obj::LArray<crate::lean::expr::MVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
