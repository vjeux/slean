//! Lean module `Lean.Util.CollectFVars`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "Lean.CollectFVars.State",
    ctor = "_private.Lean.Util.CollectFVars.0.Lean.CollectFVars.State.mk"
)]
pub struct State {
    visited:
        crate::lean_std::data::hash_set::basic::HashSet<crate::lean::meta::sym::expr_ptr::ExprPtr>,
    fvar_set: crate::lean_std::data::tree_set::basic::TreeSet<crate::lean::expr::FVarId>,
    fvar_ids: lean_obj::LArray<crate::lean::expr::FVarId>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
