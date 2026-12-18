//! Lean module `Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.AndFlattenState"
)]
pub struct AndFlattenState {
    hyps_to_delete: lean_obj::LArray<crate::lean::expr::FVarId>,
    hyps_to_add: lean_obj::LArray<AndHyp>,
    cache: crate::lean_std::data::hash_set::basic::HashSet<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct(
    "_private.Lean.Meta.Tactic.BVDecide.Normalize.AndFlatten.0.Lean.Meta.Tactic.BVDecide.Normalize.AndHyp"
)]
pub struct AndHyp {
    hyp: crate::lean::meta::tactic::assert::Hypothesis,
    original: crate::lean::expr::FVarId,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct AndFlattenState;
    pub struct AndHyp;
}
