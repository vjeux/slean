//! Lean module `Lean.Elab.PreDefinition.Eqns`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.MatchToSplit")]
#[derive(LeanBEq, LeanHashable)]
#[lean(skip(BEq), skip(Hashable))]
pub struct MatchToSplit {
    decl_name: crate::init::prelude::Name,
    levels: lean_obj::LArray<crate::lean::level::Level>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    discrs: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MatchToSplit;
}
