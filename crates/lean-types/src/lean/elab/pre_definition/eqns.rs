//! Lean module `Lean.Elab.PreDefinition.Eqns`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.EqnTypes",
    trivial
)]
pub struct EqnTypes {
    types: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("_private.Lean.Elab.PreDefinition.Eqns.0.Lean.Elab.Eqns.EqnTypesKey")]
#[derive(LeanBEq, LeanHashable)]
pub struct EqnTypesKey {
    decl_name: crate::init::prelude::Name,
    decl_names: lean_obj::LArray<crate::init::prelude::Name>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct EqnTypes;
    pub struct EqnTypesKey;
}
