//! Lean module `Lean.Elab.ComputedFields`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Elab.ComputedFields.Context")]
pub struct Context {
    to_inductive_val: crate::lean::declaration::InductiveVal,
    lparams: crate::List<crate::lean::level::Level>,
    params: lean_obj::LArray<crate::lean::expr::Expr>,
    comp_fields: lean_obj::LArray<crate::init::prelude::Name>,
    comp_field_vars: lean_obj::LArray<crate::lean::expr::Expr>,
    indices: lean_obj::LArray<crate::lean::expr::Expr>,
    val: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
}
