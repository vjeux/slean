//! Lean module `Lean.Meta.Closure`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Closure.MkValueTypeClosureResult")]
pub struct MkValueTypeClosureResult {
    level_params: lean_obj::LArray<crate::init::prelude::Name>,
    r#type: crate::lean::expr::Expr,
    value: crate::lean::expr::Expr,
    level_args: lean_obj::LArray<crate::lean::level::Level>,
    expr_args: lean_obj::LArray<crate::lean::expr::Expr>,
}

#[lean_obj::lean_struct("Lean.Meta.Closure.ToProcessElement")]
#[derive(LeanInhabited)]
#[lean(default = <ToProcessElement as ToProcessElementApi>::mk(<crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value(), <crate::lean::expr::FVarId as crate::derive::Inhabited>::default_value()))]
pub struct ToProcessElement {
    fvar_id: crate::lean::expr::FVarId,
    new_f_var_id: crate::lean::expr::FVarId,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MkValueTypeClosureResult;
    pub struct ToProcessElement;
}
