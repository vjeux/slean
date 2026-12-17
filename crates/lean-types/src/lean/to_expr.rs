//! Lean module `Lean.ToExpr`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.ToExpr")]
pub struct ToExpr<T0> {
    to_expr: lean_obj::Obj,
    to_type_expr: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ToExpr<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
