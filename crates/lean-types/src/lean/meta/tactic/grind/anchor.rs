//! Lean module `Lean.Meta.Tactic.Grind.Anchor`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.ExprWithAnchor")]
pub struct ExprWithAnchor {
    e: crate::lean::expr::Expr,
    anchor: u64,
}

#[lean_obj::lean_struct("Lean.Meta.Grind.HasAnchor", trivial)]
pub struct HasAnchor<T0> {
    get_anchor: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ExprWithAnchor;
    pub struct HasAnchor<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
