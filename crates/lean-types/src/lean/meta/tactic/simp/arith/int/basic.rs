//! Lean module `Lean.Meta.Tactic.Simp.Arith.Int.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Simp.Arith.Int.ToLinear.State")]
pub struct State {
    var_map: crate::lean::meta::k_expr_map::KExprMap<lean_obj::Nat>,
    vars: lean_obj::LArray<crate::lean::expr::Expr>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct State;
}
