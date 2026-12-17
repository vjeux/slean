//! Lean module `Lean.Meta.Tactic.Grind.MBTC`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Meta.Grind.MBTC.Context")]
pub struct Context {
    is_interpreted: lean_obj::Obj,
    has_theory_var: lean_obj::Obj,
    eq_assignment: lean_obj::Obj,
}

#[lean_obj::lean_struct("_private.Lean.Meta.Tactic.Grind.MBTC.0.Lean.Meta.Grind.Key", trivial)]
#[derive(LeanBEq, LeanHashable)]
pub struct Key {
    mask: crate::lean::expr::Expr,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Context;
    pub struct Key;
}
