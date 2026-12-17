//! Lean module `Init.Grind.AC`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.Grind.AC.Expr")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(skip(Hashable), skip(Elim))]
#[lean(default = <Expr as ExprApi>::var(lean_obj::Nat::from_u64(0)))]
pub enum Expr {
    Var { x: lean_obj::Nat },
    Op { lhs: Expr, rhs: Expr },
}

#[lean_obj::lean_enum("Lean.Grind.AC.Seq")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(skip(Hashable), skip(Elim))]
#[lean(default = <Seq as SeqApi>::var(lean_obj::Nat::from_u64(0)))]
pub enum Seq {
    Var { x: lean_obj::Nat },
    Cons { x: lean_obj::Nat, s: Seq },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Expr;
    pub struct Seq;
}
