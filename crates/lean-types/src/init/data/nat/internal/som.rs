//! Lean module `Init.Data.Nat.Internal.SOM`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Nat.Internal.SOM.Expr")]
#[derive(LeanInhabited)]
#[lean(skip(Elim))]
#[lean(default = <Expr as ExprApi>::num(lean_obj::Nat::from_u64(0)))]
pub enum Expr {
    Num { i: lean_obj::Nat },
    Var { v: lean_obj::Nat },
    Add { a: Expr, b: Expr },
    Mul { a: Expr, b: Expr },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Expr;
}
