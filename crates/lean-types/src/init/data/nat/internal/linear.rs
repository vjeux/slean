//! Lean module `Init.Data.Nat.Internal.Linear`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Nat.Internal.Linear.Expr")]
#[derive(LeanBEq, LeanRepr, LeanInhabited)]
#[lean(skip(Repr), skip(Elim))]
#[lean(default = <Expr as ExprApi>::num(lean_obj::Nat::from_u64(0)))]
pub enum Expr {
    Num { v: lean_obj::Nat },
    Var { i: lean_obj::Nat },
    Add { a: Expr, b: Expr },
    MulL { k: lean_obj::Nat, a: Expr },
    MulR { a: Expr, k: lean_obj::Nat },
}

#[lean_obj::lean_struct("Nat.Internal.Linear.ExprCnstr")]
#[derive(LeanRepr)]
#[lean(skip(Repr))]
pub struct ExprCnstr {
    eq: bool,
    lhs: Expr,
    rhs: Expr,
}

#[lean_obj::lean_struct("Nat.Internal.Linear.PolyCnstr")]
#[derive(LeanBEq, LeanRepr)]
#[lean(skip(Repr))]
pub struct PolyCnstr {
    eq: bool,
    lhs: crate::List<crate::Prod<lean_obj::Nat, lean_obj::Nat>>,
    rhs: crate::List<crate::Prod<lean_obj::Nat, lean_obj::Nat>>,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Expr;
    pub struct ExprCnstr;
    pub struct PolyCnstr;
}
