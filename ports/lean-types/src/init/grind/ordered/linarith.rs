//! Lean module `Init.Grind.Ordered.Linarith`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_enum("Lean.Grind.Linarith.Expr")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(skip(Hashable), skip(Elim))]
#[lean(default = <Expr as ExprApi>::zero())]
pub enum Expr {
    Zero,
    Var { i: lean_obj::Nat },
    Add { a: Expr, b: Expr },
    Sub { a: Expr, b: Expr },
    Neg { a: Expr },
    NatMul { k: lean_obj::Nat, a: Expr },
    IntMul { k: lean_obj::Int, a: Expr },
}

#[lean_obj::lean_enum("Lean.Grind.Linarith.Poly")]
#[derive(LeanBEq, LeanHashable, LeanRepr)]
#[lean(borrowed(Repr), skip(Hashable), skip(Elim))]
pub enum Poly {
    Nil,
    Add {
        k: lean_obj::Int,
        v: lean_obj::Nat,
        p: Poly,
    },
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Expr;
    pub struct Poly;
}
