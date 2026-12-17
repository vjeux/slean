//! Lean module `Init.Data.Int.Linear`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Int.Internal.Linear.Expr")]
#[derive(LeanBEq, LeanHashable, LeanRepr, LeanInhabited)]
#[lean(skip(Hashable), skip(Repr), skip(Elim))]
#[lean(default = <Expr as ExprApi>::num(lean_obj::Int::from_i64(0)))]
pub enum Expr {
    Num { v: lean_obj::Int },
    Var { i: lean_obj::Nat },
    Add { a: Expr, b: Expr },
    Sub { a: Expr, b: Expr },
    Neg { a: Expr },
    MulL { k: lean_obj::Int, a: Expr },
    MulR { a: Expr, k: lean_obj::Int },
}

#[lean_obj::lean_enum("Int.Internal.Linear.Poly")]
#[derive(LeanBEq, LeanHashable, LeanRepr)]
#[lean(skip(Hashable), skip(Repr), skip(Elim))]
pub enum Poly {
    Num {
        k: lean_obj::Int,
    },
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
