//! `Lean.ToExpr` (Lean/ToExpr.lean, Copyright Microsoft Corporation and Lean FRO, Apache 2.0)
//! for lean-derive's derived `ToExpr` instances (spec 002 FR17; Lean's `deriving ToExpr` handler,
//! Lean/Elab/Deriving/ToExpr.lean): the trait the derive implements, and Lean's own instances of
//! the field types derived instances reach, each building the `Expr` Lean's does. A type of
//! universe 0 gives `levelZero` wherever Lean's instance writes `toLevel.{u}`.

use crate::init::prelude::{Name, NameApi};
use crate::lean::expr::{Expr, ExprApi, Literal, LiteralApi};
use crate::lean::level::{Level, LevelApi};
use crate::{List, ListApi, Prod, ProdApi};
use lean_obj::{LArray, LString, Value};

/// `ToExpr α`: `toExpr a`, and `toTypeExpr` (the `Expr` of `α`).
pub trait ToExpr {
    fn to_expr(&self) -> Expr;
    fn to_type_expr() -> Expr;
}

/// `mkConst n (List.replicate k levelZero)`, `n` a dotted name of string components.
pub fn mk_const(n: &str, k: usize) -> Expr {
    let name = n
        .split('.')
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)));
    Expr::r#const(name, List::from_vec(vec![Level::zero(); k]))
}

/// `toExpr s = mkStrLit s`, `toTypeExpr = mkConst ``String`.
impl ToExpr for LString {
    fn to_expr(&self) -> Expr {
        Expr::lit(Literal::str_val(self.clone()))
    }
    fn to_type_expr() -> Expr {
        static TYPE: lean_obj::LeanLazy<Expr> = lean_obj::LeanLazy::new(|| mk_const("String", 0));
        TYPE.get().clone()
    }
}

/// `toExpr as = mkApp2 (mkConst ``List.toArray [u]) type (toExpr as.toList)`, the list through
/// `List`'s instance (`List.toExprAux`: `List.cons type a rest`, ending in `List.nil type`);
/// `toTypeExpr = mkApp (mkConst ``Array [u]) type`.
impl<T: ToExpr + Value> ToExpr for LArray<T> {
    fn to_expr(&self) -> Expr {
        let ty = T::to_type_expr();
        let nil = Expr::app(mk_const("List.nil", 1), ty.clone());
        let cons = Expr::app(mk_const("List.cons", 1), ty.clone());
        let items: Vec<Expr> = self.iter().map(ToExpr::to_expr).collect();
        let list = items
            .into_iter()
            .rev()
            .fold(nil, |rest, a| Expr::app(Expr::app(cons.clone(), a), rest));
        Expr::app(Expr::app(mk_const("List.toArray", 1), ty), list)
    }
    fn to_type_expr() -> Expr {
        Expr::app(mk_const("Array", 1), T::to_type_expr())
    }
}

/// `toExpr ⟨a, b⟩ = mkApp4 (mkConst ``Prod.mk [u, v]) αType βType (toExpr a) (toExpr b)`,
/// `toTypeExpr = mkApp2 (mkConst ``Prod [u, v]) αType βType`.
impl<A: ToExpr + Value, B: ToExpr + Value> ToExpr for Prod<A, B> {
    fn to_expr(&self) -> Expr {
        let c = Expr::app(
            Expr::app(mk_const("Prod.mk", 2), A::to_type_expr()),
            B::to_type_expr(),
        );
        Expr::app(Expr::app(c, self.fst().to_expr()), self.snd().to_expr())
    }
    fn to_type_expr() -> Expr {
        Expr::app(
            Expr::app(mk_const("Prod", 2), A::to_type_expr()),
            B::to_type_expr(),
        )
    }
}
