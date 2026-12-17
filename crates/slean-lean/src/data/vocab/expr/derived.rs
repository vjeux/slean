//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instReprExpr.repr`.
#[lean_obj::lean_export("Lean.instReprExpr.repr", boxed)]
pub fn lean_inst_repr_expr_repr(x: lean_types::lean::expr::Expr,
        prec: &lean_obj::Nat) -> lean_types::init::data::format::basic::Format {
    Repr::repr_prec::<Rt>(&x, lean_types::derive::prec_of(prec))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.instReprExpr.repr`.
    pap fn lean_inst_repr_expr_closure() -> lean_obj::closure::Closure = "l_Lean_instReprExpr_repr___boxed" / 2;
}
/// `Lean.instReprExpr`: the closure over its one method.
#[lean_obj::lean_export("Lean.instReprExpr", module = "Lean.Expr")]
pub fn lean_inst_repr_expr() -> lean_types::init::data::repr::Repr<lean_types::lean::expr::Expr> {
    <lean_types::init::data::repr::Repr<lean_types::lean::expr::Expr> as lean_types::init::data::repr::ReprApi<lean_types::lean::expr::Expr>>::mk(
        lean_obj::Value::into_obj(lean_inst_repr_expr_closure()))
}
lean_types::lean_elim! {
    /// `Lean.Expr.mdata.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.mdata.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_mdata_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.fvar.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.fvar.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_fvar_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.bvar.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.bvar.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_bvar_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.sort.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.sort.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_sort_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.const.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.const.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_const_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.letE.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.letE.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_let_e_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.lit.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.lit.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_lit_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.lam.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.lam.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_lam_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.ctorElim", erased = [0, 3], boxed, red_arg(x2, x4), types(x1 = "&lean_obj::Nat", x2 = "lean_types::lean::expr::Expr", x4 = "lean_obj::Obj"))] pub fn lean_expr_ctor_elim<A2, A3, A5>(_x_2: &A2, x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.forallE.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.forallE.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_forall_e_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.mvar.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.mvar.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_mvar_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.app.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.app.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_app_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
lean_types::lean_elim! {
    /// `Lean.Expr.proj.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lean.Expr.proj.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_types::lean::expr::Expr", x3 = "lean_obj::Obj"))] pub fn lean_expr_proj_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    4 => (0, 1), 5 => (0, 1), 6 => ([o 0] [o 1] [o 2] [s u8 0]), 7 => ([o 0] [o 1] [o 2] [s u8 0]), 8 => (
        [o 0] [o 1] [o 2] [o 3] [s u8 0]), 9 => (0), 10 => (0, 1), 11 => (0, 1, 2), _ => (0)
}
}
