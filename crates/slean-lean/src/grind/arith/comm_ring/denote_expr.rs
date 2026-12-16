//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/DenoteExpr.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the denotation of the solver's
//! constraints over `Sym.Arith`'s, generic over the monad's classes as Lean's is (`RingM`,
//! `ProofM` and `PP`'s monad instantiate it).

use crate::grind::arith::comm_ring::types::poly_derivation_p;
use crate::grind::handles::Res;
use crate::sym::arith::denote_expr::{denote_num, denote_poly};
use crate::sym::arith::monad::ArithM;
use lean_obj::Int;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::RingApi as _;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    DiseqCnstr, DiseqCnstrApi as _, EqCnstr, EqCnstrApi as _, PolyDerivation,
};
use lean_types::prelude::*;

crate::name! {
    EQ = "Eq",
}

/// `mkEq a b` (private): `a = b` over the ring's type.
fn mk_eq<'a, A: ArithM<'a>>(d: &mut A, a: Expr, b: Expr) -> Res<Expr> {
    use lean_types::lean::level::Level;
    let r = d.get_ring()?;
    let c = Expr::r#const(
        EQ.get().clone(),
        lean_types::List::cons(Level::succ(r.u().clone()), lean_types::List::nil()),
    );
    Ok(Expr::app(Expr::app(Expr::app(c, r.r#type().clone()), a), b))
}

/// `c.denoteExpr`: `c.p = 0`.
pub fn eq_cnstr_denote_expr<'a, A: ArithM<'a>>(d: &mut A, c: &EqCnstr) -> Res<Expr> {
    let p = denote_poly(d, c.p())?;
    let zero = denote_num(d, &Int::from_i64(0))?;
    mk_eq(d, p, zero)
}

/// `d.denoteExpr` of a derivation: its polynomial's.
pub fn poly_derivation_denote_expr<'a, A: ArithM<'a>>(d: &mut A, pd: &PolyDerivation) -> Res<Expr> {
    denote_poly(d, &poly_derivation_p(pd))
}

/// `c.denoteExpr` of a disequality: `¬ c.d.p = 0`.
pub fn diseq_cnstr_denote_expr<'a, A: ArithM<'a>>(d: &mut A, c: &DiseqCnstr) -> Res<Expr> {
    let p = poly_derivation_denote_expr(d, c.d())?;
    let zero = denote_num(d, &Int::from_i64(0))?;
    let eq = mk_eq(d, p, zero)?;
    Ok(crate::data::vocab::expr3::mk_not(eq))
}
