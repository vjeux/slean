//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/DenoteExpr.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the denotation of the solver's
//! constraints over `Sym.Arith`'s, generic over the monad's classes as Lean's is (`RingM`,
//! `ProofM` and `PP`'s monad instantiate it).

use crate::grind::handles::Res;
use crate::sym::arith::denote_expr::{denote_num, denote_poly};
use crate::sym::arith::monad::ArithM;
use lean_obj::Int;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::types::RingApi as _;
use lean_types::prelude::*;
use slean_base::ring::Poly;

names! {
    EQ = "Eq";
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

/// `c.denoteExpr` of an equation whose polynomial is `p`: `p = 0`.
pub fn denote_eq<'a, A: ArithM<'a>>(d: &mut A, p: &Poly) -> Res<Expr> {
    let p = denote_poly(d, p)?;
    let zero = denote_num(d, &Int::from_i64(0))?;
    mk_eq(d, p, zero)
}

/// `c.denoteExpr` of a disequality whose polynomial is `p`: `¬ p = 0`.
pub fn denote_diseq<'a, A: ArithM<'a>>(d: &mut A, p: &Poly) -> Res<Expr> {
    Ok(crate::data::vocab::expr3::mk_not(denote_eq(d, p)?))
}
