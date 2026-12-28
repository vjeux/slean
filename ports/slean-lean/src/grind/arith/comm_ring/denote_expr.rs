//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/DenoteExpr.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the terms of numerals, powers, monomials,
//! polynomials and ring expressions over the current ring's canonical functions, and of the
//! solver's constraints.
//!
//! Generic, as Lean's are, over the monad's classes ([`RingOps`]): `RingM`, `SemiringM`,
//! `ProofM` and `PP`'s monad instantiate them. Safe code over lean-types handles.

use super::arith_insts::{RingOps, vars_get_bang};
use super::functions::{
    app, cl, get_add_fn, get_int_cast_fn, get_mul_fn, get_nat_cast_fn, get_neg_fn, get_pow_fn,
    get_sub_fn,
};
use crate::grind::handles::Res;
use lean_obj::{Int, Nat, Value};
use lean_types::init::grind::ring::comm_solver::{Expr as RingExpr, ExprView};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::RingApi as _;
use lean_types::prelude::*;
use slean_base::number::{Integer, Natural};
use slean_base::ring::{Mon, Poly, Term};
use slean_init::tactics::init::grind::ring::comm_solver::number;

names! {
    OF_NAT = "OfNat";
    OF_NAT_OF_NAT = "OfNat.ofNat";
    SEMIRING_OF_NAT = "Lean.Grind.Semiring.ofNat";
    EQ = "Eq";
}

/// `denoteNum k`: the ring numeral `OfNat.ofNat |k|` (its `OfNat` instance synthesized by
/// `Meta.synthInstance?`, else the semiring's `ofNat`), negated through `Neg` when `k < 0`.
pub fn denote_num<'a, A: RingOps<'a>>(d: &mut A, k: &Int) -> Res<Expr> {
    let ring = d.get_ring()?;
    let u = ring.u();
    let ty = ring.r#type();
    let n = crate::data::vocab::expr::mk_raw_nat_lit(k.nat_abs());
    let of_nat_inst = match crate::tactic::calls::synth_instance_q(
        d.meta(),
        app(cl(OF_NAT.get(), &[u]), &[ty, &n]),
    )? {
        Some(i) => i,
        None => app(
            cl(SEMIRING_OF_NAT.get(), &[u]),
            &[ty, ring.semiring_inst(), &n],
        ),
    };
    let n = app(cl(OF_NAT_OF_NAT.get(), &[u]), &[ty, &n, &of_nat_inst]);
    if k < &Int::from_i64(0) {
        Ok(Expr::app(get_neg_fn(d)?, n))
    } else {
        Ok(n)
    }
}

/// `{ x, k }.denoteExpr`: the ring variable `x`, raised to `k` unless `k = 1`.
fn denote_power<'a, A: RingOps<'a>>(d: &mut A, (x, k): &(Natural, Natural)) -> Res<Expr> {
    let ring = d.get_ring()?;
    let vars = PersistentArray::<Expr>::cast_ref(ring.vars());
    let x = vars_get_bang(vars, &Nat::from(x));
    if *k == Natural::ONE {
        return Ok(x);
    }
    let k = crate::data::vocab::expr::mk_nat_lit(number(k));
    Ok(app(get_pow_fn(d)?, &[&x, &k]))
}

/// `m.denoteExpr`
pub fn denote_mon<'a, A: RingOps<'a>>(d: &mut A, m: &Mon) -> Res<Expr> {
    let powers = m.powers();
    let Some((first, rest)) = powers.split_first() else {
        return denote_num(d, &Int::from_i64(1));
    };
    let mut acc = denote_power(d, first)?;
    for power in rest {
        let f = get_mul_fn(d)?;
        acc = app(f, &[&acc, &denote_power(d, power)?]);
    }
    Ok(acc)
}

/// `Poly.denoteExpr.denoteTerm k m`.
fn denote_term<'a, A: RingOps<'a>>(d: &mut A, (k, m): &Term) -> Res<Expr> {
    if *k == Integer::ONE {
        return denote_mon(d, m);
    }
    let f = get_mul_fn(d)?;
    let k = denote_num(d, &number(k))?;
    Ok(app(f, &[&k, &denote_mon(d, m)?]))
}

/// `p.denoteExpr`
pub fn denote_poly<'a, A: RingOps<'a>>(d: &mut A, p: &Poly) -> Res<Expr> {
    let last = number(p.constant());
    let Some((first, rest)) = p.terms().split_first() else {
        return denote_num(d, &last);
    };
    let mut acc = denote_term(d, first)?;
    for term in rest {
        let f = get_add_fn(d)?;
        acc = app(f, &[&acc, &denote_term(d, term)?]);
    }
    if !p.constant().is_zero() {
        let f = get_add_fn(d)?;
        acc = app(f, &[&acc, &denote_num(d, &last)?]);
    }
    Ok(acc)
}

/// `denoteExprCore getVar e` (private).
fn denote_expr_core<'a, A: RingOps<'a>>(
    d: &mut A,
    var: &dyn Fn(&Nat) -> Expr,
    e: &RingExpr,
) -> Res<Expr> {
    Ok(match e.view() {
        ExprView::Num { k } => denote_num(d, k)?,
        ExprView::NatCast { k } => Expr::app(
            get_nat_cast_fn(d)?,
            crate::data::vocab::expr::mk_nat_lit(k.clone()),
        ),
        ExprView::IntCast { k } => Expr::app(
            get_int_cast_fn(d)?,
            crate::data::vocab::expr3::mk_int_lit(k),
        ),
        ExprView::Var { i } => var(i),
        ExprView::Add { a, b } => {
            let f = get_add_fn(d)?;
            let x = denote_expr_core(d, var, a)?;
            let y = denote_expr_core(d, var, b)?;
            app(f, &[&x, &y])
        }
        ExprView::Sub { a, b } => {
            let f = get_sub_fn(d)?;
            let x = denote_expr_core(d, var, a)?;
            let y = denote_expr_core(d, var, b)?;
            app(f, &[&x, &y])
        }
        ExprView::Mul { a, b } => {
            let f = get_mul_fn(d)?;
            let x = denote_expr_core(d, var, a)?;
            let y = denote_expr_core(d, var, b)?;
            app(f, &[&x, &y])
        }
        ExprView::Pow { a, k } => {
            let f = get_pow_fn(d)?;
            let x = denote_expr_core(d, var, a)?;
            app(f, &[&x, &crate::data::vocab::expr::mk_nat_lit(k.clone())])
        }
        ExprView::Neg { a } => {
            let f = get_neg_fn(d)?;
            let x = denote_expr_core(d, var, a)?;
            Expr::app(f, x)
        }
        ExprView::_Phantom(..) => unreachable!(),
    })
}

/// `Expr.denoteExpr e`: the variables are the current ring's.
pub fn denote_ring_expr<'a, A: RingOps<'a>>(d: &mut A, e: &RingExpr) -> Res<Expr> {
    let ring = d.get_ring()?;
    let vars = PersistentArray::<Expr>::cast_ref(ring.vars()).clone();
    denote_expr_core(d, &|x| vars_get_bang(&vars, x), e)
}

/// `Expr.denoteExpr' vars e`: the variables are `vars`.
pub fn denote_ring_expr_prime<'a, A: RingOps<'a>>(
    d: &mut A,
    vars: &[Expr],
    e: &RingExpr,
) -> Res<Expr> {
    denote_expr_core(
        d,
        &|x| {
            let i = x.to_u64().map_or(usize::MAX, |v| v as usize);
            match vars.get(i) {
                Some(v) => v.clone(),
                None => ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                    ::lean_obj::retype_ref(
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                    ),
                    lean_obj::LString::new(
                        "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
                    ),
                )),
            }
        },
        e,
    )
}

/// `mkEq a b` (private): `a = b` over the ring's type.
fn mk_eq<'a, A: RingOps<'a>>(d: &mut A, a: Expr, b: Expr) -> Res<Expr> {
    use lean_types::lean::level::Level;
    let r = d.get_ring()?;
    let c = Expr::r#const(
        EQ.get().clone(),
        lean_types::List::cons(Level::succ(r.u().clone()), lean_types::List::nil()),
    );
    Ok(Expr::app(Expr::app(Expr::app(c, r.r#type().clone()), a), b))
}

/// `c.denoteExpr` of an equation whose polynomial is `p`: `p = 0`.
pub fn denote_eq<'a, A: RingOps<'a>>(d: &mut A, p: &Poly) -> Res<Expr> {
    let p = denote_poly(d, p)?;
    let zero = denote_num(d, &Int::from_i64(0))?;
    mk_eq(d, p, zero)
}

/// `c.denoteExpr` of a disequality whose polynomial is `p`: `¬ p = 0`.
pub fn denote_diseq<'a, A: RingOps<'a>>(d: &mut A, p: &Poly) -> Res<Expr> {
    Ok(crate::data::vocab::expr3::mk_not(denote_eq(d, p)?))
}
