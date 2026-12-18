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
use crate::grind::arith::comm_ring::types::poly_derivation_p;
use crate::grind::handles::Res;
use crate::name;
use lean_obj::{Int, Nat, Value};
use lean_types::init::grind::ring::comm_solver::{
    Expr as RingExpr, ExprView, Mon, MonView, Poly, PolyView, Power,
};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    DiseqCnstr, DiseqCnstrApi as _, EqCnstr, EqCnstrApi as _, RingApi as _,
};
use lean_types::prelude::*;

name! {
    OF_NAT = "OfNat",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    SEMIRING_OF_NAT = "Lean.Grind.Semiring.ofNat",
    EQ = "Eq",
}

/// `denoteNum k`: the ring numeral `OfNat.ofNat |k|` (its `OfNat` instance synthesized by
/// `Meta.synthInstance?`, else the semiring's `ofNat`), negated through `Neg` when `k < 0`.
pub fn denote_num<'a, A: RingOps<'a>>(d: &mut A, k: &Int) -> Res<Expr> {
    let ring = d.get_ring()?;
    let u = ring.u();
    let ty = ring.r#type();
    let n = crate::data::vocab::expr::mk_raw_nat_lit(k.nat_abs());
    let of_nat_inst = match crate::meta::meta_tactic::calls::synth_instance_q(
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

/// `Power.denoteExpr pw`: the ring variable `x`, raised to `k` unless `k = 1`.
pub fn denote_power<'a, A: RingOps<'a>>(d: &mut A, pw: &Power) -> Res<Expr> {
    let ring = d.get_ring()?;
    let x = vars_get_bang(PersistentArray::<Expr>::cast_ref(ring.vars()), pw.x());
    if pw.k() == &Nat::small(1) {
        return Ok(x);
    }
    Ok(app(
        get_pow_fn(d)?,
        &[&x, &crate::data::vocab::expr::mk_nat_lit(pw.k().clone())],
    ))
}

/// `Mon.denoteExpr mn`.
pub fn denote_mon<'a, A: RingOps<'a>>(d: &mut A, mn: &Mon) -> Res<Expr> {
    match mn.view() {
        MonView::Unit => denote_num(d, &Int::from_i64(1)),
        MonView::Mult { p, m } => {
            let mut acc = denote_power(d, p)?;
            let mut cur = m.clone();
            loop {
                let next = match cur.view() {
                    MonView::Unit => return Ok(acc),
                    MonView::Mult { p, m } => {
                        let f = get_mul_fn(d)?;
                        let pe = denote_power(d, p)?;
                        acc = app(f, &[&acc, &pe]);
                        m.clone()
                    }
                    MonView::_Phantom(..) => unreachable!(),
                };
                cur = next;
            }
        }
        MonView::_Phantom(..) => unreachable!(),
    }
}

/// `Poly.denoteExpr.denoteTerm k mn`.
fn denote_term<'a, A: RingOps<'a>>(d: &mut A, k: &Int, mn: &Mon) -> Res<Expr> {
    if k == &Int::from_i64(1) {
        return denote_mon(d, mn);
    }
    let f = get_mul_fn(d)?;
    let ke = denote_num(d, k)?;
    let me = denote_mon(d, mn)?;
    Ok(app(f, &[&ke, &me]))
}

/// `Poly.denoteExpr p`.
pub fn denote_poly<'a, A: RingOps<'a>>(d: &mut A, p: &Poly) -> Res<Expr> {
    match p.view() {
        PolyView::Num { k } => denote_num(d, k),
        PolyView::Add { k, v, p } => {
            let mut acc = denote_term(d, k, v)?;
            let mut cur = p.clone();
            loop {
                let next = match cur.view() {
                    PolyView::Num { k } => {
                        if k == &Int::from_i64(0) {
                            return Ok(acc);
                        }
                        let f = get_add_fn(d)?;
                        let ke = denote_num(d, k)?;
                        return Ok(app(f, &[&acc, &ke]));
                    }
                    PolyView::Add { k, v, p } => {
                        let f = get_add_fn(d)?;
                        let t = denote_term(d, k, v)?;
                        acc = app(f, &[&acc, &t]);
                        p.clone()
                    }
                    PolyView::_Phantom(..) => unreachable!(),
                };
                cur = next;
            }
        }
        PolyView::_Phantom(..) => unreachable!(),
    }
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

/// `EqCnstr.denoteExpr c`: `c.p = 0`.
pub fn eq_cnstr_denote_expr<'a, A: RingOps<'a>>(d: &mut A, c: &EqCnstr) -> Res<Expr> {
    let p = denote_poly(d, c.p())?;
    let zero = denote_num(d, &Int::from_i64(0))?;
    mk_eq(d, p, zero)
}

/// `PolyDerivation.denoteExpr d`: its polynomial's.
pub fn poly_derivation_denote_expr<'a, A: RingOps<'a>>(
    d: &mut A,
    pd: &lean_types::lean::meta::tactic::grind::arith::comm_ring::types::PolyDerivation,
) -> Res<Expr> {
    denote_poly(d, &poly_derivation_p(pd))
}

/// `DiseqCnstr.denoteExpr c`: `¬ c.d.p = 0`.
pub fn diseq_cnstr_denote_expr<'a, A: RingOps<'a>>(d: &mut A, c: &DiseqCnstr) -> Res<Expr> {
    let p = poly_derivation_denote_expr(d, c.d())?;
    let zero = denote_num(d, &Int::from_i64(0))?;
    let eq = mk_eq(d, p, zero)?;
    Ok(crate::data::vocab::expr3::mk_not(eq))
}
