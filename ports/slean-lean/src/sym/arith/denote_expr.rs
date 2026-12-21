//! Port of Lean v4.36.0's `src/Lean/Meta/Sym/Arith/DenoteExpr.lean` (Copyright Amazon.com,
//! Inc. or its affiliates, Apache 2.0): the terms of numerals, monomials, polynomials and
//! ring and semiring expressions over the structure's canonical functions.
//!
//! Generic, as Lean's are, over the monad's classes ([`crate::sym::arith::monad::ArithM`]): the
//! normalizer calls them at `NormM`, grind's ring solver at its own monads. Safe code over
//! lean-types handles.

use crate::name;
use crate::sym::arith::functions::{
    app, cl, get_add_fn, get_add_fn_p, get_int_cast_fn, get_mul_fn, get_mul_fn_p, get_nat_cast_fn,
    get_nat_cast_fn_p, get_neg_fn, get_pow_fn, get_pow_fn_p, get_sub_fn,
};
use crate::sym::arith::monad::ArithM;
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{
    Expr as RingExpr, ExprView, Mon, MonView, Poly, PolyView, Power,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

name! {
    OF_NAT = "OfNat",
    OF_NAT_OF_NAT = "OfNat.ofNat",
    SEMIRING_OF_NAT = "Lean.Grind.Semiring.ofNat",
}

/// The `OfNat type n` instance, or the semiring's `ofNat` field.
fn of_nat_lit<'a, A: ArithM<'a>>(
    d: &mut A,
    u: &lean_types::lean::level::Level,
    ty: &Expr,
    semiring_inst: &Expr,
    n: &Nat,
) -> Res<Expr> {
    let n = crate::data::vocab::expr::mk_raw_nat_lit(n.clone());
    let inst = match d.synth_instance_q(app(cl(OF_NAT.get(), &[u]), &[ty, &n]))? {
        Some(i) => i,
        None => app(cl(SEMIRING_OF_NAT.get(), &[u]), &[ty, semiring_inst, &n]),
    };
    Ok(app(cl(OF_NAT_OF_NAT.get(), &[u]), &[ty, &n, &inst]))
}

/// `denoteNum k` (a ring numeral, negated through `Neg`).
pub fn denote_num<'a, A: ArithM<'a>>(d: &mut A, k: &Int) -> Res<Expr> {
    let ring = d.get_ring()?;
    let e = of_nat_lit(
        d,
        ring.u(),
        ring.r#type(),
        ring.semiring_inst(),
        &k.nat_abs(),
    )?;
    if k < &Int::from_i64(0) {
        Ok(Expr::app(get_neg_fn(d)?, e))
    } else {
        Ok(e)
    }
}

/// `denotePower pw`.
pub fn denote_power<'a, A: ArithM<'a>>(d: &mut A, pw: &Power) -> Res<Expr> {
    let x = d.get_var(pw.x())?;
    if pw.k() == &Nat::small(1) {
        return Ok(x);
    }
    Ok(app(
        get_pow_fn(d)?,
        &[&x, &crate::data::vocab::expr::mk_nat_lit(pw.k().clone())],
    ))
}

/// `denoteMon mn`.
pub fn denote_mon<'a, A: ArithM<'a>>(d: &mut A, mn: &Mon) -> Res<Expr> {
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

/// `denotePoly.denoteTerm k mn`.
fn denote_term<'a, A: ArithM<'a>>(d: &mut A, k: &Int, mn: &Mon) -> Res<Expr> {
    if k == &Int::from_i64(1) {
        return denote_mon(d, mn);
    }
    let f = get_mul_fn(d)?;
    let ke = denote_num(d, k)?;
    let me = denote_mon(d, mn)?;
    Ok(app(f, &[&ke, &me]))
}

/// `denotePoly p`.
pub fn denote_poly<'a, A: ArithM<'a>>(d: &mut A, p: &Poly) -> Res<Expr> {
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

/// `denoteRingExprCore getVarExpr e` (private), the variables given by `var`.
fn denote_ring_expr_core<'a, A: ArithM<'a>>(
    d: &mut A,
    var: &mut dyn FnMut(&mut A, &Nat) -> Res<Expr>,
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
        ExprView::Var { i } => var(d, i)?,
        ExprView::Add { a, b } => {
            let f = get_add_fn(d)?;
            let (x, y) = (
                denote_ring_expr_core(d, var, a)?,
                denote_ring_expr_core(d, var, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Sub { a, b } => {
            let f = get_sub_fn(d)?;
            let (x, y) = (
                denote_ring_expr_core(d, var, a)?,
                denote_ring_expr_core(d, var, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Mul { a, b } => {
            let f = get_mul_fn(d)?;
            let (x, y) = (
                denote_ring_expr_core(d, var, a)?,
                denote_ring_expr_core(d, var, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Pow { a, k } => {
            let f = get_pow_fn(d)?;
            let x = denote_ring_expr_core(d, var, a)?;
            app(f, &[&x, &crate::data::vocab::expr::mk_nat_lit(k.clone())])
        }
        ExprView::Neg { a } => {
            let f = get_neg_fn(d)?;
            let x = denote_ring_expr_core(d, var, a)?;
            Expr::app(f, x)
        }
        ExprView::_Phantom(..) => unreachable!(),
    })
}

/// `denoteRingExpr e`, the variables of the run.
pub fn denote_ring_expr<'a, A: ArithM<'a>>(d: &mut A, e: &RingExpr) -> Res<Expr> {
    denote_ring_expr_core(d, &mut |d, x| d.get_var(x), e)
}

/// `denoteRingExpr' vars e`.
pub fn denote_ring_expr_prime<'a, A: ArithM<'a>>(
    d: &mut A,
    vars: &[Expr],
    e: &RingExpr,
) -> Res<Expr> {
    denote_ring_expr_core(
        d,
        &mut |_, x| {
            let i = x.to_u64().map_or(usize::MAX, |v| v as usize);
            Ok(match vars.get(i) {
                Some(v) => v.clone(),
                None => {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    Expr::bvar(Nat::small(0))
                }
            })
        },
        e,
    )
}

/// `denoteNatNum k` (a semiring numeral).
pub fn denote_nat_num<'a, A: ArithM<'a>>(d: &mut A, k: &Nat) -> Res<Expr> {
    let sr = d.get_semiring()?;
    of_nat_lit(d, sr.u(), sr.r#type(), sr.semiring_inst(), k)
}

/// `denoteSemiringExpr' vars e`.
pub fn denote_semiring_expr_prime<'a, A: ArithM<'a>>(
    d: &mut A,
    vars: &[Expr],
    e: &RingExpr,
) -> Res<Expr> {
    Ok(match e.view() {
        ExprView::Num { k } => {
            if k < &Int::from_i64(0) {
                let msg = crate::m!("internal error: negative numeral in semiring expression");
                return crate::meta::imports::throw_error_meta(d.meta(), msg);
            }
            denote_nat_num(d, &k.nat_abs())?
        }
        ExprView::NatCast { k } => Expr::app(
            get_nat_cast_fn_p(d)?,
            crate::data::vocab::expr::mk_nat_lit(k.clone()),
        ),
        ExprView::Var { i } => {
            let i = i.to_u64().map_or(usize::MAX, |v| v as usize);
            match vars.get(i) {
                Some(v) => v.clone(),
                None => {
                    crate::sym::sym_m::lean_panic("Error: index out of bounds");
                    Expr::bvar(Nat::small(0))
                }
            }
        }
        ExprView::Add { a, b } => {
            let f = get_add_fn_p(d)?;
            let (x, y) = (
                denote_semiring_expr_prime(d, vars, a)?,
                denote_semiring_expr_prime(d, vars, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Mul { a, b } => {
            let f = get_mul_fn_p(d)?;
            let (x, y) = (
                denote_semiring_expr_prime(d, vars, a)?,
                denote_semiring_expr_prime(d, vars, b)?,
            );
            app(f, &[&x, &y])
        }
        ExprView::Pow { a, k } => {
            let f = get_pow_fn_p(d)?;
            let x = denote_semiring_expr_prime(d, vars, a)?;
            app(f, &[&x, &crate::data::vocab::expr::mk_nat_lit(k.clone())])
        }
        ExprView::Sub { .. } | ExprView::Neg { .. } | ExprView::IntCast { .. } => {
            let msg = crate::m!("internal error: ring operation in semiring expression");
            return crate::meta::imports::throw_error_meta(d.meta(), msg);
        }
        ExprView::_Phantom(..) => unreachable!(),
    })
}
