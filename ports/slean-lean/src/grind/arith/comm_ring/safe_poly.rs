//! Port of Lean v4.35.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SafePoly.lean` (Copyright
//! Amazon.com, Inc. or its affiliates, Apache 2.0): the ring's polynomial operations in `RingM`,
//! interruptible (`checkSystem`, `withIncRecDepth`) and under the ring's nonzero characteristic:
//! `toPolyM?`, `mulConstM`, `mulMonM`, `mulM`, `combineM`, S-polynomials (`spolM`),
//! simplification by a polynomial (`simpM?`), and the inverse-numeral variables
//! (`findInvNumeralVar?`).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::arith::comm_ring::arith_insts::{RingArith, vars_get_bang};
use crate::grind::arith::comm_ring::ring_m::{check_coeff_dvd, no_zero_divisors, nonzero_char};
use crate::grind::handles::{Res, core, with_inc_rec_depth};
use lean_obj::monad::{MonadHandle, ReaderLayer};
use lean_obj::{Int, LString, Nat, Value};
use lean_types::init::grind::ring::comm_solver::{
    Expr as RingExpr, ExprView, Mon, MonApi, MonView, Poly, PolyApi, PolyView, Power, PowerApi,
};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::sym::arith::poly::{SPolResult, SPolResultApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::safe_poly::{
    SimpResult, SimpResultApi,
};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::types::{
    CommRingApi as _, RingApi as _,
};
use lean_types::monad::RingM;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_init::tactics::init::grind::ring::comm_solver as cs;

names! {
    INV_INV = "Inv.inv";
    OF_NAT_OF_NAT = "OfNat.ofNat";
}

/// `withIncRecDepth x` at `RingM`.
fn with_inc_rec_depth_r<R>(m: &mut RingM<'_>, x: impl FnOnce(&mut RingM<'_>) -> Res<R>) -> Res<R> {
    let ctx = m.ctx().clone();
    with_inc_rec_depth(m.inner_mut(), |g| {
        let mut m2 = ReaderLayer::new(&ctx, g.reborrow());
        x(&mut m2)
    })
}

/// `nonzeroChar?` at `RingM`.
fn char_q(m: &mut RingM<'_>) -> Res<Option<Nat>> {
    nonzero_char(&mut RingArith(m))
}

/// `applyChar a` (private): `a % c` in a ring of nonzero characteristic `c`.
fn apply_char(m: &mut RingM<'_>, a: Int) -> Res<Int> {
    Ok(match char_q(m)? {
        Some(c) => a.emod(&Int::of_nat(&c)),
        None => a,
    })
}

/// `addConst p k` (private).
fn add_const(m: &mut RingM<'_>, p: Poly, k: &Int) -> Res<Poly> {
    Ok(match char_q(m)? {
        Some(c) => cs::add_const_c(p, k, c),
        None => cs::add_const(p, k),
    })
}

/// `mulConst k p` (private).
fn mul_const(m: &mut RingM<'_>, k: &Int, p: Poly) -> Res<Poly> {
    Ok(match char_q(m)? {
        Some(c) => cs::mul_const_c(k, p, c),
        None => cs::mul_const(k, p),
    })
}

/// `mulMon k m p` (private).
fn mul_mon(m: &mut RingM<'_>, k: &Int, mon: Mon, p: Poly) -> Res<Poly> {
    Ok(match char_q(m)? {
        Some(c) => cs::mul_mon_c(k, mon, p, c),
        None => cs::mul_mon(k, mon, p),
    })
}

/// `combine p₁ p₂` (private): the sum, its coefficients reduced by the characteristic.
fn combine(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Poly> {
    with_inc_rec_depth_r(m, |m| match (p1.view(), p2.view()) {
        (PolyView::Num { k: k1 }, PolyView::Num { k: k2 }) => {
            Ok(Poly::num(apply_char(m, k1.add(k2))?))
        }
        (PolyView::Num { k: k1 }, PolyView::Add { .. }) => add_const(m, p2.clone(), k1),
        (PolyView::Add { .. }, PolyView::Num { k: k2 }) => add_const(m, p1.clone(), k2),
        (
            PolyView::Add {
                k: k1,
                v: m1,
                p: q1,
            },
            PolyView::Add {
                k: k2,
                v: m2,
                p: q2,
            },
        ) => match cs::grevlex(m1, m2) {
            1 => {
                let k = apply_char(m, k1.add(k2))?;
                if k == Int::from_i64(0) {
                    combine(m, q1, q2)
                } else {
                    let rest = combine(m, q1, q2)?;
                    Ok(Poly::add(k, m1.clone(), rest))
                }
            }
            2 => {
                let rest = combine(m, q1, p2)?;
                Ok(Poly::add(k1.clone(), m1.clone(), rest))
            }
            _ => {
                let rest = combine(m, p1, q2)?;
                Ok(Poly::add(k2.clone(), m2.clone(), rest))
            }
        },
        _ => unreachable!(),
    })
}

/// `mul.go p₂ p₁ acc` (private).
fn mul_go(m: &mut RingM<'_>, p2: &Poly, p1: &Poly, acc: Poly) -> Res<Poly> {
    with_inc_rec_depth_r(m, |m| match p1.view() {
        PolyView::Num { k } => {
            let t = mul_const(m, k, p2.clone())?;
            combine(m, &acc, &t)
        }
        PolyView::Add { k, v, p: rest } => {
            crate::env::core_m_ops::check_system(core(m.inner_mut()), LString::new("grind ring"))?;
            let t = mul_mon(m, k, v.clone(), p2.clone())?;
            let acc = combine(m, &acc, &t)?;
            mul_go(m, p2, rest, acc)
        }
        _ => unreachable!(),
    })
}

/// `mul p₁ p₂` (private).
fn mul(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Poly> {
    mul_go(m, p2, p1, Poly::num(Int::from_i64(0)))
}

/// `pow p k` (private).
fn pow(m: &mut RingM<'_>, p: &Poly, k: &Nat) -> Res<Poly> {
    with_inc_rec_depth_r(m, |m| {
        if k.is_zero() {
            return Ok(Poly::num(Int::from_i64(1)));
        }
        if *k == Nat::small(1) {
            return Ok(p.clone());
        }
        if *k == Nat::small(2) {
            return mul(m, p, p);
        }
        let q = pow(m, p, &k.sub(&Nat::small(1)))?;
        mul(m, p, &q)
    })
}

/// `toPoly e` (private, `OptionT RingM`): `none` when a numeral power's exponent exceeds the
/// `exp` threshold.
fn to_poly(m: &mut RingM<'_>, e: &RingExpr) -> Res<Option<Poly>> {
    macro_rules! opt {
        ($e:expr) => {
            match $e? {
                Some(v) => v,
                None => return Ok(None),
            }
        };
    }
    Ok(Some(match e.view() {
        ExprView::IntCast { k } | ExprView::Num { k } => Poly::num(apply_char(m, k.clone())?),
        ExprView::NatCast { k } => Poly::num(apply_char(m, Int::of_nat(k))?),
        ExprView::Var { i } => cs::poly_of_var(i.clone()),
        ExprView::Add { a, b } => {
            let a = opt!(to_poly(m, a));
            let b = opt!(to_poly(m, b));
            combine(m, &a, &b)?
        }
        ExprView::Mul { a, b } => {
            let a = opt!(to_poly(m, a));
            let b = opt!(to_poly(m, b));
            mul(m, &a, &b)?
        }
        ExprView::Neg { a } => {
            let a = opt!(to_poly(m, a));
            mul_const(m, &Int::from_i64(-1), a)?
        }
        ExprView::Sub { a, b } => {
            let a = opt!(to_poly(m, a));
            let b = opt!(to_poly(m, b));
            let nb = mul_const(m, &Int::from_i64(-1), b)?;
            combine(m, &a, &nb)?
        }
        ExprView::Pow { a, k } => {
            if k.is_zero() {
                Poly::num(Int::from_i64(1))
            } else {
                match a.view() {
                    ExprView::Num { k: n } => {
                        if crate::grind::arith::eval_num::check_exp(
                            crate::grind::handles::grind(m.inner_mut()),
                            k,
                        )?
                        .is_none()
                        {
                            return Ok(None);
                        }
                        let v = slean_init::arith::init::data::int::basic::pow(n, k);
                        Poly::num(apply_char(m, v)?)
                    }
                    ExprView::Var { i } => {
                        cs::of_mon(Mon::mult(Power::mk(i.clone(), k.clone()), Mon::unit()))
                    }
                    _ => {
                        let a = opt!(to_poly(m, a));
                        pow(m, &a, k)?
                    }
                }
            }
        }
        _ => unreachable!(),
    }))
}

/// `Expr.toPolyM? e`: `e` as a polynomial, its coefficients reduced by the characteristic.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPolyM?", boxed)]
pub fn expr_to_poly_m_q(m: &mut RingM<'_>, e: RingExpr) -> Res<LOption<Poly>> {
    Ok(LOption::from_option(to_poly(m, &e)?))
}

/// `Poly.mulConstM p k`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulConstM", boxed)]
pub fn poly_mul_const_m(m: &mut RingM<'_>, p: Poly, k: &Int) -> Res<Poly> {
    mul_const(m, k, p)
}

/// `Poly.mulMonM p k m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMonM", boxed)]
pub fn poly_mul_mon_m(m: &mut RingM<'_>, p: Poly, k: &Int, mon: Mon) -> Res<Poly> {
    mul_mon(m, k, mon, p)
}

/// `Poly.mulM p₁ p₂`.
pub fn poly_mul_m(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Poly> {
    mul(m, p1, p2)
}

/// `Poly.combineM p₁ p₂`.
pub fn poly_combine_m(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Poly> {
    combine(m, p1, p2)
}

/// `Nat.gcd a.natAbs b.natAbs`, as an `Int`.
fn gcd_nat_abs(a: &Int, b: &Int) -> Int {
    Int::of_nat(&a.gcd(b))
}

/// `Poly.spolM p₁ p₂`: the S-polynomial of two non-constant polynomials.
pub fn poly_spol_m(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<SPolResult> {
    let (
        PolyView::Add {
            k: k1,
            v: m1,
            p: q1,
        },
        PolyView::Add {
            k: k2,
            v: m2,
            p: q2,
        },
    ) = (p1.view(), p2.view())
    else {
        // `{}`: the structure's defaults.
        return Ok(SPolResult::mk(
            Poly::num(Int::from_i64(0)),
            Int::from_i64(0),
            Mon::unit(),
            Int::from_i64(0),
            Mon::unit(),
        ));
    };
    let mm = crate::sym::arith::poly::entry_mon_lcm(m1.clone(), m2.clone());
    let mm1 = crate::sym::arith::poly::entry_mon_div(mm.clone(), m1.clone());
    let mm2 = crate::sym::arith::poly::entry_mon_div(mm, m2.clone());
    let g = gcd_nat_abs(k1, k2);
    let c1 = k2.ediv(&g);
    let c2 = k1.neg().ediv(&g);
    let r1 = mul_mon(m, &c1, mm1.clone(), q1.clone())?;
    let r2 = mul_mon(m, &c2, mm2.clone(), q2.clone())?;
    let spol = combine(m, &r1, &r2)?;
    Ok(SPolResult::mk(spol, c1, mm1, c2, mm2))
}

/// `(← getRing).vars[x]!`.
fn ring_var(m: &mut RingM<'_>, x: &Nat) -> Res<Expr> {
    let ring = crate::grind::arith::comm_ring::ring_m::get_comm_ring(m)?;
    Ok(vars_get_bang(
        PersistentArray::<Expr>::cast_ref(ring.to_ring().vars()),
        x,
    ))
}

/// `let_expr P := e`'s discriminant: cleaned of annotations.
fn discr(_m: &mut RingM<'_>, e: &Expr) -> Expr {
    crate::data::vocab::expr2::cleanup_annotations(e)
}

/// `Mon.findInvNumeralVar? m`: a variable of `m` that denotes the inverse of a numeral.
pub fn mon_find_inv_numeral_var_q(m: &mut RingM<'_>, mon: &Mon) -> Res<LOption<Prod<Nat, Nat>>> {
    let mut cur = mon.clone();
    loop {
        let MonView::Mult { p: pw, m: rest } = cur.view() else {
            return Ok(LOption::none());
        };
        let (pw, rest) = (pw.clone(), rest.clone());
        let e = ring_var(m, pw.x())?;
        let e = discr(m, &e);
        let (h, a) = crate::sym::expr_match::safe::spine(&e);
        if let Some([_, _, inner]) = crate::sym::expr_match::safe::app_of(&h, &a, INV_INV.get(), 3)
        {
            let inner = discr(m, inner);
            let (h2, a2) = crate::sym::expr_match::safe::spine(&inner);
            if let Some([_, n, _]) =
                crate::sym::expr_match::safe::app_of(&h2, &a2, OF_NAT_OF_NAT.get(), 3)
            {
                let n = n.clone();
                if let Some(v) = crate::meta::lit_values::get_nat_value_q(
                    crate::grind::handles::meta(m.inner_mut()),
                    &n,
                )? {
                    return Ok(LOption::some(Prod::new(v, pw.x().clone())));
                }
            }
        }
        cur = rest;
    }
}

/// `Poly.findInvNumeralVar? p`.
pub fn poly_find_inv_numeral_var_q(m: &mut RingM<'_>, p: &Poly) -> Res<LOption<Prod<Nat, Nat>>> {
    let mut cur = p.clone();
    loop {
        let PolyView::Add {
            v: mon, p: rest, ..
        } = cur.view()
        else {
            return Ok(LOption::none());
        };
        let (mon, rest) = (mon.clone(), rest.clone());
        if let Some(r) = mon_find_inv_numeral_var_q(m, &mon)?.get().cloned() {
            return Ok(LOption::some(r));
        }
        cur = rest;
    }
}

/// `Poly.simpM?.go? p₁` (with `p₂ = k₂' m₂ + p₂'`).
fn simp_go(
    m: &mut RingM<'_>,
    p1: &Poly,
    k2p: &Int,
    m2: &Mon,
    p2: &Poly,
    check_coeff: bool,
) -> Res<Option<SimpResult>> {
    let PolyView::Add {
        k: k1p,
        v: m1,
        p: rest1,
    } = p1.view()
    else {
        return Ok(None);
    };
    let (k1p, m1, rest1) = (k1p.clone(), m1.clone(), rest1.clone());
    if crate::sym::arith::poly::mon_divides(m2, &m1)
        && (!check_coeff || k1p.emod(k2p) == Int::from_i64(0))
    {
        let mm2 = crate::sym::arith::poly::entry_mon_div(m1.clone(), m2.clone());
        let g = gcd_nat_abs(&k1p, k2p);
        let k1 = k2p.ediv(&g);
        let k2 = k1p.neg().ediv(&g);
        let a = poly_mul_mon_m(m, p2.clone(), &k2, mm2.clone())?;
        let b = poly_mul_const_m(m, rest1, &k1)?;
        let p = poly_combine_m(m, &a, &b)?;
        return Ok(Some(SimpResult::mk(p, k1, k2, mm2)));
    }
    let Some(r) = simp_go(m, &rest1, k2p, m2, p2, check_coeff)? else {
        return Ok(None);
    };
    if let Some(ch) = char_q(m)? {
        let k = k1p.mul(r.k1()).emod(&Int::of_nat(&ch));
        if k == Int::from_i64(0) {
            return Ok(Some(r));
        }
        let p = Poly::add(k, m1, r.p().clone());
        return Ok(Some(r.with_p(p)));
    }
    let p = Poly::add(k1p.mul(r.k1()), m1, r.p().clone());
    Ok(Some(r.with_p(p)))
}

/// `Poly.simpM? p₁ p₂`: `p₁` simplified by `p₂ = 0` at its first monomial `p₂`'s leading one
/// divides.
pub fn poly_simp_m_q(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<LOption<SimpResult>> {
    let PolyView::Add {
        k: k2p,
        v: m2,
        p: rest2,
    } = p2.view()
    else {
        return Ok(LOption::none());
    };
    let (k2p, m2, rest2) = (k2p.clone(), m2.clone(), rest2.clone());
    // (Lean asks for both before it looks at either)
    let has_no_zero_divisors = no_zero_divisors(m)?;
    let check_coeff = check_coeff_dvd(m)? && !has_no_zero_divisors;
    Ok(LOption::from_option(simp_go(
        m,
        p1,
        &k2p,
        &m2,
        &rest2,
        check_coeff,
    )?))
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `Poly.mulM`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulM", boxed)]
pub fn entry_poly_mul_m(m: &mut RingM<'_>, p1: Poly, p2: Poly) -> Res<Poly> {
    poly_mul_m(m, &p1, &p2)
}
/// `Poly.combineM`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.combineM", boxed)]
pub fn entry_poly_combine_m(m: &mut RingM<'_>, p1: Poly, p2: Poly) -> Res<Poly> {
    poly_combine_m(m, &p1, &p2)
}
/// `Poly.spolM`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.spolM", boxed)]
pub fn entry_poly_spol_m(m: &mut RingM<'_>, p1: Poly, p2: Poly) -> Res<SPolResult> {
    poly_spol_m(m, &p1, &p2)
}
/// `Mon.findInvNumeralVar?`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.findInvNumeralVar?", boxed)]
pub fn entry_mon_find_inv_numeral_var_q(
    m: &mut RingM<'_>,
    mon: Mon,
) -> Res<LOption<Prod<Nat, Nat>>> {
    mon_find_inv_numeral_var_q(m, &mon)
}
/// `Poly.findInvNumeralVar?`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.findInvNumeralVar?", boxed)]
pub fn entry_poly_find_inv_numeral_var_q(
    m: &mut RingM<'_>,
    p: Poly,
) -> Res<LOption<Prod<Nat, Nat>>> {
    poly_find_inv_numeral_var_q(m, &p)
}
/// `Poly.simpM?`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.simpM?", boxed)]
pub fn entry_poly_simp_m_q(m: &mut RingM<'_>, p1: Poly, p2: Poly) -> Res<LOption<SimpResult>> {
    poly_simp_m_q(m, &p1, &p2)
}
