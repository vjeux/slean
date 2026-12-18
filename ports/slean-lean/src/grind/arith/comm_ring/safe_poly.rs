//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Arith/CommRing/SafePoly.lean`: the
//! ring's polynomial operations in `RingM`, run through `Sym.Arith`'s `PolyM` (slean-sym's port)
//! under the ring's nonzero characteristic: `toPolyM?`, `mulConstM`, `mulMonM`, `mulM`,
//! `combineM`, S-polynomials (`spolM`), simplification by a polynomial (`simpM?`), and the
//! inverse-numeral variables (`findInvNumeralVar?`). Also `src/Lean/Meta/Tactic/Grind/Arith/CommRing/RingM.lean`'s `nonzeroChar?`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::grind::arith::comm_ring::ring_m::{check_coeff_dvd, get_comm_ring, no_zero_divisors};
use crate::grind::handles::Res;
use crate::m;
use crate::name;
use crate::sym::arith::safe_poly as sym_poly;
use crate::sym::arith::safe_poly::{PolyConfig, PolyConfigApi};
use lean_obj::{Int, Nat};
use lean_types::init::grind::ring::comm_solver::{
    Mon, MonApi, MonView, Poly, PolyApi, PolyView, PowerApi,
};
use lean_types::lean::meta::sym::arith::poly::{SPolResult, SPolResultApi};
use lean_types::lean::meta::sym::arith::types::{CommRingApi, RingApi};
use lean_types::lean::meta::tactic::grind::arith::comm_ring::safe_poly::{
    SimpResult, SimpResultApi,
};
use lean_types::monad::{GoalM, RingM};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};

name! {
    INV_INV = "Inv.inv",
    OF_NAT_OF_NAT = "OfNat.ofNat",
}

fn goal<'b, 'a>(m: &'b mut RingM<'a>) -> &'b mut GoalM<'a> {
    m.inner_mut()
}

/// `nonzeroChar?` (RingM.lean): the ring's characteristic when it is nonzero.
pub fn nonzero_char_q(m: &mut RingM<'_>) -> Res<LOption<Nat>> {
    let ring = get_comm_ring(m)?;
    if let Some(ci) = ring.to_ring().char_inst_q().get() {
        let c = ci.snd();
        if !c.is_zero() {
            return Ok(LOption::some(c.clone()));
        }
    }
    Ok(LOption::none())
}

/// `runPoly`'s configuration: `{ char? := (← nonzeroChar?) }`.
fn poly_config(m: &mut RingM<'_>) -> Res<PolyConfig> {
    let ch = nonzero_char_q(m)?;
    Ok(PolyConfig::mk(
        ch,
        false,
        true,
        LOption::none(),
        LOption::none(),
    ))
}

/// `runPoly!`'s failure.
fn poly_failed<T>(m: &mut RingM<'_>) -> Res<T> {
    crate::grind::handles::throw_error(
        goal(m),
        m!("`grind` internal error, polynomial computation failed"),
    )
}

/// `Expr.toPolyM? e`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Expr.toPolyM?", boxed)]
pub fn expr_to_poly_m_q(
    m: &mut RingM<'_>,
    e: lean_types::init::grind::ring::comm_solver::Expr,
) -> Res<LOption<Poly>> {
    let cfg = poly_config(m)?;
    let r = sym_poly::to_poly_q(crate::grind::handles::sym(goal(m)), &cfg, &e)?;
    Ok(LOption::from_option(r))
}

/// `Poly.mulConstM p k`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulConstM", boxed)]
pub fn poly_mul_const_m(m: &mut RingM<'_>, p: Poly, k: &Int) -> Res<Poly> {
    let cfg = poly_config(m)?;
    Ok(sym_poly::mul_const(&cfg, k, p))
}

/// `Poly.mulMonM p k m`.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.mulMonM", boxed)]
pub fn poly_mul_mon_m(m: &mut RingM<'_>, p: Poly, k: &Int, mon: Mon) -> Res<Poly> {
    let cfg = poly_config(m)?;
    Ok(sym_poly::mul_mon(&cfg, k, mon, p))
}

/// `Poly.mulM p₁ p₂`.
pub fn poly_mul_m(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Poly> {
    let cfg = poly_config(m)?;
    match sym_poly::mul(crate::grind::handles::sym(goal(m)), &cfg, p1, p2)? {
        Some(p) => Ok(p),
        None => poly_failed(m),
    }
}

/// `Poly.combineM p₁ p₂`.
pub fn poly_combine_m(m: &mut RingM<'_>, p1: &Poly, p2: &Poly) -> Res<Poly> {
    let cfg = poly_config(m)?;
    match sym_poly::combine(crate::grind::handles::sym(goal(m)), &cfg, p1, p2)? {
        Some(p) => Ok(p),
        None => poly_failed(m),
    }
}

/// Lean's `/` on `Int` (`Int.ediv`).
fn ediv(a: &Int, b: &Int) -> Int {
    a.ediv(b)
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
    let c1 = ediv(k2, &g);
    let c2 = ediv(&k1.neg(), &g);
    let r1 = poly_mul_mon_m(m, q1.clone(), &c1, mm1.clone())?;
    let r2 = poly_mul_mon_m(m, q2.clone(), &c2, mm2.clone())?;
    let spol = poly_combine_m(m, &r1, &r2)?;
    Ok(SPolResult::mk(spol, c1, mm1, c2, mm2))
}

fn ring_var(m: &mut RingM<'_>, x: &Nat) -> Res<lean_types::lean::expr::Expr> {
    use lean_obj::Value;
    let st = crate::grind::arith::comm_ring::ring_m::get_comm_ring_state(m)?;
    let vars = lean_types::lean::data::persistent_array::PersistentArray::<
        lean_types::lean::expr::Expr,
    >::cast_ref(crate::grind::arith::comm_ring::types::comm_ring_state_vars(
        &st,
    ))
    .clone();
    let i = x.to_u64().map_or(usize::MAX, |v| v as usize);
    match slean_rt::containers::PersistentArrayExt::get(&vars, i) {
        Some(e) => Ok(e.clone()),
        None => crate::grind::handles::panic_m(
            "PANIC at Lean.PersistentArray.get! Lean.Data.PersistentArray:170:4: index out of bounds",
        ),
    }
}

/// `Mon.findInvNumeralVar? m`: a variable of `m` that is the inverse of a numeral.
pub fn mon_find_inv_numeral_var_q(m: &mut RingM<'_>, mon: &Mon) -> Res<LOption<Prod<Nat, Nat>>> {
    let mut cur = mon.clone();
    loop {
        let MonView::Mult { p: pw, m: rest } = cur.view() else {
            return Ok(LOption::none());
        };
        let (pw, rest) = (pw.clone(), rest.clone());
        let e = ring_var(m, pw.x())?;
        let (h, a) = crate::sym::expr_match::safe::spine(&e);
        if let Some([_, _, inner]) = crate::sym::expr_match::safe::app_of(&h, &a, INV_INV.get(), 3)
        {
            let (h2, a2) = crate::sym::expr_match::safe::spine(inner);
            if let Some([_, n, _]) =
                crate::sym::expr_match::safe::app_of(&h2, &a2, OF_NAT_OF_NAT.get(), 3)
            {
                let n = n.clone();
                if let Some(v) = crate::meta::lit_values::exports::get_nat_value_q(
                    crate::grind::handles::meta(goal(m)),
                    &n,
                )?
                .get()
                .cloned()
                {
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

/// Lean's `%` on `Int` (`Int.emod`).
fn emod(a: &Int, b: &Int) -> Int {
    a.emod(b)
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
    let divides = crate::sym::arith::poly::mon_divides(m2, &m1);
    if divides && (!check_coeff || emod(&k1p, k2p) == Int::from_i64(0)) {
        let mm2 = crate::sym::arith::poly::entry_mon_div(m1.clone(), m2.clone());
        let g = gcd_nat_abs(&k1p, k2p);
        let k1 = ediv(k2p, &g);
        let k2 = ediv(&k1p.neg(), &g);
        let a = poly_mul_mon_m(m, p2.clone(), &k2, mm2.clone())?;
        let b = poly_mul_const_m(m, rest1, &k1)?;
        let p = poly_combine_m(m, &a, &b)?;
        return Ok(Some(SimpResult::mk(p, k1, k2, mm2)));
    }
    if divides && k2p.nat_abs() < k1p.nat_abs() {
        // `checkCoeff` holds and `k₂' ∤ k₁'`, so `r ≠ 0`: a Euclidean remainder step, with the
        // truncated quotient and remainder (`Int.tdiv`, `Int.tmod`).
        let mm2 = crate::sym::arith::poly::entry_mon_div(m1.clone(), m2.clone());
        let k2 = k1p.div(k2p).neg();
        let r = k1p.modulo(k2p);
        let a = poly_mul_mon_m(m, p2.clone(), &k2, mm2.clone())?;
        let p = poly_combine_m(m, &a, &rest1)?;
        return Ok(Some(SimpResult::mk(
            Poly::add(r, m1, p),
            Int::from_i64(1),
            k2,
            mm2,
        )));
    }
    let Some(r) = simp_go(m, &rest1, k2p, m2, p2, check_coeff)? else {
        return Ok(None);
    };
    if let Some(ch) = nonzero_char_q(m)?.get().cloned() {
        let k = emod(&k1p.mul(r.k1()), &Int::of_nat(&ch));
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
/// divides. With `checkCoeffDvd` (and zero divisors), `p₁` is never multiplied by a constant
/// `≠ ±1`: the monomial is eliminated when `p₂`'s leading coefficient divides its coefficient, a
/// Euclidean remainder step leaves the truncated remainder when that coefficient is larger in
/// absolute value, and the monomial is skipped otherwise.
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
    let check_coeff = check_coeff_dvd(m)? && !no_zero_divisors(m)?;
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
#[lean_obj::lean_export("Lean.Grind.CommRing.Mon.findInvNumeralVar?", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
pub fn entry_mon_find_inv_numeral_var_q(
    m: &mut RingM<'_>,
    mon: Mon,
) -> Res<LOption<Prod<Nat, Nat>>> {
    mon_find_inv_numeral_var_q(m, &mon)
}
/// `Poly.findInvNumeralVar?`'s C entry signature.
#[lean_obj::lean_export("Lean.Grind.CommRing.Poly.findInvNumeralVar?", boxed, red_arg(x0, x1 borrowed, x2 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, void), red_arg_boxed)]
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
