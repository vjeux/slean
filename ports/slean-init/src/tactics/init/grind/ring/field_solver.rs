//! Port of Lean v4.36.0's `src/Init/Grind/Ring/FieldSolver.lean` (Copyright Lean FRO, LLC, Apache 2.0): the field normalizer's elimination
//! of inverses, `x⁻¹` atoms cancelled against `x` and numeral inverses cleared into a denominator (`PolyQ`: here the polynomial and that
//! number), on blocks ([`slean_base::ring`], spec 027 FR82). A program that calls Lean's functions runs Lean's own code.

use super::comm_solver::{cancel_var_onto, number};
use lean_obj::Nat;
use slean_base::heartbeats::{as_int, in_place, nat};
use slean_base::number::{Cut, Integer, Natural};
use slean_base::ring::{Modulo, Mon as Monomial, Poly as Polynomial, Term};
use std::cmp::Ordering;

const NONE: Modulo<'static> = Modulo(None);

/// `Mon.cancelInv x y m`: `x ^ a * y ^ b` in `m` (`y` denoting `x⁻¹`) cancelled down to the difference of the exponents.
fn cancel_inv(x: &Natural, y: &Natural, m: &Monomial) -> Monomial {
    let (a, b) = (m.degree_of(x), m.degree_of(y));
    if x == y || a.is_zero() || b.is_zero() {
        return m.clone();
    }
    let rest = m.cancel_var(x).cancel_var(y);
    let left = match a.cmp(&b) {
        Ordering::Less => (y.clone(), &b - &a),
        Ordering::Greater => (x.clone(), &a - &b),
        Ordering::Equal => return rest,
    };
    Monomial::new(vec![left]).mul_fuel(&rest, Cut::new(None))
}

/// `Poly.cancelInv.go x y p acc`: each monomial of `p` cancelled, the terms inserted into `acc`.
fn cancel_inv_onto(x: &Natural, y: &Natural, p: &Polynomial, acc: Polynomial) -> Polynomial {
    let without = |acc: Polynomial, (k, m): &Term| acc.insert_into(k, &cancel_inv(x, y, m), NONE);
    let acc = p.terms().iter().fold(acc, without);
    in_place(|| acc.add_const(p.constant(), NONE))
}

fn zero() -> Polynomial {
    Polynomial::num(Integer::ZERO)
}

/// `Poly.cancelInvs p ainvs`: `cancelInv x y` for each `(y, x)` of `ainvs`, in order.
pub fn cancel_invs(p: &Polynomial, ainvs: &[(Natural, Natural)]) -> Polynomial {
    let without = |p: Polynomial, (y, x): &_| cancel_inv_onto(x, y, &p, zero());
    ainvs.iter().fold(p.clone(), without)
}

/// `Poly.substInv p x c`: `x` (denoting `c⁻¹`) eliminated, `p` multiplied by `c ^ n` (`n` the largest degree of `x`); `⟨p, 1⟩` for `c = 0`.
fn subst_inv(p: Polynomial, x: &Natural, c: &Natural) -> (Polynomial, Natural) {
    if c.is_zero() {
        return (p, Natural::ONE);
    }
    let n = Nat::from(&p.max_degree_of(x));
    let den = Natural::from(&slean_rt::nat::pow(&number(c), &n));
    let (c, cn) = (as_int(c).clone().into(), as_int(&den).clone().into());
    let p = cancel_var_onto(&c, x, &p.mul_const(&cn, NONE), zero());
    (p, den)
}

/// `PolyQ.reduce ⟨p, den⟩`
fn reduced(p: Polynomial, den: Natural) -> (Polynomial, Natural) {
    let g = nat(p.gcd_coeffs().gcd(&den));
    if g <= Natural::ONE {
        return (p, den);
    }
    let by = Integer::from(as_int(&g).clone());
    let num = p.div_const(&by);
    if num.mul_const(&by, NONE) != p {
        return (p, den);
    }
    let less = nat(den.div_rem(&g).0);
    if nat(&less * &g) == den {
        (num, less)
    } else {
        (p, den)
    }
}

/// `Poly.toPolyQ p invs ainvs`: the inverse atoms cancelled, the numeral inverses `(x, c)` substituted, the result reduced.
pub fn to_poly_q(
    p: &Polynomial,
    invs: &[(Natural, Natural)],
    ainvs: &[(Natural, Natural)],
) -> (Polynomial, Natural) {
    let begin = (cancel_invs(p, ainvs), Natural::ONE);
    let (p, den) = invs.iter().fold(begin, |(p, den), (x, c)| {
        let (p, by) = subst_inv(p, x, c);
        (p, nat(&den * &by))
    });
    reduced(p, den)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "field_solver/derived.rs"]
pub mod derived;
