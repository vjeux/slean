//! Port of Lean v4.36.0's `src/Init/Omega/Constraint.lean` (Copyright Lean FRO, LLC, Apache 2.0):
//! `Constraint`, an optional lower and upper bound, and the normalization of a constraint on a
//! linear combination that `omega` runs on each fact.

use super::int_list;
use lean_obj::{Int, Nat};
use lean_types::init::omega::constraint::{Constraint, ConstraintApi as _};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption, Prod};

fn bounds(c: &Constraint) -> (Option<Int>, Option<Int>) {
    (
        c.lower_bound().get().cloned(),
        c.upper_bound().get().cloned(),
    )
}

fn mk(lo: Option<Int>, hi: Option<Int>) -> Constraint {
    Constraint::mk(LOption::from_option(lo), LOption::from_option(hi))
}

/// `Constraint.sat c t`: `t` satisfies both bounds.
fn sat(c: &Constraint, t: &Int) -> bool {
    let (lo, hi) = bounds(c);
    lo.is_none_or(|x| x <= *t) && hi.is_none_or(|y| *t <= y)
}

/// `Constraint.map c f`: `f` applied to both bounds.
fn map(c: &Constraint, f: impl Fn(&Int) -> Int) -> Constraint {
    let (lo, hi) = bounds(c);
    mk(lo.map(|x| f(&x)), hi.map(|y| f(&y)))
}

/// `Constraint.flip c`: the bounds swapped.
fn flip(c: &Constraint) -> Constraint {
    let (lo, hi) = bounds(c);
    mk(hi, lo)
}

/// `Constraint.neg c`: `c.flip.map (- ·)`.
fn neg(c: &Constraint) -> Constraint {
    map(&flip(c), Int::neg)
}

/// `Constraint.trivial`: `⟨none, none⟩`.
fn trivial() -> Constraint {
    mk(None, None)
}

/// `Constraint.impossible`: `⟨some 1, some 0⟩`.
fn impossible() -> Constraint {
    mk(Some(Int::from_i64(1)), Some(Int::from_i64(0)))
}

/// `Constraint.isImpossible`: `⟨some x, some y⟩` with `y < x`.
pub fn is_impossible(c: &Constraint) -> bool {
    matches!(bounds(c), (Some(x), Some(y)) if y < x)
}

/// `Constraint.isExact`: `⟨some x, some y⟩` with `x = y`.
pub fn is_exact(c: &Constraint) -> bool {
    matches!(bounds(c), (Some(x), Some(y)) if x == y)
}

/// `Constraint.scale k c`: `c` multiplied by `k` (flipped when `k < 0`; for `k = 0`, `c` when it is
/// impossible, else `{0}`).
pub fn scale(k: Int, c: Constraint) -> Constraint {
    let zero = Int::from_i64(0);
    if k == zero {
        if is_impossible(&c) {
            c
        } else {
            mk(Some(zero.clone()), Some(zero))
        }
    } else if zero < k {
        map(&c, |x| k.mul(x))
    } else {
        map(&flip(&c), |x| k.mul(x))
    }
}

/// `Constraint.add x y`: the bounds added, a missing bound on either side missing.
fn add(x: &Constraint, y: &Constraint) -> Constraint {
    let ((xl, xh), (yl, yh)) = (bounds(x), bounds(y));
    let plus = |a: Option<Int>, b: Option<Int>| a.and_then(|a| b.map(|b| a.add(&b)));
    mk(plus(xl, yl), plus(xh, yh))
}

/// `Constraint.combo a x b y`: `add (scale a x) (scale b y)`.
pub fn combo(a: Int, x: Constraint, b: Int, y: Constraint) -> Constraint {
    add(&scale(a, x), &scale(b, y))
}

/// `Option.merge f a b`: `f a b` when both are present, else the one that is.
fn merge(a: Option<Int>, b: Option<Int>, f: impl Fn(Int, Int) -> Int) -> Option<Int> {
    match (a, b) {
        (Some(x), Some(y)) => Some(f(x, y)),
        (x, None) => x,
        (None, y) => y,
    }
}

/// `Constraint.combine x y`: the intersection, the larger lower bound and the smaller upper bound.
pub fn combine(x: Constraint, y: Constraint) -> Constraint {
    let ((xl, xh), (yl, yh)) = (bounds(&x), bounds(&y));
    mk(merge(xl, yl, std::cmp::max), merge(xh, yh, std::cmp::min))
}

/// `Constraint.div c k`: the lower bound rounded up and the upper bound rounded down after dividing
/// by `k`.
fn div(c: &Constraint, k: &Nat) -> Constraint {
    let k = k.to_int();
    let (lo, hi) = bounds(c);
    mk(lo.map(|x| x.neg().ediv(&k).neg()), hi.map(|y| y.ediv(&k)))
}

/// `normalize? (s, x)`: `x` divided by the gcd of its coefficients, the bounds tightened; trivial or
/// impossible when the coefficients are all zero; `none` when the gcd is already `1`.
fn normalize_q(s: &Constraint, x: &List<Int>) -> Option<(Constraint, List<Int>)> {
    let gcd = int_list::gcd(x);
    if gcd.is_zero() {
        if sat(s, &Int::from_i64(0)) {
            Some((trivial(), x.clone()))
        } else {
            Some((impossible(), x.clone()))
        }
    } else if gcd == Nat::small(1) {
        None
    } else {
        let g = gcd.to_int();
        Some((div(s, &gcd), int_list::sdiv(x.clone(), &g)))
    }
}

/// `positivize? (s, x)`: the constraint negated when the leading coefficient is negative, `none`
/// when it is not.
fn positivize_q(s: &Constraint, x: &List<Int>) -> Option<(Constraint, List<Int>)> {
    if Int::from_i64(0) <= int_list::leading(x) {
        None
    } else {
        Some((neg(s), int_list::smul(x.clone(), &Int::from_i64(-1))))
    }
}

fn tidy_core(s: &Constraint, x: &List<Int>) -> Option<(Constraint, List<Int>)> {
    match positivize_q(s, x) {
        None => normalize_q(s, x),
        Some((s2, x2)) => Some(normalize_q(&s2, &x2).unwrap_or((s2, x2))),
    }
}

/// `tidy? (s, x)`: `positivize?`, then `normalize?`; `none` when neither changes anything.
pub fn tidy_q(p: Prod<Constraint, List<Int>>) -> LOption<Prod<Constraint, List<Int>>> {
    use lean_types::ProdApi as _;
    LOption::from_option(tidy_core(p.fst(), p.snd()).map(|(s, x)| Prod::new(s, x)))
}

/// `tidy p`: `tidy? p |>.getD p`.
fn tidy(s: Constraint, x: List<Int>) -> (Constraint, List<Int>) {
    tidy_core(&s, &x).unwrap_or((s, x))
}

/// `tidyConstraint s x`: `(tidy (s, x)).1`.
pub fn tidy_constraint(s: Constraint, x: List<Int>) -> Constraint {
    tidy(s, x).0
}

/// `tidyCoeffs s x`: `(tidy (s, x)).2`.
pub fn tidy_coeffs(s: Constraint, x: List<Int>) -> List<Int> {
    tidy(s, x).1
}

/// `bmod_coeffs m i x`: `Coeffs.set (Coeffs.bmod x m) i m`.
pub fn bmod_coeffs(m: Nat, i: &Nat, x: List<Int>) -> List<Int> {
    let mi = m.to_int();
    int_list::set(int_list::bmod(x, m), i, mi)
}
