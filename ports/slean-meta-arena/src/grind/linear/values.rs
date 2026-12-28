//! What the search for a model does with the values that it has given so far (Lean v4.36.0's
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/Search.lean` and `Poly.eval?` of `Linear/Util.lean`): the bounds that the constraints set on the
//! next variable, the values that its disequalities leave out, and the choice of one.

use super::cnstr::{DiseqRef, Givens, IneqRef};
use slean_base::heartbeats::int;
use slean_base::linarith::Term;
use slean_base::number::{Integer, Natural};
use slean_base::rational::Rational;
use slean_base::sync::Arc;
use std::cmp::Ordering;

/// The values that a disequality leaves out, each with that disequality.
pub type LeftOut<G> = [(Rational, DiseqRef<G>)];

/// `Poly.eval?`: what `terms` are where `of` gives the variables' values, `None` where one has none.
pub fn eval<'v>(terms: &[Term], of: impl Fn(&Natural) -> Option<&'v Rational>) -> Option<Rational> {
    let mut sum = Rational::ZERO;
    for (k, x) in terms {
        sum = sum + &Rational::from(k.clone()) * of(x)?;
    }
    Some(sum)
}

/// `getBestLower?`: of a variable's lower bounds the highest, a strict one before one that isn't; `Err`: a constraint that isn't one.
pub fn best_lower<'a, 'v, G: Givens + 'a>(
    lowers: impl Iterator<Item = &'a IneqRef<G>>,
    of: impl Fn(&Natural) -> Option<&'v Rational>,
) -> Result<Option<(Rational, IneqRef<G>)>, IneqRef<G>> {
    best(lowers, of, true)
}

/// `getBestUpper?`: of a variable's upper bounds the lowest, a strict one before one that isn't; `Err`: a constraint that isn't one.
pub fn best_upper<'a, 'v, G: Givens + 'a>(
    uppers: impl Iterator<Item = &'a IneqRef<G>>,
    of: impl Fn(&Natural) -> Option<&'v Rational>,
) -> Result<Option<(Rational, IneqRef<G>)>, IneqRef<G>> {
    best(uppers, of, false)
}

fn best<'a, 'v, G: Givens + 'a>(
    bounds: impl Iterator<Item = &'a IneqRef<G>>,
    of: impl Fn(&Natural) -> Option<&'v Rational>,
    lower: bool,
) -> Result<Option<(Rational, IneqRef<G>)>, IneqRef<G>> {
    let better = if lower {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    let mut best: Option<(Rational, &IneqRef<G>)> = None;
    for c in bounds {
        let bound = bound_of(c.p.split(), &of, lower).ok_or_else(|| Arc::clone(c))?;
        let wins = best.as_ref().is_none_or(|(old, by)| {
            let is = bound.cmp(old);
            is == better || is == Ordering::Equal && c.strict && !by.strict
        });
        if wins {
            best = Some((bound, c));
        }
    }
    Ok(best.map(|(bound, c)| (bound, Arc::clone(c))))
}

/// `-v / k` for `k * x + p` where `p` is `v`: where that is 0. For a lower bound as `v / -k`, the same number, which Lean works out by other
/// ones.
fn bound_of<'v>(
    p: Option<(&Integer, &Natural, &[Term])>,
    of: impl Fn(&Natural) -> Option<&'v Rational>,
    lower: bool,
) -> Option<Rational> {
    let (k, _, p) = p?;
    let (v, k) = (eval(p, of)?, Rational::from(k.clone()));
    Some(if lower { v / -k } else { -v / k })
}

/// `getDiseqValues`: the values that a variable's disequalities leave out; `Err`: a disequality that has none.
pub fn left_out<'a, 'v, G: Givens + 'a>(
    diseqs: impl Iterator<Item = &'a DiseqRef<G>>,
    of: impl Fn(&Natural) -> Option<&'v Rational>,
) -> Result<Vec<(Rational, DiseqRef<G>)>, DiseqRef<G>> {
    let one = |c: &DiseqRef<G>| match bound_of(c.p.split(), &of, false) {
        Some(v) => Ok((v, Arc::clone(c))),
        None => Err(Arc::clone(c)),
    };
    diseqs.map(one).collect()
}

/// `findDiseq?`: the first disequality that leaves out `v`.
pub fn leaves_out<'a, G: Givens>(v: &Rational, dvals: &'a LeftOut<G>) -> Option<&'a DiseqRef<G>> {
    dvals.iter().find(|(d, _)| d == v).map(|(_, c)| c)
}

/// `geAvoiding`: the first of `v`, `v + 1`, … that isn't left out.
pub fn at_least<G: Givens>(mut v: Rational, dvals: &LeftOut<G>) -> Rational {
    while leaves_out(&v, dvals).is_some() {
        v = v + Rational::ONE;
    }
    v
}

/// `findInt?`: the first integer between the bounds that isn't left out.
pub fn integer_between<G: Givens>(
    (lower, lower_strict): (&Rational, bool),
    (upper, upper_strict): (&Rational, bool),
    dvals: &LeftOut<G>,
) -> Option<Rational> {
    let mut v = lower.ceil();
    if lower_strict && lower.is(&v) {
        v = int(v + Integer::ONE);
    }
    let mut stop = upper.floor();
    if upper_strict && upper.is(&stop) {
        stop = int(stop - Integer::ONE);
    }
    while v <= stop {
        let value = Rational::from(v);
        if leaves_out(&value, dvals).is_none() {
            return Some(value);
        }
        v = int(value.numerator() + Integer::ONE);
    }
    None
}

/// `findRat`: the middle between the bounds, or between it and the upper one, …, that isn't left out.
pub fn rational_between<G: Givens>(
    mut lower: Rational,
    upper: &Rational,
    dvals: &LeftOut<G>,
) -> Rational {
    let half = Rational::new(Integer::ONE, 2u32.into());
    loop {
        let middle = &(&lower + upper) * &half;
        if leaves_out(&middle, dvals).is_none() {
            return middle;
        }
        lower = middle;
    }
}

#[cfg(test)]
mod tests {
    use super::super::cnstr::{DiseqCnstr, DiseqWhy, IneqCnstr, IneqWhy};
    use super::*;
    use slean_base::linarith::Poly;

    impl Givens for () {
        type RingPoly = ();
    }

    fn q(n: i64, d: u32) -> Rational {
        Rational::new(n.into(), d.into())
    }

    fn poly(terms: &[(i64, u32)]) -> Poly {
        let term = |&(k, x): &(i64, u32)| (k.into(), x.into());
        Poly::new(terms.iter().map(term).collect())
    }

    fn ineq(terms: &[(i64, u32)], strict: bool) -> IneqRef<()> {
        let why = IneqWhy::Given(());
        let p = poly(terms);
        Arc::new(IneqCnstr { p, strict, why })
    }

    fn diseq(terms: &[(i64, u32)]) -> DiseqRef<()> {
        let why = DiseqWhy::Given(());
        let p = poly(terms);
        Arc::new(DiseqCnstr { p, why })
    }

    /// spec 027 FR81: bounds, values left out and choices, worked out by hand. `x₂` between bounds that `x₀ = 1/2` and `x₁ = 3` give.
    #[test]
    fn bounds_and_choices_by_hand() {
        let first = [q(1, 2), q(3, 1)];
        let values = |x: &Natural| x.cut().of(&first);
        assert_eq!(
            eval(poly(&[(2, 1), (-3, 0)]).terms(), values),
            Some(q(9, 2))
        );
        assert_eq!(eval(poly(&[(2, 2)]).terms(), values), None);

        // `-2 x₂ + x₁ ≤ 0`: 3/2 at least; `-x₂ + 3 x₀ ≤ 0`: the same; `-x₂ + 3 x₀ < 0`: above it
        let lowers = [
            ineq(&[(-2, 2), (1, 1)], false),
            ineq(&[(-1, 2), (3, 0)], false),
            ineq(&[(-1, 2), (3, 0)], true),
            ineq(&[(-2, 2), (1, 1)], true),
        ];
        let found = |n: usize| {
            let (v, c) = best_lower(lowers[..n].iter(), values)
                .ok()
                .unwrap()
                .unwrap();
            (v, lowers.iter().position(|l| Arc::ptr_eq(l, &c)).unwrap())
        };
        assert_eq!((found(1), found(2)), ((q(3, 2), 0), (q(3, 2), 0)));
        assert_eq!((found(3), found(4)), ((q(3, 2), 2), (q(3, 2), 2)));

        // `x₂ - x₁ ≤ 0`: 3 at most; `4 x₂ - 5 x₀ ≤ 0`: 5/8
        let uppers = [
            ineq(&[(1, 2), (-1, 1)], false),
            ineq(&[(4, 2), (-5, 0)], false),
        ];
        let (v, c) = best_upper(uppers.iter(), values).ok().unwrap().unwrap();
        assert!(v == q(5, 8) && Arc::ptr_eq(&c, &uppers[1]));
        let none: &[IneqRef<()>] = &[];
        assert!(best_upper(none.iter(), values).ok().unwrap().is_none());
        // one with a variable that has no value yet, and one with none at all
        for bad in [ineq(&[(1, 2), (1, 5)], false), ineq(&[], true)] {
            let all = [Arc::clone(&uppers[0]), Arc::clone(&bad)];
            assert!(best_upper(all.iter(), values).is_err_and(|c| Arc::ptr_eq(&c, &bad)));
        }

        // `x₂ ≠ 3`, `x₂ ≠ 4`, `2 x₂ ≠ 1`
        let diseqs = [
            diseq(&[(1, 2), (-1, 1)]),
            diseq(&[(3, 2), (-4, 1)]),
            diseq(&[(2, 2), (-2, 0)]),
        ];
        let out = left_out(diseqs.iter(), values).ok().unwrap();
        let all: Vec<Rational> = out.iter().map(|(v, _)| v.clone()).collect();
        assert_eq!(all, [q(3, 1), q(4, 1), q(1, 2)]);
        assert_eq!(at_least(q(3, 1), &out), q(5, 1));
        assert_eq!(at_least(q(7, 2), &out), q(7, 2));
        assert!(leaves_out(&q(4, 1), &out).is_some_and(|c| Arc::ptr_eq(c, &diseqs[1])));

        let between = |a: (i64, u32), s, b: (i64, u32), t| {
            integer_between((&q(a.0, a.1), s), (&q(b.0, b.1), t), &out)
        };
        assert_eq!(between((3, 2), false, (9, 2), false), Some(q(2, 1)));
        assert_eq!(between((2, 1), true, (9, 2), false), None);
        assert_eq!(between((2, 1), true, (5, 1), true), None);
        assert_eq!(between((2, 1), true, (5, 1), false), Some(q(5, 1)));
        assert_eq!(between((-5, 2), false, (-1, 1), false), Some(q(-2, 1)));
        assert_eq!(between((1, 3), false, (2, 3), false), None);

        assert_eq!(rational_between(q(0, 1), &q(1, 1), &out), q(3, 4));
        assert_eq!(rational_between(q(1, 1), &q(2, 1), &out), q(3, 2));
    }
}
