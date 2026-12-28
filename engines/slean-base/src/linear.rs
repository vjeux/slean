//! `Int.Internal.Linear.Poly` (Lean v4.37.0's `src/Init/Data/Int/Linear.lean`) and the operations on it, there, in
//! `src/Lean/Meta/Tactic/Simp/Arith/Int/Simp.lean` and in `src/Lean/Meta/Tactic/Grind/Arith/Cutsat/`. A polynomial is a chain of terms, each a
//! coefficient and a variable, with a number at its end. Here the terms stand in one block, as [`crate::linarith`]'s do, and the number beside
//! it. Each function gives, on its block, what Lean's gives on the chain that it stands for, whatever is in it: terms in no order, a variable
//! twice, a coefficient that's 0. It counts the numbers that it makes, too, where they're objects in Lean
//! ([`heartbeats`](crate::heartbeats)).
//!
//! **A variable is any natural number** (spec 002 FR35), a coefficient any integer.

use crate::heartbeats::{as_int, int, nat, nat_abs};
pub use crate::linarith::Term;
use crate::linarith::{Poly as Row, combine_multiples, times};
use crate::number::{Integer, Natural};
use crate::rational::Rational;

/// `hugeFuel`
const HUGE_FUEL: usize = 100_000_000;

/// A polynomial.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Poly {
    row: Row,
    constant: Integer,
}

/// A node of a linear expression, whose parts are `E`s.
pub enum Node<E> {
    /// A number.
    Num(Integer),
    /// A variable.
    Var(Natural),
    /// `-a`
    Neg(E),
    /// `a + b`
    Add(E, E),
    /// `a - b`
    Sub(E, E),
    /// `k * a`, or `a * k`
    Mul(Integer, E),
}

/// `cdiv a b`: the least integer that's no less than `a / b`, for a `b` above 0; `-((-a) / b)` for any.
pub fn cdiv(a: &Integer, b: &Integer) -> Integer {
    int(-int(int(-a).ediv_emod(b).0))
}

/// `cmod a b`: `-((-a) % b)`, what [`cdiv`] leaves.
pub fn cmod(a: &Integer, b: &Integer) -> Integer {
    int(-int(int(-a).ediv_emod(b).1))
}

/// `Int.bmod x m`: `x` modulo `m`, by the number nearest to 0.
pub fn bmod(x: &Integer, m: &Integer) -> Integer {
    let r = int(x.ediv_emod(m).1);
    let half = int(int(m + &Integer::ONE).ediv_emod(&Integer::from(2)).0);
    if r < half { r } else { int(r - m.clone()) }
}

/// `gcd a b`: `Int.ofNat (Int.gcd a b)`
fn gcd(a: &Integer, b: &Integer) -> Integer {
    let g = nat(nat_abs(a).gcd(nat_abs(b)));
    as_int(&g).clone().into()
}

/// `gcdExt a b` (Lean's `src/Lean/Meta/Tactic/Grind/Arith/Util.lean`): `(g, α, β)` with `g = gcd a b ≥ 0` and `g = α*a + β*b`.
pub fn gcd_ext(a: &Integer, b: &Integer) -> (Integer, Integer, Integer) {
    let (mut a, mut b, mut quotients) = (a.clone(), b.clone(), Vec::new());
    while !b.is_zero() {
        let (q, r) = a.ediv_emod(&b);
        quotients.push(int(q));
        (a, b) = (b, int(r));
    }
    let g = Integer::from(as_int(nat_abs(&a)).clone());
    let (mut alpha, mut beta) = (a.ediv_emod(&g).0, Integer::ZERO);
    for q in quotients.into_iter().rev() {
        (alpha, beta) = (beta.clone(), int(alpha - int(q * beta)));
    }
    (g, alpha, beta)
}

impl Poly {
    /// The chain of `terms`, in this order, with `constant` at its end.
    pub fn new(terms: Vec<Term>, constant: Integer) -> Poly {
        let row = Row::new(terms);
        Poly { row, constant }
    }

    /// `Expr.toPoly' e`: the terms of the expression `e` from left to right, each with what it's multiplied by, and the sum of its numbers.
    /// `view` says what a node of it is.
    pub fn of<E>(e: E, view: impl Fn(E) -> Node<E>) -> Poly {
        let (mut terms, mut constant) = (Vec::new(), Integer::ZERO);
        let mut todo = vec![(Integer::ONE, e)];
        while let Some((k, e)) = todo.pop() {
            match view(e) {
                // (its sum isn't counted: Lean adds the numbers from the last one on)
                Node::Num(l) => constant = constant + int(k * l),
                Node::Var(x) => terms.push((k, x)),
                Node::Neg(a) => todo.push((int(-k), a)),
                Node::Add(a, b) => todo.extend([(k.clone(), b), (k, a)]),
                Node::Sub(a, b) => todo.extend([(int(-&k), b), (k, a)]),
                Node::Mul(l, _) if l.is_zero() => {}
                Node::Mul(l, a) => todo.push((int(k * l), a)),
            }
        }
        Poly::new(terms, constant)
    }

    /// `.num k`
    pub fn num(constant: Integer) -> Poly {
        let row = Row::nil();
        Poly { row, constant }
    }

    /// `.add k v p`
    pub fn add(k: Integer, v: Natural, p: &Poly) -> Poly {
        let row = Row::single(k, v).append(&p.row);
        p.with(row)
    }

    fn with(&self, row: Row) -> Poly {
        let constant = self.constant.clone();
        Poly { row, constant }
    }

    /// Its terms, in their order.
    pub fn terms(&self) -> &[Term] {
        self.row.terms()
    }

    /// `getConst`
    pub fn constant(&self) -> &Integer {
        &self.constant
    }

    /// The number of a polynomial without terms.
    pub fn as_num(&self) -> Option<&Integer> {
        self.row.is_nil().then_some(&self.constant)
    }

    /// `addConst`
    pub fn add_const(&self, k: &Integer) -> Poly {
        let (row, constant) = (self.row.clone(), int(k + &self.constant));
        Poly { row, constant }
    }

    /// `insert k v p`
    pub fn insert(&self, k: &Integer, v: &Natural) -> Poly {
        self.with(self.row.insert(k, v))
    }

    /// `norm`
    pub fn norm(&self) -> Poly {
        self.with(self.row.norm())
    }

    /// `combine`: `combine' hugeFuel`
    pub fn combine(&self, other: &Poly) -> Poly {
        self.combine_fuel(other, HUGE_FUEL)
    }

    /// `combine' fuel p₁ p₂`
    fn combine_fuel(&self, other: &Poly, fuel: usize) -> Poly {
        self.combine_times(None, other, None, fuel)
    }

    /// `p₁.mul k |>.combine' fuel (p₂.mul l)`; `None` is no `mul`.
    fn combine_times(
        &self,
        k: Option<&Integer>,
        other: &Poly,
        l: Option<&Integer>,
        fuel: usize,
    ) -> Poly {
        let row = combine_multiples(self.terms(), k, other.terms(), l, fuel);
        let constant = int(times(k, &self.constant) + times(l, &other.constant));
        Poly { row, constant }
    }

    /// `p₁.mul k |>.combine (p₂.mul l)`: what each rule makes of two constraints.
    pub fn combine_multiples(&self, k: &Integer, other: &Poly, l: &Integer) -> Poly {
        self.combine_times(Some(k), other, Some(l), HUGE_FUEL)
    }

    /// `mul p k`
    pub fn mul(&self, k: &Integer) -> Poly {
        let (row, constant) = (self.row.mul(k), int(k * &self.constant));
        Poly { row, constant }
    }

    /// `div k p`: the number rounded up.
    pub fn div(&self, k: &Integer) -> Poly {
        let (row, constant) = (self.row.div(k), cdiv(&self.constant, k));
        Poly { row, constant }
    }

    /// `bmodCoeffs m p`: the coefficients and the number modulo `m`, each the one nearest to 0, without the terms whose coefficient is 0 then.
    pub fn bmod_coeffs(&self, m: &Natural) -> Poly {
        let m = Integer::from(as_int(m).clone());
        let each = self.terms().iter().map(|(k, x)| (bmod(k, &m), x.clone()));
        let terms = each.filter(|(k, _)| !k.is_zero()).collect();
        Poly::new(terms, bmod(&self.constant, &m))
    }

    /// `.add k x p`: the first term, and those behind it.
    pub fn split(&self) -> Option<(&Integer, &Natural, &[Term])> {
        self.row.split()
    }

    /// `isUnsatEq`
    pub fn is_unsat_eq(&self) -> bool {
        self.as_num().is_some_and(|k| !k.is_zero())
    }

    /// `isValidEq`, `isUnsatDiseq`, `isZero`
    pub fn is_zero(&self) -> bool {
        self.as_num().is_some_and(Integer::is_zero)
    }

    /// `isUnsatLe`
    pub fn is_unsat_le(&self) -> bool {
        self.as_num()
            .is_some_and(|k| !k.is_below_zero() && !k.is_zero())
    }

    /// `isValidLe`
    pub fn is_valid_le(&self) -> bool {
        self.as_num()
            .is_some_and(|k| k.is_below_zero() || k.is_zero())
    }

    /// `gcdCoeffs p k`: of `k` and each coefficient.
    pub fn gcd_coeffs(&self, k: &Integer) -> Integer {
        let terms = self.terms().iter();
        terms.fold(k.clone(), |g, (k, _)| gcd(k, &g))
    }

    /// `gcdCoeffs' p`: of the coefficients, and 1 where there's none.
    pub fn gcd_of_coeffs(&self) -> Natural {
        let Some(((k, _), rest)) = self.terms().split_first() else {
            return Natural::ONE;
        };
        let mut g = nat_abs(k).clone();
        for (k, _) in rest {
            if g == Natural::ONE {
                break;
            }
            g = nat(g.gcd(nat_abs(k)));
        }
        g
    }

    /// `isUnsatDvd k p`
    pub fn is_unsat_dvd(&self, k: &Integer) -> bool {
        !int(self.constant.ediv_emod(&self.gcd_coeffs(k)).1).is_zero()
    }

    /// `leadCoeff`: 1 where there's no term.
    pub fn lead_coeff(&self) -> Integer {
        self.row.lead_coeff()
    }

    /// `coeff p x`
    pub fn coeff(&self, x: &Natural) -> Integer {
        self.row.coeff(x)
    }

    /// `tail`: without the first term, if there's one.
    pub fn tail(&self) -> Poly {
        let rest = self.terms().get(1..).unwrap_or_default();
        self.with(Row::new(rest.to_vec()))
    }

    /// `isSorted`: each variable below the one in front of it.
    pub fn is_sorted(&self) -> bool {
        self.row.is_sorted()
    }

    /// `checkCoeffs`: no coefficient 0.
    pub fn check_coeffs(&self) -> bool {
        self.row.check_coeffs()
    }

    /// `isNegEq p₁ p₂`: `p₁` is `-p₂`.
    pub fn is_neg_eq(&self, other: &Poly) -> bool {
        let (a, b) = (self.terms(), other.terms());
        let is_minus = |((k, x), (l, y)): (&Term, &Term)| *k == int(-l) && x == y;
        a.len() == b.len()
            && a.iter().zip(b).all(is_minus)
            && self.constant == int(-&other.constant)
    }

    /// `eval?`: its value where `of` gives those of the variables; `None`: one of them has none.
    pub fn eval<'v>(&self, of: impl Fn(&Natural) -> Option<&'v Rational>) -> Option<Rational> {
        self.value(self.terms(), of)
    }

    /// `tail.eval?`
    pub fn eval_rest<'v>(&self, of: impl Fn(&Natural) -> Option<&'v Rational>) -> Option<Rational> {
        self.value(self.terms().get(1..).unwrap_or_default(), of)
    }

    fn value<'v>(
        &self,
        terms: &[Term],
        of: impl Fn(&Natural) -> Option<&'v Rational>,
    ) -> Option<Rational> {
        let mut sum = Rational::ZERO;
        for (k, x) in terms {
            sum = sum + &Rational::from(k.clone()) * of(x)?;
        }
        Some(sum + Rational::from(self.constant.clone()))
    }

    /// `pickVarToElim?`
    pub fn pick_var_to_elim(&self) -> Option<&Term> {
        self.row.pick_var_to_elim()
    }

    /// The same with each variable `f` of what it was: `reorder`, `renameVars`.
    pub fn rename(&self, f: impl Fn(&Natural) -> Natural) -> Poly {
        self.with(self.row.rename(f))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;

    /// Lean's definitions, as they're written, on chains.
    mod lean {
        use super::*;

        #[derive(Clone, PartialEq, Debug)]
        pub enum P {
            Num(Integer),
            Add(Integer, Natural, Box<P>),
        }
        use P::{Add, Num};

        pub fn chain(p: &Poly) -> P {
            let end = Num(p.constant().clone());
            let terms = p.terms().iter().rev();
            terms.fold(end, |p, (k, v)| add(k.clone(), v.clone(), p))
        }

        pub fn add(k: Integer, v: Natural, p: P) -> P {
            Add(k, v, Box::new(p))
        }

        pub fn add_const(p: &P, k: &Integer) -> P {
            match p {
                Num(l) => Num(k + l),
                Add(l, v, p) => add(l.clone(), v.clone(), add_const(p, k)),
            }
        }

        pub fn insert(k: &Integer, v: &Natural, p: &P) -> P {
            let Add(l, w, rest) = p else {
                return add(k.clone(), v.clone(), p.clone());
            };
            if w < v {
                add(k.clone(), v.clone(), p.clone())
            } else if v == w {
                match k + l {
                    s if s.is_zero() => (**rest).clone(),
                    s => add(s, w.clone(), (**rest).clone()),
                }
            } else {
                add(l.clone(), w.clone(), insert(k, v, rest))
            }
        }

        pub fn norm(p: &P) -> P {
            match p {
                Num(_) => p.clone(),
                Add(k, v, p) => insert(k, v, &norm(p)),
            }
        }

        pub fn append(p: &P, q: &P) -> P {
            match p {
                Num(k) => add_const(q, k),
                Add(k, v, p) => add(k.clone(), v.clone(), append(p, q)),
            }
        }

        pub fn combine(fuel: usize, p: &P, q: &P) -> P {
            let Some(fuel) = fuel.checked_sub(1) else {
                return append(p, q);
            };
            match (p, q) {
                (Num(k), Num(l)) => Num(k + l),
                (Num(_), Add(a, x, q)) => add(a.clone(), x.clone(), combine(fuel, p, q)),
                (Add(a, x, p), Num(_)) => add(a.clone(), x.clone(), combine(fuel, p, q)),
                (Add(a, x, r), Add(b, y, s)) => {
                    if x == y {
                        match a + b {
                            c if c.is_zero() => combine(fuel, r, s),
                            c => add(c, x.clone(), combine(fuel, r, s)),
                        }
                    } else if y < x {
                        add(a.clone(), x.clone(), combine(fuel, r, q))
                    } else {
                        add(b.clone(), y.clone(), combine(fuel, p, s))
                    }
                }
            }
        }

        pub fn map(
            p: &P,
            f: &impl Fn(&Integer) -> Integer,
            end: &impl Fn(&Integer) -> Integer,
        ) -> P {
            match p {
                Num(k) => Num(end(k)),
                Add(k, v, p) => add(f(k), v.clone(), map(p, f, end)),
            }
        }

        pub fn bmod_coeffs(m: &Natural, p: &P) -> P {
            // (`(m + 1) / 2` of an `m` above 0)
            let bmod = |x: &Integer| {
                let m = Integer::from(m.clone());
                let r = x.ediv_emod(&m).1;
                let half = (&m + &Integer::ONE).ediv_emod(&2.into()).0;
                if r < half { r } else { r - m }
            };
            match p {
                Num(k) => Num(bmod(k)),
                Add(k, v, p) => match (bmod(k), bmod_coeffs(m, p)) {
                    (k, p) if k.is_zero() => p,
                    (k, p) => add(k, v.clone(), p),
                },
            }
        }

        pub fn gcd_coeffs(p: &P, k: Integer) -> Integer {
            match p {
                Num(_) => k,
                Add(l, _, p) => gcd_coeffs(p, gcd(l, &k)),
            }
        }

        pub fn is_neg_eq(p: &P, q: &P) -> bool {
            match (p, q) {
                (Num(k), Num(l)) => *k == -l,
                (Add(a, x, p), Add(b, y, q)) => *a == -b && x == y && is_neg_eq(p, q),
                _ => false,
            }
        }

        pub fn pick(p: &P) -> Option<(Integer, Natural)> {
            fn go(k: &Integer, x: &Natural, p: &P) -> (Integer, Natural) {
                match p {
                    Add(l, y, p) if *k.magnitude() != Natural::ONE => {
                        if l.magnitude() < k.magnitude() {
                            go(l, y, p)
                        } else {
                            go(k, x, p)
                        }
                    }
                    _ => (k.clone(), x.clone()),
                }
            }
            match p {
                Num(_) => None,
                Add(k, x, p) => Some(go(k, x, p)),
            }
        }
    }

    /// Up to 7 terms: variables of 0 to 5 (so that some come twice), in order or not, and now and then one past a word; coefficients of -3 to 3
    /// (0 too), or past a word.
    fn some(r: &mut Random) -> Poly {
        let small = |r: &mut Random| match r.below(20) {
            0 => Integer::new(r.below(2) == 0, Natural::from(u64::MAX) + Natural::ONE),
            _ => Integer::from(r.below(7) as i64 - 3),
        };
        let terms = (0..r.below(8)).map(|_| {
            let v = match r.below(10) {
                0 => Natural::from(u64::MAX) + Natural::from(r.below(3) as u64),
                _ => Natural::from(r.below(6) as u64),
            };
            (small(r), v)
        });
        let terms = terms.collect();
        Poly::new(terms, small(r))
    }

    /// spec 027 FR81: each operation on a block gives the chain of what Lean's definition gives on the chain that the block stands for,
    /// whatever is in it.
    #[test]
    fn blocks_are_leans_chains() {
        let mut r = Random::new(0x6c69_6e65_6172);
        for _ in 0..20_000 {
            let (p, q) = (some(&mut r), some(&mut r));
            let (a, b) = (lean::chain(&p), lean::chain(&q));
            let (k, v) = (
                Integer::from(r.below(7) as i64 - 3),
                Natural::from(r.below(6) as u64),
            );
            let is = |p: Poly, a: lean::P| assert_eq!(lean::chain(&p), a);
            is(p.add_const(&k), lean::add_const(&a, &k));
            is(p.insert(&k, &v), lean::insert(&k, &v, &a));
            is(
                Poly::add(k.clone(), v.clone(), &p),
                lean::add(k.clone(), v.clone(), a.clone()),
            );
            is(p.norm(), lean::norm(&a));
            is(p.combine(&q), lean::combine(100, &a, &b));
            let fuel = r.below(9);
            is(p.combine_fuel(&q, fuel), lean::combine(fuel, &a, &b));
            let l = Integer::from(r.below(7) as i64 - 3);
            let (kp, lq) = (p.mul(&k), q.mul(&l));
            is(
                p.combine_multiples(&k, &q, &l),
                lean::chain(&kp.combine(&lq)),
            );
            is(
                p.mul(&k),
                match k.is_zero() {
                    true => lean::P::Num(Integer::ZERO),
                    false => lean::map(&a, &|l| &k * l, &|l| &k * l),
                },
            );
            is(
                p.div(&k),
                lean::map(&a, &|l| l.ediv_emod(&k).0, &|l| cdiv(l, &k)),
            );
            let m = Natural::from(r.below(9) as u64);
            is(p.bmod_coeffs(&m), lean::bmod_coeffs(&m, &a));
            assert_eq!(p.gcd_coeffs(&k), lean::gcd_coeffs(&a, k.clone()));
            for q in [&q, &p.mul(&Integer::from(-1)), &p] {
                assert_eq!(p.is_neg_eq(q), lean::is_neg_eq(&a, &lean::chain(q)));
            }
            assert_eq!(p.pick_var_to_elim().cloned(), lean::pick(&a));
        }
    }
}
