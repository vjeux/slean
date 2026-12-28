//! `Lean.Grind.Linarith.Poly` (Lean v4.36.0's `src/Init/Grind/Ordered/Linarith.lean`) and the operations on it, there and in
//! `src/Lean/Meta/Tactic/Grind/Arith/Linear/Util.lean`. A polynomial is a chain of terms, each a coefficient and a variable; here its terms
//! stand in one block. Each function gives, on its block, what Lean's gives on the chain that it stands for, whatever is in it: terms in no
//! order, a variable twice, a coefficient that's 0. It counts the coefficients that it makes, too, where they're objects in Lean
//! ([`heartbeats`](crate::heartbeats)).
//!
//! **A variable is any natural number** (spec 002 FR35), a coefficient any integer.

use crate::heartbeats::{as_int, int, nat, nat_abs};
use crate::number::{Integer, Natural};
use crate::sync::Arc;
use std::cmp::Ordering;

/// A term: its coefficient and its variable.
pub type Term = (Integer, Natural);

/// A polynomial: its terms in their order; `nil` has none.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Poly(Arc<[Term]>);

impl Poly {
    /// `.nil`
    pub fn nil() -> Poly {
        Poly(Arc::from(Vec::new()))
    }

    /// The chain of these terms, in this order.
    pub fn new(terms: Vec<Term>) -> Poly {
        Poly(Arc::from(terms))
    }

    /// `.add k v .nil`
    pub fn single(k: Integer, v: Natural) -> Poly {
        Poly::new(vec![(k, v)])
    }

    pub fn terms(&self) -> &[Term] {
        &self.0
    }

    /// `p == .nil`
    pub fn is_nil(&self) -> bool {
        self.0.is_empty()
    }

    /// The number of terms.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// `Poly.coeff p x`: the coefficient of the first term of `x`, and 0 where there's none.
    pub fn coeff(&self, x: &Natural) -> Integer {
        self.0
            .iter()
            .find(|(_, v)| v == x)
            .map_or(Integer::ZERO, |(k, _)| k.clone())
    }

    /// `Poly.insert k v p`: in front of the first term whose variable is below `v`, or that term's coefficient plus `k` where it is `v`
    /// (and that term gone where the sum is 0), or at the end.
    pub fn insert(&self, k: &Integer, v: &Natural) -> Poly {
        let mut turned: Vec<Term> = Vec::with_capacity(self.0.len() + 1);
        turned.extend(self.0.iter().rev().cloned());
        insert_turned(&mut turned, k, v);
        turned.reverse();
        Poly::new(turned)
    }

    /// `Poly.norm p`: the terms put in, from the last one to the first.
    pub fn norm(&self) -> Poly {
        let mut turned = Vec::with_capacity(self.0.len());
        for (k, v) in self.0.iter().rev() {
            insert_turned(&mut turned, k, v);
        }
        turned.reverse();
        Poly::new(turned)
    }

    /// `Poly.append p₁ p₂`
    pub fn append(&self, other: &Poly) -> Poly {
        let mut out: Vec<Term> = Vec::with_capacity(self.0.len() + other.0.len());
        out.extend(self.0.iter().cloned());
        out.extend(other.0.iter().cloned());
        Poly::new(out)
    }

    /// `Poly.combine p₁ p₂`: the two merged by their variables, the greater one first; of two terms of one variable the sum, gone where
    /// it's 0. (Each chain is taken as it is: a term that it has twice, or out of order, stays so.)
    pub fn combine(&self, other: &Poly) -> Poly {
        combine_multiples(&self.0, None, &other.0, None, usize::MAX)
    }

    /// `Poly.mul' p k`: each coefficient times `k`.
    pub fn mul_each(&self, k: &Integer) -> Poly {
        let by = |(k2, v): &Term| (int(k * k2), v.clone());
        Poly::new(self.0.iter().map(by).collect())
    }

    /// `Poly.mul p k`: `nil` for `k = 0`, and else `mul'`.
    pub fn mul(&self, k: &Integer) -> Poly {
        if k.is_zero() {
            Poly::nil()
        } else {
            self.mul_each(k)
        }
    }

    /// `Poly.leadCoeff p`: the first coefficient, 1 for `nil`.
    pub fn lead_coeff(&self) -> Integer {
        self.0.first().map_or(Integer::ONE, |(k, _)| k.clone())
    }

    /// `.add k x p`: the first term, and those behind it.
    pub fn split(&self) -> Option<(&Integer, &Natural, &[Term])> {
        let ((k, x), rest) = self.0.split_first()?;
        Some((k, x, rest))
    }

    /// `Poly.gcdCoeffs p`: of the coefficients' absolute values, from the first one on (`gcdCoeffsAux p k` starts with the first one's).
    pub fn gcd_coeffs(&self) -> Natural {
        match self.0.split_first() {
            None => Natural::ONE,
            Some(((k, _), rest)) => rest.iter().fold(nat_abs(k).clone(), |g, (k, _)| {
                // (`Int.gcd` of `k` and of `g` as an `Int`)
                nat(nat(as_int(&g)).gcd(nat_abs(k)))
            }),
        }
    }

    /// `Poly.div p k`: each coefficient divided by `k`, as `/` on `Int` does it (`Int.ediv`).
    pub fn div(&self, k: &Integer) -> Poly {
        let by = |(k2, v): &Term| (int(k2.ediv_emod(k).0), v.clone());
        Poly::new(self.0.iter().map(by).collect())
    }

    /// `Poly.pickVarToElim? p`: of the terms up to the first whose coefficient is 1 or -1 (of all, where there's none), the one whose
    /// coefficient is nearest to 0; of equal ones the first.
    pub fn pick_var_to_elim(&self) -> Option<&Term> {
        let (mut best, rest) = self.0.split_first()?;
        for t in rest {
            if *best.0.magnitude() == Natural::ONE {
                break;
            }
            if nat_abs(&t.0) < nat_abs(&best.0) {
                best = t;
            }
        }
        Some(best)
    }

    /// `Poly.isSorted p`: the variables strictly decreasing.
    pub fn is_sorted(&self) -> bool {
        self.0.windows(2).all(|w| w[1].1 < w[0].1)
    }

    /// `Poly.checkCoeffs p`: no coefficient 0.
    pub fn check_coeffs(&self) -> bool {
        self.0.iter().all(|(k, _)| !k.is_zero())
    }

    /// The same chain with each variable `f` of what it was (`Poly.renameVars`).
    pub fn rename(&self, f: impl Fn(&Natural) -> Natural) -> Poly {
        Poly::new(self.0.iter().map(|(k, v)| (k.clone(), f(v))).collect())
    }
}

/// `Poly.insert k v` into terms that stand the other way round, the first one last: so a term that goes to the front moves no other.
fn insert_turned(terms: &mut Vec<Term>, k: &Integer, v: &Natural) {
    match terms.iter().rposition(|(_, v2)| v2 <= v) {
        Some(i) if terms[i].1 == *v => {
            let sum = int(k + &terms[i].0);
            if sum.is_zero() {
                terms.remove(i);
            } else {
                terms[i].0 = sum;
            }
        }
        Some(i) => terms.insert(i + 1, (k.clone(), v.clone())),
        None => terms.insert(0, (k.clone(), v.clone())),
    }
}

/// `by * k`, or `k` where there's no `mul`.
pub(crate) fn times(by: Option<&Integer>, k: &Integer) -> Integer {
    by.map_or_else(|| k.clone(), |by| int(by * k))
}

/// `p.mul k |>.combine (q.mul l)`: what each rule makes of two constraints. (`mul 0` gives `nil`; `None` is no `mul`, which gives what 1
/// does.) After `fuel` steps, each of which takes a term of one side or one of each, what's left of the first one and then of the second
/// one, as `Int.Internal.Linear`'s `combine'` does.
pub fn combine_multiples(
    p: &[Term],
    k: Option<&Integer>,
    q: &[Term],
    l: Option<&Integer>,
    fuel: usize,
) -> Poly {
    let is_zero = |by: Option<&Integer>| by.is_some_and(Integer::is_zero);
    let p = if is_zero(k) { &[] } else { p };
    let q = if is_zero(l) { &[] } else { q };
    let times = |by, (k, v): &Term| (times(by, k), v.clone());
    let mut out: Vec<Term> = Vec::with_capacity(p.len() + q.len());
    let (mut i, mut j) = (0, 0);
    let mut fuel = fuel;
    while let (Some(a), Some(b), 1..) = (p.get(i), q.get(j), fuel) {
        fuel -= 1;
        match a.1.cmp(&b.1) {
            Ordering::Equal => {
                let sum = int(&times(k, a).0 + &times(l, b).0);
                if !sum.is_zero() {
                    out.push((sum, a.1.clone()));
                }
                i += 1;
                j += 1;
            }
            Ordering::Greater => {
                out.push(times(k, a));
                i += 1;
            }
            Ordering::Less => {
                out.push(times(l, b));
                j += 1;
            }
        }
    }
    out.extend(p[i..].iter().map(|t| times(k, t)));
    out.extend(q[j..].iter().map(|t| times(l, t)));
    Poly::new(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::Random;

    /// Lean's definitions, as they're written, on chains of terms.
    mod lean {
        use super::*;

        pub fn insert(k: &Integer, v: &Natural, p: &[Term]) -> Vec<Term> {
            match p.split_first() {
                None => vec![(k.clone(), v.clone())],
                Some(((k2, v2), rest)) => {
                    if v2 < v {
                        let mut out = vec![(k.clone(), v.clone()), (k2.clone(), v2.clone())];
                        out.extend(rest.iter().cloned());
                        out
                    } else if v == v2 {
                        let s = k + k2;
                        if s.is_zero() {
                            rest.to_vec()
                        } else {
                            let mut out = vec![(s, v2.clone())];
                            out.extend(rest.iter().cloned());
                            out
                        }
                    } else {
                        let mut out = vec![(k2.clone(), v2.clone())];
                        out.extend(insert(k, v, rest));
                        out
                    }
                }
            }
        }

        pub fn norm(p: &[Term]) -> Vec<Term> {
            match p.split_first() {
                None => vec![],
                Some(((k, v), rest)) => insert(k, v, &norm(rest)),
            }
        }

        pub fn mul(p: &[Term], k: &Integer) -> Vec<Term> {
            if k.is_zero() {
                return vec![];
            }
            p.iter().map(|(k2, v)| (k * k2, v.clone())).collect()
        }

        /// (`Int.ediv`: what's left is never below 0)
        pub fn div(p: &[Term], k: &Integer) -> Vec<Term> {
            let by = |a: &Integer| {
                let (a, k): (i64, i64) = (
                    a.to_string().parse().unwrap(),
                    k.to_string().parse().unwrap(),
                );
                Integer::from(if k == 0 { 0 } else { a.div_euclid(k) })
            };
            p.iter().map(|(a, v)| (by(a), v.clone())).collect()
        }

        pub fn gcd_coeffs(p: &[Term]) -> Natural {
            fn aux(p: &[Term], k: Natural) -> Natural {
                match p.split_first() {
                    None => k,
                    Some(((k2, _), rest)) => aux(rest, k2.magnitude().gcd(&k)),
                }
            }
            match p.split_first() {
                None => Natural::ONE,
                Some(((k, _), rest)) => aux(rest, k.magnitude().clone()),
            }
        }

        pub fn pick(p: &[Term]) -> Option<Term> {
            fn go(k: Integer, x: Natural, p: &[Term]) -> Term {
                if k == Integer::ONE || k == -Integer::ONE {
                    return (k, x);
                }
                match p.split_first() {
                    None => (k, x),
                    Some(((k2, x2), rest)) if k2.magnitude() < k.magnitude() => {
                        go(k2.clone(), x2.clone(), rest)
                    }
                    Some((_, rest)) => go(k, x, rest),
                }
            }
            let ((k, x), rest) = p.split_first()?;
            Some(go(k.clone(), x.clone(), rest))
        }

        pub fn is_sorted(p: &[Term]) -> bool {
            fn go(x: Option<&Natural>, p: &[Term]) -> bool {
                match (x, p.split_first()) {
                    (_, None) => true,
                    (None, Some(((_, y), rest))) => go(Some(y), rest),
                    (Some(x), Some(((_, y), rest))) => x > y && go(Some(y), rest),
                }
            }
            go(None, p)
        }

        pub fn combine(p1: &[Term], p2: &[Term]) -> Vec<Term> {
            match (p1.split_first(), p2.split_first()) {
                (None, _) => p2.to_vec(),
                (_, None) => p1.to_vec(),
                (Some(((a1, x1), r1)), Some(((a2, x2), r2))) => {
                    if x1 == x2 {
                        let a = a1 + a2;
                        if a.is_zero() {
                            combine(r1, r2)
                        } else {
                            let mut out = vec![(a, x1.clone())];
                            out.extend(combine(r1, r2));
                            out
                        }
                    } else if x2 < x1 {
                        let mut out = vec![(a1.clone(), x1.clone())];
                        out.extend(combine(r1, p2));
                        out
                    } else {
                        let mut out = vec![(a2.clone(), x2.clone())];
                        out.extend(combine(p1, r2));
                        out
                    }
                }
            }
        }
    }

    /// A chain of up to 7 terms: variables of 0 to 5 (so that some come twice), in order or not, coefficients of -3 to 3 (0 too),
    /// and now and then a variable past a word.
    fn chain(r: &mut Random) -> Vec<Term> {
        let n = r.below(8);
        let term = |_| {
            let k = Integer::from(r.below(7i64) - 3);
            let v = match r.chance(1, 10) {
                true => Natural::from(u64::MAX) + Natural::from(r.below(3u64)),
                false => Natural::from(r.below(6u64)),
            };
            (k, v)
        };
        (0..n).map(term).collect()
    }

    /// spec 027 FR81: each operation on a block gives the chain of what Lean's definition gives on the chain that the block stands for,
    /// whatever is in it. (The definitions are Lean's, written out above; `proofs/LinearPolynomials.lean` has them from Lean itself.)
    #[test]
    fn blocks_are_leans_chains() {
        let mut r = Random::new(0x6c69_6e65_6172);
        for _ in 0..20_000 {
            let (a, b) = (chain(&mut r), chain(&mut r));
            let (pa, pb) = (Poly::new(a.clone()), Poly::new(b.clone()));
            let k = Integer::from(r.below(7i64) - 3);
            let v = Natural::from(r.below(6u64));
            assert_eq!(
                pa.insert(&k, &v).terms(),
                &lean::insert(&k, &v, &a)[..],
                "insert {a:?}"
            );
            assert_eq!(pa.norm().terms(), &lean::norm(&a)[..], "norm {a:?}");
            assert_eq!(
                pa.combine(&pb).terms(),
                &lean::combine(&a, &b)[..],
                "combine {a:?} {b:?}"
            );
            assert_eq!(
                pa.append(&pb).terms(),
                &[&a[..], &b[..]].concat()[..],
                "append {a:?} {b:?}"
            );
            assert_eq!(pa.mul(&k).terms(), &lean::mul(&a, &k)[..], "mul {a:?} {k}");
            assert_eq!(pa.div(&k).terms(), &lean::div(&a, &k)[..], "div {a:?} {k}");
            assert_eq!(pa.gcd_coeffs(), lean::gcd_coeffs(&a), "gcdCoeffs {a:?}");
            assert_eq!(
                pa.pick_var_to_elim().cloned(),
                lean::pick(&a),
                "pickVarToElim? {a:?}"
            );
            assert_eq!(pa.is_sorted(), lean::is_sorted(&a), "isSorted {a:?}");
            assert_eq!(
                pa.check_coeffs(),
                !a.iter().any(|t| t.0.is_zero()),
                "checkCoeffs {a:?}"
            );
            let l = Integer::from(r.below(7i64) - 3);
            let both = lean::combine(&lean::mul(&a, &k), &lean::mul(&b, &l));
            assert_eq!(
                combine_multiples(&a, Some(&k), &b, Some(&l), usize::MAX).terms(),
                &both[..],
                "{a:?} by {k}, {b:?} by {l}"
            );
            assert_eq!(
                pa.coeff(&v),
                a.iter()
                    .find(|t| t.1 == v)
                    .map_or(Integer::ZERO, |t| t.0.clone())
            );
            assert_eq!(
                pa.lead_coeff(),
                a.first().map_or(Integer::ONE, |t| t.0.clone())
            );
        }
    }
}
