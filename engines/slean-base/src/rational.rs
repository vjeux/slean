//! Rational numbers: Lean's `Rat` (v4.37.0's `src/Init/Data/Rat/Basic.lean`), a numerator and a denominator above 0 without a common
//! divisor. A number has one such form, so what an operator gives is what Lean's function of that sign does; each takes that function's
//! steps, too, so that the numbers in between stay as small, and counts those that are objects in Lean ([`heartbeats`](crate::heartbeats)).

use crate::heartbeats::{as_int, int, nat, nat_abs};
use crate::number::{Integer, Natural, operators};
use core::cmp::Ordering;
use core::fmt;
use core::ops::{Add, Div, Mul, Neg, Sub};

/// A rational number.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Rational {
    num: Integer,
    den: Natural,
}

impl Rational {
    pub const ZERO: Rational = Rational {
        num: Integer::ZERO,
        den: Natural::ONE,
    };
    pub const ONE: Rational = Rational {
        num: Integer::ONE,
        den: Natural::ONE,
    };

    /// `mkRat num den`: 0 for `den = 0`.
    pub fn new(num: Integer, den: Natural) -> Rational {
        if den.is_zero() {
            return Rational::ZERO;
        }
        let g = nat(nat_abs(&num).gcd(&den));
        Rational::without(num, den, &g)
    }

    /// `{ num, den }`, of a number that Lean has in that form.
    pub fn of_parts(num: Integer, den: Natural) -> Rational {
        Rational { num, den }
    }

    /// `Rat.maybeNormalize num den g`
    fn without(num: Integer, den: Natural, g: &Natural) -> Rational {
        if *g == Natural::ONE {
            return Rational { num, den };
        }
        Rational {
            num: over(&num, g),
            den: nat(&den / g),
        }
    }

    /// `num`
    pub fn numerator(&self) -> &Integer {
        &self.num
    }

    /// `den`
    pub fn denominator(&self) -> &Natural {
        &self.den
    }

    /// Whether it's the integer `n`.
    pub fn is(&self, n: &Integer) -> bool {
        self.den == Natural::ONE && self.num == *n
    }

    /// `Rat.inv`: 0 for 0.
    pub fn inverse(&self) -> Rational {
        if self.num.is_zero() {
            return self.clone();
        }
        let den = Integer::from(as_int(&self.den).clone());
        Rational {
            num: match self.num.is_below_zero() {
                true => int(-den),
                false => den,
            },
            den: nat_abs(&self.num).clone(),
        }
    }

    /// `Rat.floor`
    pub fn floor(&self) -> Integer {
        if self.den == Natural::ONE {
            return self.num.clone();
        }
        let den = Integer::from(as_int(&self.den).clone());
        int(self.num.ediv_emod(&den).0)
    }

    /// `Rat.ceil`
    pub fn ceil(&self) -> Integer {
        if self.den == Natural::ONE {
            return self.num.clone();
        }
        int(self.floor() + Integer::ONE)
    }

    /// `Rat.add` and `Rat.sub`
    fn sum(&self, b: &Rational, op: fn(Integer, Integer) -> Integer) -> Rational {
        if self.den == Natural::ONE && b.den == Natural::ONE {
            // (Lean multiplies each by 1 first)
            return int(op(int(self.num.clone()), int(b.num.clone()))).into();
        }
        let g = nat(self.den.gcd(&b.den));
        if g == Natural::ONE {
            return Rational {
                num: int(op(by(&self.num, &b.den), by(&b.num, &self.den))),
                den: nat(&self.den * &b.den),
            };
        }
        let (ad, bd) = (nat(&self.den / &g), nat(&b.den / &g));
        let num = int(op(by(&self.num, &bd), by(&b.num, &ad)));
        let g = nat(nat_abs(&num).gcd(&g));
        Rational::without(num, nat(&ad * &b.den), &g)
    }

    /// `Rat.neg`
    fn negated(&self) -> Rational {
        Rational {
            num: int(-&self.num),
            den: self.den.clone(),
        }
    }

    fn plus(&self, b: &Rational) -> Rational {
        self.sum(b, |a, b| a + b)
    }

    fn minus(&self, b: &Rational) -> Rational {
        self.sum(b, |a, b| a - b)
    }

    /// (0 for `b = 0`)
    fn quotient(&self, b: &Rational) -> Rational {
        self.times(&b.inverse())
    }

    /// `Rat.mul`: the common divisors go out before anything is multiplied.
    fn times(&self, b: &Rational) -> Rational {
        let (n1, n2) = (nat_abs(&self.num), nat_abs(&b.num));
        if self.den == Natural::ONE && b.den == Natural::ONE {
            // (Lean divides each by 1 first)
            return int(int(&self.num) * int(&b.num)).into();
        }
        let (g1, g2) = (nat(n1.gcd(&b.den)), nat(n2.gcd(&self.den)));
        Rational {
            num: int(&over(&self.num, &g1) * &over(&b.num, &g2)),
            den: nat(&nat(&self.den / &g2) * &nat(&b.den / &g1)),
        }
    }
}

/// `a * n`
fn by(a: &Integer, n: &Natural) -> Integer {
    int(Integer::new(a.is_below_zero(), a.magnitude() * as_int(n)))
}

/// `a / n`, which `n` divides.
fn over(a: &Integer, n: &Natural) -> Integer {
    int(Integer::new(a.is_below_zero(), a.magnitude() / as_int(n)))
}

impl From<Integer> for Rational {
    fn from(num: Integer) -> Rational {
        let den = Natural::ONE;
        Rational { num, den }
    }
}

impl Neg for &Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        self.negated()
    }
}

impl Neg for Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        self.negated()
    }
}

operators! { Rational:
    Add add plus,
    Sub sub minus,
    Mul mul times,
    Div div quotient,
}

/// `Rat.blt`: by the signs, and where they're the same by the products.
impl Ord for Rational {
    fn cmp(&self, b: &Rational) -> Ordering {
        let sign = |n: &Integer| n.cmp(&Integer::ZERO);
        let signs = sign(&self.num).cmp(&sign(&b.num));
        if signs.is_ne() || self.num.is_zero() {
            return signs;
        }
        by(&self.num, &b.den).cmp(&by(&b.num, &self.den))
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, b: &Rational) -> Option<Ordering> {
        Some(self.cmp(b))
    }
}

/// `toString`
impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == Natural::ONE {
            return fmt::Display::fmt(&self.num, f);
        }
        write!(f, "{}/{}", self.num, self.den)
    }
}

impl fmt::Debug for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `n / d` with the numbers' own arithmetic, `d ≠ 0`: without a common divisor, `d` above 0.
    fn reduced(n: i128, d: i128) -> (i128, i128) {
        let gcd = |mut a: i128, mut b: i128| {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a.abs()
        };
        let (g, sign) = (gcd(n, d), d.signum());
        (sign * n / g, sign * d / g)
    }

    fn parts(q: &Rational) -> (i128, i128) {
        let n = |s: String| s.parse().expect("a small number");
        (n(q.num.to_string()), n(q.den.to_string()))
    }

    /// spec 027 FR81: each operator gives the reduced fraction of what 128-bit arithmetic on the parts does, for every two of the 325
    /// fractions with a numerator of -12 to 12 and a denominator of 0 to 12; so do order, floor, ceiling and the string.
    #[test]
    fn rationals_are_reduced_fractions() {
        let all: Vec<(i128, i128, Rational)> = (-12i64..=12)
            .flat_map(|n| (0u32..=12).map(move |d| (n, d)))
            .map(|(n, d)| {
                let q = Rational::new(n.into(), d.into());
                let (n, d) = if d == 0 { (0, 1) } else { (n.into(), d.into()) };
                (n, d, q)
            })
            .collect();
        for (n, d, q) in &all {
            assert_eq!(parts(q), reduced(*n, *d));
            assert_eq!(parts(&-q), reduced(-n, *d));
            assert_eq!(q.floor().to_string(), n.div_euclid(*d).to_string());
            assert_eq!(q.ceil().to_string(), (-(-n).div_euclid(*d)).to_string());
            let inverse = if *n == 0 { (0, 1) } else { reduced(*d, *n) };
            assert_eq!(parts(&q.inverse()), inverse);
            let (n, d) = reduced(*n, *d);
            let text = if d == 1 {
                format!("{n}")
            } else {
                format!("{n}/{d}")
            };
            assert_eq!(q.to_string(), text);
            assert_eq!(q.is(&(n as i64).into()), d == 1);
        }
        for (n, d, a) in &all {
            for (m, e, b) in &all {
                assert_eq!(parts(&(a + b)), reduced(n * e + m * d, d * e), "{a} + {b}");
                assert_eq!(parts(&(a - b)), reduced(n * e - m * d, d * e), "{a} - {b}");
                assert_eq!(parts(&(a * b)), reduced(n * m, d * e), "{a} * {b}");
                let quotient = if *m == 0 {
                    (0, 1)
                } else {
                    reduced(n * e, d * m)
                };
                assert_eq!(parts(&(a / b)), quotient, "{a} / {b}");
                assert_eq!(a.cmp(b), (n * e).cmp(&(m * d)), "{a} {b}");
            }
        }
    }
}
