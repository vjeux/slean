//! An integer of Lean's (`Int`) in Rust arithmetic, exact at every size (spec 002 FR37): an `i128`
//! while the value fits one, the runtime's `Int` past it. Every operation is checked, so none wraps,
//! caps or gives a default; a remainder by an `i64` is an `i64`, and the calendar's bounded fields
//! (a month, a day, an hour) go on in `i64` arithmetic from there.

use lean_obj::{Int, Obj, Value as _};
use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Rem, Sub};

#[derive(Clone)]
pub(crate) enum Exact {
    Small(i128),
    Big(Int),
}

impl Exact {
    /// The value of an offset, a year or another `Int` object.
    pub(crate) fn of(o: &Obj) -> Exact {
        let i = Int::cast_ref(o);
        match i.parts() {
            None => match i.to_small() {
                Some(v) => Exact::Small(v.into()),
                None => Exact::Big(i.clone()),
            },
            Some((neg, &[lo])) => Exact::Small(signed(neg, lo.into())),
            Some((neg, &[lo, hi])) if hi < 1 << 63 => {
                Exact::Small(signed(neg, u128::from(hi) << 64 | u128::from(lo)))
            }
            Some(_) => Exact::Big(i.clone()),
        }
    }

    pub(crate) fn to_int(&self) -> Int {
        match self {
            Exact::Small(v) => match i64::try_from(*v) {
                Ok(v) => Int::from_i64(v),
                Err(_) => {
                    let m = v.unsigned_abs();
                    Int::from_parts(*v < 0, &[m as u64, (m >> 64) as u64])
                }
            },
            Exact::Big(i) => i.clone(),
        }
    }

    pub(crate) fn into_obj(self) -> Obj {
        self.to_int().into_obj()
    }

    /// `small` of two values that fit an `i128` when its result does, else `big` of both.
    fn op(
        &self,
        other: &Exact,
        small: impl FnOnce(i128, i128) -> Option<i128>,
        big: impl FnOnce(&Int, &Int) -> Int,
    ) -> Exact {
        if let (Exact::Small(a), Exact::Small(b)) = (self, other)
            && let Some(r) = small(*a, *b)
        {
            return Exact::Small(r);
        }
        Exact::of(big(&self.to_int(), &other.to_int()).as_obj())
    }

    /// `Int.ediv` (`/`) by a positive number.
    #[inline]
    pub(crate) fn ediv(&self, m: i64) -> Exact {
        self.divided(m, i64::div_euclid, i128::checked_div_euclid, Int::ediv)
    }

    /// `Int.emod` (`%`) by a positive number: `0 … m - 1`.
    #[inline]
    pub(crate) fn emod(&self, m: i64) -> i64 {
        self.divided(m, i64::rem_euclid, i128::checked_rem_euclid, Int::emod)
            .remainder()
    }

    /// `Int.tdiv` by a positive number.
    #[inline]
    pub(crate) fn tdiv(&self, m: i64) -> Exact {
        self.divided(m, i64::div, i128::checked_div, Int::div)
    }

    /// `Int.tmod` by a positive number: of the value's sign, `-(m - 1) … m - 1`.
    #[inline]
    pub(crate) fn tmod(&self, m: i64) -> i64 {
        self.divided(m, i64::rem, i128::checked_rem, Int::modulo)
            .remainder()
    }

    /// A quotient or remainder by the positive `m`: `word`'s for a value that fits an `i64`, whose
    /// division is one instruction, else as [`Exact::op`].
    #[inline]
    fn divided(
        &self,
        m: i64,
        word: impl FnOnce(i64, i64) -> i64,
        small: impl FnOnce(i128, i128) -> Option<i128>,
        big: impl FnOnce(&Int, &Int) -> Int,
    ) -> Exact {
        if let Exact::Small(v) = self
            && let Ok(v) = i64::try_from(*v)
        {
            return word(v, m).into();
        }
        self.op(&m.into(), small, big)
    }

    /// A remainder by an `i64`, which fits one.
    #[inline]
    fn remainder(self) -> i64 {
        let Exact::Small(v) = self else {
            unreachable!("a remainder by a 64-bit number")
        };
        i64::try_from(v).expect("a remainder by a 64-bit number")
    }

    /// `Int.natAbs` as an integer, and whether the value is negative.
    pub(crate) fn sign_and_magnitude(&self) -> (bool, Exact) {
        let neg = *self < 0;
        (neg, if neg { -self } else { self.clone() })
    }

    /// The decimal digits, a minus before a negative number's.
    pub(crate) fn digits(&self) -> String {
        match self {
            Exact::Small(v) => match i64::try_from(*v) {
                Ok(v) => v.to_string(),
                Err(_) => v.to_string(),
            },
            Exact::Big(i) => i.to_string(),
        }
    }
}

/// `neg` and a magnitude below 2^127.
fn signed(neg: bool, m: u128) -> i128 {
    let m = i128::try_from(m).expect("a magnitude below 2^127");
    if neg { -m } else { m }
}

/// A month, a day, an hour, …: a `Bounded.LE` whose bounds are Lean's small integers, as its type
/// proves.
pub(crate) fn bounded(o: &Obj) -> i64 {
    Int::cast_ref(o)
        .to_small()
        .expect("an ordinal within its bounds")
}

impl From<i32> for Exact {
    fn from(v: i32) -> Exact {
        Exact::Small(v.into())
    }
}

impl From<i64> for Exact {
    fn from(v: i64) -> Exact {
        Exact::Small(v.into())
    }
}

impl From<&Exact> for Exact {
    fn from(v: &Exact) -> Exact {
        v.clone()
    }
}

macro_rules! operators {
    ($($trait:ident $name:ident: $small:ident, $big:ident;)*) => {$(
        impl<T: Into<Exact>> $trait<T> for &Exact {
            type Output = Exact;
            fn $name(self, other: T) -> Exact {
                self.op(&other.into(), i128::$small, Int::$big)
            }
        }
        impl<T: Into<Exact>> $trait<T> for Exact {
            type Output = Exact;
            fn $name(self, other: T) -> Exact {
                (&self).$name(other)
            }
        }
    )*};
}

operators! {
    Add add: checked_add, add;
    Sub sub: checked_sub, sub;
    Mul mul: checked_mul, mul;
}

impl Neg for &Exact {
    type Output = Exact;
    fn neg(self) -> Exact {
        Exact::Small(0) - self
    }
}

impl PartialEq for Exact {
    fn eq(&self, other: &Exact) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Exact {}

impl PartialOrd for Exact {
    fn partial_cmp(&self, other: &Exact) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Exact {
    fn cmp(&self, other: &Exact) -> Ordering {
        match (self, other) {
            (Exact::Small(a), Exact::Small(b)) => a.cmp(b),
            _ => self.to_int().cmp(&other.to_int()),
        }
    }
}

impl PartialEq<i64> for Exact {
    fn eq(&self, other: &i64) -> bool {
        *self == Exact::from(*other)
    }
}

impl PartialOrd<i64> for Exact {
    fn partial_cmp(&self, other: &i64) -> Option<Ordering> {
        self.partial_cmp(&Exact::from(*other))
    }
}

impl std::fmt::Display for Exact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.digits())
    }
}

impl std::fmt::Debug for Exact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR37: every operation gives `Int`'s result, on both sides of each machine integer's
    /// limits and past them.
    #[test]
    fn exact_arithmetic_is_ints() {
        let mut numbers = Vec::new();
        for bits in [0, 31, 62, 63, 64, 126, 127, 128, 200] {
            let power = (0..bits).fold(Int::from_i64(1), |p, _| p.add(&p));
            for d in -2..=2 {
                let n = power.add(&Int::from_i64(d));
                numbers.push(n.neg());
                numbers.push(n);
            }
        }
        for a in &numbers {
            let x = Exact::of(a.as_obj());
            assert_eq!((x.to_int(), x.to_string()), (a.clone(), a.to_string()));
            let zero = Int::from_i64(0);
            let magnitude = Int::of_nat(&a.nat_abs());
            let (neg, m) = x.sign_and_magnitude();
            assert_eq!((neg, m.to_int()), (*a < zero, magnitude), "{a}");
            for b in &numbers {
                let y = Exact::of(b.as_obj());
                assert_eq!((&x + &y).to_int(), a.add(b), "{a} + {b}");
                assert_eq!((&x - &y).to_int(), a.sub(b), "{a} - {b}");
                assert_eq!((&x * &y).to_int(), a.mul(b), "{a} * {b}");
                assert_eq!(x.cmp(&y), a.cmp(b), "{a} and {b}");
                assert_eq!(x == y, a == b, "{a} and {b}");
            }
            for m in [1, 7, 60, 400, 146_097, 1_000_000_000, i64::MAX] {
                let n = Int::from_i64(m);
                assert_eq!(x.ediv(m).to_int(), a.ediv(&n), "{a} / {m}");
                assert_eq!(Int::from_i64(x.emod(m)), a.emod(&n), "{a} % {m}");
                assert_eq!(x.tdiv(m).to_int(), a.div(&n), "{a}.tdiv {m}");
                assert_eq!(Int::from_i64(x.tmod(m)), a.modulo(&n), "{a}.tmod {m}");
            }
        }
    }
}
