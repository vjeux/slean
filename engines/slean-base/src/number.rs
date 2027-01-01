//! Numbers of any size, and Lean's arithmetic of them: [`Natural`] and [`Integer`], over the functions
//! of [`mag`]. The terms, the kernel, `Meta`, compiled code and what reads and writes files hold and
//! compute their big numbers with these (spec 010 FR2, spec 014 FR92).
//!
//! An operator is Lean's function of that sign, for every argument: `a - b` is 0 where `b` is the
//! greater one, `a / 0` is 0, and `a % 0` is `a`.

use crate::mag;
use core::cmp::Ordering;
use core::fmt;
use core::ops::{Add, BitAnd, BitOr, BitXor, Div, Mul, Neg, Rem, Shl, Shr, Sub};

/// A natural number.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Natural(Form);

/// A number below `2^64` is a word and no other form, so that equal numbers are equal forms.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Form {
    Word(u64),
    /// Little-endian limbs: two or more, the last not 0.
    Long(Vec<u64>),
}

use Form::{Long, Word};

/// How an object of Lean's has a natural number (spec 014 FR78).
///
/// Lean makes one object of each number from 2^63 on, and a scalar of each one below that (`mpz_to_nat` of its runtime). `unsafe` code, C code and a forged file can have
/// others, and to Lean these are other numbers than the ones that their digits say: no scalar is equal to an object there (`lean_nat_eq`), so that `x.5` is another name
/// with the 5 as an object than with the 5 that Lean makes. Who goes by a number's digits MUST ask this first ([`NatForm::of`]), or takes two of Lean's numbers for one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum NatForm {
    /// As Lean makes it.
    Leans,
    /// An `Int` below zero, cast.
    BelowZero,
    /// An object where Lean has a scalar, or one with zeros above its digits.
    Another,
}

impl NatForm {
    /// That of the object with these limbs, little-endian.
    #[inline]
    pub const fn of(below_zero: bool, limbs: &[u64]) -> NatForm {
        match limbs {
            _ if below_zero => NatForm::BelowZero,
            [] | [.., 0] => NatForm::Another,
            [n] if *n < 1 << 63 => NatForm::Another,
            _ => NatForm::Leans,
        }
    }
}

/// Up to this many limbs, a result is worked out on the stack ([`Natural::written`]).
const FEW: usize = 8;

impl Natural {
    pub const ZERO: Natural = Natural(Word(0));
    pub const ONE: Natural = Natural(Word(1));

    /// The number with these limbs, little-endian; zeros above the others don't count.
    pub fn from_limbs(mut limbs: Vec<u64>) -> Natural {
        mag::trim(&mut limbs);
        match limbs[..] {
            [] => Self::ZERO,
            [n] => Natural(Word(n)),
            _ => {
                // (a remainder comes with the room its division took)
                if limbs.len() < limbs.capacity() / 4 * 3 {
                    limbs.shrink_to_fit();
                }
                Natural(Long(limbs))
            }
        }
    }

    /// The number of at most `n` limbs that `write` puts, little-endian, into the room it's given, which has only zeros, and of which it says how many limbs
    /// it takes, the last one not 0.
    #[inline(always)]
    fn written(n: usize, write: impl FnOnce(&mut [u64]) -> usize) -> Natural {
        if n <= FEW {
            // (often a word, or shorter than its room: none to take, to clear and to give back)
            let mut few = [0; FEW];
            return match write(&mut few[..n]) {
                0 => Self::ZERO,
                1 => Natural(Word(few[0])),
                k => Natural(Long(few[..k].to_vec())),
            };
        }
        let mut limbs = vec![0; n];
        match write(&mut limbs) {
            0 => Self::ZERO,
            1 => Natural(Word(limbs[0])),
            k => {
                limbs.truncate(k);
                // (a remainder comes with the room its division took)
                if k < n / 4 * 3 {
                    limbs.shrink_to_fit();
                }
                Natural(Long(limbs))
            }
        }
    }

    /// The number `n`.
    #[inline(always)]
    fn of_wide(n: u128) -> Natural {
        match u64::try_from(n) {
            Ok(n) => Natural(Word(n)),
            Err(_) => Natural(Long(vec![n as u64, (n >> 64) as u64])),
        }
    }

    /// The number that `digits` say in decimal: `None` if there is none, or another byte than a digit.
    #[inline]
    pub fn from_decimal(digits: &[u8]) -> Option<Natural> {
        match mag::word_from_decimal(digits) {
            Some(n) => Some(Natural(Word(n))),
            None => mag::from_decimal(digits).map(Self::from_limbs),
        }
    }

    /// The number with these bytes, little-endian: `None` where a 0 stands above the others, with which
    /// one number would have many spellings.
    pub fn from_le_bytes(bytes: &[u8]) -> Option<Natural> {
        if bytes.last() == Some(&0) {
            return None;
        }
        let limb = |part: &[u8]| part.iter().rev().fold(0, |x, &b| x << 8 | u64::from(b));
        Some(Self::from_limbs(bytes.chunks(8).map(limb).collect()))
    }

    /// The bytes, little-endian, without zeros above the others: none for 0.
    pub fn to_le_bytes(&self) -> Vec<u8> {
        let mut bytes: Vec<u8> = self.limbs().iter().flat_map(|x| x.to_le_bytes()).collect();
        bytes.truncate(self.bits().div_ceil(8));
        bytes
    }

    /// The limbs, little-endian, without zeros above the others: none for 0.
    pub fn limbs(&self) -> &[u64] {
        match &self.0 {
            Word(0) => &[],
            Word(n) => core::slice::from_ref(n),
            Long(limbs) => limbs,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.0 == Word(0)
    }

    /// The number for what only compares it with counts of what is in memory.
    pub fn cut(&self) -> Cut {
        Cut::new(self.to_u64().map(|n| n as usize))
    }

    /// The number, where it is below `2^64`.
    pub fn to_u64(&self) -> Option<u64> {
        match self.0 {
            Word(n) => Some(n),
            Long(_) => None,
        }
    }

    pub fn to_u32(&self) -> Option<u32> {
        self.to_u64()?.try_into().ok()
    }

    pub fn to_usize(&self) -> Option<usize> {
        self.to_u64()?.try_into().ok()
    }

    /// Whether Lean has it as an object: from `2^63` on, where a pointer has no room for it (`lean.h`'s `LEAN_MAX_SMALL_NAT`).
    #[inline]
    pub fn is_object(&self) -> bool {
        self.to_u64().is_none_or(|n| n >> 63 != 0)
    }

    /// The number modulo `2^64`.
    pub fn low_u64(&self) -> u64 {
        self.limbs().first().copied().unwrap_or(0)
    }

    /// How many binary digits it has: 0 for 0.
    pub fn bits(&self) -> usize {
        mag::bit_length(self.limbs())
    }

    /// `Nat.testBit`
    pub fn bit(&self, i: usize) -> bool {
        mag::bit(self.limbs(), i)
    }

    /// `Nat.log2`: 0 for 0.
    pub fn log2(&self) -> usize {
        self.bits().saturating_sub(1)
    }

    /// The quotient and the remainder at once ([`Div`], [`Rem`]).
    pub fn div_rem(&self, b: &Natural) -> (Natural, Natural) {
        match (&self.0, &b.0) {
            (_, Word(0)) => (Self::ZERO, self.clone()),
            (Word(a), Word(b)) => (Natural(Word(a / b)), Natural(Word(a % b))),
            _ if *self < *b => (Self::ZERO, self.clone()),
            _ => mag::apart(|| {
                let (x, y) = (self.limbs(), b.limbs());
                if let (Some(x), Some(y)) = (mag::wide_mag(x), mag::wide_mag(y)) {
                    return (Self::of_wide(x / y), Self::of_wide(x % y));
                }
                match mag::log2_exact(y) {
                    // (by a power of two: a shift, and the bits below it)
                    Some(k) => (self >> k, self.below(k)),
                    None => {
                        let (mut rest, mut n) = (Self::ZERO, 0);
                        let quotient = Self::written(mag::div_room(x, y), |q| {
                            rest = Self::written(y.len(), |r| {
                                let (k, m) = mag::divrem_mag_into(x, y, q, r);
                                n = k;
                                m
                            });
                            n
                        });
                        (quotient, rest)
                    }
                }
            }),
        }
    }

    /// `self % 2^k`: the bits below the bit `k`, which are as many limbs as `k` needs, however long `self` is. (`#[inline]`: its one caller has it in
    /// its own codegen unit.)
    #[inline]
    fn below(&self, k: usize) -> Natural {
        let a = self.limbs();
        Self::written(a.len().min(k / 64 + 1), |o| mag::low_mag_into(a, k, o))
    }

    /// `Nat.gcd`
    pub fn gcd(&self, b: &Natural) -> Natural {
        match mag::gcd_wide(self.limbs(), b.limbs()) {
            Some(g) => Self::of_wide(g),
            None => Self::written(mag::gcd_room(self.limbs(), b.limbs()), |o| {
                mag::gcd_mag_into(self.limbs(), b.limbs(), o)
            }),
        }
    }

    /// `Nat.pow`
    pub fn pow(&self, e: usize) -> Natural {
        if let (Word(a), Ok(e)) = (&self.0, u32::try_from(e))
            && let Some(n) = a.checked_pow(e)
        {
            return Natural(Word(n));
        }
        Self::from_limbs(mag::pow_mag(self.limbs(), e))
    }

    /// `Nat.powMod`: `self ^ e % m`, by products no longer than two of `m`.
    pub fn pow_mod(&self, e: &Natural, m: &Natural) -> Natural {
        if m.is_zero() {
            // (Lean's rest of 0: the power, however long)
            return (0..e.bits()).rev().fold(Self::ONE, |r, i| {
                let r = &r * &r;
                if e.bit(i) { r * self } else { r }
            });
        }
        Self::from_limbs(mag::pow_mod_mag(self.limbs(), e.limbs(), m.limbs()))
    }

    /// `self + b`, written where it's wanted ([`Natural::plus`] is this, out of line but for words).
    #[inline(always)]
    fn sum(&self, b: &Natural) -> Natural {
        if let (Word(a), Word(b)) = (&self.0, &b.0) {
            return match a.overflowing_add(*b) {
                (n, false) => Natural(Word(n)),
                (n, true) => Natural(Long(vec![n, 1])),
            };
        }
        let (a, b) = (self.limbs(), b.limbs());
        Self::written(a.len().max(b.len()) + 1, |o| mag::add_mag_into(a, b, o))
    }

    /// `self - b` for a `b` that isn't larger, written where it's wanted.
    #[inline(always)]
    fn difference(&self, b: &Natural) -> Natural {
        let (a, b) = (self.limbs(), b.limbs());
        match (mag::wide_mag(a), mag::wide_mag(b)) {
            (Some(a), Some(b)) => Self::of_wide(a - b),
            _ => Self::written(a.len(), |o| mag::sub_mag_into(a, b, o)),
        }
    }

    /// `self * b`, written where it's wanted ([`Natural::times`] is this, out of line but for words).
    #[inline(always)]
    fn product(&self, b: &Natural) -> Natural {
        if let (Word(a), Word(b)) = (&self.0, &b.0) {
            return Self::of_wide(u128::from(*a) * u128::from(*b));
        }
        // (by a power of two: a shift)
        match (mag::log2_exact(b.limbs()), mag::log2_exact(self.limbs())) {
            (Some(k), _) => self << k,
            (_, Some(k)) => b << k,
            _ => {
                let (a, b) = (self.limbs(), b.limbs());
                Self::written(a.len() + b.len(), |o| mag::mul_mag_into(a, b, o))
            }
        }
    }

    #[inline]
    fn plus(&self, b: &Natural) -> Natural {
        match (&self.0, &b.0) {
            (Word(_), Word(_)) => self.sum(b),
            _ => mag::apart(|| self.sum(b)),
        }
    }

    #[inline]
    fn minus(&self, b: &Natural) -> Natural {
        match (&self.0, &b.0) {
            (Word(a), Word(b)) => Natural(Word(a.saturating_sub(*b))),
            // (mostly the lengths or the highest limbs say so)
            _ if *self <= *b => Self::ZERO,
            _ => mag::apart(|| self.difference(b)),
        }
    }

    #[inline]
    fn times(&self, b: &Natural) -> Natural {
        match (&self.0, &b.0) {
            (Word(_), Word(_)) => self.product(b),
            _ => mag::apart(|| self.product(b)),
        }
    }

    #[inline]
    fn quotient(&self, b: &Natural) -> Natural {
        match (&self.0, &b.0) {
            (_, Word(0)) => Self::ZERO,
            (Word(a), Word(b)) => Natural(Word(a / b)),
            _ => mag::apart(|| {
                let (a, b) = (self.limbs(), b.limbs());
                match (mag::wide_mag(a), mag::wide_mag(b)) {
                    (Some(a), Some(b)) => Self::of_wide(a / b),
                    _ => Self::written(mag::div_room(a, b), |o| mag::div_mag_into(a, b, o)),
                }
            }),
        }
    }

    #[inline]
    fn rest(&self, b: &Natural) -> Natural {
        match (&self.0, &b.0) {
            (_, Word(0)) => self.clone(),
            (Word(a), Word(b)) => Natural(Word(a % b)),
            // (by a power of two: the lowest limb's bits below it)
            (Long(a), Word(d)) if d.is_power_of_two() => Natural(Word(a[0] & (d - 1))),
            (Long(a), Word(d)) => Natural(Word(match mag::wide_mag(a) {
                Some(a) => (a % u128::from(*d)) as u64,
                None => mag::rem_limb(a, *d),
            })),
            _ => mag::apart(|| {
                let (x, y) = (self.limbs(), b.limbs());
                match (mag::wide_mag(x), mag::wide_mag(y)) {
                    (Some(x), Some(y)) => Self::of_wide(x % y),
                    _ => Self::written(x.len().min(y.len()), |o| mag::rem_mag_into(x, y, o)),
                }
            }),
        }
    }

    #[inline]
    fn and(&self, b: &Natural) -> Natural {
        match (&self.0, &b.0) {
            (Word(_), _) | (_, Word(_)) => Natural(Word(self.low_u64() & b.low_u64())),
            (Long(a), Long(b)) => {
                mag::apart(|| Self::written(a.len().min(b.len()), |o| mag::and_mag_into(a, b, o)))
            }
        }
    }

    #[inline]
    fn or(&self, b: &Natural) -> Natural {
        match (&self.0, &b.0) {
            (Word(a), Word(b)) => Natural(Word(a | b)),
            _ => mag::apart(|| {
                let (a, b) = (self.limbs(), b.limbs());
                Self::written(a.len().max(b.len()), |o| mag::or_mag_into(a, b, o))
            }),
        }
    }

    #[inline]
    fn xor(&self, b: &Natural) -> Natural {
        match (&self.0, &b.0) {
            (Word(a), Word(b)) => Natural(Word(a ^ b)),
            _ => mag::apart(|| {
                let (a, b) = (self.limbs(), b.limbs());
                Self::written(a.len().max(b.len()), |o| mag::xor_mag_into(a, b, o))
            }),
        }
    }
}

impl From<u64> for Natural {
    fn from(n: u64) -> Natural {
        Natural(Word(n))
    }
}

impl From<u32> for Natural {
    fn from(n: u32) -> Natural {
        Natural(Word(n.into()))
    }
}

impl From<usize> for Natural {
    fn from(n: usize) -> Natural {
        // (no machine Lean runs on has a wider one)
        Natural(Word(n as u64))
    }
}

impl Default for Natural {
    fn default() -> Natural {
        Self::ZERO
    }
}

impl Ord for Natural {
    fn cmp(&self, b: &Natural) -> Ordering {
        match (&self.0, &b.0) {
            (Word(a), Word(b)) => a.cmp(b),
            _ => mag::cmp_mag(self.limbs(), b.limbs()),
        }
    }
}

impl PartialOrd for Natural {
    fn partial_cmp(&self, b: &Natural) -> Option<Ordering> {
        Some(self.cmp(b))
    }
}

impl fmt::Display for Natural {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Word(n) => n.fmt(f),
            Long(limbs) => f.pad_integral(true, "", &mag::to_decimal(limbs)),
        }
    }
}

impl fmt::Debug for Natural {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// An operator by a function of two references, for owned operands too; `#[inline]` where `inline` stands before the type.
macro_rules! operators {
    (inline $type:ty: $($trait:ident $method:ident $function:ident,)*) => {
        $(operators! { @ $type, $trait, $method, $function, #[inline] })*
    };
    ($type:ty: $($trait:ident $method:ident $function:ident,)*) => {
        $(operators! { @ $type, $trait, $method, $function, })*
    };
    (@ $type:ty, $trait:ident, $method:ident, $function:ident, $(#[$attr:meta])*) => {
        impl $trait<&$type> for &$type {
            type Output = $type;
            $(#[$attr])*
            fn $method(self, b: &$type) -> $type {
                self.$function(b)
            }
        }
        impl $trait<$type> for &$type {
            type Output = $type;
            $(#[$attr])*
            fn $method(self, b: $type) -> $type {
                self.$function(&b)
            }
        }
        impl $trait<&$type> for $type {
            type Output = $type;
            $(#[$attr])*
            fn $method(self, b: &$type) -> $type {
                self.$function(b)
            }
        }
        impl $trait<$type> for $type {
            type Output = $type;
            $(#[$attr])*
            fn $method(self, b: $type) -> $type {
                self.$function(&b)
            }
        }
    };
}

pub(crate) use operators;

operators! { Natural:
    Add add plus,
    Sub sub minus,
    Mul mul times,
    Div div quotient,
    Rem rem rest,
    BitAnd bitand and,
    BitOr bitor or,
    BitXor bitxor xor,
}

/// `Nat.shiftLeft`
impl Shl<usize> for &Natural {
    type Output = Natural;
    fn shl(self, k: usize) -> Natural {
        match self.0 {
            Word(n) if k < 64 && n >> (63 - k) <= 1 => Natural(Word(n << k)),
            _ => mag::apart(|| {
                Natural::written(mag::shl_room(self.limbs(), k), |o| {
                    mag::shl_mag_into(self.limbs(), k, o)
                })
            }),
        }
    }
}

/// `Nat.shiftRight`
impl Shr<usize> for &Natural {
    type Output = Natural;
    fn shr(self, k: usize) -> Natural {
        // (a word or less is left: proofs that go through a number's words ask for many)
        if self.bits() <= k.saturating_add(64) {
            let limb = |i: usize| self.limbs().get(i).copied().unwrap_or(0);
            let two = u128::from(limb(k / 64 + 1)) << 64 | u128::from(limb(k / 64));
            return Natural(Word((two >> (k % 64)) as u64));
        }
        mag::apart(|| {
            Natural::written(self.limbs().len() - k / 64, |o| {
                mag::shr_mag_into(self.limbs(), k, o)
            })
        })
    }
}

/// A number of Lean's that's only compared with counts of what is in memory: an index, an end, how many to take, how
/// often to go on. One that a word doesn't hold is past every count, and all of those are alike.
///
/// So the number plus, times or minus a count is one of these again, and a count minus one is a count. Nothing else is right
/// with a number that's cut, and there is nothing else: two of these can't be compared, and none is given back to Lean.
/// There, two numbers would be one, and `native_decide` proves `False` with that (spec 002 FR35).
///
/// ```
/// # use slean_base::number::Cut;
/// let n = Cut::new(None);
/// assert!(n + 1 > 7 && n.of(&["a", "b"]).is_none());
/// ```
/// ```compile_fail,E0308
/// # use slean_base::number::Cut;
/// let n = Cut::new(None);
/// assert!(n + 1 > n);
/// ```
/// ```compile_fail,E0308
/// # use slean_base::number::Cut;
/// let n: usize = Cut::new(None);
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Cut(usize);

impl Cut {
    /// The number, `None` for one that's past every count.
    #[inline]
    pub fn new(n: Option<usize>) -> Cut {
        Cut(n.unwrap_or(usize::MAX))
    }

    /// The one of `all` at this index.
    #[inline]
    pub fn of<T>(self, all: &[T]) -> Option<&T> {
        all.get(self.0)
    }

    /// The smaller one of the number and a count: a count.
    #[inline]
    pub fn min(self, count: usize) -> usize {
        self.0.min(count)
    }

    /// So many steps, for a loop that ends sooner by itself, or with the memory.
    #[inline]
    pub fn times(self) -> impl Iterator<Item = ()> {
        core::iter::repeat_n((), self.0)
    }

    /// The one of `all` at this index.
    #[inline]
    pub fn nth<I: IntoIterator>(self, all: I) -> Option<I::Item> {
        all.into_iter().nth(self.0)
    }

    /// `all` without the first so many.
    #[inline]
    pub fn skip<I: IntoIterator>(self, all: I) -> impl Iterator<Item = I::Item> {
        all.into_iter().skip(self.0)
    }

    /// The first so many of `all`.
    #[inline]
    pub fn take<I: IntoIterator>(self, all: I) -> impl Iterator<Item = I::Item> {
        all.into_iter().take(self.0)
    }
}

impl From<usize> for Cut {
    #[inline]
    fn from(count: usize) -> Cut {
        Cut(count)
    }
}

impl Add<usize> for Cut {
    type Output = Cut;
    #[inline]
    fn add(self, count: usize) -> Cut {
        Cut(self.0.saturating_add(count))
    }
}

/// Lean's difference: 0 where the count is the larger one.
impl Sub<usize> for Cut {
    type Output = Cut;
    #[inline]
    fn sub(self, count: usize) -> Cut {
        match self.0 {
            usize::MAX => self,
            n => Cut(n.saturating_sub(count)),
        }
    }
}

/// Lean's difference: 0 where the number is the larger one.
impl Sub<Cut> for usize {
    type Output = usize;
    #[inline]
    fn sub(self, n: Cut) -> usize {
        self.saturating_sub(n.0)
    }
}

impl PartialEq<usize> for Cut {
    #[inline]
    fn eq(&self, count: &usize) -> bool {
        self.0 == *count
    }
}

impl PartialOrd<usize> for Cut {
    #[inline]
    fn partial_cmp(&self, count: &usize) -> Option<Ordering> {
        self.0.partial_cmp(count)
    }
}

/// An integer: a natural number, or one below zero.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Integer {
    /// (never of 0)
    below_zero: bool,
    magnitude: Natural,
}

impl Integer {
    pub const ZERO: Integer = Integer {
        below_zero: false,
        magnitude: Natural::ZERO,
    };
    pub const ONE: Integer = Integer {
        below_zero: false,
        magnitude: Natural::ONE,
    };

    /// `magnitude`, or `-magnitude` where `below_zero` says so.
    pub fn new(below_zero: bool, magnitude: Natural) -> Integer {
        Integer {
            below_zero: below_zero && !magnitude.is_zero(),
            magnitude,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.magnitude.is_zero()
    }

    pub fn is_below_zero(&self) -> bool {
        self.below_zero
    }

    /// Whether Lean has it as an object: where 32 bits with a sign have no room for it (`lean.h`'s `LEAN_MIN_SMALL_INT` and
    /// `LEAN_MAX_SMALL_INT`).
    #[inline]
    pub fn is_object(&self) -> bool {
        Self::is_object_of(self.below_zero, &self.magnitude)
    }

    /// [`Integer::is_object`] of `magnitude`, or of `-magnitude` where `below_zero` says so.
    #[inline]
    pub fn is_object_of(below_zero: bool, magnitude: &Natural) -> bool {
        let most = i32::MAX as u64 + u64::from(below_zero);
        magnitude.to_u64().is_none_or(|n| n > most)
    }

    /// `Int.natAbs`
    pub fn magnitude(&self) -> &Natural {
        &self.magnitude
    }

    /// `Int.toNat`: 0 for a number below 0.
    pub fn to_natural(&self) -> Natural {
        if self.below_zero {
            Natural::ZERO
        } else {
            self.magnitude.clone()
        }
    }

    /// `Int.tdiv` and `Int.tmod`, which round towards 0.
    pub fn tdiv_tmod(&self, b: &Integer) -> (Integer, Integer) {
        let (q, r) = self.magnitude.div_rem(&b.magnitude);
        (
            Self::new(self.below_zero != b.below_zero, q),
            Self::new(self.below_zero, r),
        )
    }

    /// `Int.ediv` and `Int.emod` (Lean's `/` and `%`), whose remainder is never below 0 but by 0.
    pub fn ediv_emod(&self, b: &Integer) -> (Integer, Integer) {
        let (q, r) = self.tdiv_tmod(b);
        if !r.below_zero || b.is_zero() {
            return (q, r);
        }
        let sign = Self::new(b.below_zero, Natural::ONE);
        (q - sign, r + Self::from(b.magnitude.clone()))
    }

    /// `self + b`, or `self - b` where `minus` says so, by the magnitudes: their sum where the signs are the same, else the difference with the sign of the
    /// larger one. (Each is written into the result itself: one that's moved right after it was written has to wait for that.)
    #[inline(never)]
    fn sum(&self, b: &Integer, minus: bool) -> Integer {
        let (x, y) = (&self.magnitude, &b.magnitude);
        let sign = b.below_zero != minus;
        if self.below_zero == sign {
            return Self::new(sign, x.sum(y));
        }
        match x.cmp(y) {
            Ordering::Less => Self::new(sign, y.difference(x)),
            _ => Self::new(self.below_zero, x.difference(y)),
        }
    }

    fn plus(&self, b: &Integer) -> Integer {
        self.sum(b, false)
    }

    fn minus(&self, b: &Integer) -> Integer {
        self.sum(b, true)
    }

    #[inline(never)]
    fn times(&self, b: &Integer) -> Integer {
        Self::new(
            self.below_zero != b.below_zero,
            self.magnitude.product(&b.magnitude),
        )
    }
}

impl From<Natural> for Integer {
    fn from(n: Natural) -> Integer {
        Integer::new(false, n)
    }
}

impl From<i64> for Integer {
    fn from(n: i64) -> Integer {
        Integer::new(n < 0, n.unsigned_abs().into())
    }
}

impl Neg for &Integer {
    type Output = Integer;
    fn neg(self) -> Integer {
        -self.clone()
    }
}

impl Neg for Integer {
    type Output = Integer;
    fn neg(self) -> Integer {
        Integer::new(!self.below_zero, self.magnitude)
    }
}

// (`#[inline]`: an `Integer`'s operator only passes its operands on, and where its caller lies in another codegen unit, that would be a call of its own)
operators! { inline Integer:
    Add add plus,
    Sub sub minus,
    Mul mul times,
}

impl Ord for Integer {
    fn cmp(&self, b: &Integer) -> Ordering {
        match (self.below_zero, b.below_zero) {
            (false, false) => self.magnitude.cmp(&b.magnitude),
            (true, true) => b.magnitude.cmp(&self.magnitude),
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
        }
    }
}

impl PartialOrd for Integer {
    fn partial_cmp(&self, b: &Integer) -> Option<Ordering> {
        Some(self.cmp(b))
    }
}

impl fmt::Display for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad_integral(!self.below_zero, "", &self.magnitude.to_string())
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR78: each natural number is an object of Lean's from 2^63 on and a scalar below, and its last limb isn't 0.
    #[test]
    fn one_object_of_a_number_is_leans() {
        use NatForm::{Another, BelowZero, Leans};
        let last = (1 << 63) - 1;
        for (limbs, form) in [
            (&[][..], Another),
            (&[0], Another),
            (&[5], Another),
            (&[last], Another),
            (&[last, 0], Another),
            (&[last + 1], Leans),
            (&[last + 1, 0], Another),
            (&[u64::MAX], Leans),
            (&[0, 1], Leans),
            (&[0, 1, 0], Another),
            (&[0, 0, 1], Leans),
        ] {
            assert_eq!(NatForm::of(false, limbs), form, "{limbs:?}");
            assert_eq!(NatForm::of(true, limbs), BelowZero, "{limbs:?}");
        }
    }

    /// spec 002 FR35: a [`Cut`] answers as the number itself does, for every number and every count: compared with one, with
    /// one added or taken away, as an index and as how many to take. A number that a word doesn't hold is past every count, also
    /// after the largest count is taken from it.
    #[test]
    fn a_cut_number_is_past_every_count() {
        let counts = [0, 1, 2, 3, 1000, isize::MAX as usize];
        let all = ["a", "b", "c"];
        let mut words = vec![0, 1, 2, 3, 4, 1000, u128::from(u64::MAX) >> 2];
        words.extend([
            1 << 63,
            u128::from(u64::MAX) - 1,
            1 << 64,
            (1 << 64) + 1,
            1 << 70,
        ]);
        for n in words {
            let cut = natural(n).cut();
            for count in counts {
                let k = count as u128;
                assert_eq!(cut.partial_cmp(&count), Some(n.cmp(&k)), "{n} {count}");
                assert_eq!(cut == count, n == k);
                assert_eq!(cut.min(count) as u128, n.min(k));
                assert_eq!((count - cut) as u128, k.saturating_sub(n));
                for other in counts {
                    let o = other as u128;
                    let more = (cut + count).partial_cmp(&other);
                    assert_eq!(more, Some((n + k).cmp(&o)), "{n} + {count}, {other}");
                    let less = (cut - count).partial_cmp(&other);
                    assert_eq!(
                        less,
                        Some(n.saturating_sub(k).cmp(&o)),
                        "{n} - {count}, {other}"
                    );
                }
            }
            let at = usize::try_from(n).unwrap_or(usize::MAX);
            assert_eq!(cut.of(&all), all.get(at));
            assert_eq!(cut.nth(all), all.get(at).copied());
            assert!(cut.take(all).eq(all.into_iter().take(at)));
            assert!(cut.skip(all).eq(all.into_iter().skip(at)));
            assert_eq!(cut.times().take(5).count(), at.min(5));
        }
    }

    /// Numbers at and around the ends of a word and of two.
    fn edges() -> Vec<u128> {
        let mut edges = vec![
            0,
            1,
            2,
            3,
            7,
            10,
            1 << 63,
            u128::MAX / 3,
            u128::MAX - 1,
            u128::MAX,
        ];
        for end in [1 << 32, 1 << 64, 1 << 65, 1 << 127] {
            edges.extend([end - 1, end, end + 1]);
        }
        edges
    }

    fn natural(n: u128) -> Natural {
        Natural::from_limbs(vec![n as u64, (n >> 64) as u64])
    }

    fn integer(n: i128) -> Integer {
        Integer::new(n < 0, natural(n.unsigned_abs()))
    }

    /// spec 010 FR2, spec 014 FR92: every function of natural numbers gives what the compiler's 128-bit
    /// arithmetic gives, where that has room for the result, and what Lean defines for 0 as a divisor
    /// and for a difference below 0; where it has no room, the inverse operation gives the number back.
    #[test]
    fn naturals_against_128_bits() {
        for (a, x) in edges().into_iter().map(|a| (a, natural(a))) {
            assert_eq!(
                (x.to_string(), format!("{x:>41}")),
                (a.to_string(), format!("{a:>41}"))
            );
            assert_eq!(
                Natural::from_decimal(a.to_string().as_bytes()),
                Some(x.clone())
            );
            assert_eq!(x.to_u64(), u64::try_from(a).ok());
            assert_eq!((x.to_u32(), x.low_u64()), (u32::try_from(a).ok(), a as u64));
            assert_eq!(x.bits(), 128 - a.leading_zeros() as usize);
            assert_eq!(x.log2(), a.checked_ilog2().unwrap_or(0) as usize);
            assert_eq!(x.is_zero(), a == 0);
            let bytes = &a.to_le_bytes()[..x.bits().div_ceil(8)];
            assert_eq!(x.to_le_bytes(), bytes);
            assert_eq!(Natural::from_le_bytes(bytes), Some(x.clone()));
            assert_eq!(Natural::from_le_bytes(&[bytes, &[0]].concat()), None);
            for k in [0, 1, 31, 63, 64, 65, 127, 128, 1000] {
                assert_eq!(
                    &x >> k,
                    natural(a.checked_shr(k as u32).unwrap_or(0)),
                    "{a} >> {k}"
                );
                assert_eq!(&(&x << k) >> k, x);
                assert_eq!(
                    &x << k,
                    &x * natural(1 << (k % 64)) * Natural::from(2u64).pow(k - k % 64)
                );
                assert_eq!(x.bit(k), k < 128 && a >> k & 1 == 1);
            }
            assert_eq!((x.pow(0), x.pow(1)), (Natural::ONE, x.clone()));
            for (e, m) in [
                (0, 0),
                (0, 1),
                (0, 9),
                (3, 0),
                (5, 1),
                (13, 1 << 64),
                (77, 10u128.pow(25)),
            ] {
                let (e, m) = (Natural::from(e as u64), natural(m));
                assert_eq!(
                    x.pow_mod(&e, &m),
                    x.pow(e.low_u64() as usize) % &m,
                    "{x} ^ {e} % {m}"
                );
            }
            assert_eq!(x.pow(3), &x * &x * &x);
            for (b, y) in edges().into_iter().map(|b| (b, natural(b))) {
                assert_eq!((x.cmp(&y), x == y), (a.cmp(&b), a == b));
                let (sum, product) = (&x + &y, &x * &y);
                assert_eq!(&sum - &y, x);
                assert_eq!(
                    &product / &y,
                    if b == 0 { Natural::ZERO } else { x.clone() }
                );
                if let Some(n) = a.checked_add(b) {
                    assert_eq!(sum, natural(n));
                }
                if let Some(n) = a.checked_mul(b) {
                    assert_eq!(product, natural(n), "{a}·{b}");
                }
                assert_eq!(&x - &y, natural(a.saturating_sub(b)));
                assert_eq!(&x / &y, natural(a.checked_div(b).unwrap_or(0)));
                assert_eq!(&x % &y, natural(a.checked_rem(b).unwrap_or(a)));
                assert_eq!(x.div_rem(&y), (&x / &y, &x % &y));
                assert_eq!(&x & &y, natural(a & b));
                assert_eq!(&x | &y, natural(a | b));
                assert_eq!(&x ^ &y, natural(a ^ b));
                let (mut g, mut h) = (a, b);
                while h > 0 {
                    (g, h) = (h, g % h);
                }
                assert_eq!(x.gcd(&y), natural(g));
            }
        }
    }

    /// spec 010 FR2, spec 014 FR92: every function of integers gives what the compiler's 128-bit
    /// arithmetic gives, and what Lean defines for 0 as a divisor.
    #[test]
    fn integers_against_128_bits() {
        let edges: Vec<i128> = edges()
            .into_iter()
            .filter_map(|n| i128::try_from(n).ok())
            .flat_map(|n| [n, -n])
            .collect();
        for (a, x) in edges.iter().map(|&a| (a, integer(a))) {
            assert_eq!(
                (x.to_string(), format!("{x:>41}")),
                (a.to_string(), format!("{a:>41}"))
            );
            assert_eq!(-x.clone(), integer(-a));
            assert_eq!(x.to_natural(), natural(a.max(0) as u128));
            assert_eq!((x.is_below_zero(), x.is_zero()), (a < 0, a == 0));
            if let Ok(n) = i64::try_from(a) {
                assert_eq!(Integer::from(n), x);
            }
            for (b, y) in edges.iter().map(|&b| (b, integer(b))) {
                assert_eq!((x.cmp(&y), x == y), (a.cmp(&b), a == b));
                assert_eq!(&x + &y - &y, x);
                assert_eq!(&x - &y, &x + -y.clone());
                if let Some(n) = a.checked_add(b) {
                    assert_eq!(&x + &y, integer(n));
                }
                if let Some(n) = a.checked_mul(b) {
                    assert_eq!(&x * &y, integer(n));
                }
                let (tdiv, tmod) = (a.checked_div(b), a.checked_rem(b));
                let t = (integer(tdiv.unwrap_or(0)), integer(tmod.unwrap_or(a)));
                assert_eq!(x.tdiv_tmod(&y), t);
                let (ediv, emod) = (a.checked_div_euclid(b), a.checked_rem_euclid(b));
                let e = (integer(ediv.unwrap_or(0)), integer(emod.unwrap_or(a)));
                assert_eq!(x.ediv_emod(&y), e, "{a} by {b}");
            }
        }
        assert_eq!(Integer::from(i64::MIN).to_string(), i64::MIN.to_string());
        assert_eq!(Integer::new(true, Natural::ZERO), Integer::ZERO);
    }
}
