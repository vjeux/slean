//! Products of long magnitudes by a number-theoretic transform, exact (no floating point), in a
//! time that grows little faster than the numbers' length; GMP multiplies long numbers by such a
//! transform too (Schönhage and Strassen's). Karatsuba's product of two numbers of 26 million bits
//! takes 7.5 s, and a half-gcd ([`super::gcd`]) of numbers of 10^8 bits thousands of products.
//!
//! The numbers' 16-bit digits are the coefficients of two polynomials. Their product's
//! coefficients are sums of as many products of two digits as the shorter number has digits, so
//! they lie below the prime `P = 2^64 - 2^32 + 1` ([`MAX`]), and are found modulo `P` by three
//! transforms of a length that is a power of 2 or three times one.
//!
//! [`product`] checks each result modulo another prime, one pass over the three numbers: a wrong
//! product would leave the transform's code only with a chance of 2^-61.

use super::{mul_karatsuba, rem_limb, trim};

/// `2^64 - 2^32 + 1`, prime; `P - 1 = 2^32·3·5·17·257·65537`.
const P: u64 = 0xffff_ffff_0000_0001;

/// `2^64 mod P`.
const EPS: u64 = 0xffff_ffff;

/// A generator of the numbers modulo `P`, without 0, under multiplication.
const GENERATOR: u64 = 7;

/// The most limbs of both numbers together: they have at most `2^32` digits, the longest transform
/// there is, and the shorter one's `n` keep a coefficient below `n·(2^16 - 1)^2 < P`.
const MAX: usize = 1 << 30;

/// The prime that long computations are checked by.
pub(super) const CHECK: u64 = (1 << 61) - 1;

fn add(a: u64, b: u64) -> u64 {
    let (s, carry) = a.overflowing_add(b);
    if carry || s >= P {
        s.wrapping_sub(P)
    } else {
        s
    }
}

fn sub(a: u64, b: u64) -> u64 {
    let (d, borrow) = a.overflowing_sub(b);
    if borrow { d.wrapping_add(P) } else { d }
}

/// `a·b mod P`, for any two words: with `2^64 = 2^32 - 1` and `2^96 = -1` modulo `P`.
#[inline(always)]
fn mul(a: u64, b: u64) -> u64 {
    let x = u128::from(a) * u128::from(b);
    let (lo, hi) = (x as u64, (x >> 64) as u64);
    let (t, borrow) = lo.overflowing_sub(hi >> 32);
    // (after a borrow `t` is at least `2^64 - 2^32`, so this takes nothing below 0)
    let t = if borrow { t - EPS } else { t };
    let (r, carry) = t.overflowing_add((hi & EPS) * EPS);
    // (after a carry `r` is at most `2^64 - 2^33`, so this stays a word)
    let r = if carry { r + EPS } else { r };
    if r >= P { r - P } else { r }
}

fn pow(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, b);
        }
        b = mul(b, b);
        e >>= 1;
    }
    r
}

/// A number whose first power that is 1 is the `n`-th, for an `n` that divides `P - 1`.
fn root(n: usize) -> u64 {
    pow(GENERATOR, (P - 1) / n as u64)
}

/// A stage's powers are made a run at a time: this many from a table, times the run's first.
const RUN: usize = 1 << 10;

/// Parts of at most this many numbers are transformed whole before the next one is begun.
const NEAR: usize = 1 << 15;

/// `f(lo, hi, w^j)` on each pair `j` of a part's halves, in order, for `w` of order `2·lo.len()`.
#[inline(always)]
fn stage(lo: &mut [u64], hi: &mut [u64], w: u64, f: impl Fn(&mut u64, &mut u64, u64)) {
    let mut run = [1u64; RUN];
    let n = lo.len().min(RUN);
    for j in 1..n {
        run[j] = mul(run[j - 1], w);
    }
    let step = mul(run[n - 1], w);
    let mut first = 1;
    for (lo, hi) in lo.chunks_mut(RUN).zip(hi.chunks_mut(RUN)) {
        if first == 1 {
            for ((a, b), &t) in lo.iter_mut().zip(hi).zip(&run) {
                f(a, b, t);
            }
        } else {
            for ((a, b), &t) in lo.iter_mut().zip(hi).zip(&run) {
                f(a, b, mul(first, t));
            }
        }
        first = mul(first, step);
    }
}

/// The transform of `v`, of a length that is a power of 2, its values in bit-reversed order: `w` has
/// that order.
fn forward(v: &mut [u64], w: u64) {
    if v.len() < 2 {
        return;
    }
    let (lo, hi) = v.split_at_mut(v.len() / 2);
    stage(lo, hi, w, |a, b, t| {
        (*a, *b) = (add(*a, *b), mul(sub(*a, *b), t));
    });
    let w = mul(w, w);
    if lo.len() > NEAR {
        forward(lo, w);
        forward(hi, w);
    } else {
        near_forward(lo, w);
        near_forward(hi, w);
    }
}

/// `v.len()` times what [`forward`] made `v` of, for the inverse `w` of its root.
fn inverse(v: &mut [u64], w: u64) {
    if v.len() < 2 {
        return;
    }
    let (lo, hi) = v.split_at_mut(v.len() / 2);
    let w2 = mul(w, w);
    if lo.len() > NEAR {
        inverse(lo, w2);
        inverse(hi, w2);
    } else {
        near_inverse(lo, w2);
        near_inverse(hi, w2);
    }
    stage(lo, hi, w, |a, b, t| {
        let u = mul(*b, t);
        (*a, *b) = (add(*a, u), sub(*a, u));
    });
}

/// The powers `w^0, w^1, …`, `n / 2` of them, for the stages of a part of `n` numbers: a stage of
/// parts half as long takes every second one.
fn powers(w: u64, n: usize) -> Vec<u64> {
    let mut t = Vec::with_capacity(n / 2);
    let mut p = 1;
    for _ in 0..n / 2 {
        t.push(p);
        p = mul(p, w);
    }
    t
}

/// [`forward`] on a part of at most [`NEAR`] numbers, stage by stage.
fn near_forward(v: &mut [u64], w: u64) {
    let mut t = powers(w, v.len());
    let mut n = v.len();
    while n > 1 {
        for part in v.chunks_exact_mut(n) {
            let (lo, hi) = part.split_at_mut(n / 2);
            for ((a, b), &t) in lo.iter_mut().zip(hi).zip(&t) {
                (*a, *b) = (add(*a, *b), mul(sub(*a, *b), t));
            }
        }
        n /= 2;
        halve(&mut t);
    }
}

/// [`inverse`] on a part of at most [`NEAR`] numbers, stage by stage.
fn near_inverse(v: &mut [u64], w: u64) {
    let len = v.len();
    let mut tables = vec![powers(w, len)];
    while let Some(t) = tables.last()
        && t.len() > 1
    {
        let mut t = t.clone();
        halve(&mut t);
        tables.push(t);
    }
    let mut n = 2;
    while n <= len {
        let t = tables.pop().unwrap_or_default();
        for part in v.chunks_exact_mut(n) {
            let (lo, hi) = part.split_at_mut(n / 2);
            for ((a, b), &t) in lo.iter_mut().zip(hi).zip(&t) {
                let u = mul(*b, t);
                (*a, *b) = (add(*a, u), sub(*a, u));
            }
        }
        n *= 2;
    }
}

/// Every second power of a table.
fn halve(t: &mut Vec<u64>) {
    let n = t.len() / 2;
    for k in 0..n {
        t[k] = t[2 * k];
    }
    t.truncate(n);
}

/// The transform of `v` at a length [`length`] gives: a stage of three parts first when 3 divides it.
fn transform(v: &mut [u64]) {
    let n = v.len();
    let w = root(n);
    if n % 3 != 0 {
        forward(v, w);
        return;
    }
    let (a, rest) = v.split_at_mut(n / 3);
    let (b, c) = rest.split_at_mut(n / 3);
    let (r, r2) = (root(3), mul(root(3), root(3)));
    let mut t = 1;
    for ((a, b), c) in a.iter_mut().zip(b.iter_mut()).zip(c.iter_mut()) {
        let (x, y, z) = (*a, *b, *c);
        *a = add(add(x, y), z);
        *b = mul(add(x, add(mul(y, r), mul(z, r2))), t);
        *c = mul(add(x, add(mul(y, r2), mul(z, r))), mul(t, t));
        t = mul(t, w);
    }
    let w = pow(w, 3);
    for part in [a, b, c] {
        forward(part, w);
    }
}

/// `v.len()` times what [`transform`] made `v` of.
fn transform_back(v: &mut [u64]) {
    let n = v.len();
    let w = pow(root(n), n as u64 - 1);
    if n % 3 != 0 {
        inverse(v, w);
        return;
    }
    let (a, rest) = v.split_at_mut(n / 3);
    let (b, c) = rest.split_at_mut(n / 3);
    let w3 = pow(w, 3);
    for part in [&mut *a, &mut *b, &mut *c] {
        inverse(part, w3);
    }
    let (r, r2) = (root(3), mul(root(3), root(3)));
    let mut t = 1;
    for ((a, b), c) in a.iter_mut().zip(b.iter_mut()).zip(c.iter_mut()) {
        let (x, y, z) = (*a, mul(*b, t), mul(*c, mul(t, t)));
        *a = add(add(x, y), z);
        *b = add(x, add(mul(y, r2), mul(z, r)));
        *c = add(x, add(mul(y, r), mul(z, r2)));
        t = mul(t, w);
    }
}

/// The least length of a transform, at least `n`: a power of 2, or three times one.
fn length(n: usize) -> usize {
    let two = n.next_power_of_two();
    let three = 3 * n.div_ceil(3).next_power_of_two();
    two.min(three)
}

/// The 16-bit digits of `a`, least first, and zeros up to `n`.
fn digits(a: &[u64], n: usize) -> Vec<u64> {
    let mut v = Vec::with_capacity(n);
    for &limb in a {
        v.extend([
            limb & 0xffff,
            (limb >> 16) & 0xffff,
            (limb >> 32) & 0xffff,
            limb >> 48,
        ]);
    }
    v.resize(n, 0);
    v
}

/// `a·b` by three transforms (two for a square), unchecked.
fn transformed(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = length(4 * (a.len() + b.len()));
    let mut x = digits(a, n);
    transform(&mut x);
    // `1/n` modulo `P`, for what the way back multiplies by
    let part = pow(n as u64 % P, P - 2);
    if core::ptr::eq(a, b) {
        for x in &mut x {
            *x = mul(mul(*x, *x), part);
        }
    } else {
        let mut y = digits(b, n);
        transform(&mut y);
        for (x, y) in x.iter_mut().zip(&y) {
            *x = mul(mul(*x, *y), part);
        }
    }
    transform_back(&mut x);
    // the coefficients, each times its place, carried into limbs
    let mut out = Vec::with_capacity(a.len() + b.len());
    let mut carry = 0u128;
    for c in x.chunks_exact(4).take(a.len() + b.len()) {
        for (k, &c) in c.iter().enumerate() {
            carry += u128::from(c) << (16 * k);
        }
        out.push(carry as u64);
        carry >>= 64;
    }
    debug_assert!(carry == 0, "a product is as long as its factors together");
    trim(&mut out);
    out
}

/// `a·b` modulo [`CHECK`].
pub(super) fn mul_check(a: u64, b: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(CHECK)) as u64
}

/// Whether `r` is `a·b` modulo [`CHECK`].
fn agrees(a: &[u64], b: &[u64], r: &[u64]) -> bool {
    mul_check(rem_limb(a, CHECK), rem_limb(b, CHECK)) == rem_limb(r, CHECK)
}

/// `a·b` for long `a` and `b`.
pub(super) fn product(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.len() + b.len() <= MAX {
        let r = transformed(a, b);
        if agrees(a, b, &r) {
            return r;
        }
        debug_assert!(false, "a transform's product is the product");
    }
    // (Karatsuba's step, whose parts are shorter)
    mul_karatsuba(a, b)
}

#[cfg(test)]
mod tests {
    use super::super::{add_mag, mul_school, shl_mag, sub_mag};
    use super::*;

    /// A xorshift generator.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn mag(&mut self, len: usize) -> Vec<u64> {
            let plain = self.next() % 2 == 0;
            let mut v: Vec<u64> = (0..len)
                .map(|_| match (plain, self.next() % 4) {
                    (false, 0) => 0,
                    (false, 1) => u64::MAX,
                    _ => self.next(),
                })
                .collect();
            if let Some(top) = v.last_mut() {
                *top |= 1;
            }
            v
        }
    }

    /// spec 014 FR92: arithmetic modulo `P` against 128-bit division, at the edges and at random.
    #[test]
    fn arithmetic_modulo_p() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
        let edges = [
            0,
            1,
            2,
            EPS - 1,
            EPS,
            EPS + 1,
            1 << 63,
            P - 1,
            P,
            P + 1,
            u64::MAX,
        ];
        let check = |a: u64, b: u64| {
            let big = |x: u128| (x % u128::from(P)) as u64;
            assert_eq!(mul(a, b), big(u128::from(a) * u128::from(b)), "{a}·{b}");
            let (a, b) = (a % P, b % P);
            assert_eq!(add(a, b), big(u128::from(a) + u128::from(b)));
            assert_eq!(
                sub(a, b),
                big(u128::from(a) + u128::from(P) - u128::from(b))
            );
        };
        for a in edges {
            edges.iter().for_each(|&b| check(a, b));
        }
        for _ in 0..200_000 {
            check(rng.next(), rng.next());
            check(P - 1 - rng.next() % 8, rng.next());
            check(rng.next() << 32, rng.next() | EPS);
        }
        for n in [2, 3, 1 << 20, 3 << 20, 1 << 32] {
            let w = root(n);
            assert_eq!(pow(w, n as u64), 1);
            assert_ne!(pow(w, n as u64 / 2), 1);
            assert!(n % 3 != 0 || pow(w, n as u64 / 3) != 1);
        }
    }

    /// spec 014 FR92: the way back undoes the transform, at every kind of length.
    #[test]
    fn a_transform_and_back() {
        let mut rng = Rng(0x2545f4914f6cdd1d);
        for n in [
            1,
            2,
            3,
            4,
            6,
            8,
            12,
            768,
            1 << 11,
            3 << 14,
            1 << 16,
            1 << 17,
            3 << 16,
        ] {
            assert_eq!(length(n), n);
            let v: Vec<u64> = (0..n).map(|_| rng.next() % P).collect();
            let mut u = v.clone();
            transform(&mut u);
            transform_back(&mut u);
            let times = |x: &u64| mul(*x, n as u64);
            assert!(
                u.iter().eq(v.iter().map(times).collect::<Vec<_>>().iter()),
                "{n}"
            );
        }
        assert_eq!(
            [5, 7, 9, 13, 25, 33, 49].map(length),
            [6, 8, 12, 16, 32, 48, 64]
        );
    }

    /// spec 014 FR92: the transform's products are the schoolbook's, for numbers of like and
    /// unlike lengths, random, with long runs of zeros and ones, and all ones (the largest
    /// coefficients), and the check tells a wrong one.
    #[test]
    fn products_are_the_schoolbooks() {
        let mut rng = Rng(0x452821e638d01377);
        let school = |a: &[u64], b: &[u64]| {
            let mut r = vec![0u64; a.len() + b.len()];
            mul_school(a, b, &mut r);
            trim(&mut r);
            r
        };
        for (n, m) in [
            (1, 1),
            (1, 2),
            (2, 3),
            (7, 5),
            (31, 33),
            (100, 100),
            (300, 7),
            (511, 513),
            (1000, 1000),
            (3000, 200),
            (4096, 4096),
            (6000, 5000),
        ] {
            for _ in 0..3 {
                let (a, b) = (rng.mag(n), rng.mag(m));
                let r = transformed(&a, &b);
                assert!(r == school(&a, &b), "{n} and {m} limbs");
                assert!(agrees(&a, &b, &r));
                assert!(product(&b, &a) == r);
                assert!(product(&a, &a) == school(&a, &a));
                if !r.is_empty() {
                    let mut wrong = r.clone();
                    let k = rng.next() as usize % wrong.len();
                    wrong[k] ^= 1 << (rng.next() % 64);
                    assert!(!agrees(&a, &b, &wrong));
                }
            }
            // (2^(64n) - 1)·(2^(64m) - 1)
            let (a, b) = (vec![u64::MAX; n], vec![u64::MAX; m]);
            let mut whole = add_mag(&shl_mag(&[1], 64 * (n + m)), &[1]);
            whole = sub_mag(&whole, &shl_mag(&[1], 64 * n));
            whole = sub_mag(&whole, &shl_mag(&[1], 64 * m));
            assert!(transformed(&a, &b) == whole);
        }
    }
}
