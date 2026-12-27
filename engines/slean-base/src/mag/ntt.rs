//! Products of long magnitudes by number-theoretic transforms, exact (no floating point), in a time
//! that grows little faster than the numbers' length: by Schönhage and Strassen's, as GMP ([`fft`]), and
//! for the longest ones by that of three primes, which is faster there.
//!
//! The numbers' limbs are the coefficients of two polynomials. A coefficient of their product is a sum
//! of fewer than `2^48` products of two limbs, so it lies below the product of three primes that are
//! nearly `2^60`, and is found modulo each of them by three transforms ([`Field`]) of a length that is a
//! power of 2 or three times one.
//!
//! [`product`] checks each result modulo another prime, one pass over the three numbers: a wrong
//! product would leave the transform's code only with a chance of 2^-61.

use super::{fft, mul};

/// Arithmetic modulo `P`, a prime below `2^60` whose predecessor `3·2^36` divides and that has `G` as a
/// generator, on numbers below `2^64` of which only the remainder counts. A number `x` stands for `x/β`
/// (Montgomery's form), but where it says plain.
struct Field<const P: u64, const G: u64>;

/// The primes.
type One = Field<0x0fff_fed0_0000_0001, 5>;
type Two = Field<0x0fff_fba0_0000_0001, 5>;
type Three = Field<0x0fff_fa50_0000_0001, 11>;

/// Their first two, and the first two's product, in limbs.
const P1: u64 = One::P;
const P12: u128 = One::P as u128 * Two::P as u128;

/// The longest transform there is, `3·2^36` numbers, is far longer than a product of numbers in memory.
const ORDERS: usize = 34;

/// Parts of at most this many numbers are transformed whole before the next one is begun.
const NEAR: usize = 1 << 13;

impl<const P: u64, const G: u64> Field<P, G> {
    const P: u64 = P;

    /// `1/P` modulo `β`: each step doubles the bits that are right, of which `P` itself has three.
    const INVERSE: u64 = {
        let (mut x, mut k) = (P, 0);
        while k < 5 {
            x = x.wrapping_mul(2u64.wrapping_sub(P.wrapping_mul(x)));
            k += 1;
        }
        x
    };

    /// 1, and what turns a plain number into the number for it.
    const ONE: u64 = ((1u128 << 64) % P as u128) as u64;
    const ENTER: u64 = (Self::ONE as u128 * Self::ONE as u128 % P as u128) as u64;

    /// A number whose first power that is 1 is the fourth, and one of which it is the third.
    const I: u64 = Self::root(4);
    const THIRD: u64 = Self::root(3);

    /// For each `k` the turn of the block after one whose number ends in `k` ones ([`Self::turn`]), and
    /// its inverse.
    const NEXT: [[u64; ORDERS]; 2] = {
        let (mut next, mut k) = ([[0; ORDERS]; 2], 0);
        let mut ones = [Self::ONE; 2];
        while k < ORDERS {
            let root = Self::root(8 << k);
            let both = [root, Self::power(root, P - 2)];
            next[0][k] = Self::least(Self::times(both[0], ones[1]));
            next[1][k] = Self::least(Self::times(both[1], ones[0]));
            ones = [
                Self::least(Self::times(ones[0], both[0])),
                Self::least(Self::times(ones[1], both[1])),
            ];
            k += 1;
        }
        next
    };

    /// `x·y`, below `2P`, for an `x·y` below `β·P`.
    #[inline(always)]
    const fn times(x: u64, y: u64) -> u64 {
        let xy = x as u128 * y as u128;
        // the multiple of `P` with the same low limb
        let q = (xy as u64).wrapping_mul(Self::INVERSE);
        let less = ((q as u128 * P as u128) >> 64) as u64;
        ((xy >> 64) as u64).wrapping_sub(less).wrapping_add(P)
    }

    /// The least number that stands for what `x`, below `2P`, does.
    #[inline(always)]
    const fn least(x: u64) -> u64 {
        if x >= P { x - P } else { x }
    }

    const fn power(mut x: u64, mut e: u64) -> u64 {
        let mut r = Self::ONE;
        while e > 0 {
            if e & 1 == 1 {
                r = Self::least(Self::times(r, x));
            }
            x = Self::least(Self::times(x, x));
            e >>= 1;
        }
        r
    }

    /// A number whose first power that is 1 is the `n`-th, for an `n` that divides `P - 1`.
    const fn root(n: u64) -> u64 {
        let generator = Self::least(Self::times(G, Self::ENTER));
        Self::power(generator, (P - 1) / n)
    }

    /// The transform finds the remainders of a polynomial by `x - z` for each `z` whose `n`-th power
    /// is 1, by the remainders of remainders: that by `x^n - z⁴`, a block, becomes those by
    /// `x^(n/4) - z`, `+ z`, `- i·z` and `+ i·z`. The four from the block numbered `s` are numbered from
    /// `4s` on, and `z` is its [turn](Self::turn). This is the step for a coefficient of each quarter
    /// of a block, given the first three powers of `z`; it leaves numbers below 12P, and takes such.
    #[inline(always)]
    fn split(x: [u64; 4], z: [u64; 3]) -> [u64; 4] {
        let x0 = if x[0] >= 6 * P { x[0] - 6 * P } else { x[0] };
        let [x1, x2, x3] = [
            Self::times(x[1], z[0]),
            Self::times(x[2], z[1]),
            Self::times(x[3], z[2]),
        ];
        let (even, odd) = (x0 + x2, x1 + x3);
        let even_less = x0 + 2 * P - x2;
        let odd_less = Self::times(x1 + 2 * P - x3, Self::I);
        [
            even + odd,
            even + 4 * P - odd,
            even_less + odd_less,
            even_less + 2 * P - odd_less,
        ]
    }

    /// Four times what [`split`](Self::split) made `x` of, given the first three powers of the inverse
    /// of the turn: from numbers below `4P` to such numbers.
    #[inline(always)]
    fn join(x: [u64; 4], z: [u64; 3]) -> [u64; 4] {
        let (even, odd) = (x[0] + x[1], x[0] + 4 * P - x[1]);
        let even_more = x[2] + x[3];
        // (`-1/i` is `i`)
        let odd_more = Self::times(x[3] + 4 * P - x[2], Self::I);
        let sum = even + even_more;
        let sum = if sum >= 8 * P { sum - 8 * P } else { sum };
        [
            if sum >= 4 * P { sum - 4 * P } else { sum },
            Self::times(odd + odd_more, z[0]),
            Self::times(even + 8 * P - even_more, z[1]),
            Self::times(odd + 2 * P - odd_more, z[2]),
        ]
    }

    /// The first three powers of `z`.
    #[inline(always)]
    fn powers(z: u64) -> [u64; 3] {
        let z2 = Self::least(Self::times(z, z));
        [z, z2, Self::least(Self::times(z2, z))]
    }

    /// `f` on the four numbers at each place of the quarters of `block`.
    #[inline(always)]
    fn quarters(block: &mut [u64], f: impl Fn([u64; 4]) -> [u64; 4]) {
        let (ab, cd) = block.split_at_mut(block.len() / 2);
        let (a, b) = ab.split_at_mut(ab.len() / 2);
        let (c, d) = cd.split_at_mut(cd.len() / 2);
        for (((a, b), c), d) in a.iter_mut().zip(b).zip(c).zip(d) {
            [*a, *b, *c, *d] = f([*a, *b, *c, *d]);
        }
    }

    /// `f` on the quarters of each block of `n` numbers of `v`, given the powers of the block's turn or
    /// of its inverse, for blocks numbered from `s` on, and `by` ([`turn`](Self::turn)).
    #[inline(always)]
    fn blocks(
        v: &mut [u64],
        n: usize,
        (s, by, inverse): (usize, u64, bool),
        f: impl Fn([u64; 4], [u64; 3]) -> [u64; 4],
    ) {
        let next = &Self::NEXT[usize::from(inverse)];
        let mut z = Self::turn(s, by, inverse);
        // the turn of the block after that numbered `s + k`
        let after =
            |z, k: usize| Self::least(Self::times(z, next[(s + k).trailing_ones() as usize]));
        if n == 4 {
            for (k, block) in v.as_chunks_mut().0.iter_mut().enumerate() {
                *block = f(*block, Self::powers(z));
                z = after(z, k);
            }
        } else {
            for (k, block) in v.chunks_exact_mut(n).enumerate() {
                let powers = Self::powers(z);
                Self::quarters(block, |x| f(x, powers));
                z = after(z, k);
            }
        }
    }

    /// The turn of the block numbered `s`, times `by` ([`split`](Self::split)), or its inverse: the
    /// fourth root of what the block's remainders are by. A bit `k` of `s` multiplies it by the root
    /// that `8·2^k` is the order of.
    fn turn(s: usize, by: u64, inverse: bool) -> u64 {
        let next = &Self::NEXT[usize::from(inverse)];
        // (from the turn of 0, one, by the bits that `s` has: `2^k` follows `2^k - 1`, which has `k`
        // ones, and the turn of that is the product of the turns of its bits)
        let (mut z, mut all) = (by, Self::ONE);
        for (k, &next) in next.iter().enumerate().take_while(|&(k, _)| s >> k > 0) {
            let of_bit = Self::least(Self::times(next, all));
            all = Self::least(Self::times(all, of_bit));
            if s >> k & 1 == 1 {
                z = Self::least(Self::times(z, of_bit));
            }
        }
        z
    }

    /// The transform of the block numbered `s`, of a length that is a power of 4.
    fn forward(v: &mut [u64], s: usize, by: u64) {
        let len = v.len();
        if len > NEAR {
            Self::blocks(v, len, (s, by, false), Self::split);
            for (k, v) in v.chunks_exact_mut(len / 4).enumerate() {
                Self::forward(v, 4 * s + k, by);
            }
            return;
        }
        let mut n = len;
        while n > 1 {
            Self::blocks(v, n, (s * (len / n), by, false), Self::split);
            n /= 4;
        }
    }

    /// `v.len()` times what [`forward`](Self::forward) made `v` of, for the inverse of its `by`.
    fn inverse(v: &mut [u64], s: usize, by: u64) {
        let len = v.len();
        if len > NEAR {
            for (k, v) in v.chunks_exact_mut(len / 4).enumerate() {
                Self::inverse(v, 4 * s + k, by);
            }
            Self::blocks(v, len, (s, by, true), Self::join);
            return;
        }
        let mut n = 4;
        while n <= len {
            Self::blocks(v, n, (s * (len / n), by, true), Self::join);
            n *= 4;
        }
    }

    /// The transform of `v`, whose length is a power of 2.
    fn power_of_two(v: &mut [u64], by: u64) {
        if v.len().trailing_zeros().is_multiple_of(2) {
            return Self::forward(v, 0, by);
        }
        // the remainders by `x^(n/2) - by²` and `+ by²`: a cube root of 1 is its own fourth root, and
        // its square its square root
        let by = Self::least(Self::times(by, by));
        let (a, b) = v.split_at_mut(v.len() / 2);
        for (a, b) in a.iter_mut().zip(&mut *b) {
            let y = Self::times(*b, by);
            let x = Self::times(*a, Self::ONE);
            (*a, *b) = (x + y, x + 2 * P - y);
        }
        Self::forward(a, 0, by);
        Self::forward(b, 1, by);
    }

    /// `v.len()` times what [`power_of_two`](Self::power_of_two) made `v` of, for the inverse of `by`.
    fn power_of_two_back(v: &mut [u64], by: u64) {
        if v.len().trailing_zeros().is_multiple_of(2) {
            return Self::inverse(v, 0, by);
        }
        let by = Self::least(Self::times(by, by));
        let (a, b) = v.split_at_mut(v.len() / 2);
        Self::inverse(a, 0, by);
        Self::inverse(b, 1, by);
        for (a, b) in a.iter_mut().zip(b) {
            let (x, y) = (*a + *b, *a + 4 * P - *b);
            (*a, *b) = (Self::times(x, Self::ONE), Self::times(y, by));
        }
    }

    /// The transform of `v` at a length that [`length`] gives.
    fn transform(v: &mut [u64]) {
        let n = v.len();
        if !n.is_multiple_of(3) {
            return Self::power_of_two(v, Self::ONE);
        }
        // the remainders by `x^(n/3) - 1`, `- r` and `- r²`
        let (r, r2) = (
            Self::THIRD,
            Self::least(Self::times(Self::THIRD, Self::THIRD)),
        );
        let (a, rest) = v.split_at_mut(n / 3);
        let (b, c) = rest.split_at_mut(n / 3);
        for ((a, b), c) in a.iter_mut().zip(&mut *b).zip(&mut *c) {
            let (x, y, z) = (*a, *b, *c);
            // (`r² + r + 1` is 0)
            let w = Self::times(y, r) + Self::times(z, r2);
            *a = x + y + z;
            *b = x + w;
            *c = x + 8 * P - y - z - w;
        }
        for (v, by) in [(a, Self::ONE), (b, r), (c, r2)] {
            Self::power_of_two(v, by);
        }
    }

    /// `v.len()` times what [`transform`](Self::transform) made `v` of.
    fn transform_back(v: &mut [u64]) {
        let n = v.len();
        if !n.is_multiple_of(3) {
            return Self::power_of_two_back(v, Self::ONE);
        }
        let (r, r2) = (
            Self::THIRD,
            Self::least(Self::times(Self::THIRD, Self::THIRD)),
        );
        let (a, rest) = v.split_at_mut(n / 3);
        let (b, c) = rest.split_at_mut(n / 3);
        for (v, by) in [(&mut *a, Self::ONE), (&mut *b, r2), (&mut *c, r)] {
            Self::power_of_two_back(v, by);
        }
        for ((a, b), c) in a.iter_mut().zip(b).zip(c) {
            let one = |x: u64| Self::times(x, Self::ONE);
            let (x, y, z) = (one(*a), one(*b), one(*c));
            let w = Self::times(y, r2) + Self::times(z, r);
            *a = x + y + z;
            *b = x + w;
            *c = x + 8 * P - y - z - w;
        }
    }

    /// The coefficients of the product of the polynomials with the limbs of `a` and of `b` as
    /// coefficients, plain and below `P`, by transforms of length `n`.
    fn product(a: &[u64], b: &[u64], n: usize) -> Vec<u64> {
        let enter = |a: &[u64]| {
            let mut v = Vec::with_capacity(n);
            v.extend(a.iter().map(|&x| Self::times(x, Self::ENTER)));
            v.resize(n, 0);
            Self::transform(&mut v);
            v
        };
        let mut x = enter(a);
        // (from below 12P to below 4P)
        let low = |x: u64| {
            let x = if x >= 8 * P { x - 8 * P } else { x };
            if x >= 4 * P { x - 4 * P } else { x }
        };
        if core::ptr::eq(a, b) {
            for x in &mut x {
                *x = Self::times(low(*x), low(*x));
            }
        } else {
            for (x, &y) in x.iter_mut().zip(&enter(b)) {
                *x = Self::times(low(*x), low(y));
            }
        }
        Self::transform_back(&mut x);
        x.truncate(a.len() + b.len());
        // `1/n`, plain: the way back multiplies by `n`, and what it gives stands for the coefficients
        let part = Self::power(Self::least(Self::times(n as u64, Self::ENTER)), P - 2);
        let part = Self::least(Self::times(part, 1));
        for x in &mut x {
            *x = Self::least(Self::times(*x, part));
        }
        x
    }
}

/// The least length of a transform, at least `n`: a power of 2, or three times one.
fn length(n: usize) -> usize {
    let two = n.next_power_of_two();
    let three = 3 * n.div_ceil(3).next_power_of_two();
    two.min(three)
}

/// The number with the coefficients that have these remainders by the three primes, each below their
/// product, at its limbs' places: into `out`, as long as they are many, and what's above.
fn number(out: &mut [u64], ones: &[u64], twos: &[u64], threes: &[u64]) -> [u64; 2] {
    // `1/P1` by the second prime, and `P1` and `1/(P1·P2)` by the third, for numbers that are plain
    const PART: u64 = Two::power(Two::least(Two::times(P1, Two::ENTER)), Two::P - 2);
    const FIRST: u64 = Three::least(Three::times(P1, Three::ENTER));
    const PARTS: u64 = {
        let second = Three::least(Three::times(Two::P, Three::ENTER));
        Three::power(Three::least(Three::times(FIRST, second)), Three::P - 2)
    };
    let mut above = (0u64, 0u64);
    for (((out, &x), &y), &z) in out.iter_mut().zip(ones).zip(twos).zip(threes) {
        // the coefficient is `x + y·P1 + z·P1·P2` (Garner)
        let y = Two::least(Two::times(y + 2 * Two::P - x, PART));
        let z = z + 4 * Three::P - x - Three::times(y, FIRST);
        let z = Three::least(Three::times(z, PARTS));
        let xy = u128::from(y) * u128::from(P1) + u128::from(x);
        let low = u128::from(z) * u128::from(P12 as u64);
        let high = u128::from(z) * (P12 >> 64);
        let sum = u128::from(xy as u64) + u128::from(low as u64) + u128::from(above.0);
        *out = sum as u64;
        let sum = (sum >> 64) + (xy >> 64) + (low >> 64) + u128::from(high as u64);
        let sum = sum + u128::from(above.1);
        above = (sum as u64, ((sum >> 64) + (high >> 64)) as u64);
    }
    [above.0, above.1]
}

/// The prime that long computations are checked by.
pub(super) const CHECK: u64 = (1 << 61) - 1;

/// `a` modulo [`CHECK`]: `β` is 8 there, and four limbs at a time a number of 74 bits.
pub(super) fn rest(a: &[u64]) -> u64 {
    // (below `2^75` to below `2^61 + 2^14`)
    let fold = |x: u128| (x as u64 & CHECK) + (x >> 61) as u64;
    let (fours, ones) = a.as_chunks();
    let high = ones.iter().rev().fold(0, |r, &x| (r << 3) + u128::from(x));
    let r = fours.iter().rev().fold(fold(high), |r, x: &[u64; 4]| {
        let [x0, x1, x2, x3] = x.map(u128::from);
        fold((u128::from(r) << 12) + x0 + (x1 << 3) + (x2 << 6) + (x3 << 9))
    });
    let r = fold(u128::from(r));
    if r >= CHECK { r - CHECK } else { r }
}

/// `a·b` modulo [`CHECK`].
pub(super) fn mul_check(a: u64, b: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(CHECK)) as u64
}

/// Whether `r` is `a·b` modulo [`CHECK`].
fn agrees(a: &[u64], b: &[u64], r: &[u64]) -> bool {
    mul_check(rest(a), rest(b)) == rest(r)
}

/// `r = a·b`, unchecked, for `r` as long as both together.
fn transformed(r: &mut [u64], a: &[u64], b: &[u64]) {
    let n = length(a.len() + b.len());
    let above = number(
        r,
        &One::product(a, b, n),
        &Two::product(a, b, n),
        &Three::product(a, b, n),
    );
    debug_assert!(
        above == [0, 0],
        "a product is as long as its factors together"
    );
}

/// From this many limbs on, a square is made by a transform, and a product of two numbers of about one length from this many of the shorter one: by
/// Schönhage and Strassen's ([`fft`]), and from [`PRIMES`] on by that of the three primes.
const SQUARE_FROM: usize = 1570;
const PRODUCT_FROM: usize = 1980;
const PRIMES: usize = 256_000;

/// A product of a number at least a quarter longer than the other one is made by a transform from this many limbs of the shorter one on, where both have as
/// many as this together: the other ways take it in pieces, for which its length has to fit.
const UNLIKE_FROM: usize = 625;
const UNLIKE_BOTH: usize = 3950;

/// Whether the product of `a` and a `b` no longer is made by a transform: the same slice twice is a square.
pub(super) fn takes(a: &[u64], b: &[u64]) -> bool {
    let (n, m) = (a.len(), b.len());
    // (one question for the shorter ones, which most products are: it takes none below the least of the three)
    if m < UNLIKE_FROM {
        return false;
    }
    if core::ptr::eq(a, b) {
        return m >= SQUARE_FROM;
    }
    m >= PRODUCT_FROM || 4 * n >= 5 * m && n + m >= UNLIKE_BOTH
}

/// `r = a·b` for `r` as long as both together, `a` no shorter than `b`, and lengths that [`takes`] says; the same slice twice is a square.
pub(super) fn product_into(r: &mut [u64], a: &[u64], b: &[u64]) {
    if b.len() < PRIMES {
        return fft::product_into(r, a, b);
    }
    transformed(r, a, b);
    if agrees(a, b, r) {
        return;
    }
    debug_assert!(false, "a transform's product is the product");
    mul::write_short_product(r, a, b);
}

#[cfg(test)]
mod tests {
    use super::super::{add_mag, mul::by_school, shl_mag, sub_mag, trim};
    use super::*;
    use crate::random::Random;

    /// A magnitude of `len` limbs, random or with many limbs of zeros and of ones.
    fn some_mag(r: &mut Random, len: usize) -> Vec<u64> {
        let plain = r.bits().is_multiple_of(2);
        let mut v: Vec<u64> = (0..len)
            .map(|_| match (plain, r.bits() % 4) {
                (false, 0) => 0,
                (false, 1) => u64::MAX,
                _ => r.bits(),
            })
            .collect();
        if let Some(top) = v.last_mut() {
            *top |= 1;
        }
        v
    }

    impl<const P: u64, const G: u64> Field<P, G> {
        /// `x^e` modulo `P`, by division.
        fn plain_power(x: u64, e: u64) -> u64 {
            let times = |x: u64, y: u64| (u128::from(x) * u128::from(y) % u128::from(P)) as u64;
            let (mut r, mut x) = (1, x);
            for k in 0..64 {
                if e >> k & 1 == 1 {
                    r = times(r, x);
                }
                x = times(x, x);
            }
            r
        }

        /// The plain number that `x` stands for.
        fn plain(x: u64) -> u64 {
            Self::least(Self::times(x, 1))
        }

        fn check(rng: &mut Random, factors: &[u64]) {
            // P is a prime, and G a generator: its order is P - 1, whose prime factors these are
            let mut left = P - 1;
            for &f in factors {
                while left.is_multiple_of(f) {
                    left /= f;
                }
                assert_ne!(Self::plain_power(G, (P - 1) / f), 1);
            }
            assert!(left == 1 && Self::plain_power(G, P - 1) == 1);
            assert!(P < 1 << 60 && (P - 1).is_multiple_of(3 << 36));
            assert_eq!(P.wrapping_mul(Self::INVERSE), 1);
            // products, against division
            let edges = [0, 1, 2, P - 1, P, 2 * P - 1, 4 * P - 1, u64::MAX];
            let each = |x: u64, y: u64| {
                let y = y % P;
                let r = Self::times(x, y);
                assert!(r < 2 * P);
                let right = u128::from(x) * u128::from(y) % u128::from(P);
                let back = u128::from(r) * (1 << 64) % u128::from(P);
                assert_eq!(back, right, "{x}·{y}");
            };
            for x in edges {
                edges.iter().for_each(|&y| each(x, y));
            }
            for _ in 0..50_000 {
                each(rng.bits(), rng.bits());
            }
            // a block's turn: its fourth power is what the block's remainders are by
            let fourth = |z: u64| Self::plain_power(Self::plain(z), 4);
            for s in (0..64).chain([1 << 20, (1 << 20) - 1, 0x5_5555]) {
                let z = Self::turn(s, Self::ONE, false);
                let by = Self::plain(z);
                let i = Self::plain(Self::I);
                for (k, turns) in [(0, 0), (1, 2), (2, 1), (3, 3)] {
                    let part = Self::plain_power(i, turns);
                    let right = u128::from(by) * u128::from(part) % u128::from(P);
                    let of_part = fourth(Self::turn(4 * s + k, Self::ONE, false));
                    assert_eq!(u128::from(of_part), right, "block {s}, part {k}");
                }
                let inverse = Self::plain(Self::turn(s, Self::ONE, true));
                assert_eq!(u128::from(by) * u128::from(inverse) % u128::from(P), 1);
                // (the turns of a run of blocks, each from the one before)
                for (by, inverse) in [(Self::ONE, false), (Self::THIRD, true)] {
                    let mut v = [0; 12];
                    let see = |_, [z, _, _]: [u64; 3]| [z; 4];
                    Self::blocks(&mut v, 4, (s, by, inverse), see);
                    let turns = [0, 1, 2].map(|k| [Self::turn(s + k, by, inverse); 4]);
                    assert_eq!(v.as_chunks().0, turns);
                }
            }
            // the way back undoes the transform, at every kind of length
            for n in [
                1,
                2,
                3,
                4,
                6,
                8,
                12,
                24,
                48,
                256,
                768,
                1 << 14,
                1 << 15,
                3 << 14,
                3 << 15,
            ] {
                assert_eq!(length(n), n);
                let v: Vec<u64> = (0..n).map(|_| rng.below(P)).collect();
                let mut u = v.clone();
                Self::transform(&mut u);
                assert!(u.iter().all(|&x| x < 12 * P));
                u.iter_mut().for_each(|x| *x = Self::times(*x, Self::ONE));
                Self::transform_back(&mut u);
                for (x, y) in v.iter().zip(&u) {
                    let right = u128::from(*x) * n as u128 % u128::from(P);
                    assert_eq!(u128::from(*y) % u128::from(P), right, "{n}");
                }
            }
        }
    }

    /// spec 014 FR92: the three primes and their generators, arithmetic modulo them against 128-bit
    /// division, at the edges and at random, the numbers a transform multiplies by, and that the way
    /// back undoes it.
    #[test]
    fn transforms_modulo_three_primes() {
        let mut rng = Random::new(0x9e37_79b9_7f4a_7c15);
        One::check(&mut rng, &[2, 3, 613, 3041]);
        Two::check(&mut rng, &[2, 3, 719, 3889]);
        Three::check(&mut rng, &[2, 3, 5, 1657]);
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
        let mut rng = Random::new(0x4528_21e6_38d0_1377);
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
            (9000, 9000),
        ] {
            // (the product into room of both lengths, the longer one first)
            let product = |a: &[u64], b: &[u64]| {
                let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
                let mut r = vec![0; a.len() + b.len()];
                product_into(&mut r, a, b);
                trim(&mut r);
                r
            };
            let unchecked = |a: &[u64], b: &[u64]| {
                let mut r = vec![0; a.len() + b.len()];
                transformed(&mut r, a, b);
                trim(&mut r);
                r
            };
            for _ in 0..3 {
                let (a, b) = (some_mag(&mut rng, n), some_mag(&mut rng, m));
                let r = unchecked(&a, &b);
                assert!(r == by_school(&a, &b), "{n} and {m} limbs");
                assert!(agrees(&a, &b, &r));
                assert!(product(&b, &a) == r);
                assert!(product(&a, &a) == by_school(&a, &a));
                if !r.is_empty() {
                    let mut wrong = r.clone();
                    let k = rng.below(wrong.len());
                    wrong[k] ^= 1 << (rng.below(64));
                    assert!(!agrees(&a, &b, &wrong));
                }
            }
            // (2^(64n) - 1)·(2^(64m) - 1)
            let (a, b) = (vec![u64::MAX; n], vec![u64::MAX; m]);
            let mut whole = add_mag(&shl_mag(&[1], 64 * (n + m)), &[1]);
            whole = sub_mag(&whole, &shl_mag(&[1], 64 * n));
            whole = sub_mag(&whole, &shl_mag(&[1], 64 * m));
            assert!(unchecked(&a, &b) == whole);
        }
    }

    /// spec 014 FR92: the remainder that products are checked by, against division.
    #[test]
    fn remainders_that_check() {
        let mut rng = Random::new(0x3f84_d5b5_b547_0917);
        for n in 0..200 {
            let mut a = some_mag(&mut rng, n % 40);
            if n % 5 == 0 {
                a.fill(u64::MAX);
            }
            assert_eq!(rest(&a), super::super::rem_limb(&a, CHECK));
        }
        assert_eq!(
            [&[CHECK][..], &[2 * CHECK], &[CHECK + 1]].map(rest),
            [0, 0, 1]
        );
    }
}
