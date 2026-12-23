//! Products of magnitudes. Lean multiplies with GMP, which takes another algorithm for each length of
//! the shorter number; so does this:
//!
//! - the schoolbook's ([`school`]), and half of it for a square ([`square`]);
//! - Karatsuba's ([`karatsuba`]) from [`KARATSUBA`] limbs on: three products of half the length;
//! - Toom and Cook's ([`toom3`]) from [`TOOM3`] on: five of a third of the length (the points and the
//!   order of the last steps are M. Bodrato's, "Towards Optimal Toom-Cook Multiplication for
//!   Univariate and Multivariate Polynomials in Characteristic 2 and 0", 2007);
//! - a number-theoretic transform's ([`ntt`]) from [`NTT`] on;
//! - the schoolbook's by a longer number that is mostly zeros, for its other limbs only ([`sparse`]).
//!
//! A product takes its room once: each step works in the result and in scratch that its caller gives.

use super::{add_at, add_to, difference, negate, ntt, sub_from};

/// From this many limbs of the shorter number on, a product is Karatsuba's, and a square.
const KARATSUBA: usize = 28;
const KARATSUBA_SQUARE: usize = 56;

/// From this many limbs of the shorter number on, a product is Toom and Cook's.
const TOOM3: usize = 110;

/// From this many limbs of the shorter number on, a product is made by a transform.
const NTT: usize = 3000;

/// Up to this many limbs of the shorter number, zeros in the longer one are looked for.
const SPARSE: usize = 32;

/// `r += a·x`, for an `r` as long as `a`: the limb that goes above it.
///
/// (The carry is added last, here and below: a product then waits for none before it, and the carries
/// take the processor two steps a limb, not three.)
#[inline(always)]
pub(super) fn add_mul(r: &mut [u64], a: &[u64], x: u64) -> u64 {
    let mut above = 0;
    for (r, &a) in r.iter_mut().zip(a) {
        let (low, high) = a.carrying_mul(x, *r);
        let carry;
        (*r, carry) = low.overflowing_add(above);
        above = high + u64::from(carry);
    }
    above
}

/// `r -= a·x`, for an `r` as long as `a`: what is to be taken from the limb above it.
#[inline(always)]
pub(super) fn sub_mul(r: &mut [u64], a: &[u64], x: u64) -> u64 {
    let mut above = 0;
    for (r, &a) in r.iter_mut().zip(a) {
        let (low, high) = a.carrying_mul(x, 0);
        let (rest, one) = r.overflowing_sub(low);
        let two;
        (*r, two) = rest.overflowing_sub(above);
        above = high + u64::from(one) + u64::from(two);
    }
    above
}

/// `r += a·x` for the four limbs `x`, and an `r` as long as `a`: the four limbs that go above it.
#[inline(always)]
fn add_mul_four(r: &mut [u64], a: &[u64], x: &[u64; 4]) -> [u64; 4] {
    let mut above = [0; 4];
    for (r, &a) in r.iter_mut().zip(a) {
        let (l0, h0) = a.carrying_mul(x[0], *r);
        let (l1, h1) = a.carrying_mul(x[1], h0);
        let (l2, h2) = a.carrying_mul(x[2], h1);
        let (l3, h3) = a.carrying_mul(x[3], h2);
        let mut carry;
        (*r, carry) = l0.overflowing_add(above[0]);
        (above[0], carry) = l1.carrying_add(above[1], carry);
        (above[1], carry) = l2.carrying_add(above[2], carry);
        (above[2], carry) = l3.carrying_add(above[3], carry);
        above[3] = h3 + u64::from(carry);
    }
    above
}

/// `r += a·x` for the two limbs `x`, and an `r` as long as `a`: the two limbs that go above it.
#[inline(always)]
fn add_mul_two(r: &mut [u64], a: &[u64], x: &[u64; 2]) -> [u64; 2] {
    let mut above = [0; 2];
    for (r, &a) in r.iter_mut().zip(a) {
        let (l0, h0) = a.carrying_mul(x[0], *r);
        let (l1, h1) = a.carrying_mul(x[1], h0);
        let mut carry;
        (*r, carry) = l0.overflowing_add(above[0]);
        (above[0], carry) = l1.carrying_add(above[1], carry);
        above[1] = h1 + u64::from(carry);
    }
    above
}

/// `r = |a - b|` of the length of `r`, that of `a`, for a `b` no longer: whether `a` is below `b`.
fn distance(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let below = difference(r, a, b);
    if below {
        negate(r);
    }
    below
}

/// `r = a·b`, for `r` as long as both together, and `a` no shorter than `b`.
fn school(r: &mut [u64], a: &[u64], b: &[u64]) {
    let n = a.len();
    r[..n].fill(0);
    let mut r = r;
    let (fours, rest) = b.as_chunks();
    for x in fours {
        let above = add_mul_four(&mut r[..n], a, x);
        r[n..n + 4].copy_from_slice(&above);
        r = &mut r[4..];
    }
    let (twos, rest) = rest.as_chunks();
    for x in twos {
        let above = add_mul_two(&mut r[..n], a, x);
        r[n..n + 2].copy_from_slice(&above);
        r = &mut r[2..];
    }
    if let [x] = *rest {
        r[n] = add_mul(&mut r[..n], a, x);
    }
}

/// Whether [`sparse`] is the faster way: `a` is some times longer than a short `b`, and not one of eight
/// of its limbs is another than 0.
fn is_sparse(a: &[u64], b: &[u64]) -> bool {
    (2..=SPARSE).contains(&b.len())
        && a.len() >= 4 * b.len()
        && 8 * a.iter().filter(|&&x| x != 0).count() < a.len()
}

/// `r = a·b`, for `r` as long as both together, by the limbs of `a` that aren't 0. Numbers that hold a
/// matrix or a polynomial have few, and proofs multiply such by short ones: the Lean Kernel Arena's
/// `perf/gf3-matrix-product` those of 9,519 limbs with some 200 of them by 13 limbs (spec 014 FR49).
fn sparse(r: &mut [u64], a: &[u64], b: &[u64]) {
    r.fill(0);
    for (i, &x) in a.iter().enumerate().filter(|&(_, &x)| x != 0) {
        let end = i + b.len();
        let above = add_mul(&mut r[i..end], b, x);
        add_at(r, end, &[above]);
    }
}

/// `r = a·a`, for `r` twice as long as `a`: the products of two different limbs once, doubled, and
/// each limb's square.
fn square(r: &mut [u64], a: &[u64]) {
    r.fill(0);
    let (fours, ones) = a.as_chunks::<4>();
    let mut at = 0;
    for x in fours {
        // the four limbs with each other, then with all above them
        let mut own = [0; 6];
        own[3] = add_mul(&mut own[..3], &x[1..], x[0]);
        own[4] = add_mul(&mut own[2..4], &x[2..], x[1]);
        own[5] = add_mul(&mut own[4..5], &x[3..], x[2]);
        let (own_at, end) = (2 * at + 1, at + a.len());
        at += 4;
        let above = add_mul_four(&mut r[2 * at - 4..end], &a[at..], x);
        r[end..end + 4].copy_from_slice(&above);
        add_to(&mut r[own_at..], &own);
    }
    for (i, &x) in ones.iter().enumerate() {
        let (at, end) = (2 * (at + i) + 1, at + i + a.len());
        r[end] = add_mul(&mut r[at..end], &ones[i + 1..], x);
    }
    let (mut above, mut carry) = (0, false);
    for (r, &x) in r.as_chunks_mut::<2>().0.iter_mut().zip(a) {
        let (low, high) = x.carrying_mul(x, 0);
        let twice = [r[0] << 1 | above, r[1] << 1 | r[0] >> 63];
        above = r[1] >> 63;
        (r[0], carry) = twice[0].carrying_add(low, carry);
        (r[1], carry) = twice[1].carrying_add(high, carry);
    }
}

/// How much scratch [`multiply`] needs for a longer number of `n` limbs: what each step takes, and what
/// the longest product it makes needs.
fn scratch(mut n: usize) -> usize {
    let mut room = 0;
    while n >= KARATSUBA {
        if n < TOOM3 {
            n = n.div_ceil(2);
            room += 2 * n + 1;
        } else {
            n = n.div_ceil(3) + 1;
            room += 9 * n;
        }
    }
    room
}

/// `a·b`, neither empty.
pub(super) fn product(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if b.len() >= NTT {
        return ntt::product(a, b);
    }
    short_product(a, b)
}

/// [`product`] without a transform.
pub(super) fn short_product(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut r = vec![0; a.len() + b.len()];
    write_short_product(&mut r, a, b);
    super::trim(&mut r);
    r
}

/// `r = a·b` for `r` as long as both together, and `a` no shorter than `b`.
pub(super) fn product_into(r: &mut [u64], a: &[u64], b: &[u64]) {
    if b.len() >= NTT {
        let product = ntt::product(a, b);
        let (r, zeros) = r.split_at_mut(product.len());
        r.copy_from_slice(&product);
        return zeros.fill(0);
    }
    write_short_product(r, a, b);
}

/// [`product_into`] without a transform.
fn write_short_product(r: &mut [u64], a: &[u64], b: &[u64]) {
    if is_sparse(a, b) {
        return sparse(r, a, b);
    }
    if b.len() < KARATSUBA && !core::ptr::eq(a, b) {
        return school(r, a, b);
    }
    let mut t = vec![0; scratch(a.len().min(2 * b.len()))];
    multiply(r, a, b, &mut t);
}

/// `r = a·b`, for `r` as long as both together, `a` no shorter than `b`, and [`scratch`] `t`.
fn multiply(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let (n, m) = (a.len(), b.len());
    if core::ptr::eq(a, b) && n < KARATSUBA_SQUARE {
        square(r, a);
    } else if m < KARATSUBA {
        school(r, a, b);
    } else if m <= n.div_ceil(2) {
        by_pieces(r, a, b, t);
    } else if m < TOOM3 || m <= 2 * n.div_ceil(3) {
        karatsuba(r, a, b, t);
    } else {
        toom3(r, a, b, t);
    }
}

/// [`multiply`] for an `a` twice as long as `b` or longer: a piece of it as long as `b` at a time.
fn by_pieces(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let m = b.len();
    let mut pieces = a.chunks(m);
    let first = pieces.next().unwrap_or_default();
    multiply(&mut r[..2 * m], first, b, t);
    r[2 * m..].fill(0);
    let (piece, t) = t.split_at_mut(2 * m);
    for (k, a) in pieces.enumerate() {
        let piece = &mut piece[..a.len() + m];
        if a.len() >= m {
            multiply(piece, a, b, t);
        } else if !a.is_empty() {
            multiply(piece, b, a, t);
        }
        add_at(r, (k + 1) * m, piece);
    }
}

/// [`multiply`] by the products of the low halves, of the high halves, and of the halves' differences,
/// for a `b` with a high half.
fn karatsuba(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let h = a.len().div_ceil(2);
    let ((a0, a1), (b0, b1)) = (a.split_at(h), b.split_at(h));
    let (middle, t) = t.split_at_mut(2 * h + 1);
    middle[2 * h] = 0;
    let (x, rest) = r.split_at_mut(h);
    let less = if core::ptr::eq(a, b) {
        distance(x, a0, a1);
        multiply(&mut middle[..2 * h], x, x, t);
        true
    } else {
        let y = &mut rest[..h];
        let less = distance(x, a0, a1) == distance(y, b0, b1);
        multiply(&mut middle[..2 * h], x, y, t);
        less
    };
    let (r0, r2) = r.split_at_mut(2 * h);
    multiply(r0, a0, b0, t);
    if a1.len() >= b1.len() {
        multiply(r2, a1, b1, t);
    } else {
        multiply(r2, b1, a1, t);
    }
    // the middle is `r0 + r2` less the product of the differences, or more
    if less {
        negate(middle);
    }
    add_to(middle, r0);
    add_to(middle, r2);
    add_at(r, h, middle);
}

/// The values of `a0 + a1·x + a2·x²` at 1, -1 and -2, of `k + 1` limbs, for parts `a0` and `a1` of `k`
/// limbs and `a2` of at most `k`; the ones below 0 as what is above 0, with `true`.
fn values(at: [&mut [u64]; 3], a: &[u64], k: usize) -> [bool; 2] {
    let [one, minus_one, minus_two] = at;
    let ((a0, rest), top) = (a.split_at(k), k);
    let (a1, a2) = rest.split_at(k);
    // a0 + a2 in all three
    one[..k].copy_from_slice(a0);
    one[top] = 0;
    add_to(one, a2);
    minus_one.copy_from_slice(one);
    sub_from(minus_one, a1);
    add_to(one, a1);
    // -2: twice the value at -1 and a2 together, less a0
    minus_two.copy_from_slice(minus_one);
    add_to(minus_two, a2);
    let mut above = 0;
    for x in minus_two.iter_mut() {
        (*x, above) = (*x << 1 | above, *x >> 63);
    }
    sub_from(minus_two, a0);
    [minus_one, minus_two].map(|v| {
        let below = v[top] >> 63 == 1;
        if below {
            negate(v);
        }
        below
    })
}

/// `x / 2`, for an even `x` that may be below 0.
fn halve(x: &mut [u64]) {
    let n = x.len();
    for i in 0..n - 1 {
        x[i] = x[i] >> 1 | x[i + 1] << 63;
    }
    x[n - 1] = (x[n - 1] as i64 >> 1) as u64;
}

/// `x / 3`, for a multiple `x` of 3 that may be below 0.
fn third(x: &mut [u64]) {
    /// `1/3` modulo `β`.
    const THIRD: u64 = 0xaaaa_aaaa_aaaa_aaab;
    let mut take = 0;
    for x in x {
        let (rest, borrow) = x.overflowing_sub(take);
        *x = rest.wrapping_mul(THIRD);
        // three times the quotient's limb is `rest` and this many `β`
        take = u64::from(*x > u64::MAX / 3) + u64::from(*x > u64::MAX / 3 * 2) + u64::from(borrow);
    }
}

/// [`multiply`] by the products of the values at 0, 1, -1, -2 and infinity of the two polynomials
/// that have the numbers' thirds as coefficients, for a `b` with a high third.
fn toom3(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(3);
    let (w, same) = (2 * k + 2, core::ptr::eq(a, b));
    let (v1, t) = t.split_at_mut(w);
    let (v2, t) = t.split_at_mut(w);
    let (v3, t) = t.split_at_mut(w);
    {
        let (x, rest) = r.split_at_mut(k + 1);
        let (y, rest) = rest.split_at_mut(k + 1);
        let z = &mut rest[..k + 1];
        let x_signs = values([&mut *x, &mut *y, &mut *z], a, k);
        if same {
            multiply(v1, x, x, t);
            multiply(v2, y, y, t);
            multiply(v3, z, z, t);
        } else {
            let (u, t) = t.split_at_mut(3 * (k + 1));
            let (ux, u) = u.split_at_mut(k + 1);
            let (uy, uz) = u.split_at_mut(k + 1);
            let y_signs = values([&mut *ux, &mut *uy, &mut *uz], b, k);
            multiply(v1, x, ux, t);
            multiply(v2, y, uy, t);
            multiply(v3, z, uz, t);
            if x_signs[0] != y_signs[0] {
                negate(v2);
            }
            if x_signs[1] != y_signs[1] {
                negate(v3);
            }
        }
    }
    let (v0, high) = r.split_at_mut(2 * k);
    let (between, v4) = high.split_at_mut(2 * k);
    multiply(v0, &a[..k], &b[..k], t);
    multiply(v4, &a[2 * k..], &b[2 * k..], t);
    // the coefficients of the product, from its values at 1, -1 and -2
    sub_from(v3, v1);
    third(v3);
    sub_from(v1, v2);
    halve(v1);
    sub_from(v2, v0);
    // v3 = (v2 - v3)/2 + 2·v4
    negate(v3);
    add_to(v3, v2);
    halve(v3);
    add_to(v3, v4);
    add_to(v3, v4);
    add_to(v2, v1);
    sub_from(v2, v4);
    sub_from(v1, v3);
    between.copy_from_slice(&v2[..2 * k]);
    add_to(v4, &v2[2 * k..]);
    add_at(r, k, v1);
    add_at(r, 3 * k, v3);
}

/// `a·b` by the schoolbook alone, whatever their lengths.
#[cfg(test)]
pub(super) fn by_school(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut r = vec![0; a.len() + b.len()];
    school(&mut r, a, b);
    super::trim(&mut r);
    r
}

#[cfg(test)]
mod tests {
    use super::super::{add_mag, shl_mag, sub_mag};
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
        /// A magnitude of `n` limbs: random, or with long runs of zeros and of ones.
        fn mag(&mut self, n: usize) -> Vec<u64> {
            let kind = self.next() % 3;
            let run = 1 + self.next() % 40;
            let mut limb = 0;
            let mut v: Vec<u64> = (0..n)
                .map(|_| {
                    if self.next().is_multiple_of(run) || kind == 0 {
                        limb = match self.next() % 4 {
                            0 if kind == 1 => 0,
                            1 if kind != 0 => u64::MAX,
                            _ => self.next(),
                        };
                    }
                    limb
                })
                .collect();
            if let Some(top) = v.last_mut() {
                *top = (*top).max(1);
            }
            v
        }
    }

    /// spec 010 FR2: products are the schoolbook's at and around every length where the algorithm
    /// changes, for numbers of like and of unlike lengths, squares, and all ones (the largest values
    /// that Toom's and Karatsuba's steps carry), of which the product is also known.
    #[test]
    fn products_are_the_schoolbooks() {
        let mut rng = Rng(0x9216_d5d9_8979_fb1b);
        let edges = [
            KARATSUBA,
            2 * KARATSUBA,
            KARATSUBA_SQUARE,
            TOOM3,
            2 * TOOM3,
            3 * TOOM3,
        ];
        let mut lengths: Vec<usize> = (1..=8).chain([13, 350, 694, 1000]).collect();
        lengths.extend(edges.iter().flat_map(|&n| n - 2..=n + 2));
        for &n in &lengths {
            for m in [
                n,
                n - n / 9,
                n.div_ceil(2) + 1,
                n.div_ceil(2),
                n.div_ceil(3),
                1,
            ] {
                for _ in 0..3 {
                    let (a, b) = (rng.mag(n), rng.mag(m));
                    let r = by_school(&a, &b);
                    assert!(
                        short_product(&a, &b) == r && short_product(&b, &a) == r,
                        "{n} and {m}"
                    );
                }
                let whole = add_mag(&shl_mag(&[1], 64 * (n + m)), &[1]);
                let whole = sub_mag(&whole, &shl_mag(&[1], 64 * n));
                let whole = sub_mag(&whole, &shl_mag(&[1], 64 * m));
                let r = short_product(&vec![u64::MAX; n], &vec![u64::MAX; m]);
                assert!(r == whole, "{n} and {m}");
            }
            let a = rng.mag(n);
            assert!(
                short_product(&a, &a) == by_school(&a, &a.clone()),
                "{n} squared"
            );
        }
    }

    /// spec 010 FR2, spec 014 FR49: products of a number that is mostly zeros by a short one, with
    /// carries that go up past the short one's limbs, and at the edge of what counts as mostly.
    #[test]
    fn products_of_mostly_zeros() {
        let mut rng = Rng(0x3c6e_f372_fe94_f82b);
        for n in [8, 9, 64, 129, 1000, 9519] {
            for m in [1, 2, 3, 13, SPARSE, SPARSE + 1] {
                for others in [1, n / 200 + 1, n / 8 - 1, n / 8, n / 8 + 1] {
                    let mut a = vec![0; n];
                    a[n - 1] = 1;
                    for _ in 0..others {
                        let at = rng.next() as usize % n;
                        a[at] = [u64::MAX, rng.next()][at % 2];
                    }
                    for b in [vec![u64::MAX; m], rng.mag(m)] {
                        assert!(short_product(&a, &b) == by_school(&a, &b), "{n} and {m}");
                    }
                }
            }
        }
        assert!(is_sparse(&[0, 0, 0, 0, 0, 0, 0, 0, 5], &[1, 2]));
        assert!(!is_sparse(&[0, 0, 0, 0, 0, 0, 0, 5], &[1, 2]));
    }

    /// spec 010 FR2: the parts of a product by thirds: a value below 0 as its negation, a half and a
    /// third of one.
    #[test]
    fn halves_and_thirds_of_numbers_below_zero() {
        let mut rng = Rng(0xd131_0ba6_98df_b5ac);
        for _ in 0..2000 {
            let n = 1 + (rng.next() % 9) as usize;
            let mut x = rng.mag(n);
            // (room for three times it, and for a sign)
            x.extend([0, 0]);
            for below in [false, true] {
                let mut y = x.clone();
                if below {
                    negate(&mut y);
                }
                let (mut two, mut three) = (y.clone(), y.clone());
                add_to(&mut two, &y);
                add_to(&mut three, &two);
                halve(&mut two);
                third(&mut three);
                assert!(two == y && three == y, "{x:x?} {below}");
            }
        }
    }
}
