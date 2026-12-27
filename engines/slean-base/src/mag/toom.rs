//! Products by Toom and Cook's way in more pieces than three, as GMP's (its manual's "Toom 4-Way Multiplication"): the numbers' quarters are the
//! coefficients of two polynomials, whose values at seven points are multiplied, and the product's coefficients are found from the seven products.
//!
//! The points are GMP's: 0, 1/2, −1/2, 1, −1, 2 and ∞. The order of the steps that find the coefficients is M. Bodrato's and A. Zanoni's ("What
//! About Toom-Cook Matrices Optimality?", 2006, appendix A, Toom-4), with the two values that may be below 0 taken with their signs in its first steps,
//! so that no value is below 0 where it's divided.
//!
//! Every value here is a number of a fixed number of limbs; sums and differences are taken modulo that power of `β`, and a value that is below 0 for a
//! while is above it again before it's divided or taken for a coefficient.

use super::mul::{add_mul, distance, interpolate3, multiply};
use super::{add_at, add_to, negate, sub_from, sum};

/// What [`combined`] makes of `r` and `x`.
pub(super) const PLUS: u8 = 0;
pub(super) const MINUS: u8 = 1;
pub(super) const LESS: u8 = 2;

/// So many limbs go at a time in the loops here: within a turn, what goes from one limb to the next stays in the processor's flag; the shifts and products
/// of a turn are made before its sums (both a shift and a product change the flag).
const TURN: usize = 8;

/// `r = r·2^R + x·2^X` for [`PLUS`], `r·2^R − x·2^X` for [`MINUS`], `x·2^X − r·2^R` for [`LESS`], modulo `β^n` for the `n` limbs of `r`, and an `x` no
/// longer (its limbs past its end are 0).
#[inline(always)]
pub(super) fn combined<const R: u32, const X: u32, const OP: u8>(r: &mut [u64], x: &[u64]) {
    // (`v·2^s` with the bits of the limb below it that go up into it)
    let up = |v: u64, below: u64, s: u32| match s {
        0 => v,
        _ => v << s | below >> (64 - s),
    };
    let step = |v: u64, w: u64, c: bool| match OP {
        PLUS => v.carrying_add(w, c),
        MINUS => v.borrowing_sub(w, c),
        _ => w.borrowing_sub(v, c),
    };
    let (low, high) = r.split_at_mut(x.len());
    let (mut r_below, mut x_below, mut c) = (0, 0, false);
    let k = low.len() % TURN;
    let ((r_first, r_turns), (x_first, x_turns)) = (low.split_at_mut(k), x.split_at(k));
    for (r, &x) in r_first.iter_mut().zip(x_first) {
        let (v, w) = (up(*r, r_below, R), up(x, x_below, X));
        (r_below, x_below) = (*r, x);
        (*r, c) = step(v, w, c);
    }
    for (r, x) in r_turns
        .as_chunks_mut::<TURN>()
        .0
        .iter_mut()
        .zip(x_turns.as_chunks::<TURN>().0)
    {
        let (mut v, mut w) = ([0; TURN], [0; TURN]);
        for i in 0..TURN {
            v[i] = up(r[i], if i == 0 { r_below } else { r[i - 1] }, R);
            w[i] = up(x[i], if i == 0 { x_below } else { x[i - 1] }, X);
        }
        (r_below, x_below) = (r[TURN - 1], x[TURN - 1]);
        for i in 0..TURN {
            (r[i], c) = step(v[i], w[i], c);
        }
    }
    for r in high {
        let (v, w) = (up(*r, r_below, R), up(0, x_below, X));
        (r_below, x_below) = (*r, 0);
        (*r, c) = step(v, w, c);
    }
}

/// `x = x / 2^S`, for an `S` below 64.
#[inline(always)]
fn shifted_down<const S: u32>(x: &mut [u64]) {
    if S == 0 {
        return;
    }
    let n = x.len();
    for i in 0..n.saturating_sub(1) {
        x[i] = x[i] >> S | x[i + 1] << (64 - S);
    }
    if let Some(last) = x.last_mut() {
        *last >>= S;
    }
}

/// `x = x / (2^S·D)` for a multiple `x` of `2^S·D` that is above 0, and a `D` that divides `β − 1`: as `x / D` times `(β − 1) / D` is the quotient times
/// `β − 1`, each limb of the quotient is what the limbs below it leave less the low half of that product's limb, and what they leave is what they leave
/// less its high half (in GMP's manual, "Exact Division": a divisor of `β − 1` takes a product and two subtractions a limb).
#[inline(always)]
pub(super) fn exact<const S: u32, const D: u64>(x: &mut [u64]) {
    if D == 1 {
        return shifted_down::<S>(x);
    }
    let times = u64::MAX / D;
    // (what the quotient's limbs so far times `β − 1` are less what they're the quotient of times `(β − 1) / D`, at the limb that's next: it's below `β`, and
    // the next one is this one less the product's two halves, and less one where the low half is above it)
    let mut left = 0u64;
    let mut quotient = |(low, high): (u64, u64)| {
        let q = left.wrapping_sub(low);
        left = left.borrowing_sub(low.wrapping_add(high), left < low).0;
        q
    };
    let Some(n) = x.len().checked_sub(1) else {
        return;
    };
    // (a limb shifted down has the low bits of the one above it; the highest one goes last)
    let limb = |x: &[u64], i: usize| match S {
        0 => x[i],
        _ => x[i] >> S | x[i + 1] << (64 - S),
    };
    let k = n % TURN;
    for i in 0..k {
        x[i] = quotient(limb(x, i).carrying_mul(times, 0));
    }
    for at in (k..n).step_by(TURN) {
        let mut products = [(0, 0); TURN];
        for i in 0..TURN {
            products[i] = limb(x, at + i).carrying_mul(times, 0);
        }
        for i in 0..TURN {
            x[at + i] = quotient(products[i]);
        }
    }
    x[n] = quotient((x[n] >> S).carrying_mul(times, 0));
}

/// Whether `x` is below 0 (its highest bit, for a value that is less than half of `β^n` away from 0), and `x` its absolute value.
pub(super) fn sign(x: &mut [u64]) -> bool {
    let below = x.last().is_some_and(|&top| top >> 63 == 1);
    if below {
        negate(x);
    }
    below
}

/// The four parts of `a`: three of `k` limbs and the highest, of fewer.
fn quarters(a: &[u64], k: usize) -> [&[u64]; 4] {
    let (a0, rest) = a.split_at(k);
    let (a1, rest) = rest.split_at(k);
    let (a2, a3) = rest.split_at(k);
    [a0, a1, a2, a3]
}

/// The values at 1 and −1 of the polynomial with the coefficients `a`, in `k + 1` limbs each, the second one as its absolute value: whether it's below 0.
fn at_one(one: &mut [u64], minus_one: &mut [u64], a: [&[u64]; 4]) -> bool {
    let [a0, a1, a2, a3] = a;
    let k = a0.len();
    // a0 + a2 and a1 + a3, then their difference and their sum
    one[..k].copy_from_slice(a0);
    one[k] = u64::from(add_to(&mut one[..k], a2));
    minus_one[..k].copy_from_slice(a1);
    minus_one[k] = u64::from(add_to(&mut minus_one[..k], a3));
    combined::<0, 0, LESS>(minus_one, one);
    combined::<1, 0, MINUS>(one, minus_one);
    sign(minus_one)
}

/// The values at 1/2 and −1/2 of the polynomial with the coefficients `a`, times 8, in `k + 1` limbs each, the second one as its absolute value: whether it's
/// below 0.
fn at_half(half: &mut [u64], minus_half: &mut [u64], a: [&[u64]; 4]) -> bool {
    let [a0, a1, a2, a3] = a;
    let k = a0.len();
    // e = 4·a0 + a2 and o = 4·a1 + a3, then 2·e − o and 4·e − (2·e − o)
    half[..k].copy_from_slice(a2);
    half[k] = 0;
    combined::<0, 2, PLUS>(half, a0);
    minus_half.fill(0);
    minus_half[..a3.len()].copy_from_slice(a3);
    combined::<0, 2, PLUS>(minus_half, a1);
    combined::<0, 1, LESS>(minus_half, half);
    combined::<2, 0, MINUS>(half, minus_half);
    sign(minus_half)
}

/// The value at 2 of the polynomial with the coefficients `a`, in `k + 1` limbs: `((2·a3 + a2)·2 + a1)·2 + a0`.
fn at_two(two: &mut [u64], a: [&[u64]; 4]) {
    let [a0, a1, a2, a3] = a;
    two.fill(0);
    two[..a3.len()].copy_from_slice(a3);
    for part in [a2, a1, a0] {
        combined::<1, 0, PLUS>(two, part);
    }
}

/// [`multiply`] by the products of the values at 0, 1, −1, 2 and ∞ of `a`'s polynomial in four parts and `b`'s in two (GMP's manual, "Unbalanced
/// Multiplication"), for an `a` of more than three and at most four quarters `k` and a `b` of more than one and at most two, and scratch for the
/// products at three points and for theirs. The product's coefficients come from these values as in Toom-3 ([`interpolate3`]).
pub(super) fn toom42(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(4);
    let w = 2 * k + 2;
    let (v1, t) = t.split_at_mut(w);
    let (vm1, t) = t.split_at_mut(w);
    let (v2, t) = t.split_at_mut(w);
    let x = quarters(a, k);
    let (b0, b1) = b.split_at(k);
    let below = {
        // `a`'s values at 1 and −1 in the room of the result, `b`'s in that of the product at 2 until it's made
        let (one, rest) = r.split_at_mut(k + 1);
        let other = &mut rest[..k + 1];
        let sign = at_one(one, other, x);
        let (one_b, other_b) = v2.split_at_mut(k + 1);
        one_b[k] = u64::from(sum(&mut one_b[..k], b0, b1));
        other_b[k] = 0;
        let below = sign != distance(&mut other_b[..k], b0, b1);
        multiply(v1, one, one_b, t);
        multiply(vm1, other, other_b, t);
        // the values at 2: `b`'s is its value at 1 and `b1`
        at_two(one, x);
        other.copy_from_slice(one_b);
        add_to(other, b1);
        multiply(v2, one, other, t);
        below
    };
    let (c0, high) = r.split_at_mut(2 * k);
    let (_, c4) = high.split_at_mut(2 * k);
    multiply(c0, x[0], b0, t);
    match x[3].len() >= b1.len() {
        true => multiply(c4, x[3], b1, t),
        false => multiply(c4, b1, x[3], t),
    }
    interpolate3(r, k, [v1, vm1, v2], below);
}

/// How much scratch [`toom44`] takes for itself, for a longer number of `n` limbs: the products at five points.
pub(super) fn toom44_room(n: usize) -> usize {
    5 * (2 * n.div_ceil(4) + 2)
}

/// `p = u·v`, or `u·u` where both numbers are the same.
fn product_of(p: &mut [u64], u: &[u64], v: &[u64], same: bool, t: &mut [u64]) {
    match same {
        true => multiply(p, u, u, t),
        false => multiply(p, u, v, t),
    }
}

/// [`multiply`] by the products of the values at 0, 1/2, −1/2, 1, −1, 2 and ∞ of the two polynomials that have the numbers' quarters as coefficients, for a
/// `b` with a top quarter, and scratch for these products ([`toom44_room`]) and for theirs.
pub(super) fn toom44(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(4);
    let w = 2 * k + 2;
    let same = core::ptr::eq(a, b);
    let (at_2, t) = t.split_at_mut(w);
    let (at_1, t) = t.split_at_mut(w);
    let (at_minus_1, t) = t.split_at_mut(w);
    let (at_half_, t) = t.split_at_mut(w);
    let (at_minus_half, t) = t.split_at_mut(w);
    let (x, y) = (quarters(a, k), quarters(b, k));
    let below = {
        // the values in the room of the result, two points at a time
        let (one, rest) = r.split_at_mut(k + 1);
        let (other, rest) = rest.split_at_mut(k + 1);
        let (one_b, rest) = rest.split_at_mut(k + 1);
        let other_b = &mut rest[..k + 1];
        // (a square's values are of one sign)
        let sign = at_one(one, other, x);
        let below = !same && sign != at_one(one_b, other_b, y);
        product_of(at_1, one, one_b, same, t);
        product_of(at_minus_1, other, other_b, same, t);
        let sign = at_half(one, other, x);
        let below_half = !same && sign != at_half(one_b, other_b, y);
        product_of(at_half_, one, one_b, same, t);
        product_of(at_minus_half, other, other_b, same, t);
        at_two(one, x);
        if !same {
            at_two(one_b, y);
        }
        product_of(at_2, one, one_b, same, t);
        [below, below_half]
    };
    // 0 and ∞
    product_of(&mut r[..2 * k], x[0], y[0], same, t);
    product_of(&mut r[6 * k..], x[3], y[3], same, t);
    interpolate(
        r,
        k,
        [at_2, at_1, at_minus_1, at_half_, at_minus_half],
        below,
    );
}

/// The product's coefficients from its values at 2, 1, −1, 1/2 and −1/2 (the last two times 64), the absolute values of those at −1 and −1/2 with whether
/// they're below 0, and those at 0 and ∞ in their places in `r`; and `r` the product.
fn interpolate(r: &mut [u64], k: usize, values: [&mut [u64]; 5], below: [bool; 2]) {
    let [r2, r3, r4, r5, r6] = values;
    {
        let (c0, rest) = r.split_at(2 * k);
        let c6 = &rest[4 * k..];
        // (with c0, …, c6 the coefficients: r2 = 64c6 + 32c5 + 16c4 + 8c3 + 4c2 + 2c1 + c0, r3 = c6 + c5 + … + c0, r4 = ±(c6 − c5 + c4 − … + c0),
        // r5 = c6 + 2c5 + 4c4 + … + 64c0, r6 = ±(c6 − 2c5 + 4c4 − … + 64c0))
        // r4 = (r3 − W(−1))/2 = c5 + c3 + c1
        match below[0] {
            true => add_to(r4, r3),
            false => {
                combined::<0, 0, LESS>(r4, r3);
                false
            }
        };
        exact::<1, 1>(r4);
        // r6 = r5 − W(−1/2) = 4c5 + 16c3 + 64c1
        if below[1] {
            add_to(r6, r5);
        } else {
            combined::<0, 0, LESS>(r6, r5);
        }
        // r2 = W(2) + r5 = 65c6 + 34c5 + 20c4 + 16c3 + 20c2 + 34c1 + 65c0
        add_to(r2, r5);
        // r3 = r3 − r4 = c6 + c4 + c2 + c0
        sub_from(r3, r4);
        // r5 = r5 − c6 − 64c0 = 2c5 + 4c4 + 8c3 + 16c2 + 32c1, then 2·r5 − r6 = 8c4 + 32c2
        sub_from(r5, c6);
        combined::<0, 6, MINUS>(r5, c0);
        combined::<1, 0, MINUS>(r5, r6);
        // r2 = r2 − 65·r3 = 34c5 − 45c4 + 16c3 − 45c2 + 34c1
        sub_from(r2, r3);
        combined::<0, 6, MINUS>(r2, r3);
        // r3 = r3 − c0 − c6 = c4 + c2
        sub_from(r3, c0);
        sub_from(r3, c6);
        // r2 = r2 + 45·r3 = 34c5 + 16c3 + 34c1; r5 = r5 − 8·r3 = 24c2
        add_mul(r2, r3, &[45]);
        combined::<0, 3, MINUS>(r5, r3);
    }
    // r5 = c2
    exact::<3, 3>(r5);
    // r6 = r6 − r2 = 30c1 − 30c5; r2 = r2 − 16·r4 = 18c5 + 18c1, then c5 + c1
    sub_from(r6, r2);
    combined::<0, 4, MINUS>(r2, r4);
    exact::<1, 3>(r2);
    exact::<0, 3>(r2);
    // r3 = c4; r4 = c3
    sub_from(r3, r5);
    sub_from(r4, r2);
    // r6 = r6 + 30·r2 = 60c1, then c1; r2 = c5
    add_mul(r6, r2, &[30]);
    exact::<2, 15>(r6);
    sub_from(r2, r6);
    // the product: c0 and c6 are in their places, c2 and c4 go into theirs, and c1, c3 and c5 are added
    let w = r2.len();
    r[2 * k..4 * k].copy_from_slice(&r5[..2 * k]);
    r[4 * k..6 * k].copy_from_slice(&r3[..2 * k]);
    add_at(r, 4 * k, &r5[2 * k..w]);
    add_at(r, 6 * k, &r3[2 * k..w]);
    add_at(r, k, r6);
    add_at(r, 3 * k, r4);
    add_at(r, 5 * k, r2);
}
