//! Products by Toom and Cook's way in more pieces than three, as GMP's (its manual's "Toom 4-Way Multiplication"): the numbers' quarters are the
//! coefficients of two polynomials, whose values at seven points are multiplied, and the product's coefficients are found from the seven products.
//!
//! The points are GMP's: 0, 1/2, −1/2, 1, −1, 2 and ∞. The order of the steps that find the coefficients is M. Bodrato's and A. Zanoni's ("What
//! About Toom-Cook Matrices Optimality?", 2006, appendix A, Toom-4), with the two values that may be below 0 taken with their signs in its first steps,
//! so that no value is below 0 where it's divided.
//!
//! Every value here is a number of a fixed number of limbs; sums and differences are taken modulo that power of `β`, and a value that is below 0 for a
//! while is above it again before it's divided or taken for a coefficient.

use core::cell::Cell;

use super::div::{from_below_by_limb, sub_mul};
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
    // (what the quotient's limbs so far times `β − 1` are less what they're the quotient of times `(β − 1) / D`, at the limb that's next: it's below `β`;
    // the quotient's limb is it less the product's low half, and the next one is that less the high half and what went below 0)
    let mut left = 0u64;
    let n = x.len();
    let mut next = match x.first() {
        Some(&first) => first,
        None => return,
    };
    for i in 0..n {
        let this = next;
        next = x.get(i + 1).copied().unwrap_or(0);
        // (a limb shifted down has the low bits of the one above it)
        let limb = match S {
            0 => this,
            _ => this >> S | next << (64 - S),
        };
        let (low, high) = limb.carrying_mul(times, 0);
        let (q, below) = left.overflowing_sub(low);
        left = q.borrowing_sub(high, below).0;
        x[i] = q;
    }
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

/// How much scratch [`toom32`] takes for itself, for a longer number of `n` limbs: the products at two points, and the shorter number's values.
pub(super) fn toom32_room(n: usize) -> usize {
    3 * (2 * n.div_ceil(3) + 2)
}

/// [`multiply`] by the products of the values at 0, 1, −1 and ∞ of `a`'s polynomial in three parts and `b`'s in two (GMP's manual, "Unbalanced
/// Multiplication"), for an `a` of more than two and at most three thirds `k` and a `b` of more than one and at most two, and scratch for the products at
/// two points, `b`'s values ([`toom32_room`]) and for theirs.
pub(super) fn toom32(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(3);
    let w = 2 * k + 2;
    let (v1, t) = t.split_at_mut(w);
    let (vm1, t) = t.split_at_mut(w);
    let (values_b, t) = t.split_at_mut(w);
    let (a0, rest) = a.split_at(k);
    let (a1, a2) = rest.split_at(k);
    let (b0, b1) = b.split_at(k);
    let below = {
        // `a`'s values at 1 and −1 in the room of the result (`at_one` with a fourth part of 0), `b`'s in scratch
        let (one, rest) = r.split_at_mut(k + 1);
        let other = &mut rest[..k + 1];
        let sign = at_one(one, other, [a0, a1, a2, &[]]);
        let (one_b, other_b) = values_b.split_at_mut(k + 1);
        one_b[k] = u64::from(sum(&mut one_b[..k], b0, b1));
        other_b[k] = 0;
        let below = sign != distance(&mut other_b[..k], b0, b1);
        multiply(v1, one, one_b, t);
        multiply(vm1, other, other_b, t);
        below
    };
    let (c0, high) = r.split_at_mut(2 * k);
    let (gap, c3) = high.split_at_mut(k);
    multiply(c0, a0, b0, t);
    match a2.len() >= b1.len() {
        true => multiply(c3, a2, b1, t),
        false => multiply(c3, b1, a2, t),
    }
    gap.fill(0);
    interpolate32(r, k, v1, vm1, below);
}

/// The product's coefficients `c1` and `c2` from its values at 1 and −1 (the second one's absolute value, with whether it's below 0), and those at 0 and
/// ∞ in their places in `r` (the limbs between them 0); and `r` the product: half the difference less `c3` is `c1`, half the sum less `c0` is `c2`.
fn interpolate32(r: &mut [u64], k: usize, v1: &mut [u64], vm1: &mut [u64], below: bool) {
    {
        let (c0, high) = r.split_at(2 * k);
        let c3 = &high[k..];
        if below {
            add_to(vm1, v1);
        } else {
            combined::<0, 0, LESS>(vm1, v1);
        }
        exact::<1, 1>(vm1);
        sub_from(v1, vm1);
        sub_from(v1, c0);
        sub_from(vm1, c3);
    }
    add_at(r, k, vm1);
    add_at(r, 2 * k, v1);
}

/// How much scratch [`toom43`] takes for itself, for a longer number of `n` limbs: the products at four points, and the shorter number's values.
pub(super) fn toom43_room(n: usize) -> usize {
    5 * (2 * n.div_ceil(4) + 2)
}

/// [`multiply`] by the products of the values at 0, 1, −1, 2, −2 and ∞ of `a`'s polynomial in four parts and `b`'s in three (Bodrato and Zanoni's
/// Toom-3.5, the points of their section 7.3), for an `a` of more than three and at most four quarters `k` and a `b` of more than two and at most three,
/// and scratch for the products at four points, `b`'s values ([`toom43_room`]) and for theirs.
pub(super) fn toom43(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(4);
    let w = 2 * k + 2;
    let (v2, t) = t.split_at_mut(w);
    let (vm2, t) = t.split_at_mut(w);
    let (v1, t) = t.split_at_mut(w);
    let (vm1, t) = t.split_at_mut(w);
    let (values_b, t) = t.split_at_mut(w);
    let x = quarters(a, k);
    let (b0, rest) = b.split_at(k);
    let (b1, b2) = rest.split_at(k);
    let below = {
        // `a`'s values in the room of the result, `b`'s in scratch, two points at a time
        let (one, rest) = r.split_at_mut(k + 1);
        let other = &mut rest[..k + 1];
        let (one_b, other_b) = values_b.split_at_mut(k + 1);
        let sign = at_one(one, other, x);
        let below1 = sign != at_one(one_b, other_b, [b0, b1, b2, &[]]);
        multiply(v1, one, one_b, t);
        multiply(vm1, other, other_b, t);
        // at 2 and −2: the even parts at 4, and the odd ones, then their sum and difference
        horner::<2>(one, &[x[2], x[0]]);
        horner::<2>(other, &[x[3], x[1]]);
        let sign = pair::<0, 1, 1>(one, other);
        horner::<2>(one_b, &[b2, b0]);
        horner::<2>(other_b, &[b1]);
        let below2 = sign != pair::<0, 1, 1>(one_b, other_b);
        multiply(v2, one, one_b, t);
        multiply(vm2, other, other_b, t);
        [below2, below1]
    };
    let (c0, high) = r.split_at_mut(2 * k);
    let (gap, c5) = high.split_at_mut(3 * k);
    multiply(c0, x[0], b0, t);
    match x[3].len() >= b2.len() {
        true => multiply(c5, x[3], b2, t),
        false => multiply(c5, b2, x[3], t),
    }
    gap.fill(0);
    interpolate43(r, k, [v2, vm2, v1, vm1], below);
}

/// The product's coefficients `c1` to `c4` from its values at 2, −2, 1 and −1 (at the negative points their absolute values, with whether they're below
/// 0), and those at 0 and ∞ in their places in `r` (the limbs between them 0); and `r` the product. Bodrato and Zanoni's sequence for Toom-3.5 (their
/// section 7.3), in an order that keeps every value that is halved or divided above 0.
fn interpolate43(r: &mut [u64], k: usize, values: [&mut [u64]; 4], below: [bool; 2]) {
    let [v2, vm2, v1, vm1] = values;
    {
        let (c0, high) = r.split_at(2 * k);
        let c5 = &high[3 * k..];
        // the differences of the pairs, twice the odd parts
        if below[0] {
            add_to(vm2, v2);
        } else {
            combined::<0, 0, LESS>(vm2, v2);
        }
        if below[1] {
            add_to(vm1, v1);
        } else {
            combined::<0, 0, LESS>(vm1, v1);
        }
        sub_from(v2, c0);
        exact::<1, 1>(vm2);
        sub_from(v2, vm2);
        sub_from(v1, c0);
        exact::<1, 1>(vm1);
        combined::<0, 1, MINUS>(vm2, vm1);
        exact::<1, 3>(vm2);
        sub_from(v1, vm1);
        combined::<0, 2, MINUS>(vm2, c5);
        combined::<0, 2, MINUS>(v2, v1);
        exact::<2, 3>(v2);
        sub_from(vm1, vm2);
        sub_from(vm2, c5);
        sub_from(v1, v2);
    }
    add_at(r, k, vm1);
    add_at(r, 2 * k, v1);
    add_at(r, 3 * k, vm2);
    add_at(r, 4 * k, v2);
}

/// The five parts of `a`: four of `k` limbs and the highest, of fewer.
fn fifths(a: &[u64], k: usize) -> [&[u64]; 5] {
    let (a0, rest) = a.split_at(k);
    let (a1, rest) = rest.split_at(k);
    let (a2, rest) = rest.split_at(k);
    let (a3, a4) = rest.split_at(k);
    [a0, a1, a2, a3, a4]
}

/// [`multiply`] by the products of the values at 0, 1/2, −1/2, 1, −1, 2 and ∞ of `a`'s polynomial in five parts and `b`'s in three: Toom-4's points, whose
/// steps ([`interpolate`]) find the seven coefficients of this product too (Bodrato and Zanoni, "What about Toom-Cook matrices optimality?", section 2:
/// for five parts by three, Toom-4's matrix). For an `a` of more than four and at most five fifths `k`, a `b` of more than two and at most three, and
/// scratch for the products at five points (fewer limbs than [`toom44_room`]'s) and for theirs.
pub(super) fn toom53(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(5);
    let w = 2 * k + 2;
    let (at_2, t) = t.split_at_mut(w);
    let (at_1, t) = t.split_at_mut(w);
    let (at_minus_1, t) = t.split_at_mut(w);
    let (at_half_, t) = t.split_at_mut(w);
    let (at_minus_half, t) = t.split_at_mut(w);
    let x = fifths(a, k);
    let (b0, rest) = b.split_at(k);
    let (b1, b2) = rest.split_at(k);
    let below = {
        // the values in the room of the result, two points at a time
        let (one, rest) = r.split_at_mut(k + 1);
        let (other, rest) = rest.split_at_mut(k + 1);
        let (one_b, rest) = rest.split_at_mut(k + 1);
        let other_b = &mut rest[..k + 1];
        // at 1 and −1: `a`'s even parts and odd ones, their sum and difference; `b`'s as `at_one`'s with a fourth part of 0
        horner::<0>(one, &[x[4], x[2], x[0]]);
        horner::<0>(other, &[x[3], x[1]]);
        let sign = pair::<0, 1, 0>(one, other);
        let below = sign != at_one(one_b, other_b, [b0, b1, b2, &[]]);
        multiply(at_1, one, one_b, t);
        multiply(at_minus_1, other, other_b, t);
        // at 1/2 and −1/2, times 16 and 4: the even parts read from the lowest up by 4s, the odd ones, and twice the odd part
        horner::<2>(one, &[x[0], x[2], x[4]]);
        horner::<2>(other, &[x[1], x[3]]);
        let sign = pair::<0, 1, 1>(one, other);
        horner::<2>(one_b, &[b0, b2]);
        horner::<2>(other_b, &[b1]);
        let below_half = sign != pair::<0, 1, 1>(one_b, other_b);
        multiply(at_half_, one, one_b, t);
        multiply(at_minus_half, other, other_b, t);
        // at 2
        horner::<1>(one, &[x[4], x[3], x[2], x[1], x[0]]);
        horner::<1>(one_b, &[b2, b1, b0]);
        multiply(at_2, one, one_b, t);
        [below, below_half]
    };
    // 0 and ∞
    let (c0, high) = r.split_at_mut(2 * k);
    multiply(c0, x[0], b0, t);
    let c6 = &mut high[4 * k..];
    match x[4].len() >= b2.len() {
        true => multiply(c6, x[4], b2, t),
        false => multiply(c6, b2, x[4], t),
    }
    interpolate(
        r,
        k,
        [at_2, at_1, at_minus_1, at_half_, at_minus_half],
        below,
    );
}

/// How much scratch [`toom63`] and [`toom54`] take for themselves, for parts of `k` limbs: the products at six points.
pub(super) fn toom8_room(k: usize) -> usize {
    6 * (2 * k + 2)
}

/// [`multiply`] by the products of the values at 0, 1, −1, 2, −2, 1/2, −1/2 and ∞ of `a`'s polynomial in six parts and `b`'s in three (GMP's
/// Toom-6/3: Bodrato and Zanoni, "What about Toom-Cook matrices optimality?", section 2: a product of eight coefficients, as Toom-5/4's), for an `a` of
/// more than five and at most six sixths `k`, a `b` of more than two and at most three, and scratch for the products at six points
/// ([`toom8_room`]) and for theirs.
pub(super) fn toom63(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(6);
    let x = sixths(a, k);
    let (b0, rest) = b.split_at(k);
    let (b1, b2) = rest.split_at(k);
    let (values, t) = t.split_at_mut(toom8_room(k));
    let below = {
        // the values in the room of the result, two points at a time
        let (one, rest) = r.split_at_mut(k + 1);
        let (other, rest) = rest.split_at_mut(k + 1);
        let (one_b, rest) = rest.split_at_mut(k + 1);
        let other_b = &mut rest[..k + 1];
        let mut products = values.chunks_exact_mut(2 * k + 2);
        let mut below = [false; 3];
        for (point, below) in [0, 1, 3].into_iter().zip(&mut below) {
            let sign = at_pair(one, other, x, point);
            // `b`'s: at 1, as `at_one`'s with a fourth part of 0; at 2 and at 1/2 (times 4), the even parts by 4s and twice the odd one
            *below = sign
                != match point {
                    0 => at_one(one_b, other_b, [b0, b1, b2, &[]]),
                    1 => {
                        horner::<2>(one_b, &[b2, b0]);
                        horner::<2>(other_b, &[b1]);
                        pair::<0, 1, 1>(one_b, other_b)
                    }
                    _ => {
                        horner::<2>(one_b, &[b0, b2]);
                        horner::<2>(other_b, &[b1]);
                        pair::<0, 1, 1>(one_b, other_b)
                    }
                };
            multiply(products.next().unwrap(), one, one_b, t);
            multiply(products.next().unwrap(), other, other_b, t);
        }
        below
    };
    ends8(r, k, x[0], b0, x[5], b2, t);
    let [v1, vm1, v2, vm2, vh, vmh] = values
        .chunks_exact_mut(2 * k + 2)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    interpolate8(r, k, [v1, vm1, v2, vm2, vh, vmh], below);
}

/// [`multiply`] by the products of the values at 0, 1, −1, 2, −2, 1/2, −1/2 and ∞ of `a`'s polynomial in five parts and `b`'s in four (Bodrato and
/// Zanoni's Toom-4.5, at the points of [`toom63`], whose steps it shares), for an `a` of more than four and at most five fifths `k`, a `b` of more than
/// three and at most four, and scratch for the products at six points ([`toom8_room`]) and for theirs.
pub(super) fn toom54(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(5);
    let x = fifths(a, k);
    let y = quarters(b, k);
    let (values, t) = t.split_at_mut(toom8_room(k));
    let below = {
        let (one, rest) = r.split_at_mut(k + 1);
        let (other, rest) = rest.split_at_mut(k + 1);
        let (one_b, rest) = rest.split_at_mut(k + 1);
        let other_b = &mut rest[..k + 1];
        let mut products = values.chunks_exact_mut(2 * k + 2);
        let mut below = [false; 3];
        // at 1, at 2, and at 1/2 (times 16 and 8): the even parts and the odd ones, as `toom53`'s and `toom44`'s
        horner::<0>(one, &[x[4], x[2], x[0]]);
        horner::<0>(other, &[x[3], x[1]]);
        let sign = pair::<0, 1, 0>(one, other);
        below[0] = sign != at_one(one_b, other_b, y);
        multiply(products.next().unwrap(), one, one_b, t);
        multiply(products.next().unwrap(), other, other_b, t);
        horner::<2>(one, &[x[4], x[2], x[0]]);
        horner::<2>(other, &[x[3], x[1]]);
        let sign = pair::<0, 1, 1>(one, other);
        horner::<2>(one_b, &[y[2], y[0]]);
        horner::<2>(other_b, &[y[3], y[1]]);
        below[1] = sign != pair::<0, 1, 1>(one_b, other_b);
        multiply(products.next().unwrap(), one, one_b, t);
        multiply(products.next().unwrap(), other, other_b, t);
        horner::<2>(one, &[x[0], x[2], x[4]]);
        horner::<2>(other, &[x[1], x[3]]);
        let sign = pair::<0, 1, 1>(one, other);
        horner::<2>(one_b, &[y[0], y[2]]);
        horner::<2>(other_b, &[y[1], y[3]]);
        below[2] = sign != pair::<1, 2, 0>(one_b, other_b);
        multiply(products.next().unwrap(), one, one_b, t);
        multiply(products.next().unwrap(), other, other_b, t);
        below
    };
    ends8(r, k, x[0], y[0], x[4], y[3], t);
    let [v1, vm1, v2, vm2, vh, vmh] = values
        .chunks_exact_mut(2 * k + 2)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    interpolate8(r, k, [v1, vm1, v2, vm2, vh, vmh], below);
}

/// The products at 0 and ∞ of a product of eight coefficients where they go, `c0 = a0·b0` and `c7` of the highest parts, the longer one first, and the
/// limbs between them 0.
fn ends8(
    r: &mut [u64],
    k: usize,
    a0: &[u64],
    b0: &[u64],
    a_high: &[u64],
    b_high: &[u64],
    t: &mut [u64],
) {
    let (c0, high) = r.split_at_mut(2 * k);
    multiply(c0, a0, b0, t);
    let (gap, c7) = high.split_at_mut(5 * k);
    match a_high.len() >= b_high.len() {
        true => multiply(c7, a_high, b_high, t),
        false => multiply(c7, b_high, a_high, t),
    }
    gap.fill(0);
}

/// The product's coefficients `c1` to `c6` from its values at 1, −1, 2, −2, 1/2 and −1/2 (the last two times 2^7; at the negative points their absolute
/// values, with whether they're below 0), and those at 0 and ∞ in their places in `r`; and `r` the product. By the even and the odd parts of each pair
/// of values (GMP's manual, "Other Multiplication"): with `c0` and `c7` taken out, the even coefficients and the odd ones each satisfy the same three
/// equations, and the same steps solve both.
fn interpolate8(r: &mut [u64], k: usize, values: [&mut [u64]; 6], below: [bool; 3]) {
    let [v1, vm1, v2, vm2, vh, vmh] = values;
    {
        let (c0, high) = r.split_at(2 * k);
        let c7 = &high[5 * k..];
        // each pair: the difference shifted is the odd part's value, and the value less it the even part's
        for (v, vm, below, odd, back) in [
            (&mut *v1, &mut *vm1, below[0], 1, 0),
            (&mut *v2, &mut *vm2, below[1], 2, 1),
            (&mut *vh, &mut *vmh, below[2], 1, 0),
        ] {
            if below {
                add_to(vm, v);
            } else {
                combined::<0, 0, LESS>(vm, v);
            }
            match odd {
                1 => exact::<1, 1>(vm),
                _ => exact::<2, 1>(vm),
            }
            match back {
                0 => {
                    sub_from(v, vm);
                }
                _ => combined::<0, 1, MINUS>(v, vm),
            }
        }
        // without c0 and c7: e1 = c2 + c4 + c6, e2 = c2 + 4·c4 + 16·c6, eh = 16·c2 + 4·c4 + c6, and so for the odd ones
        sub_from(v1, c0);
        sub_from(v2, c0);
        exact::<2, 1>(v2);
        combined::<0, 7, MINUS>(vh, c0);
        exact::<1, 1>(vh);
        sub_from(vm1, c7);
        combined::<0, 6, MINUS>(vm2, c7);
        sub_from(vmh, c7);
        exact::<2, 1>(vmh);
    }
    for (y1, y2, yh) in [
        (&mut *v1, &mut *v2, &mut *vh),
        (&mut *vm1, &mut *vm2, &mut *vmh),
    ] {
        // f = (y2 − y1)/3, g = (16·y1 − yh)/3, x4 = (g − f)/3, x6 = (f − x4)/5, x2 = y1 − x4 − x6
        sub_from(y2, y1);
        exact::<0, 3>(y2);
        combined::<0, 4, LESS>(yh, y1);
        exact::<0, 3>(yh);
        sub_from(yh, y2);
        exact::<0, 3>(yh);
        sub_from(y2, yh);
        exact::<0, 5>(y2);
        sub_from(y1, yh);
        sub_from(y1, y2);
    }
    // c2, c4, c6 in v1, vh, v2; c1, c3, c5 in vm1, vmh, vm2
    add_at(r, k, vm1);
    add_at(r, 2 * k, v1);
    add_at(r, 3 * k, vmh);
    add_at(r, 4 * k, vh);
    add_at(r, 5 * k, vm2);
    add_at(r, 6 * k, v2);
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

/// `x = x / D` for an odd `D` and a multiple of `D` modulo `β^n` for the `n` limbs of `x`, whatever its sign there: from the lowest limb up, with the
/// inverse of `D` modulo `β` (the exact division of `div.rs`), in place.
#[inline(always)]
fn exact_odd<const D: u64>(x: &mut [u64]) {
    let x = Cell::from_mut(x).as_slice_of_cells();
    // (what's above the limbs is that of the value modulo `β^n`, whatever its sign: it isn't asked)
    let _ = from_below_by_limb(x.len(), |i| x[i].get(), D, |i, q| x[i].set(q), x.len() >= 4);
}

/// `t = ((p[0]·2^S + p[1])·2^S + …)·2^S + p[last]`, for parts of fewer limbs than `t`.
fn horner<const S: u32>(t: &mut [u64], parts: &[&[u64]]) {
    let Some((first, rest)) = parts.split_first() else {
        return;
    };
    t.fill(0);
    t[..first.len()].copy_from_slice(first);
    for p in rest {
        combined::<S, 0, PLUS>(t, p);
    }
}

/// `e = 2^A·e + 2^B·o` and `o = |2^A·e − 2^B·o|`, for `A1 = A + 1` and values that are less than half of `β^n` away from 0: whether `2^A·e` is below
/// `2^B·o` (`at_one`'s last steps).
fn pair<const A: u32, const A1: u32, const B: u32>(e: &mut [u64], o: &mut [u64]) -> bool {
    combined::<B, A, LESS>(o, e);
    combined::<A1, 0, MINUS>(e, o);
    sign(o)
}

/// The six parts of `a`: five of `k` limbs and the highest, of fewer.
fn sixths(a: &[u64], k: usize) -> [&[u64]; 6] {
    let (a0, rest) = a.split_at(k);
    let (a1, rest) = rest.split_at(k);
    let (a2, rest) = rest.split_at(k);
    let (a3, rest) = rest.split_at(k);
    let (a4, a5) = rest.split_at(k);
    [a0, a1, a2, a3, a4, a5]
}

/// The values at `x` and `−x` of the polynomial with the coefficients `a`, the second one as its absolute value (whether it's below 0), in `k + 1` limbs
/// each, for `x` = 1, 2, 4 and 1/2 (that one times `2^5`) as `point` = 0 to 3: the sums of the parts at the even powers and at the odd ones, each by `x²`,
/// then their sum and difference.
fn at_pair(one: &mut [u64], other: &mut [u64], a: [&[u64]; 6], point: usize) -> bool {
    let [a0, a1, a2, a3, a4, a5] = a;
    match point {
        0 => {
            horner::<0>(one, &[a4, a2, a0]);
            horner::<0>(other, &[a5, a3, a1]);
            pair::<0, 1, 0>(one, other)
        }
        1 => {
            horner::<2>(one, &[a4, a2, a0]);
            horner::<2>(other, &[a5, a3, a1]);
            pair::<0, 1, 1>(one, other)
        }
        2 => {
            horner::<4>(one, &[a4, a2, a0]);
            horner::<4>(other, &[a5, a3, a1]);
            pair::<0, 1, 2>(one, other)
        }
        _ => {
            horner::<2>(one, &[a0, a2, a4]);
            horner::<2>(other, &[a1, a3, a5]);
            pair::<1, 2, 0>(one, other)
        }
    }
}

/// How much scratch [`toom66`] takes for itself, for a longer number of `n` limbs: the products at nine points.
pub(super) fn toom66_room(n: usize) -> usize {
    9 * (2 * n.div_ceil(6) + 2)
}

/// [`multiply`] by the products of the values at 0, 1, −1, 2, −2, 4, −4, 1/2, −1/2, 1/4 and ∞ of the two polynomials that have the numbers' sixths as
/// coefficients (GMP's points of Toom-6.5, but −1/4: eleven for the eleven coefficients of a product of sixths), for a `b` with a top sixth, and scratch
/// for these products ([`toom66_room`]) and for theirs.
pub(super) fn toom66(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(6);
    let w = 2 * k + 2;
    let same = core::ptr::eq(a, b);
    let (slots, t) = t.split_at_mut(9 * w);
    let mut chunks = slots.chunks_exact_mut(w);
    let mut slots: [&mut [u64]; 9] = core::array::from_fn(|_| chunks.next().unwrap_or_default());
    let (x, y) = (sixths(a, k), sixths(b, k));
    let mut below = [false; 4];
    {
        // the values in the room of the result, two points at a time
        let (one, rest) = r.split_at_mut(k + 1);
        let (other, rest) = rest.split_at_mut(k + 1);
        let (one_b, rest) = rest.split_at_mut(k + 1);
        let other_b = &mut rest[..k + 1];
        for (p, below) in below.iter_mut().enumerate() {
            // (a square's values are of one sign)
            let sign = at_pair(one, other, x, p);
            *below = !same && sign != at_pair(one_b, other_b, y, p);
            let [s, s_minus] = &mut slots[2 * p..2 * p + 2] else {
                unreachable!()
            };
            product_of(s, one, one_b, same, t);
            product_of(s_minus, other, other_b, same, t);
        }
        horner::<2>(one, &x);
        if !same {
            horner::<2>(one_b, &y);
        }
        product_of(slots[8], one, one_b, same, t);
    }
    // 0 and ∞
    product_of(&mut r[..2 * k], x[0], y[0], same, t);
    product_of(&mut r[10 * k..], x[5], y[5], same, t);
    interpolate6(r, k, slots, below);
}

/// The product's coefficients from its values at 1, −1, 2, −2, 4, −4, 1/2, −1/2 (both times `2^10`) and 1/4 (times `4^10`), at the negative points their
/// absolute values with whether they're below 0, and those at 0 and ∞ in their places in `r`; and `r` the product. First each pair's sum and difference
/// (the coefficients of the even powers and of the odd ones); then the even coefficients from four sums, and the odd ones from four differences and the
/// value at 1/4 less its even part, by eliminations that divide exactly by 3, 5, 15, 17 (as `β − 1` does) and by 21, 315 and 945 (from below).
fn interpolate6(r: &mut [u64], k: usize, values: [&mut [u64]; 9], below: [bool; 4]) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = values;
    {
        let (c0, high) = r.split_at(2 * k);
        let c10 = &high[8 * k..];
        if below[0] {
            add_to(v1, v0);
        } else {
            combined::<0, 0, LESS>(v1, v0);
        }
        exact::<1, 1>(v1);
        sub_from(v0, v1);
        if below[1] {
            add_to(v3, v2);
        } else {
            combined::<0, 0, LESS>(v3, v2);
        }
        exact::<2, 1>(v3);
        combined::<0, 1, MINUS>(v2, v3);
        if below[2] {
            add_to(v5, v4);
        } else {
            combined::<0, 0, LESS>(v5, v4);
        }
        exact::<3, 1>(v5);
        combined::<0, 2, MINUS>(v4, v5);
        if below[3] {
            add_to(v7, v6);
        } else {
            combined::<0, 0, LESS>(v7, v6);
        }
        exact::<2, 1>(v7);
        combined::<0, 1, MINUS>(v6, v7);
        sub_from(v0, c0);
        sub_from(v0, c10);
        sub_from(v2, c0);
        combined::<0, 10, MINUS>(v2, c10);
        exact::<2, 1>(v2);
        sub_from(v4, c0);
        combined::<0, 20, MINUS>(v4, c10);
        exact::<4, 1>(v4);
        combined::<0, 10, MINUS>(v6, c0);
        sub_from(v6, c10);
        exact::<2, 1>(v6);
        sub_from(v4, v2);
        exact::<2, 3>(v4);
        sub_from(v2, v0);
        exact::<0, 3>(v2);
        sub_from(v4, v2);
        exact::<0, 15>(v4);
        combined::<0, 6, LESS>(v6, v0);
        combined::<0, 5, LESS>(v6, v2);
        combined::<0, 4, PLUS>(v6, v2);
        exact::<0, 15>(v6);
        exact::<0, 3>(v6);
        sub_from(v6, v4);
        exact::<0, 3>(v6);
        sub_from(v4, v6);
        exact_odd::<21>(v4);
        sub_mul(v2, v6, 5);
        sub_mul(v2, v4, 21);
        sub_from(v0, v2);
        sub_from(v0, v6);
        sub_from(v0, v4);
        combined::<0, 20, MINUS>(v8, c0);
        combined::<0, 16, MINUS>(v8, v0);
        combined::<0, 12, MINUS>(v8, v2);
        combined::<0, 8, MINUS>(v8, v6);
        combined::<0, 4, MINUS>(v8, v4);
        sub_from(v8, c10);
        exact::<2, 1>(v8);
        sub_from(v5, v3);
        exact::<2, 3>(v5);
        sub_from(v3, v1);
        exact::<0, 3>(v3);
        sub_from(v8, v7);
        exact::<2, 3>(v8);
        sub_from(v7, v1);
        exact::<0, 3>(v7);
        sub_from(v5, v3);
        exact::<0, 15>(v5);
        sub_from(v8, v7);
        exact::<0, 15>(v8);
        add_to(v3, v7);
        add_to(v5, v8);
        sub_mul(v3, v1, 10);
        exact::<0, 3>(v3);
        combined::<0, 1, MINUS>(v5, v1);
        combined::<2, 0, MINUS>(v5, v3);
        sub_mul(v5, v3, 18);
        exact_odd::<945>(v5);
        sub_mul(v3, v5, 25);
        exact::<2, 1>(v3);
        sub_from(v1, v5);
        sub_from(v1, v3);
        sub_mul(v7, v1, 5);
        sub_from(v7, v3);
        sub_from(v8, v1);
        combined::<0, 2, MINUS>(v8, v7);
        sub_mul(v7, v8, 5);
        exact_odd::<315>(v7);
        add_mul(v8, v7, &[59]);
        exact::<0, 17>(v8);
        sub_from(v5, v8);
        sub_from(v3, v7);
    }
    // the product: c0 and c10 are in their places, c2, c4, c6 and c8 go into theirs, and c1, c3, c5, c7 and c9 are added
    let w = v0.len();
    r[2 * k..4 * k].copy_from_slice(&v0[..2 * k]);
    r[4 * k..6 * k].copy_from_slice(&v2[..2 * k]);
    r[6 * k..8 * k].copy_from_slice(&v6[..2 * k]);
    r[8 * k..10 * k].copy_from_slice(&v4[..2 * k]);
    add_at(r, 4 * k, &v0[2 * k..w]);
    add_at(r, 6 * k, &v2[2 * k..w]);
    add_at(r, 8 * k, &v6[2 * k..w]);
    add_at(r, 10 * k, &v4[2 * k..w]);
    add_at(r, k, v8);
    add_at(r, 3 * k, v7);
    add_at(r, 5 * k, v1);
    add_at(r, 7 * k, v3);
    add_at(r, 9 * k, v5);
}
