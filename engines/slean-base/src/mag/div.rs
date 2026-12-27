//! Division of numbers of any length (little-endian `u64` limbs), as GMP has it (its manual, "Division Algorithms"), with which Lean divides big
//! numbers; quotients and remainders are the same for every input (spec 010 FR2). That they are what Lean defines, for numbers of any length, is proved in
//! `proofs/big-numbers`.
//!
//! - By one limb and by two, each limb of the quotient is found by two products with an inverse of the divisor instead of the processor's division (N. Möller
//!   and T. Granlund, "Improved division by invariant integers", IEEE Transactions on Computers 60, 2011).
//! - The remainder of a longer number by one limb is that of a sum of its limbs times what the powers of `β` leave ([`folded`]).
//! - By more limbs, each of the quotient's is that of the three highest limbs by the two highest of the divisor, or one less ([`by_digits`]).
//! - A long quotient by a long divisor is found by halves ([`divide_by`]): the higher half by the higher half of the divisor alone, and one product for the
//!   lower half.
//! - A very long one takes the divisor's inverse, found by Newton's iteration, for as many of the quotient's limbs at once as it has, by two products
//!   ([`by_inverse`]): the second, which puts that part of the quotient right, modulo `β^m − 1` ([`put_right`]).
//! - A quotient alone needs only the highest limbs of both numbers, as many of the divisor as it has itself ([`estimate`]). It's one more than the right one
//!   once in `β` times about, and says where it may be.
//! - The remainder of a long number by one that's little shorter is what the quotient's product leaves ([`leave`]).
//! - The quotient of a multiple is found from its lowest limb up, without an estimate ([`from_below`]), and the higher half of a long one from the highest
//!   limbs ([`exact_mag_into`]).

use super::{
    add_to, cmp_mag, fft, log2_exact, low_mag_into, mul, norm, shr_into, shr_mag_into, sub_from,
};
use core::cell::Cell;
use core::cmp::Ordering as Ord;
use core::hint::{cold_path, select_unpredictable};

// ----- By one limb -----

/// A number of this many limbs or more is divided by one limb two limbs at a time.
const PAIRS: usize = 8;

/// `⌊(β² − 1) / d⌋ − β` for a `d` whose top bit is set: the inverse by which [`div_2by1`] divides.
pub(super) fn reciprocal(d: u64) -> u64 {
    // (`β² − 1 − β·d`, whose quotient fits a limb)
    (((!d as u128) << 64 | u64::MAX as u128) / d as u128) as u64
}

/// `⌊(β³ − 1) / d⌋ − β²`, the lowest limb first, from the [`reciprocal`] `v` of `d`, which is its high limb: the inverse by which [`div_3by1`] divides.
fn reciprocal_of_pairs(d: u64, v: u64) -> [u64; 2] {
    // (what `β + v` times `d` leaves of `β² − 1`)
    let rest = !v.wrapping_mul(d);
    [div_2by1(rest, u64::MAX, d, v).0, v]
}

/// `(⌊(u1·β + u0) / d⌋, (u1·β + u0) mod d)` for a `d` whose top bit is set, `u1 < d` and the [`reciprocal`] `v` of `d`: two products in the place of a
/// division (N. Möller and T. Granlund, "Improved division by invariant integers", IEEE Transactions on Computers 60, 2011, Algorithm 4).
#[inline(always)]
pub(super) fn div_2by1(u1: u64, u0: u64, d: u64, v: u64) -> (u64, u64) {
    let (below, q) = u1.carrying_mul(v, u0);
    let q = q.wrapping_add(u1);
    let (more, r) = rest(u0, q, below, d);
    (q.wrapping_add(more), r)
}

/// The remainder that the quotient leaves, and how much larger that is than its estimate, whose lowest limb is `q` and which `below` is behind: it's the
/// same or one more, about as often, so that no branch may ask for it; and hardly ever two more.
#[inline(always)]
fn rest(u0: u64, q: u64, below: u64, d: u64) -> (u64, u64) {
    let r = u0.wrapping_sub(q.wrapping_add(1).wrapping_mul(d));
    let same = r > below;
    let r = select_unpredictable(same, r.wrapping_add(d), r);
    if r >= d {
        cold_path();
        return (u64::from(!same) + 1, r - d);
    }
    (u64::from(!same), r)
}

/// `(⌊u / d⌋, u mod d)` for `u = r·β² + u1·β + u0`, a `d` whose top bit is set, `r < d` and its [`reciprocal_of_pairs`]: [`div_2by1`] with `β²` for `β`
/// and `d·β` for `d` ("Single Limb Division" in GMP's manual). The two limbs take about the time of one, as their products don't wait for each other.
#[inline(always)]
fn div_3by1(r: u64, [u0, u1]: [u64; 2], d: u64, [v0, v1]: [u64; 2]) -> ([u64; 2], u64) {
    // `u1` times the inverse, and `u`: all that doesn't wait for `r`
    let (_, x1) = u1.carrying_mul(v0, 0);
    let (y1, y2) = u1.carrying_mul(v1, u0);
    let (x1, carry) = x1.overflowing_add(y1);
    let (x2, x3) = y2.carrying_add(u1, carry);
    // and `r` times the inverse
    let (below, y2) = r.carrying_mul(v0, x1);
    let (q0, q1) = r.carrying_mul_add(v1, y2, x2);
    let q1 = q1.wrapping_add(r).wrapping_add(u64::from(x3));
    let (more, r) = rest(u0, q0, below, d);
    let (q0, carry) = q0.overflowing_add(more);
    ([q0, q1.wrapping_add(u64::from(carry))], r)
}

/// Limb `i` of `a·2^s`, for the `n` limbs `a` and an `s` below 64: it has one more than `a`.
#[inline(always)]
fn shifted_limb(a: &impl Fn(usize) -> u64, n: usize, s: u32, i: usize) -> u64 {
    let below = if i > 0 { a(i - 1) } else { 0 };
    let own = if i < n { a(i) } else { 0 };
    own << s | below >> 1 >> (63 - s)
}

/// The remainder of the number of the `n` limbs `a` by a `d` above 0, whose quotient has `k` limbs as [`digits`] says. Each of these goes to `put`, from the
/// highest one down, when the limb of `a` in its place has been read, and all above it.
#[inline(always)]
fn by_limb(
    a: impl Fn(usize) -> u64,
    n: usize,
    k: usize,
    d: u64,
    mut put: impl FnMut(usize, u64),
) -> u64 {
    // both shifted for the divisor's top bit to be set
    let s = d.leading_zeros();
    let limb = |i| shifted_limb(&a, n, s, i);
    let d = d << s;
    let v = reciprocal(d);
    let mut r = limb(k);
    let mut i = k;
    if k >= PAIRS {
        let v = reciprocal_of_pairs(d, v);
        while i >= 2 {
            i -= 2;
            let q;
            (q, r) = div_3by1(r, [limb(i), limb(i + 1)], d, v);
            put(i + 1, q[1]);
            put(i, q[0]);
        }
    }
    while i > 0 {
        i -= 1;
        let q;
        (q, r) = div_2by1(r, limb(i), d, v);
        put(i, q);
    }
    r >> s
}

/// Divides `a` by a `d` above 0: the remainder. (Inline, for the compiler to find the inverse of a `d` that it knows.)
#[inline(always)]
pub(super) fn div_limb(a: &mut [u64], d: u64) -> u64 {
    let k = digits(a, &[d]);
    let cells = Cell::from_mut(a).as_slice_of_cells();
    let r = by_limb(
        |i| cells[i].get(),
        cells.len(),
        k,
        d,
        |i, q| cells[i].set(q),
    );
    if let Some(above) = a.get_mut(k) {
        *above = 0;
    }
    r
}

/// The remainder alone, of a number of this many limbs or more by one limb, is found from four of them at a time, or from six: for a divisor that's small
/// enough for the sum, and from the last one of these on for any.
const FOURS: usize = 14;
const SIXES: usize = 64;
const WIDE: usize = 22;

/// `a mod d`, for a `d` above 0.
pub fn rem_limb(a: &[u64], d: u64) -> u64 {
    rest_by_limb(a, digits(a, &[d]), d)
}

/// [`rem_limb`] for a quotient of `k` limbs, as [`digits`] says.
#[inline(always)]
fn rest_by_limb(a: &[u64], k: usize, d: u64) -> u64 {
    let n = a.len();
    // (one question for the short ones)
    if n >= FOURS && (n >= WIDE || d <= u64::MAX / 5) {
        return rest_of_many(a, d);
    }
    by_limb(|i| a[i], n, k, d, |_, _| {})
}

/// [`rest_by_limb`] for many limbs. (A function of its own, so that a few take no longer.)
#[inline(never)]
fn rest_of_many(a: &[u64], d: u64) -> u64 {
    match a.len() {
        SIXES.. if d <= u64::MAX / 7 => folded::<6, 2>(a, d),
        _ if d <= u64::MAX / 5 => folded::<4, 2>(a, d),
        _ => folded::<4, 3>(a, d),
    }
}

/// `a mod d`, for a `d` above 0: `N` limbs at a time, from the highest ones on, and above them the `K` limbs that those before have become, are as much
/// modulo `d` as the sum of each times what `β^i` leaves in its place `i`; that's how GMP's `mpn_mod_1s_4p` does it. Only `K` of the products wait for the sum
/// before, where in a division each limb of the quotient waits for what the one above has left. The sum has `K` limbs again where `(N + K − 1)·(d − 1)`
/// is below `β^(K−1)`.
#[inline(always)]
fn folded<const N: usize, const K: usize>(a: &[u64], d: u64) -> u64 {
    let mut left = [0; 7];
    left_by(d, &mut left[..N + K - 1]);
    let sum = |part: &[u64], above: [u64; K]| {
        let mut r = [0; K];
        if let [x, more @ ..] = part {
            r[0] = *x;
            for (x, y) in more.iter().zip(&left) {
                add_to(&mut r, &<[u64; 2]>::from(x.carrying_mul(*y, 0)));
            }
        }
        // (last, as they are known last)
        for (x, y) in above.iter().zip(&left[N - 1..]) {
            add_to(&mut r, &<[u64; 2]>::from(x.carrying_mul(*y, 0)));
        }
        r
    };
    let (parts, highest) = a.as_chunks::<N>();
    let mut r = sum(highest, [0; K]);
    for part in parts.iter().rev() {
        r = sum(part, r);
    }
    by_limb(|i| r[i], K, K, d, |_, _| {})
}

/// `β^i mod d` for each `i` from 1 on.
#[inline(always)]
fn left_by(d: u64, left: &mut [u64]) {
    let s = d.leading_zeros();
    // (`1 mod d`, shifted as `d` is)
    let mut x = u64::from(d > 1) << s;
    let d = d << s;
    let v = reciprocal(d);
    for y in left {
        x = div_2by1(x, 0, d, v).1;
        *y = x >> s;
    }
}

// ----- By two limbs and more -----

/// `high·β + low`
fn two(high: u64, low: u64) -> u128 {
    u128::from(high) << 64 | u128::from(low)
}

/// `⌊(β³ − 1) / d⌋ − β` for a `d` whose top bit is set: the inverse by which [`div_3by2`] divides (Möller and Granlund's Algorithm 6).
fn reciprocal_3by2(d: u128) -> u64 {
    let (d1, d0) = ((d >> 64) as u64, d as u64);
    // the largest `v` for which `(β + v)·d1 + d0` is below `β²`: that less `β² − β` is `p`,
    let mut v = reciprocal(d1);
    let (mut p, over) = d1.wrapping_mul(v).overflowing_add(d0);
    if over {
        v = v.wrapping_sub(1);
        if p >= d1 {
            v = v.wrapping_sub(1);
            p -= d1;
        }
        p = p.wrapping_sub(d1);
    }
    // and the largest one for which `(β + v)·d`, with `v·d0` in it, is below `β³`
    let t = u128::from(v) * u128::from(d0);
    let (p, over) = p.overflowing_add((t >> 64) as u64);
    if over {
        v = v.wrapping_sub(1);
        if two(p, t as u64) >= d {
            v = v.wrapping_sub(1);
        }
    }
    v
}

/// The quotient and the remainder of `u·β + u0` by a `d` whose top bit is set, for a `u` below `d` and the [`reciprocal_3by2`] `v` of `d` (Möller and
/// Granlund's Algorithm 5).
#[inline(always)]
fn div_3by2(u: u128, u0: u64, d: u128, v: u64) -> (u64, u128) {
    let (u2, u1, d1, d0) = ((u >> 64) as u64, u as u64, (d >> 64) as u64, d as u64);
    let (below, q) = u2.carrying_mul(v, u1);
    let q = q.wrapping_add(u2);
    // what the quotient `q + 1` leaves, modulo `β²`
    let r = two(u1.wrapping_sub(q.wrapping_mul(d1)), u0)
        .wrapping_sub(u128::from(q) * u128::from(d0))
        .wrapping_sub(d);
    // it's `q` about half of the time, so that no branch may ask for it, and hardly ever `q + 2`
    let same = (r >> 64) as u64 >= below;
    let r = r.wrapping_add(select_unpredictable(same, d, 0));
    let q = q.wrapping_add(u64::from(!same));
    if r >= d {
        cold_path();
        return (q.wrapping_add(1), r - d);
    }
    (q, r)
}

/// [`by_limb`] by a `d` of two limbs, the highest one not 0.
#[inline(always)]
fn by_two(
    a: impl Fn(usize) -> u64,
    n: usize,
    k: usize,
    d: u128,
    mut put: impl FnMut(usize, u64),
) -> u128 {
    let s = d.leading_zeros();
    let limb = |i| shifted_limb(&a, n, s, i);
    let d = d << s;
    let v = reciprocal_3by2(d);
    let mut r = two(limb(k + 1), limb(k));
    for i in (0..k).rev() {
        let q;
        (q, r) = div_3by2(r, limb(i), d, v);
        put(i, q);
    }
    r >> s
}

// ----- By more limbs -----

/// `r -= a·x + above`, for limbs of one number: what is to be taken from the limb above them. The carries between the products, and then the difference's
/// borrows, go from limb to limb in the processor's flag.
#[inline(always)]
fn turn<const T: usize>(r: &mut [u64; T], a: &[u64; T], x: u64, above: u64) -> u64 {
    let (mut low, mut high) = ([0; T], [0; T]);
    for i in 0..T {
        (low[i], high[i]) = a[i].carrying_mul(x, 0);
    }
    let mut carry;
    (low[0], carry) = low[0].overflowing_add(above);
    for i in 1..T {
        (low[i], carry) = low[i].carrying_add(high[i - 1], carry);
    }
    let mut borrow = false;
    for i in 0..T {
        (r[i], borrow) = r[i].borrowing_sub(low[i], borrow);
    }
    high[T - 1] + u64::from(carry) + u64::from(borrow)
}

/// `r -= a·x`, for an `r` as long as `a`: what is to be taken from the limb above it.
#[inline(always)]
pub(super) fn sub_mul(r: &mut [u64], a: &[u64], x: u64) -> u64 {
    let k = r.len() % 4;
    let ((few, r), (a_few, a)) = (r.split_at_mut(k), a.split_at(k));
    let mut above = match k {
        1 => first::<1>(few, a_few, x),
        2 => first::<2>(few, a_few, x),
        3 => first::<3>(few, a_few, x),
        _ => 0,
    };
    let turns = r.as_chunks_mut::<4>().0.iter_mut();
    for (r, a) in turns.zip(a.as_chunks::<4>().0) {
        above = turn(r, a, x, above);
    }
    above
}

/// [`turn`] for the first `T` limbs of `r` and `a`.
#[inline(always)]
fn first<const T: usize>(r: &mut [u64], a: &[u64], x: u64) -> u64 {
    match (r.first_chunk_mut::<T>(), a.first_chunk::<T>()) {
        (Some(r), Some(a)) => turn(r, a, x, 0),
        _ => 0,
    }
}

/// From this many limbs of the divisor and of the quotient on, half of the divisor's length of the quotient is found at once; for fewer, limb by limb, with a
/// row of products for each.
const HALVES: usize = 48;
const ROWS: usize = 12;

/// A quotient alone of this many limbs or more is found by halves.
const CUTS: usize = 160;

/// Whether a quotient of `k` limbs by a divisor of `n` is found limb by limb.
fn by_rows(n: usize, k: usize) -> bool {
    n < HALVES || k < ROWS
}

/// The schoolbook's division of `u` by a `d` of two limbs or more whose top bit is set, `v` being the [`reciprocal_3by2`] of its two highest limbs, for a
/// `u` whose highest limbs, as many as `d` has, are below `d`: `u` becomes the remainder, as long as `d`, and above it the quotient. Each limb of the
/// quotient, from the highest one down, is that of the three highest limbs left by the two highest of `d`, or one less; it takes the place of the highest
/// limb left, which is gone then.
///
/// With `CUT` only the quotient is asked for, and limb `i` of it is found by the `i + 2` highest limbs of `d` alone (R. Brent and P. Zimmermann, "Modern
/// Computer Arithmetic", 3.4). It may be one more than the right one then, but not where the remainder's highest limb is more than the number of the
/// quotient's limbs.
#[inline(always)]
fn by_digits<const CUT: bool>(u: &mut [u64], d: &[u64], v: u64) {
    let n = d.len();
    let dd = two(d[n - 1], d[n - 2]);
    let mut i = u.len() - n;
    // (the two highest limbs left; those in `u` are gone)
    let mut top = two(u[i + n - 1], u[i + n - 2]);
    while i > 0 {
        let cut = if CUT { n.saturating_sub(i + 1) } else { 0 };
        let low = &d[cut..n - 2];
        i -= 1;
        let w = &mut u[i + cut..=i + n];
        let u0 = w[low.len()];
        let (mut digit, over);
        if top < dd {
            (digit, top) = div_3by2(top, u0, dd, v);
            over = false;
        } else {
            cold_path();
            if CUT && cmp_mag(&w[1..=low.len()], low) != Ord::Less {
                // what's left is so close to `d` that all other limbs are the largest ones
                u[n..=i + n].fill(u64::MAX);
                u[n - 1] = 0;
                return;
            }
            digit = u64::MAX;
            (top, over) = dd.overflowing_add(u0.into());
        }
        let rest = &mut w[..low.len()];
        let below;
        (top, below) = top.overflowing_sub(sub_mul(rest, low, digit).into());
        if below && !over {
            cold_path();
            digit -= 1;
            let carry = add_to(rest, low);
            top = top.wrapping_add(dd).wrapping_add(carry.into());
        }
        w[low.len() + 2] = digit;
    }
    (u[n - 2], u[n - 1]) = (top as u64, (top >> 64) as u64);
}

/// [`by_digits`], where the compiler knows the length of a short divisor: that takes a quarter less of the time.
fn by_school(u: &mut [u64], d: &[u64], v: u64) {
    match *d {
        [a, b, c] => by_digits::<false>(u, &[a, b, c], v),
        [a, b, c, e] => by_digits::<false>(u, &[a, b, c, e], v),
        [a, b, c, e, f] => by_digits::<false>(u, &[a, b, c, e, f], v),
        [a, b, c, e, f, g] => by_digits::<false>(u, &[a, b, c, e, f, g], v),
        _ => by_digits::<false>(u, d, v),
    }
}

/// [`by_digits`] for numbers of any length, with [`scratch`] `t`: of a long quotient by a long divisor, as many limbs at once as half of the divisor has
/// (C. Burnikel and J. Ziegler, "Fast Recursive Division", MPI-I-98-1-022, 1998; "Divide and Conquer Division" in GMP's manual). (Inlined into its callers,
/// as it was before it asked for the inverse.)
#[inline(always)]
fn divide_by(u: &mut [u64], d: &[u64], v: u64, t: &mut [u64]) {
    let (n, k) = (d.len(), u.len() - d.len());
    if by_rows(n, k) {
        return by_school(u, d, v);
    }
    if takes_inverse::<false>(n, k) {
        return by_inverse::<false>(u, d);
    }
    let half = n.div_ceil(2);
    let mut i = k;
    while i > 0 {
        let b = if i % half == 0 { half } else { i % half };
        i -= b;
        by_top(&mut u[i..i + n + b], d, v, t);
    }
}

/// [`divide_by`] for a quotient of fewer limbs than `d` has: that of the highest limbs by those of `d`, of which it takes one more than the quotient has, or
/// one less than that. The other limbs of `d` need one product.
fn by_top(u: &mut [u64], d: &[u64], v: u64, t: &mut [u64]) {
    let (n, k) = (d.len(), u.len() - d.len());
    if by_rows(n, k) {
        return by_school(u, d, v);
    }
    let (low, high) = d.split_at(n - k - 1);
    let over = by_equal_top(&mut u[low.len()..], high, v, t);
    let (rest, q) = u.split_at_mut(n);
    let t = &mut t[..n - 1];
    match k >= low.len() {
        true => mul::product_into(t, q, low),
        false => mul::product_into(t, low, q),
    }
    if sub_from(rest, t) && !over {
        cold_path();
        add_to(rest, d);
        sub_from(q, &[1]);
    }
}

/// [`divide_by`] for a `u` whose highest limbs may be `d` itself: then all limbs of the quotient are the largest ones, and what they leave is `d` and the
/// limbs below, which may be more than `d` has room for. Whether it's more.
fn by_equal_top(u: &mut [u64], d: &[u64], v: u64, t: &mut [u64]) -> bool {
    let (n, k) = (d.len(), u.len() - d.len());
    if cmp_mag(&u[k..], d) == Ord::Less {
        divide_by(u, d, v, t);
        return false;
    }
    cold_path();
    u[k..n].fill(0);
    u[n..].fill(u64::MAX);
    add_to(&mut u[..n], d)
}

/// The quotient alone, as [`by_digits`] with `CUT` finds it, for numbers of any length: first the limbs for which all of `d` counts, and then half of those
/// that are left, by as many limbs of `d` and one more, for as long as they are many.
#[inline(always)]
fn quotient_by(u: &mut [u64], d: &[u64], v: u64, t: &mut [u64]) {
    let n = d.len();
    let mut i = u.len() - n;
    if takes_inverse::<true>(n, i) {
        return by_inverse::<true>(u, d);
    }
    if i >= n {
        i = n - 1;
        divide_by(&mut u[i..], d, v, t);
    }
    while i >= CUTS {
        let cut = n - (i + 1);
        let (u, d) = (&mut u[..i + n], &d[cut..]);
        if cmp_mag(&u[i + cut..], d) != Ord::Less {
            cold_path();
            u[n..].fill(u64::MAX);
            u[n - 1] = 0;
            return;
        }
        i -= i / 2;
        divide_by(&mut u[i + cut..], d, v, t);
    }
    by_digits::<true>(&mut u[..i + n], d, v);
}

// ----- By an inverse -----

/// The inverse of a number of fewer limbs than this is found by a division.
const NEWTON: usize = 1800;

/// Where a quotient takes the divisor's inverse, as measured: from so many limbs of the divisor on ([`INVERSE`]), and from so many of the quotient, and
/// half as many as the divisor has, for a quotient and its remainder ([`LONG`]) and for a quotient alone, which needs fewer products otherwise
/// ([`ALONE`]): from the first many limbs of the divisor on from the second many of the quotient, and below that from the third.
const INVERSE: usize = 300;
const LONG: [usize; 3] = [2000, 3500, 5000];
const ALONE: [usize; 3] = [3000, 5000, 6000];

/// Whether a quotient of `k` limbs by a divisor of `n` takes the divisor's inverse; `CUT` for a quotient alone.
fn takes_inverse<const CUT: bool>(n: usize, k: usize) -> bool {
    let [longer, early, late] = if CUT { ALONE } else { LONG };
    let least = if n >= longer { early } else { late };
    n >= INVERSE && k >= least.max(n.div_ceil(2))
}

/// The remainder of `u` by `d`, as long as `d`, for a quotient `q` that may be off by a few units, which it puts right. A product modulo `β^m − 1` says what `u`
/// and `q·d` are apart but for a multiple of that number; as they are few times `d` apart, the lowest limb says which.
fn put_right(q: &mut [u64], u: &[u64], d: &[u64]) -> Vec<u64> {
    let m = fft::length(d.len());
    let mut r = vec![0; m];
    fft::fold(&mut r, u);
    let mut p = vec![0; m + fft::wrapped_room(m, true)];
    let (p, room) = p.split_at_mut(m);
    fft::wrapped(p, q, Some(d), room);
    if sub_from(&mut r, p) {
        sub_from(&mut r, &[1]);
    }
    let lowest = u[0].wrapping_sub(q[0].wrapping_mul(d[0]));
    // `r + times·(β^m − 1)`: `r`, and `above` times `β^m`
    let times = r[0].wrapping_sub(lowest) as i64;
    let by = [times.unsigned_abs()];
    let mut above = match times < 0 {
        true => times + i64::from(add_to(&mut r, &by)),
        false => times - i64::from(sub_from(&mut r, &by)),
    };
    while above < 0 {
        above += i64::from(add_to(&mut r, d));
        sub_from(q, &[1]);
    }
    while above > 0 || cmp_mag(norm(&r), d) != Ord::Less {
        above -= i64::from(sub_from(&mut r, d));
        add_to(q, &[1]);
    }
    r.truncate(d.len());
    r
}

/// The inverse of `d`, whose top bit is set, in as many limbs: an `x` for which `(β^n + x)·d` is below `β^(2n)`, and `(β^n + x + 2)·d` above it. From that of the
/// higher half of the limbs, put right for all of them, a step of Newton's iteration makes the lower half of its limbs (R. Brent and P. Zimmermann, "Modern
/// Computer Arithmetic", 3.4.1).
fn invert(d: &[u64]) -> Vec<u64> {
    let n = d.len();
    // `β^(n+h) − 1 − d·β^h`
    let all_but = |h: usize| {
        let mut u = vec![u64::MAX; h];
        u.extend(d.iter().map(|x| !x));
        u
    };
    if n < NEWTON {
        let mut u = all_but(n);
        divide(&mut u, d, &mut vec![0; scratch(n, n)]);
        return u.split_off(n);
    }
    let l = (n - 1) / 2;
    let h = n - l;
    let mut high = invert(&d[l..]);
    let rest = put_right(&mut high, &all_but(h), d).split_off(l);
    let mut t = vec![0; 2 * h];
    mul::product_into(&mut t, &rest, &high);
    add_to(&mut t[h..], &rest);
    let mut x = t.split_off(2 * h - l);
    x.extend(high);
    x
}

/// [`divide_by`] for very long numbers, and with `CUT` [`quotient_by`]: as many limbs of the quotient at once as the divisor's inverse has, by two products
/// each time ("Block-Wise Barrett Division" in GMP's manual). (Out of line, so that Burnikel and Ziegler's way, which calls it, keeps its own code.)
#[inline(never)]
fn by_inverse<const CUT: bool>(u: &mut [u64], d: &[u64]) {
    let n = d.len();
    let mut i = u.len() - n;
    // (half as many as the divisor has, so that all are about as many; as many for a long quotient)
    let most = if i >= 2 * n { n } else { n.div_ceil(2) };
    let l = i.div_ceil(i.div_ceil(most));
    let x = invert(&d[n - l..]);
    while i > 0 {
        let cut = if CUT { n.saturating_sub(i + 1) } else { 0 };
        let (u, d) = (&mut u[cut..i + n], &d[cut..]);
        if CUT && cmp_mag(&u[i..], d) != Ord::Less {
            cold_path();
            let n = d.len();
            u[n..].fill(u64::MAX);
            u[n - 1] = 0;
            return;
        }
        let k = if i % l == 0 { l } else { i % l };
        i -= k;
        by_block(&mut u[i..], d, &x[l - k..]);
    }
}

/// [`by_inverse`] for a quotient of as many limbs as `x` has, the inverse of as many of the highest limbs of `d`.
fn by_block(u: &mut [u64], d: &[u64], x: &[u64]) {
    let (n, k) = (d.len(), x.len());
    let mut t = vec![0; 2 * k];
    mul::product_into(&mut t, &u[n..], x);
    let mut q = t.split_off(k);
    add_to(&mut q, &u[n..]);
    let r = put_right(&mut q, u, d);
    let (rest, quotient) = u.split_at_mut(n);
    rest.copy_from_slice(&r);
    quotient.copy_from_slice(&q);
}

/// How much room [`divide`] needs for a divisor of `n` limbs and a quotient of `k`.
pub(super) fn scratch(n: usize, k: usize) -> usize {
    if by_rows(n, k) { 0 } else { n }
}

/// Divides `u` by a `d` whose top bit is set, and which is no longer: `u` becomes the remainder, as long as `d`, and above it the quotient, as long as
/// what's left. Whether the quotient has a 1 above that. `t` is room as [`scratch`] says.
pub(super) fn divide(u: &mut [u64], d: &[u64], t: &mut [u64]) -> bool {
    let (n, k) = (d.len(), u.len() - d.len());
    let above = cmp_mag(&u[k..], d) != Ord::Less;
    if above {
        sub_from(&mut u[k..], d);
    }
    if let [d] = *d {
        let r = div_limb(u, d);
        u.copy_within(..k, 1);
        u[0] = r;
    } else {
        divide_by(u, d, reciprocal_3by2(two(d[n - 1], d[n - 2])), t);
    }
    above
}

/// The limbs from the `p`-th one on of `a·2^s`, for an `s` below 64: `r` has room for as many as `a` has there, or for one more.
#[inline(always)]
fn shifted(r: &mut [u64], a: &[u64], p: usize, s: u32) {
    let (low, high) = a.split_at(p);
    let mut below = low.last().copied().unwrap_or(0);
    let (r, above) = r.split_at_mut(high.len());
    for (r, &x) in r.iter_mut().zip(high) {
        *r = x << s | below >> 1 >> (63 - s);
        below = x;
    }
    if let [above] = above {
        *above = below >> 1 >> (63 - s);
    }
}

/// [`shifted`] for a divisor, whose own limbs they are for an `s` of 0.
#[inline(always)]
fn divisor<'a>(r: &'a mut [u64], b: &'a [u64], p: usize, s: u32) -> &'a [u64] {
    if s == 0 {
        return &b[p..];
    }
    shifted(r, b, p, s);
    r
}

/// `f` of room for `n` limbs, all 0: on the stack for a few.
#[inline(always)]
pub fn in_room<T>(n: usize, f: impl FnOnce(&mut [u64]) -> T) -> T {
    let (mut few, mut more, mut many);
    let room: &mut [u64] = match n {
        0..=24 => {
            few = [0; 24];
            &mut few[..n]
        }
        25..=128 => {
            more = [0; 128];
            &mut more[..n]
        }
        _ => {
            many = vec![0; n];
            &mut many
        }
    };
    f(room)
}

/// The quotient of `a` by `b`, or one more, into `q`, as long as [`digits`] says: from the highest limbs alone, of `b` as many as the quotient has and one
/// more ("Small Quotient Division" in GMP's manual). Whether it's sure to be the quotient.
fn estimate(q: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let k = q.len();
    let m = b.len().min(k + 1);
    // (where the compiler knows the lengths, the shortest ones take half of the time)
    match (k, m) {
        (1, 2) => by_highest(q, a, b, &mut [0; 2], &mut [0; 3], &mut []),
        (2, 3) => by_highest(q, a, b, &mut [0; 3], &mut [0; 5], &mut []),
        (3, 4) => by_highest(q, a, b, &mut [0; 4], &mut [0; 7], &mut []),
        (4, 5) => by_highest(q, a, b, &mut [0; 5], &mut [0; 9], &mut []),
        (_, 3) => in_room(3 + k, |u| by_highest(q, a, b, &mut [0; 3], u, &mut [])),
        (_, 4) => in_room(4 + k, |u| by_highest(q, a, b, &mut [0; 4], u, &mut [])),
        (_, 5) => in_room(5 + k, |u| by_highest(q, a, b, &mut [0; 5], u, &mut [])),
        (_, 6) => in_room(6 + k, |u| by_highest(q, a, b, &mut [0; 6], u, &mut [])),
        _ => in_room(2 * m + k + scratch(m, k), |room| {
            let (d, room) = room.split_at_mut(m);
            let (u, t) = room.split_at_mut(m + k);
            by_highest(q, a, b, d, u, t)
        }),
    }
}

/// [`estimate`], with room `d` for the limbs of `b` that it takes, `u` for as many and those of the quotient, and [`scratch`] `t`.
#[inline(always)]
fn by_highest(
    q: &mut [u64],
    a: &[u64],
    b: &[u64],
    d: &mut [u64],
    u: &mut [u64],
    t: &mut [u64],
) -> bool {
    let (n, m) = (b.len(), d.len());
    let s = b[n - 1].leading_zeros();
    let d = divisor(d, b, n - m, s);
    shifted(u, a, n - m, s);
    let v = reciprocal_3by2(two(d[m - 1], d[m - 2]));
    quotient_by(u, d, v, t);
    q.copy_from_slice(&u[m..]);
    u[m - 1] > q.len() as u64
}

/// `r = a − b·q`, for a `q` that's the quotient of `a` by `b` or one more, and puts `q` right. As many of the lowest limbs as `b` has and one more say it: by
/// a row for each of the quotient's, or by one product.
fn leave(r: &mut [u64], a: &[u64], b: &[u64], q: &mut [u64]) {
    let (n, k) = (b.len(), q.len());
    r.copy_from_slice(&a[..n]);
    let mut above = a.get(n).copied().unwrap_or(0);
    if k < ROWS {
        for (i, &x) in q.iter().enumerate().take(n + 1) {
            let (low, high) = b.split_at(n - i);
            above = above.wrapping_sub(sub_mul(&mut r[i..], low, x));
            if let [y, ..] = high {
                above = above.wrapping_sub(x.wrapping_mul(*y));
            }
        }
    } else {
        in_room(n + k, |t| {
            match k >= n {
                true => mul::product_into(t, q, b),
                false => mul::product_into(t, b, q),
            }
            let borrow = sub_from(r, &t[..n]);
            above = above.wrapping_sub(t[n]).wrapping_sub(borrow.into());
        })
    }
    if above != 0 {
        cold_path();
        add_to(r, b);
        sub_from(q, &[1]);
    }
}

/// Whether a remainder by a divisor of `n` limbs is what a quotient of `k` leaves that's found from the highest limbs: then neither number is shifted.
fn is_short(n: usize, k: usize) -> bool {
    k.saturating_mul(k) < 2 * n
}

/// The quotient of `a` by a `b` of two limbs or more into `q`, as long as [`digits`] says, and the remainder into `r`, as long as `b`.
fn both(q: &mut [u64], r: &mut [u64], a: &[u64], b: &[u64]) {
    let (n, k) = (b.len(), q.len());
    if is_short(n, k) {
        estimate(q, a, b);
        return leave(r, a, b, q);
    }
    in_room(2 * n + k + scratch(n, k), |room| {
        let (d, room) = room.split_at_mut(n);
        let (u, t) = room.split_at_mut(n + k);
        let s = b[n - 1].leading_zeros();
        let d = divisor(d, b, 0, s);
        shifted(u, a, 0, s);
        divide(u, d, t);
        q.copy_from_slice(&u[n..]);
        shr_into(r, &u[..n], s);
    })
}

// ----- Exact quotients -----

/// `1/d` modulo `β`, for an odd `d`.
fn odd_inverse(d: u64) -> u64 {
    // where `x·d` is `1 - y`, `x·(1 + y)·d` is `1 - y²`; of `d` itself `y` is a multiple of 8, so after five times it's 0
    let (mut x, mut y) = (d, 1u64.wrapping_sub(d.wrapping_mul(d)));
    for _ in 0..5 {
        x = x.wrapping_mul(y.wrapping_add(1));
        y = y.wrapping_mul(y);
    }
    x
}

/// `q = q/d` modulo `β^k`, for the `k` limbs of `q` and an odd `d`: each limb from the lowest one of what's left, and a row of products taken from the others
/// (T. Jebelean, "An algorithm for exact division", 1993; "Exact Division" in GMP's manual).
pub(super) fn from_below(q: &mut [u64], d: &[u64]) {
    let k = q.len();
    let v = odd_inverse(d[0]);
    let mut borrow = false;
    for i in 0..k {
        let x = q[i].wrapping_mul(v);
        let end = k.min(i + d.len());
        let above = sub_mul(&mut q[i..end], &d[..end - i], x);
        // (the limb above that is the highest one of the next row)
        if let Some(y) = q.get_mut(end) {
            (*y, borrow) = y.borrowing_sub(above, borrow);
        }
        q[i] = x;
    }
}

/// [`from_below`] by one limb, for the `k` limbs `a`: two at a time first where `pairs` says so. Each goes to `put`. What's given back is what the
/// quotient, times `d`, has above those limbs.
#[inline(always)]
pub(super) fn from_below_by_limb(
    k: usize,
    a: impl Fn(usize) -> u64,
    d: u64,
    mut put: impl FnMut(usize, u64),
    pairs: bool,
) -> u64 {
    let v = odd_inverse(d);
    // what the quotient so far, times `d`, has above the limbs that it's the quotient of
    let mut above = 0;
    let mut i = 0;
    if pairs {
        // `1/d` modulo `β²`
        let v = u128::from(v);
        let v = v.wrapping_mul(2u128.wrapping_sub(v.wrapping_mul(d.into())));
        while i + 2 <= k {
            let (a0, a1) = (a(i), a(i + 1));
            // (the first of the products doesn't wait for the limbs before)
            let x = two(a1, a0)
                .wrapping_mul(v)
                .wrapping_sub(v.wrapping_mul(above.into()));
            let high = (x >> 64) as u64;
            let (low, up) = high.carrying_mul(d, 0);
            above = up + u64::from(low > a1);
            put(i, x as u64);
            put(i + 1, high);
            i += 2;
        }
    }
    while i < k {
        let a = a(i);
        let x = a.wrapping_sub(above).wrapping_mul(v);
        let (low, up) = x.carrying_mul(d, 0);
        above = up + u64::from(low > a);
        put(i, x);
        i += 1;
    }
    above
}

/// `-a/β^n` modulo an odd `d`, for the `n` limbs of `a`: so it has the divisors in common with `d` that `a` has, and is 0 where `d` divides `a` ("Exact
/// Remainder" in GMP's manual). For few limbs that's done before [`rem_limb`] has its inverse.
pub(super) fn exact_rem_limb(a: &[u64], d: u64) -> u64 {
    from_below_by_limb(a.len(), |i| a[i], d, |_, _| {}, false)
}

/// How many of the `k` limbs of an exact quotient by a divisor of `n` are found from below. The others are found from the highest limbs: the first ones from
/// each end take the fewest products, which for few limbs isn't worth the time that it takes to begin again, and for very many those from above are found by
/// halves.
fn below(n: usize, k: usize) -> usize {
    let m = n.min(k);
    match k < 32 || m * m < 4 * k + 100 {
        true => k,
        false => (k / 2 + 1).min(48),
    }
}

/// `a / b` for an `a` that is a multiple of a `b` above 0, into `q` (at least [`div_room`] limbs, all 0): the result's length. Its lower limbs are found from
/// below and the higher ones from above (W. Krandick and T. Jebelean, "Bidirectional exact integer division", 1996). For any other `a` it's some number, as
/// GMP's is.
pub fn exact_mag_into(a: &[u64], b: &[u64], q: &mut [u64]) -> usize {
    let k = digits(a, b);
    let q = &mut q[..k];
    if k == 0 {
        return 0;
    }
    // both without the zeros below `b`, which are below `a`, too
    let zeros = b.iter().take_while(|&&x| x == 0).count();
    let (a, b) = (&a[zeros..], &b[zeros..]);
    let s = b[0].trailing_zeros();
    let limb = |x: &[u64], i: usize| {
        let above = x.get(i + 1).copied().unwrap_or(0);
        x[i] >> s | above << 1 << (63 - s)
    };
    if let [d] = *b {
        from_below_by_limb(k, |i| limb(a, i), d >> s, |i, x| q[i] = x, k >= 4);
        return norm(q).len();
    }
    let h = below(b.len(), k);
    let low = &mut q[..h];
    in_room(b.len().min(h), |d| {
        for (i, d) in d.iter_mut().enumerate() {
            *d = limb(b, i);
        }
        for (i, q) in low.iter_mut().enumerate() {
            *q = limb(a, i);
        }
        from_below(low, d);
    });
    if h < k {
        // the highest limb of these is the lowest one of the others, too, and says whether they are one too many
        let last = q[h - 1];
        let q = &mut q[h - 1..];
        estimate(q, &a[h - 1..], b);
        if q[0] != last {
            cold_path();
            sub_from(q, &[1]);
        }
    }
    norm(q).len()
}

/// The quotient and the remainder of `a` by a `b` above 0.
pub fn divrem_mag(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let (mut q, mut r) = (vec![0; div_room(a, b)], vec![0; a.len().min(b.len())]);
    let (n, m) = divrem_mag_into(a, b, &mut q, &mut r);
    q.truncate(n);
    r.truncate(m);
    (q, r)
}

/// The most limbs that `a / b` can have.
pub fn div_room(a: &[u64], b: &[u64]) -> usize {
    (a.len() + 1).saturating_sub(b.len())
}

/// How many limbs the quotient of `a` by `b` has, or that and a 0 above them.
fn digits(a: &[u64], b: &[u64]) -> usize {
    match (a.last(), b.last()) {
        (Some(x), Some(y)) if a.len() >= b.len() => a.len() - b.len() + usize::from(x >= y),
        _ => 0,
    }
}

/// `a / b` into `q` (at least [`div_room`] limbs, all 0): the result's length. For a `b` without limbs it's 0, as in Lean.
#[inline(never)]
pub fn div_mag_into(a: &[u64], b: &[u64], q: &mut [u64]) -> usize {
    if let Some(k) = log2_exact(b) {
        return shr_mag_into(a, k, q);
    }
    let (n, k) = (a.len(), digits(a, b));
    let q = &mut q[..k];
    match *b {
        _ if k == 0 => return 0,
        [d] => {
            by_limb(|i| a[i], n, k, d, |i, x| q[i] = x);
        }
        [d0, d1] => {
            by_two(|i| a[i], n, k, two(d1, d0), |i, x| q[i] = x);
        }
        _ => {
            if !estimate(q, a, b) {
                cold_path();
                in_room(b.len(), |r| leave(r, a, b, q));
            }
        }
    }
    norm(q).len()
}

/// `a % b` for a `b` above 0 into `r` (at least as long as the shorter one of them, all 0): the result's length.
#[inline(never)]
pub fn rem_mag_into(a: &[u64], b: &[u64], r: &mut [u64]) -> usize {
    if let Some(k) = log2_exact(b) {
        return low_mag_into(a, k, r);
    }
    let (n, k) = (a.len(), digits(a, b));
    if k == 0 {
        r[..n].copy_from_slice(a);
        return n;
    }
    let r = &mut r[..b.len()];
    match *b {
        [d] => r[0] = rest_by_limb(a, k, d),
        [d0, d1] => {
            let rest = by_two(|i| a[i], n, k, two(d1, d0), |_, _| {});
            (r[0], r[1]) = (rest as u64, (rest >> 64) as u64);
        }
        _ => in_room(k, |q| both(q, r, a, b)),
    }
    norm(r).len()
}

/// [`div_mag_into`] and [`rem_mag_into`] at once: the lengths of both.
pub fn divrem_mag_into(a: &[u64], b: &[u64], q: &mut [u64], r: &mut [u64]) -> (usize, usize) {
    if let Some(k) = log2_exact(b) {
        return (shr_mag_into(a, k, q), low_mag_into(a, k, r));
    }
    let (n, k) = (a.len(), digits(a, b));
    if k == 0 {
        r[..n].copy_from_slice(a);
        return (0, n);
    }
    let (q, r) = (&mut q[..k], &mut r[..b.len()]);
    match *b {
        [d] => r[0] = by_limb(|i| a[i], n, k, d, |i, x| q[i] = x),
        [d0, d1] => {
            let rest = by_two(|i| a[i], n, k, two(d1, d0), |i, x| q[i] = x);
            (r[0], r[1]) = (rest as u64, (rest >> 64) as u64);
        }
        _ => both(q, r, a, b),
    }
    (norm(q).len(), norm(r).len())
}

#[cfg(test)]
mod tests {
    use super::super::{add_mag, mul_mag, sub_mag};
    use super::*;
    use crate::random::Random;

    /// A magnitude of exactly `len` limbs (top limb nonzero), random or with runs of
    /// all-ones and zero limbs, which reach the corner cases of the quotient estimates.
    fn some_mag(r: &mut Random, len: usize) -> Vec<u64> {
        let style = r.bits() % 4;
        let mut v: Vec<u64> = (0..len)
            .map(|_| match (style, r.bits() % 8) {
                (0, _) => r.bits(),
                (1, 0..=5) => u64::MAX,
                (2, 0..=3) => 0,
                (_, 0) => 0,
                (_, 1) => u64::MAX,
                (_, 2) => 1u64 << (r.bits() % 64),
                _ => r.bits(),
            })
            .collect();
        if len > 0 {
            // a top limb with any number of leading zeros
            let top = r.bits() >> (r.bits() % 64);
            v[len - 1] = top.max(1);
        }
        v
    }

    /// Three functions of `a` and `b`: the quotient alone, the remainder alone and both are the same numbers, and those that make `a`.
    fn check(a: &[u64], b: &[u64]) {
        let what = || format!("{} by {} limbs", a.len(), b.len());
        let (q, r) = divrem_mag(a, b);
        assert_eq!(cmp_mag(&r, b), Ord::Less, "{}", what());
        assert!(add_mag(&mul_mag(&q, b), &r) == a, "{}", what());
        let mut alone = vec![0; div_room(a, b)];
        let n = div_mag_into(a, b, &mut alone);
        assert!(alone[..n] == q, "{}: the quotient", what());
        let mut alone = vec![0; a.len().min(b.len())];
        let n = rem_mag_into(a, b, &mut alone);
        assert!(alone[..n] == r, "{}: the remainder", what());
    }

    /// spec 010 FR2: `a = q·b + r` with `r < b` for numbers of every length to 40 limbs, quotients and divisors of every length to 20 that is.
    #[test]
    fn divrem_identity() {
        let mut rng = Random::new(0x9e3779b97f4a7c15);
        for _ in 0..40 {
            for n in 1..=20 {
                for k in 0..=20 {
                    let (a, b) = (some_mag(&mut rng, n + k), some_mag(&mut rng, n));
                    check(&a, &b);
                }
            }
        }
    }

    /// spec 010 FR2, spec 014 FR92: the quotient and the remainder by one limb are those of the compiler's 128-bit division, a limb after the other: for
    /// numbers of no limb up to some more than from how many on six are taken at once, and divisors with any number of zeros above, powers of two and
    /// numbers beside them, the largest ones, and the largest ones that four or six limbs at once are for.
    #[test]
    fn remainders_by_a_limb() {
        let mut rng = Random::new(0x3f84d5b5b5470917);
        for i in 0..60_000 {
            let n = match i % 4 {
                0 => rng.below(SIXES + 20),
                1 => rng.below(WIDE + 6),
                _ => rng.below(PAIRS + 6),
            };
            let mut a = some_mag(&mut rng, n);
            if i % 7 == 0 {
                a.fill(u64::MAX);
            }
            let d = match rng.below(7) {
                0 => u64::MAX - rng.below(3),
                1 => 1 << rng.below(64),
                2 => (1 << rng.below(64)) + 1,
                3 => u64::MAX >> rng.below(64),
                4 => u64::MAX / 5 + 2 - rng.below(4),
                5 => u64::MAX / 7 + 2 - rng.below(4),
                _ => (rng.bits() >> rng.below(64)).max(1),
            };
            let (mut q, mut rest) = (a.clone(), 0);
            for x in q.iter_mut().rev() {
                let two = u128::from(rest) << 64 | u128::from(*x);
                *x = (two / u128::from(d)) as u64;
                rest = (two % u128::from(d)) as u64;
            }
            let mut by_limb = a.clone();
            assert_eq!(div_limb(&mut by_limb, d), rest, "{a:x?} by {d:x}");
            assert_eq!(by_limb, q, "{a:x?} by {d:x}");
            assert_eq!(rem_limb(&a, d), rest, "{a:x?} by {d:x}");
        }
    }

    /// spec 010 FR2: the quotient of a multiple is the number that it's a multiple by, for quotients and divisors of every length to 20 and some to 150, in
    /// both of which any of the lowest limbs may be 0; for those of a quotient that has only zeros there, the highest limbs alone say one too many.
    #[test]
    fn exact_quotients() {
        let mut rng = Random::new(0x452821e638d01377);
        for case in 0..60_000 {
            let length = |rng: &mut Random| match rng.below(12) {
                0 => rng.below(150) + 1,
                _ => rng.below(20) + 1,
            };
            let (n, k) = (length(&mut rng), length(&mut rng));
            let (mut b, mut q) = (some_mag(&mut rng, n), some_mag(&mut rng, k));
            for (x, some) in [(&mut b, case % 3 == 0), (&mut q, case % 4 == 0)] {
                if some {
                    let zeros = rng.below(x.len());
                    x[..zeros].fill(0);
                    x[zeros] = (x[zeros] | 1) << rng.below(64) | u64::from(case % 8 == 0);
                }
            }
            let (b, q) = (norm(&b), norm(&q));
            let a = mul_mag(q, b);
            let mut r = vec![0; div_room(&a, b)];
            let m = exact_mag_into(&a, b, &mut r);
            assert!(r[..m] == *q, "{} by {} limbs", a.len(), b.len());
        }
    }

    /// spec 010 FR2: at and around the lengths where another way begins, and at some beyond, for each length of the quotient and of the divisor.
    #[test]
    fn long_quotients_and_long_divisors() {
        let mut rng = Random::new(0x243f6a8885a308d3);
        let h = HALVES;
        let mut lengths = vec![2, 3, 5, 9, 30, 150, 301];
        lengths.extend([
            h - 1,
            h,
            h + 1,
            2 * h - 1,
            2 * h,
            2 * h + 1,
            4 * h,
            4 * h + 1,
        ]);
        for &n in &lengths {
            for &k in &lengths {
                for _ in 0..6 {
                    let (a, b) = (some_mag(&mut rng, n + k), some_mag(&mut rng, n));
                    check(&a, &b);
                }
            }
        }
    }

    /// spec 010 FR2: quotients and remainders of very long numbers by the divisor's inverse ([`by_inverse`]), at and beside the lengths where it's
    /// taken, with an inverse found by a division and by one or two steps of Newton's ([`NEWTON`]): of random numbers, and of numbers beside multiples
    /// whose quotient is all ones or one less, by divisors of all ones and by the least divisors with all ones below their top bit, where the first
    /// estimates are too large.
    #[test]
    fn very_long_quotients() {
        let mut rng = Random::new(0x452821e638d01377);
        let lengths = [
            (INVERSE, LONG[2]),
            (INVERSE - 1, ALONE[2] + 1),
            (LONG[0], LONG[1]),
            (LONG[0] - 1, LONG[1] + 2),
            (ALONE[0] + 3, ALONE[1] + 5),
            (NEWTON + 1, 2 * NEWTON + 3),
            (NEWTON + 700, 2 * NEWTON + 1400),
            (2 * NEWTON + 100, 4 * NEWTON + 200),
        ];
        for &(n, k) in &lengths {
            let (a, b) = (some_mag(&mut rng, n + k), some_mag(&mut rng, n));
            check(&a, &b);
            // (the last one: the least top limb, and all ones below it, where estimates by the highest limbs alone are off the most)
            let least = [vec![u64::MAX; n - 1], vec![1 << 63]].concat();
            let ones = vec![u64::MAX; k];
            for b in [vec![u64::MAX; n], some_mag(&mut rng, n), least] {
                for q in [&ones[..], &sub_mag(&ones, &[1])] {
                    let product = mul_mag(q, &b);
                    let less = sub_mag(&b, &[1]);
                    check(&product, &b);
                    check(&add_mag(&product, &less), &b);
                }
            }
        }
    }

    /// spec 010 FR2: a quotient alone by the inverse ([`by_inverse`] with `CUT`) is the quotient or one more, and the quotient where the limb above
    /// what it leaves is more than the quotient has limbs: for short numbers too, which take more than one block, of quotients that are all ones but
    /// for a few limbs, and divisors with all ones below their top limbs, where the highest limbs alone are the furthest off.
    #[test]
    fn quotients_alone_by_the_inverse() {
        let mut rng = Random::new(0xa4093822299f31d0);
        for case in 0..20_000 {
            let n = 4 + rng.below(40usize);
            let i = 2 + rng.below(n + 8);
            let mut d = some_mag(&mut rng, n);
            if case % 2 == 0 {
                d[..n - 1].fill(u64::MAX);
                d[..rng.below(n)].fill(rng.bits());
            }
            d[n - 1] |= 1 << 63;
            let mut q = vec![u64::MAX; i];
            for _ in 0..rng.below(3usize) {
                let at = rng.below(i);
                q[at] = rng.bits() >> rng.below(64u32);
            }
            let r = match rng.below(4usize) {
                0 => vec![],
                1 => sub_mag(&d, &[1]),
                2 => sub_mag(&d, &[1 + rng.below(1000u64)]),
                _ => norm(&some_mag(&mut rng, n - 1)).to_vec(),
            };
            let u = add_mag(&mul_mag(norm(&q), &d), &r);
            let mut w = [u.clone(), vec![0; n + i - u.len()]].concat();
            by_inverse::<true>(&mut w, &d);
            let (right, _) = divrem_mag(&u, &d);
            let found = norm(&w[n..]).to_vec();
            let more = add_mag(&right, &[1]);
            assert!(found == right || found == more, "{case}: {n} by {i}");
            if w[n - 1] > i as u64 {
                assert!(found == right, "{case}: {n} by {i}, said to be sure");
            }
        }
    }

    /// spec 010 FR2: [`put_right`] where what a quotient leaves is several times `β^m − 1`, the number that its product is taken modulo, so that the
    /// residue is 0 or all ones, which stands for 0 too, or a few units more: by a `d` of `2·(β^m − 1)/3` (all limbs `0xAA…`) as long as that product, of a
    /// short and a long one, with every quotient that's off by eight units at most.
    #[test]
    fn put_right_beside_multiples_of_the_modulus() {
        let lengths = [64, (320..4000).find(|&n| fft::length(n) == n).unwrap()];
        for n in lengths {
            assert_eq!(fft::length(n), n);
            let d = vec![0xAAAA_AAAA_AAAA_AAAA; n];
            let three = mul_mag(&d, &[3]);
            for left in [vec![], vec![1], vec![2], sub_mag(&d, &[1])] {
                let u = add_mag(&three, &left);
                for x in 0..=11 {
                    let mut q = vec![x];
                    let r = put_right(&mut q, &u, &d);
                    assert_eq!(q, [3], "{n} limbs, {x}");
                    assert!(norm(&r) == norm(&left), "{n} limbs, {x}");
                }
            }
        }
    }

    /// spec 010 FR2: numbers made as `q·b + r` for the remainders 0, 1, `b - 1` and any other, and for quotients and divisors of all ones, powers of `β` and
    /// numbers beside them: the estimates of a quotient's limbs are too large there, or the largest ones.
    #[test]
    fn numbers_beside_multiples() {
        let mut rng = Random::new(0x13198a2e03707344);
        let ones = |n: usize| vec![u64::MAX; n];
        let power = |n: usize| [vec![0; n - 1], vec![1]].concat();
        let mut lengths = vec![1, 2, 3, 4, 5, 6, 7, 8, 13, 100, 257];
        lengths.extend([HALVES - 1, HALVES, HALVES + 1, 2 * HALVES + 1]);
        lengths.extend([CUTS, 2 * CUTS + 3]);
        for &n in &lengths {
            for &k in &lengths {
                let one = [1];
                let numbers = |rng: &mut Random, n: usize| {
                    let less = sub_mag(&ones(n), &one);
                    let half = [vec![0; n - 1], vec![1 << 63]].concat();
                    let more = add_mag(&half, &one);
                    [
                        ones(n),
                        less,
                        power(n),
                        add_mag(&power(n), &one),
                        half,
                        more,
                        some_mag(rng, n),
                    ]
                };
                for b in numbers(&mut rng, n) {
                    for q in numbers(&mut rng, k) {
                        let (q, b) = (norm(&q), norm(&b));
                        if q.is_empty() || b.is_empty() {
                            continue;
                        }
                        let product = mul_mag(q, b);
                        let len = rng.below(n);
                        let less = sub_mag(b, &one);
                        for r in [&[], &one[..], &less, &some_mag(&mut rng, len)] {
                            if cmp_mag(r, b) == Ord::Less {
                                check(&add_mag(&product, r), b);
                            }
                        }
                    }
                }
            }
        }
    }

    /// spec 010 FR2: a division in place, for divisors of every length and quotients of every length, none and those with a 1 above their limbs among them.
    #[test]
    fn divisions_in_place() {
        let mut rng = Random::new(0x082efa98ec4e6c89);
        for case in 0..3000 {
            let length = |rng: &mut Random| match rng.below(8) {
                0 => rng.below(4 * HALVES),
                1 => rng.below(3),
                _ => rng.below(12),
            };
            let (n, k) = (length(&mut rng) + 1, length(&mut rng));
            let (mut u, mut d) = (some_mag(&mut rng, n + k), some_mag(&mut rng, n));
            d[n - 1] |= 1 << 63;
            if case % 5 == 0 {
                u[k..].copy_from_slice(&d);
            }
            let number = u.clone();
            let above = divide(&mut u, &d, &mut vec![0; scratch(n, k)]);
            let (r, q) = u.split_at(n);
            let q = [q, &[u64::from(above)]].concat();
            assert_eq!(cmp_mag(norm(r), &d), Ord::Less);
            let product = mul_mag(norm(&q), &d);
            assert!(add_mag(&product, norm(r)) == norm(&number), "{n} and {k}");
        }
    }

    /// spec 010 FR2: the inverse of two limbs is the largest `v` for which `(β + v)·d` is below `β³`, and the division by it is right for the largest numbers below
    /// each divisor, too.
    #[test]
    fn three_limbs_by_two() {
        let mut rng = Random::new(0xa4093822299f31d0);
        let limb = |rng: &mut Random| match rng.below(5) {
            0 => 0,
            1 => u64::MAX,
            2 => 1 << rng.below(64),
            3 => u64::MAX << rng.below(64),
            _ => rng.bits(),
        };
        let below_cube = |x: &[u64]| x.len() <= 3;
        for _ in 0..200_000 {
            let high = limb(&mut rng) | 1 << 63;
            let low = match rng.below(4) {
                // (the inverse's first estimate is wrong by the high limb exactly)
                0 => high.wrapping_sub(high.wrapping_mul(reciprocal(high))),
                _ => limb(&mut rng),
            };
            let d = [low, high];
            let wide = two(d[1], d[0]);
            let v = reciprocal_3by2(wide);
            assert!(below_cube(&mul_mag(&[v, 1], &d)), "{d:x?}");
            assert!(!below_cube(&mul_mag(&add_mag(&[v, 1], &[1]), &d)), "{d:x?}");
            let u = match rng.below(3) {
                0 => wide - 1 - u128::from(rng.below(3u64)),
                _ => two(limb(&mut rng), limb(&mut rng)) % wide,
            };
            let u0 = limb(&mut rng);
            let (q, r) = div_3by2(u, u0, wide, v);
            assert!(r < wide);
            let r = [r as u64, (r >> 64) as u64];
            let u = [u0, u as u64, (u >> 64) as u64];
            assert_eq!(add_mag(&mul_mag(norm(&[q]), &d), norm(&r)), norm(&u));
        }
    }
}
