//! Products of long numbers by Schönhage and Strassen's transform, as GMP makes them (its manual, "FFT Multiplication"; A. Schönhage and V. Strassen,
//! "Schnelle Multiplikation großer Zahlen", Computing 7, 1971; R. Brent and P. Zimmermann, "Modern Computer Arithmetic", 2.3.3).
//!
//! - A product modulo `β^n + 1` ([`fermat`]): both numbers are cut into `K = 2^k` pieces of `M = n/K` limbs, the coefficients of two polynomials whose
//!   product is asked for modulo `x^K + 1`, at `x = β^M`. Each of its coefficients is found modulo `β^m + 1` for an `m` of a little more than `2M` limbs:
//!   a power of 2 is a root of unity there, and a product by it a shift, so that the transforms need neither products nor divisions. The `K` products of
//!   the transformed coefficients are those of numbers of `m` limbs.
//! - A product modulo `β^n − 1` ([`wrapped`]): those modulo `β^(n/2) − 1` and `β^(n/2) + 1` make it (the remainders of the Chinese), for as long as `n`
//!   is even and long.
//! - The product of two numbers ([`product_into`]) is one modulo `β^n − 1`, for an `n` no less than both lengths together.
//!
//! A number modulo `β^n + 1` has `n + 1` limbs here, and is no more than `β^n`.

use super::{add_to, difference, mul, row_up_to, sub_from, sum};
use core::hint::cold_path;

/// `x = lo − top` modulo `β^n + 1`, for the `n` limbs `lo` of `x`, whose highest limb is not read, and a `top` of a few units: that's what
/// `lo + top·β^n` is.
#[inline(always)]
fn settle(x: &mut [u64], top: i64) {
    let n = x.len() - 1;
    x[n] = 0;
    // (`top` is as often one number as another, and hardly ever goes past the lowest limb: no branch may ask for it)
    let (lowest, past) = x[0].overflowing_sub_signed(top);
    match past {
        false => x[0] = lowest,
        true => settle_past(x, top),
    }
}

/// [`settle`] where more limbs than the lowest one change.
#[cold]
fn settle_past(x: &mut [u64], top: i64) {
    let n = x.len() - 1;
    if top > 0 {
        if sub_from(&mut x[..n], &[top as u64]) {
            // `lo − top + β^n`, and 1 for `β^n + 1`
            x[n] = u64::from(add_to(&mut x[..n], &[1]));
        }
    } else if add_to(&mut x[..n], &[top.unsigned_abs()]) {
        // `lo + β^n`, which is `lo − 1`
        if sub_from(&mut x[..n], &[1]) {
            x[..n].fill(0);
            x[n] = 1;
        }
    }
}

/// `x = −x` modulo `β^n + 1`.
fn negate(x: &mut [u64]) {
    let n = x.len() - 1;
    if x[n] != 0 {
        // `β^n`, which is −1
        x.fill(0);
        x[0] = 1;
    } else if x.iter().any(|&y| y != 0) {
        // `β^n + 1 − x`, which is the complement and 2
        for y in &mut x[..n] {
            *y = !*y;
        }
        x[n] = u64::from(add_to(&mut x[..n], &[2]));
    }
}

/// `r += a` modulo `β^n + 1`.
fn add_in(r: &mut [u64], a: &[u64]) {
    let n = r.len() - 1;
    let carry = add_to(&mut r[..n], &a[..n]);
    let top = r[n] + a[n] + u64::from(carry);
    settle(r, top as i64);
}

/// `r = a + b` modulo `β^n + 1`.
fn add(r: &mut [u64], a: &[u64], b: &[u64]) {
    let n = r.len() - 1;
    let carry = sum(&mut r[..n], &a[..n], &b[..n]);
    let top = a[n] + b[n] + u64::from(carry);
    settle(r, top as i64);
}

/// `r −= a` modulo `β^n + 1`.
fn sub_in(r: &mut [u64], a: &[u64]) {
    let n = r.len() - 1;
    let borrow = sub_from(&mut r[..n], &a[..n]);
    settle(r, r[n] as i64 - a[n] as i64 - i64::from(borrow));
}

/// `r = a − b` modulo `β^n + 1`.
fn sub(r: &mut [u64], a: &[u64], b: &[u64]) {
    let n = r.len() - 1;
    let borrow = difference(&mut r[..n], &a[..n], &b[..n]);
    settle(r, a[n] as i64 - b[n] as i64 - i64::from(borrow));
}

/// `r[i] = step(a[i], a[i − 1])` for slices of one length, with `below` for `a[−1]`; four limbs a turn, which the compiler takes at once.
#[inline(always)]
fn each(r: &mut [u64], a: &[u64], below: u64, step: impl Fn(u64, u64) -> u64) {
    let Some((lowest, r)) = r.split_first_mut() else {
        return;
    };
    *lowest = step(a[0], below);
    let (below, a) = (&a[..r.len()], &a[1..r.len() + 1]);
    let ((r, r_high), (a, a_high)) = (r.as_chunks_mut::<4>(), a.as_chunks::<4>());
    let (below, below_high) = below.as_chunks::<4>();
    for ((r, a), below) in r.iter_mut().zip(a).zip(below) {
        for i in 0..4 {
            r[i] = step(a[i], below[i]);
        }
    }
    for ((r, &a), &below) in r_high.iter_mut().zip(a_high).zip(below_high) {
        *r = step(a, below);
    }
}

/// `r = a·2^b` for a `b` below 64 and as many limbs, with the highest bits of `below` in the lowest ones; the complement of each limb where `flip` is
/// all ones, and not where it's 0.
#[inline(always)]
fn shl(r: &mut [u64], a: &[u64], below: u64, b: u32, flip: u64) {
    match b {
        0 => each(r, a, below, |x, _| x ^ flip),
        _ => each(r, a, below, |x, below| (x << b | below >> (64 - b)) ^ flip),
    }
}

/// `r = a·2^s` modulo `β^n + 1`, for an `s` below `128·n` (`2^(64n)` is −1 there).
fn shift(r: &mut [u64], a: &[u64], s: usize) {
    let n = r.len() - 1;
    let (negative, s) = match s.checked_sub(64 * n) {
        Some(s) => (true, s),
        None => (false, s),
    };
    let (q, b) = (s / 64, (s % 64) as u32);
    if a[n] != 0 {
        // `a` is −1
        cold_path();
        r.fill(0);
        r[q] = 1 << b;
        if !negative {
            negate(r);
        }
        return;
    }
    // `a·2^b` in two parts: `low` of `n − q` limbs, which go up by `q`, and `high` with what's above it, which come back below them with the other
    // sign, as `β^n` is −1. The part to be taken away is there by its complement, which is `β^i − 1` less it for its `i` limbs: so for `low` as
    // for `high` there's 1 to add, and `β^q` to take away for `high`, to add for `low`.
    let (low, high) = a[..n].split_at(n - q);
    let flip = if negative { u64::MAX } else { 0 };
    shl(&mut r[q..n], low, 0, b, flip);
    shl(&mut r[..q], high, a[n - q - 1], b, !flip);
    let above = (a[n - 1] >> 1 >> (63 - b)) + 1;
    let (x, higher) = (r[q], q + 1..n);
    let top = if negative {
        let (x, carry) = x.overflowing_add(above);
        r[q] = x;
        i64::from(row_up_to(&mut r[higher], carry, u64::overflowing_add))
    } else {
        let (x, borrow) = x.overflowing_sub(above);
        r[q] = x;
        -i64::from(row_up_to(&mut r[higher], borrow, u64::overflowing_sub))
    };
    settle(r, top - 1);
}

/// The transform of the coefficients of `n + 1` limbs each in `x`, as many as a power of 2, by `ω = 2^e`, which is a root of unity of that order (its
/// `x.len() / (n + 1)`-th power is 1): the remainders of the polynomial by `y − ω^j` for each `j`, the numbers `j` in the order of their bits from the
/// lowest one. Each step makes the remainders by `y^h − c` and by `y^h + c` of that by `y^(2h) − c²`: the coefficients' sums and differences.
fn forward(x: &mut [u64], n: usize, e: usize, t: &mut [u64]) {
    if x.len() < 2 * (n + 1) {
        return;
    }
    let (lo, hi) = x.split_at_mut(x.len() / 2);
    for (i, (u, v)) in lo
        .chunks_exact_mut(n + 1)
        .zip(hi.chunks_exact_mut(n + 1))
        .enumerate()
    {
        sub(t, u, v);
        add_in(u, v);
        match i {
            0 => v.copy_from_slice(t),
            _ => shift(v, t, i * e),
        }
    }
    forward(lo, n, 2 * e, t);
    forward(hi, n, 2 * e, t);
}

/// [`forward`]'s way back: the coefficients again, times their number, from the remainders in that order.
fn backward(x: &mut [u64], n: usize, e: usize, t: &mut [u64]) {
    if x.len() < 2 * (n + 1) {
        return;
    }
    let (lo, hi) = x.split_at_mut(x.len() / 2);
    backward(lo, n, 2 * e, t);
    backward(hi, n, 2 * e, t);
    for (i, (u, v)) in lo
        .chunks_exact_mut(n + 1)
        .zip(hi.chunks_exact_mut(n + 1))
        .enumerate()
    {
        if i == 0 {
            t.copy_from_slice(v);
            sub(v, u, t);
            add_in(u, t);
        } else {
            // `ω^-i` is `−2^(64n − i·e)`, as `2^(64n)` is −1
            shift(t, v, 64 * n - i * e);
            add(v, u, t);
            sub_in(u, t);
        }
    }
}

/// Below this many limbs, a product modulo `β^n + 1` is a whole product, less its higher half.
const FERMAT: usize = 224;

/// The most pieces, `2^MOST`.
const MOST: usize = 13;

/// The limbs of the products of the pieces, where a number of `n` limbs is cut into `2^k`: each coefficient of the product is less than `2^k·β^(2M)` for
/// pieces of `M` limbs, and the roots need a multiple of `2^k` bits.
fn limbs(n: usize, k: u32) -> usize {
    let m = (128 * (n >> k) + k as usize + 3).div_ceil(64);
    m.next_multiple_of(((1 << k) / 64).max(1))
}

/// About how long a product modulo `β^n + 1` takes: a whole one as the square of its length, which it does for the short ones that are made so.
fn cost(n: usize) -> usize {
    match shape(n) {
        None => n * (n + 20),
        Some((k, m)) => cost_by_pieces(k, m),
    }
}

/// [`cost`] by `2^k` pieces whose products have `m` limbs: for each its product, and `k` steps of the transforms with a sum, a difference and a shift.
fn cost_by_pieces(k: u32, m: usize) -> usize {
    (cost(m) + 5 * k as usize * (m + 10)) << k
}

/// The shape of a product modulo `β^n + 1` by the transform: the number of pieces' bits `k`, of those for which `2^k` divides `n` the one that takes the
/// least time, and the limbs `m` of the pieces' products; none for a whole product.
fn shape(n: usize) -> Option<(u32, usize)> {
    if n < FERMAT {
        return None;
    }
    (4..=n.trailing_zeros().min(MOST as u32))
        .map(|k| (k, limbs(n, k)))
        .min_by_key(|&(k, m)| cost_by_pieces(k, m))
}

/// How much room [`fermat`] needs for `n` limbs, and for a second number where there's one.
fn fermat_room(n: usize, second: bool) -> usize {
    match shape(n) {
        None => 2 * n,
        Some((k, m)) => ((1 << k << u32::from(second)) + 1) * (m + 1) + fermat_room(m, second),
    }
}

/// `x = x·y` modulo `β^n + 1`, for the `n + 1` limbs of each, or `x = x²` where there's no `y`, with as much `room` as [`fermat_room`] says.
pub(super) fn fermat(x: &mut [u64], y: Option<&[u64]>, room: &mut [u64]) {
    let n = x.len() - 1;
    // −1 times a number
    if x[n] != 0 || y.is_some_and(|y| y[n] != 0) {
        cold_path();
        match y {
            Some(y) if x[n] != 0 => x.copy_from_slice(y),
            Some(_) => {}
            None => {
                x.fill(0);
                x[0] = 1;
                return;
            }
        }
        return negate(x);
    }
    let Some((k, m)) = shape(n) else {
        return whole(x, y, room);
    };
    let (count, piece, w) = (1 << k, n >> k, m + 1);
    let (u, room) = room.split_at_mut(count * w);
    let (v, room) = room.split_at_mut(y.map_or(0, |_| count * w));
    let (t, room) = room.split_at_mut(w);
    // the pieces, each times `θ^i` for `θ = 2^(64m/K)`, whose `K`-th power is −1: the product is then asked for modulo `y^K − 1`
    let theta = (64 * m) >> k;
    let cut = |v: &mut [u64], x: &[u64], t: &mut [u64]| {
        for (i, (v, p)) in v
            .chunks_exact_mut(w)
            .zip(x[..n].chunks_exact(piece))
            .enumerate()
        {
            t.fill(0);
            t[..piece].copy_from_slice(p);
            shift(v, t, i * theta);
        }
        forward(v, m, (128 * m) >> k, t);
    };
    cut(u, x, t);
    match y {
        None => {
            for u in u.chunks_exact_mut(w) {
                fermat(u, None, room);
            }
        }
        Some(y) => {
            cut(v, y, t);
            for (u, v) in u.chunks_exact_mut(w).zip(v.chunks_exact(w)) {
                fermat(u, Some(v), room);
            }
        }
    }
    backward(u, m, (128 * m) >> k, t);
    // each coefficient, without `θ^i` and divided by `K`, as a number
    let mut top = 0i64;
    x.fill(0);
    let size = 2 * piece + 1;
    for (i, u) in u.chunks_exact(w).enumerate() {
        // (`2^(-k - iθ)` is `−2^(64m − k − iθ)`, and `2^(128m)` is 1)
        shift(t, u, (192 * m - k as usize - i * theta) % (128 * m));
        if t.iter().all(|&y| y == 0) {
            continue;
        }
        // the coefficient is `−t`: `t` is no more than `(K − 1 − i)·β^(2M)`, or it stands for a number below 0
        let above = t[size..].iter().any(|&y| y != 0) || t[size - 1] >= (count - 1 - i) as u64;
        let c = &mut t[..size];
        if above {
            // `β^m + 1 − t`, in its lowest limbs
            for y in c.iter_mut() {
                *y = !*y;
            }
            add_to(c, &[2]);
        }
        top += add_around(&mut x[..n], i * piece, c, !above);
    }
    settle(x, top);
}

/// `r += c·β^at`, or `r −= …` for `less`, modulo `β^n + 1` for the `n` limbs `r`, of whose highest one the result is the [`settle`]ment: what goes
/// above `β^n` comes back negative.
fn add_around(r: &mut [u64], at: usize, c: &[u64], less: bool) -> i64 {
    let n = r.len();
    let (low, high) = c.split_at(c.len().min(n - at));
    let sign = if less { -1 } else { 1 };
    let mut top = 0;
    let carry = match less {
        false => add_to(&mut r[at..], low),
        true => sub_from(&mut r[at..], low),
    };
    top += sign * i64::from(carry);
    if !high.is_empty() {
        let carry = match less {
            false => sub_from(r, high),
            true => add_to(r, high),
        };
        top -= sign * i64::from(carry);
    }
    top
}

/// [`fermat`] for a short `x`, by the whole product, less its higher half.
fn whole(x: &mut [u64], y: Option<&[u64]>, room: &mut [u64]) {
    let n = x.len() - 1;
    let p = &mut room[..2 * n];
    match y {
        None => mul::product_into(p, &x[..n], &x[..n]),
        Some(y) => mul::product_into(p, &x[..n], &y[..n]),
    }
    let (lo, hi) = p.split_at(n);
    let borrow = difference(&mut x[..n], lo, hi);
    settle(x, -i64::from(borrow));
}

/// From this many limbs on, a product modulo `β^n − 1` is made from those modulo `β^(n/2) ± 1`.
const HALVES: usize = 320;

/// `r = a` modulo `β^h − 1` and `x = a` modulo `β^h + 1`, for the `h` limbs of `r` and the `h + 1` of `x`, and an `a` of up to `2h` limbs.
fn rests(r: &mut [u64], x: &mut [u64], a: &[u64]) {
    let h = r.len();
    let (lo, hi) = a.split_at(a.len().min(h));
    if lo.len() < h {
        r[..lo.len()].copy_from_slice(lo);
        r[lo.len()..].fill(0);
        x[..lo.len()].copy_from_slice(lo);
        x[lo.len()..].fill(0);
        return;
    }
    if sum(r, lo, hi) {
        add_to(r, &[1]);
    }
    let borrow = difference(&mut x[..h], lo, hi);
    settle(x, -i64::from(borrow));
}

/// `r = p` modulo `β^n − 1`, for the `n` limbs of `r`: the parts of `p`, `n` limbs each, added up.
pub(super) fn fold(r: &mut [u64], p: &[u64]) {
    r.fill(0);
    for part in p.chunks(r.len()) {
        // (`β^n` is 1, and what's left below it no more than `β^n − 2`)
        if add_to(r, part) {
            add_to(r, &[1]);
        }
    }
}

/// How much room [`wrapped`] needs for `n` limbs, and for a second number where there's one.
pub(super) fn wrapped_room(n: usize, second: bool) -> usize {
    if n < HALVES || n % 2 == 1 {
        return 2 * n;
    }
    let h = n / 2;
    let rests = h + 1 + if second { 2 * h + 1 } else { 0 };
    rests + wrapped_room(h, second).max(fermat_room(h, second))
}

/// `r = a·b` modulo `β^n − 1`, for the `n` limbs of `r` and an `a` and a `b` no longer, or `r = a²` where there's no `b`, with as much `room` as
/// [`wrapped_room`] says. `r` is below `β^n − 1`.
pub(super) fn wrapped(r: &mut [u64], a: &[u64], b: Option<&[u64]>, room: &mut [u64]) {
    let n = r.len();
    if n < HALVES || n % 2 == 1 {
        let b = b.unwrap_or(a);
        let p = &mut room[..a.len() + b.len()];
        match (core::ptr::eq(a, b), a.len() >= b.len()) {
            (true, _) => mul::product_into(p, a, a),
            (false, true) => mul::product_into(p, a, b),
            (false, false) => mul::product_into(p, b, a),
        }
        fold(r, p);
        return least(r);
    }
    let h = n / 2;
    // modulo `β^h − 1` into the higher half, and modulo `β^h + 1`
    let (x, room) = room.split_at_mut(h + 1);
    let (lo, hi) = r.split_at_mut(h);
    rests(lo, x, a);
    match b {
        None => {
            wrapped(hi, lo, None, room);
            fermat(x, None, room);
        }
        Some(b) => {
            let (y, room) = room.split_at_mut(h + 1);
            let (z, room) = room.split_at_mut(h);
            rests(z, y, b);
            wrapped(hi, lo, Some(z), room);
            fermat(x, Some(y), room);
        }
    }
    // `x + (β^h + 1)·d`, where `2·d` is the remainder of the higher half less `x` modulo `β^h − 1`, where `β^h + 1` is 2
    if sub_from(hi, &x[..h]) {
        sub_from(hi, &[1]);
    }
    if sub_from(hi, &[x[h]]) {
        sub_from(hi, &[1]);
    }
    least(hi);
    // (half of it: its bits turned by one, as `2^(64h)` is 1)
    let lowest = hi[0] & 1;
    for i in 0..h - 1 {
        hi[i] = hi[i] >> 1 | hi[i + 1] << 63;
    }
    hi[h - 1] = hi[h - 1] >> 1 | lowest << 63;
    let carry = sum(lo, &x[..h], hi);
    add_to(hi, &[x[h] + u64::from(carry)]);
}

/// `x` modulo `β^n − 1` below it: 0 for `β^n − 1`.
fn least(x: &mut [u64]) {
    if x.iter().all(|&y| y == u64::MAX) {
        x.fill(0);
    }
}

/// About how long a product modulo `β^n − 1` takes.
fn cost_wrapped(n: usize) -> usize {
    match n < HALVES || n % 2 == 1 {
        true => n * (n + 20),
        false => cost(n / 2) + cost_wrapped(n / 2),
    }
}

/// A length no less than `n` for a product modulo `β^n − 1`: of those that are 32 to 64 times a power of 2, and up to a quarter longer, the one that takes
/// the least time.
pub(super) fn length(n: usize) -> usize {
    let step = 1 << (n / 32).max(1).ilog2();
    let n = n.next_multiple_of(step);
    (n..=n + n / 4)
        .step_by(step)
        .min_by_key(|&n| cost_wrapped(n))
        .unwrap_or(n)
}

/// The length of the products modulo `β^n − 1` that make one of `a` limbs by `b`, no more than those: one product with room for all of it, or for an `a`
/// many times as long one for each `n − b` limbs of it, where that takes less time.
fn length_for(a: usize, b: usize) -> usize {
    let whole = length(a + b);
    if a < 8 * b {
        return whole;
    }
    let step = 1 << b.max(1).ilog2();
    (4 * step..=16 * step)
        .step_by(step)
        .filter(|n| *n >= 4 * b)
        .chain([whole])
        .min_by_key(|n| cost_wrapped(*n) * a.div_ceil(n - b))
        .unwrap_or(whole)
}

/// From this many limbs on, a square is made by the transform, and a product of two numbers of about one length from this many of the shorter one.
const SQUARE_FROM: usize = 1570;
const PRODUCT_FROM: usize = 1980;

/// A product of a number at least a quarter longer than the other one is made by the transform from this many limbs of the shorter one on, where both have as
/// many as this together: the other ways take it in pieces, for which its length has to fit.
const UNLIKE_FROM: usize = 625;
const UNLIKE_BOTH: usize = 3950;

/// Whether the product of `a` and a `b` no longer is made by the transform: the same slice twice is a square.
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
    let n = length_for(a.len(), b.len());
    let second = (!core::ptr::eq(a, b)).then_some(b);
    let mut x = vec![0; n + wrapped_room(n, second.is_some())];
    let (x, room) = x.split_at_mut(n);
    // `a` in pieces that leave room for `b`, often one: each product's lowest limbs are added to the highest ones of the product so far
    let (piece, m) = (n - b.len(), b.len());
    r[..m].fill(0);
    for (i, a) in a.chunks(piece).enumerate() {
        wrapped(x, a, second, room);
        let r = &mut r[i * piece..][..a.len() + m];
        r[m..].copy_from_slice(&x[m..a.len() + m]);
        add_to(r, &x[..m]);
    }
}

#[cfg(test)]
mod tests {
    use super::super::{divrem_mag, mul::by_school, sub_mag, trim};
    use super::*;
    use crate::random::Random;

    fn some(r: &mut Random, len: usize) -> Vec<u64> {
        let style = r.below(3);
        (0..len)
            .map(|_| match (style, r.below(4)) {
                (1, 0) => 0,
                (1, 1) | (2, _) => u64::MAX,
                _ => r.bits(),
            })
            .collect()
    }

    fn norm(mut x: Vec<u64>) -> Vec<u64> {
        trim(&mut x);
        x
    }

    /// spec 010 FR2: a product modulo `β^n + 1` is what a division by it leaves of the whole product, for numbers below it, `β^n` among them, and of all ones.
    #[test]
    fn products_modulo_one_more_than_a_power() {
        let mut rng = Random::new(0x5be0_cd19_137e_2179);
        for n in [
            1, 2, 3, 8, 100, 160, 256, 320, 512, 768, 1024, 1536, 2048, 4096,
        ] {
            let mut modulus = vec![0; n + 1];
            modulus[0] = 1;
            modulus[n] = 1;
            for case in 0..6 {
                let mut a = some(&mut rng, n);
                a.push(0);
                let mut b = some(&mut rng, n);
                b.push(0);
                if case == 1 {
                    a.fill(0);
                    a[n] = 1;
                }
                let mut p = vec![0; fermat_room(n, true)];
                let mut r = a.clone();
                fermat(&mut r, Some(&b), &mut p);
                let right = divrem_mag(
                    &by_school(&norm(a.clone()), &norm(b.clone())),
                    &norm(modulus.clone()),
                )
                .1;
                assert!(norm(r) == right, "{n} limbs, case {case}");
                let mut r = b.clone();
                fermat(&mut r, None, &mut p);
                let right = divrem_mag(
                    &by_school(&norm(b.clone()), &norm(b.clone())),
                    &norm(modulus.clone()),
                )
                .1;
                assert!(norm(r) == right, "{n} limbs squared, case {case}");
            }
        }
    }

    /// The number of the `n + 1` limbs `x` modulo `β^n + 1`, by division.
    fn modulo(x: &[u64], n: usize) -> Vec<u64> {
        let mut f = vec![0; n + 1];
        f[0] = 1;
        f[n] = 1;
        divrem_mag(&norm(x.to_vec()), &norm(f)).1
    }

    /// spec 010 FR2: sums, differences, numbers less and products by powers of 2 modulo `β^n + 1` are what a division by it leaves, for 0, 1, `β^n`
    /// (which is −1) and the numbers beside them, and the highest limbs' carries taken away as they come.
    #[test]
    fn residues_modulo_one_more_than_a_power() {
        let mut rng = Random::new(0x2f2b_3c1a_9d8e_7f61);
        for n in [1, 2, 3, 5, 8] {
            let mut values: Vec<Vec<u64>> = vec![vec![0; n + 1]];
            let mut one = vec![0; n + 1];
            one[0] = 1;
            let mut top = vec![0; n + 1];
            top[n] = 1;
            let mut below = vec![u64::MAX; n + 1];
            below[n] = 0;
            let mut two = vec![0; n + 1];
            two[0] = 2;
            values.extend([one, top, below, two]);
            for _ in 0..6 {
                let mut x = some(&mut rng, n);
                x.push(0);
                values.push(x);
            }
            let big = |x: &[u64]| norm(x.to_vec());
            for a in &values {
                for b in &values {
                    let mut r = vec![0; n + 1];
                    add(&mut r, a, b);
                    assert!(
                        norm(r.clone()) == modulo(&super::super::add_mag(&big(a), &big(b)), n)
                            && r[n] <= 1,
                        "{a:x?} + {b:x?}"
                    );
                    let mut r = a.clone();
                    add_in(&mut r, b);
                    assert!(norm(r) == modulo(&super::super::add_mag(&big(a), &big(b)), n));
                    // `a − b` as `a + (β^n + 1)·2 − b`
                    let mut f2 = vec![0; n + 2];
                    f2[0] = 2;
                    f2[n] = 2;
                    let right = modulo(
                        &sub_mag(&super::super::add_mag(&big(a), &norm(f2)), &big(b)),
                        n,
                    );
                    let mut r = vec![0; n + 1];
                    sub(&mut r, a, b);
                    assert!(norm(r) == right, "{a:x?} − {b:x?}");
                    let mut r = a.clone();
                    sub_in(&mut r, b);
                    assert!(norm(r) == right);
                }
                let mut r = a.clone();
                negate(&mut r);
                let mut f = vec![0; n + 1];
                f[0] = 1;
                f[n] = 1;
                assert!(
                    norm(r) == modulo(&sub_mag(&norm(f), &modulo(a, n)), n),
                    "−{a:x?}"
                );
                for s in [
                    0,
                    1,
                    63,
                    64,
                    65,
                    64 * n - 1,
                    64 * n,
                    64 * n + 1,
                    128 * n - 1,
                    rng.below(128 * n),
                ] {
                    let mut r = vec![0; n + 1];
                    shift(&mut r, a, s);
                    assert!(
                        norm(r) == modulo(&super::super::shl_mag(&big(a), s), n),
                        "{a:x?}·2^{s}"
                    );
                }
            }
            for t in -2i64..=2 {
                for _ in 0..4 {
                    let mut x = match rng.below(3) {
                        0 => vec![0; n + 1],
                        1 => vec![u64::MAX; n + 1],
                        _ => some(&mut rng, n + 1),
                    };
                    let lo = norm(x[..n].to_vec());
                    settle(&mut x, t);
                    // `lo − t` as `lo + 2·(β^n + 1) − t`
                    let mut f2 = vec![0; n + 2];
                    f2[0] = 2;
                    f2[n] = 2;
                    let plus = super::super::add_mag(&lo, &norm(f2));
                    let right = match t >= 0 {
                        true => sub_mag(&plus, &[t as u64]),
                        false => super::super::add_mag(&plus, &[t.unsigned_abs()]),
                    };
                    assert!(
                        norm(x.clone()) == modulo(&right, n) && x[n] <= 1,
                        "{lo:x?} − {t}"
                    );
                }
            }
        }
    }

    /// spec 010 FR2: products modulo `β^n − 1` of numbers that are −1 or 0 modulo `β^(n/2) + 1` or `β^(n/2) − 1`, where the remainders take their
    /// largest values.
    #[test]
    fn products_at_the_edges() {
        for n in [HALVES, 2 * HALVES + 2, 1024, 4096] {
            let h = n / 2;
            let power = |k: usize| [vec![0; k], vec![1]].concat();
            let ones = |k: usize| vec![u64::MAX; k];
            let numbers = [
                power(h),
                ones(h),
                super::super::add_mag(&power(h), &[1]),
                ones(n),
                power(n - 1),
                vec![1],
                vec![2],
            ];
            let modulus = ones(n);
            for a in &numbers {
                for b in &numbers {
                    let mut r = vec![0; n];
                    wrapped(&mut r, a, Some(b), &mut vec![0; wrapped_room(n, true)]);
                    let right = divrem_mag(&by_school(a, b), &modulus).1;
                    assert!(
                        norm(r) == right,
                        "{} by {} limbs modulo β^{n} − 1",
                        a.len(),
                        b.len()
                    );
                }
                let mut r = vec![0; n];
                wrapped(&mut r, a, None, &mut vec![0; wrapped_room(n, true)]);
                assert!(
                    norm(r) == divrem_mag(&by_school(a, a), &modulus).1,
                    "{} limbs squared modulo β^{n} − 1",
                    a.len()
                );
            }
        }
    }

    /// spec 010 FR2: products by the transform are the schoolbook's, squares among them, at lengths of every kind about where it begins.
    #[test]
    fn products_by_the_transform() {
        let mut rng = Random::new(0x1f83_d9ab_fb41_bd6b);
        for (n, m) in [
            (160, 160),
            (300, 200),
            (700, 700),
            (1000, 999),
            (2048, 2048),
            (3001, 2999),
            (5000, 1000),
            (6000, 6000),
            (6000, 150),
            (9001, 300),
        ] {
            let (a, b) = (some(&mut rng, n), some(&mut rng, m));
            let mut r = vec![0; n + m];
            product_into(&mut r, &a, &b);
            assert!(norm(r) == by_school(&a, &b), "{n} by {m}");
            let mut r = vec![0; 2 * n];
            product_into(&mut r, &a, &a);
            assert!(norm(r) == by_school(&a, &a), "{n} squared");
            let mut w = vec![0; n];
            wrapped(
                &mut w,
                &a,
                Some(&b[..m.min(n)]),
                &mut vec![0; wrapped_room(n, true)],
            );
            let b = norm(b[..m.min(n)].to_vec());
            let right = divrem_mag(&by_school(&norm(a), &b), &vec![u64::MAX; n]).1;
            assert!(norm(w) == right, "{n} by {m} modulo");
        }
    }
}
