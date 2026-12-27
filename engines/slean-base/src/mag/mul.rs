//! Products of magnitudes. Lean multiplies with GMP, which takes another algorithm for each length of
//! the shorter number; so does this:
//!
//! - the schoolbook's ([`school`]), and half of it for a square ([`square`]);
//! - Karatsuba's ([`karatsuba`]) from [`KARATSUBA`] limbs on: three products of half the length;
//! - for two numbers of one length of 6 to 32 limbs a function for each length ([`of_length`]), by the one or the other: the compiler knows where each of its
//!   loops ends, and Karatsuba's is the faster one from [`HALVES`] limbs on;
//! - Toom and Cook's ([`toom3`]) from [`TOOM3`] on: five of a third of the length, at GMP's points (the
//!   order of the last steps is M. Bodrato's, "Towards Optimal Toom-Cook Multiplication for
//!   Univariate and Multivariate Polynomials in Characteristic 2 and 0", 2007);
//! - Toom and Cook's in four pieces ([`toom44`]) from [`TOOM4`] on: seven of a quarter of the length;
//!   and in six ([`toom66`]) from [`TOOM6`] on: eleven of a sixth;
//! - for numbers of unlike lengths, Toom and Cook's with the longer one in more pieces than the shorter one:
//!   three by two ([`toom32`]), four by two ([`toom42`]), four by three ([`toom43`]) and five by three ([`toom53`]);
//! - Schönhage and Strassen's transform's ([`fft`]), from the length that [`fft::takes`] says on;
//! - the schoolbook's by a longer number that is mostly zeros, for its other limbs only ([`sparse`]).
//!
//! A product takes its room once: each step works in the result and in scratch that its caller gives.

use super::toom::{
    LESS, MINUS, combined, exact, sign, toom8_room, toom32, toom32_room, toom42, toom43,
    toom43_room, toom44, toom44_room, toom53, toom54, toom63, toom66, toom66_room,
};
use super::{add_at, add_to, difference, fft, row, row_up, sub_from, sum};
use core::hint::select_unpredictable;

// The limits are set by measuring, as GMP's `tuneup` sets its own: the time of every way that can take a pair of lengths, for each length to 440 limbs and
// for lengths 1% apart from there to 3,400, with the shorter number of each hundredth of the longer one's length that can matter; then the limits whose choices
// lose least; then all of it again, with those limits at work in the products that the ways ask for, until they stay. (A way is at its best where its
// parts split evenly further down, so the ways' times cross many times about each limit, by some hundredths.)

/// From this many limbs of the shorter number on, a product is Karatsuba's, and a square.
const KARATSUBA: usize = 24;
const KARATSUBA_SQUARE: usize = 40;

/// From this many limbs of the shorter number on, a product of numbers of about one length is Toom and Cook's ([`toom3`]), and a square.
const TOOM3: usize = 130;
const TOOM3_SQUARE: usize = 126;

/// From this many limbs of the shorter number on, a product of numbers of about one length is Toom and Cook's in four pieces ([`toom44`]), and a square.
const TOOM4: usize = 650;

/// From this many limbs of the shorter number on, a product of numbers of about one length is Toom and Cook's in six pieces ([`toom66`]), and a square.
const TOOM6: usize = 900;
const TOOM6_SQUARE: usize = 860;

/// From this many limbs of the shorter number on, a product of a longer number in four parts and this one in two ([`toom42`]) is taken where the shorter one
/// has at most half of the longer one's limbs and at least 45% of them; and from so many on where it has at least 40%. A longer one goes by pieces.
const TOOM42: usize = 50;
const TOOM42_LONGER: usize = 80;

/// From this many limbs of the shorter number on, a product of a longer number in three parts and this one in two ([`toom32`]) is taken where the shorter one
/// has at least 7 limbs more than half of the longer one's and at most two of its thirds. (Nearer to half it's Karatsuba's: a half is then hardly shorter
/// than the shorter number, and Toom-3/2 is up to 6% slower at some lengths.)
const TOOM32: usize = 44;

/// From this many limbs of the shorter number on, a product of a longer number in four parts and this one in three ([`toom43`]) is taken where the shorter
/// one has more than two of the longer one's thirds and at most three of its quarters.
const TOOM43: usize = 74;

/// From this many limbs of the shorter number on, a product of a longer number in five parts and this one in three ([`toom53`]) is taken where the shorter
/// one has at least 7 limbs more than half of the longer one's and at most three of its fifths.
const TOOM53: usize = 130;

// (Toom-5/3's room, five products of a fifth's length and one more, is less than Toom-3's, which `scratch` counts from Toom-3's limit on: so that it
// does for Toom-5/3 too, its limit is not below it)
const _: () = assert!(TOOM53 >= TOOM3);

/// From this many limbs of the shorter number on, a product of a longer number in six parts and this one in three ([`toom63`]) is taken where the shorter
/// one has more than two of the longer one's sixths and at most half of its limbs: where Toom-4/2 can't take it; from so many on where Toom-4/2 can
/// (below, Toom-6/3 is up to 7% slower than Toom-4/2 at some lengths); and from so many on where the shorter one has less than 37% of the longer one's
/// limbs (below, pieces are up to 3% faster at some lengths).
const TOOM63: usize = 124;
const TOOM63_OVER_42: usize = 300;
const TOOM63_NEAR_A_THIRD: usize = 200;

/// From this many limbs of the shorter number on, a product of a longer number in five parts and this one in four ([`toom54`]) is taken where the shorter
/// one has more than three quarters of the longer one's limbs and at most four of its fifths; from so many on where it has more than three fifths (below,
/// Toom-4/3 and Toom-3/2 are up to 2% faster at some lengths).
const TOOM54: usize = 148;
const TOOM54_BELOW: usize = 540;

/// Up to this many limbs of the shorter number, zeros in the longer one are looked for.
const SPARSE: usize = 32;

/// `r += a·x` for the limbs `x`, and an `r` as long as `a`: the limbs that go above it.
///
/// (What goes above is added last: a product then waits for none before it, and the carries of one limb take the processor
/// two steps, not three. Four limbs of `x` at once take a quarter less time than one after the other.)
#[inline(always)]
pub(super) fn add_mul<const W: usize>(r: &mut [u64], a: &[u64], x: &[u64; W]) -> [u64; W] {
    let mut above = [0; W];
    for (r, &a) in r.iter_mut().zip(a) {
        // `r + a·x`
        let (mut low, mut high) = ([0; W], *r);
        for (low, &x) in low.iter_mut().zip(x) {
            (*low, high) = a.carrying_mul(x, high);
        }
        // and what came from below
        let mut carry;
        (*r, carry) = low[0].overflowing_add(above[0]);
        for i in 1..W {
            (above[i - 1], carry) = low[i].carrying_add(above[i], carry);
        }
        above[W - 1] = high + u64::from(carry);
    }
    above
}

/// `r = |a - b|` of the length of `r`, that of `a`, for a `b` no longer: whether `a` is below `b`. The order is found from the highest limbs, and then one
/// difference is taken, in that order. (Nobody can foresee which one it is: the processor chooses the operands, and doesn't guess the way.)
#[inline(always)]
pub(super) fn distance(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let (low, high) = a.split_at(b.len());
    let below = high.iter().all(|&x| x == 0)
        && low
            .iter()
            .rev()
            .zip(b.iter().rev())
            .find(|(x, y)| x != y)
            .is_some_and(|(x, y)| x < y);
    let (x, y) = select_unpredictable(below, (b, low), (low, b));
    let (r, r_high) = r.split_at_mut(b.len());
    let borrow = row(r, x, y, u64::borrowing_sub);
    row_up(r_high, high, borrow, u64::overflowing_sub);
    below
}

/// `r = a·b` for `a` and `b` of one length, and `r` as long as both together: for a caller that knows the length, a short one.
#[inline(always)]
pub(super) fn of_one_length(r: &mut [u64], a: &[u64], b: &[u64]) {
    match core::ptr::eq(a, b) {
        true if matches!(a.len(), 6 | 7) => square_rows(r, a),
        true if few_squared(r, a) => {}
        // (up to five limbs in one loop: rows of a length that the compiler knows are no faster there)
        false if a.len() < 6 && few::<false>(r, a, b) => {}
        false if by_known_length(r, a, b) => {}
        _ => by_rows(r, a, b),
    }
}

/// `r = a·b`, for `r` as long as both together, and `a` no shorter than `b`: [`ROWS`] limbs of `b` at a time, and first those that it has beside whole rows.
#[inline(always)]
fn school(r: &mut [u64], a: &[u64], b: &[u64]) {
    let Some(others) = b.len().checked_sub(1) else {
        return r.fill(0);
    };
    let (n, k) = (a.len(), 1 + others % ROWS);
    let (first, rows) = b.split_at(k);
    few::<false>(&mut r[..n + k], a, first);
    for (i, b) in rows.as_chunks::<ROWS>().0.iter().enumerate() {
        let at = k + ROWS * i;
        by_hand::<ROWS, true>(&mut r[at..at + n + ROWS], b, a);
    }
}

/// [`school`] for lengths that nobody knows before.
#[inline(never)]
fn by_rows(r: &mut [u64], a: &[u64], b: &[u64]) {
    school(r, a, b);
}

/// So many limbs of the shorter number make a row of [`by_hand`] in the schoolbook's product.
const ROWS: usize = 4;

/// The product of two numbers of `N` limbs, which the compiler knows: no loop asks where it ends. Up to [`HALVES`] by the schoolbook, and by halves from there
/// on, `H` limbs and the others.
#[inline(never)]
fn of_length<const N: usize, const H: usize>(r: &mut [u64], a: &[u64], b: &[u64]) {
    let (r, a, b) = (&mut r[..2 * N], &a[..N], &b[..N]);
    if N < HALVES {
        return school(r, a, b);
    }
    let mut middle = [[0; H]; 2];
    karatsuba(r, a, b, false, middle.as_flattened_mut(), |r, a, b| {
        if !by_known_length(r, a, b) {
            school(r, a, b);
        }
    });
}

/// From this many limbs on a product of two numbers of one length that the compiler knows is Karatsuba's.
const HALVES: usize = 12;

/// `r = a·b` by [`of_length`] for two numbers of one length that has one; false for others.
#[inline(always)]
fn by_known_length(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    macro_rules! lengths {
        ($($n:literal)*) => {
            match a.len() {
                $($n => of_length::<$n, { ($n + 1) / 2 }>(r, a, b),)*
                _ => return false,
            }
        };
    }
    lengths!(6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32);
    true
}

/// Below this many limbs nobody asks whether [`sparse`] is the faster way.
const LONG: usize = 32;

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
        let above = add_mul(&mut r[i..end], b, &[x]);
        add_at(r, end, &above);
    }
}

/// `r = a·a`, for `r` twice as long as `a`: the products of two different limbs once, doubled, and each limb's square. The products of two different limbs
/// go four limbs at a time: their products with all limbs above them by [`by_hand`] first, of every four, and then those of the four with each other.
fn square(r: &mut [u64], a: &[u64]) {
    let n = a.len();
    r.fill(0);
    let (fours, rest) = a.as_chunks::<4>();
    for (i, x) in fours.iter().enumerate() {
        let above = &a[4 * i + 4..];
        if !above.is_empty() {
            by_hand::<4, true>(&mut r[8 * i + 4..n + 4 * i + 4], x, above);
        }
    }
    for (i, x) in fours.iter().enumerate() {
        let mut cross = [0; 8];
        add_row::<3>(&mut cross, x[0], x[1..].first_chunk().unwrap());
        add_row::<2>(&mut cross[2..], x[1], x[2..].first_chunk().unwrap());
        add_row::<1>(&mut cross[4..], x[2], x[3..].first_chunk().unwrap());
        add_to(&mut r[8 * i + 1..], &cross[..6]);
    }
    let at = 2 * (n - rest.len()) + 1;
    match *rest {
        [x, y] => {
            let (low, high) = x.carrying_mul(y, 0);
            add_to(&mut r[at..], &[low, high]);
        }
        [x, y, z] => {
            let mut cross = [0; 4];
            add_row::<2>(&mut cross, x, &[y, z]);
            add_row::<1>(&mut cross[2..], y, &[z]);
            add_to(&mut r[at..], &cross);
        }
        _ => {}
    }
    doubled(r, a);
}

/// `r = 2·r` and the square of each limb of `a`, for `r` twice as long as `a`: the last pass of a square, where `r` has the products of two different
/// limbs, each once.
#[inline(always)]
fn doubled(r: &mut [u64], a: &[u64]) {
    let (mut below, mut carry) = (0, false);
    for (r, &x) in r.as_chunks_mut::<2>().0.iter_mut().zip(a) {
        let (low, high) = x.carrying_mul(x, 0);
        let twice = [r[0] << 1 | below, r[1] << 1 | r[0] >> 63];
        below = r[1] >> 63;
        (r[0], carry) = twice[0].carrying_add(low, carry);
        (r[1], carry) = twice[1].carrying_add(high, carry);
    }
}

/// `r = a·a`, for `r` twice as long as `a`, in rows of [`add_mul`]: the products of each four limbs with each other and with all limbs above them, those
/// of each limb above the last four with the limbs above it, and [`doubled`]. [`of_one_length`] takes it for 6 and 7 limbs. In `Nat.powMod` each square
/// waits for the one before, and so this one takes 5% less time than [`few_squared`] at 6 limbs (29.7 ns instead of 31.4) and 4% at 7. A square that
/// nothing waits for takes 9% more (26.4 instead of 24.1).
#[inline(always)]
fn square_rows(r: &mut [u64], a: &[u64]) {
    r.fill(0);
    let (fours, ones) = a.as_chunks::<4>();
    let mut at = 0;
    for x in fours {
        // the four limbs with each other, then with all above them
        let mut own = [0; 6];
        [own[3]] = add_mul(&mut own[..3], &x[1..], &[x[0]]);
        [own[4]] = add_mul(&mut own[2..4], &x[2..], &[x[1]]);
        [own[5]] = add_mul(&mut own[4..5], &x[3..], &[x[2]]);
        let (own_at, end) = (2 * at + 1, at + a.len());
        at += 4;
        let above = add_mul(&mut r[2 * at - 4..end], &a[at..], x);
        r[end..end + 4].copy_from_slice(&above);
        add_to(&mut r[own_at..], &own);
    }
    for (i, &x) in ones.iter().enumerate() {
        let (at, end) = (2 * (at + i) + 1, at + i + a.len());
        [r[end]] = add_mul(&mut r[at..end], &ones[i + 1..], &[x]);
    }
    doubled(r, a);
}

/// How much scratch [`multiply`] needs for numbers of which the longer one has `n` limbs and the shorter at least half of that, or for twice the shorter
/// one's length: what each step takes, the most of the ways that it may take at that length, and what the longest products that it makes need, which
/// are Karatsuba's halves.
fn scratch(mut n: usize) -> usize {
    let mut room = 0;
    while n >= KARATSUBA {
        let mut step = 2 * n.div_ceil(2) + 1;
        if n >= TOOM3.min(TOOM3_SQUARE) {
            step = step.max(9 * (n.div_ceil(3) + 1));
        }
        if n >= TOOM4 {
            step = step.max(toom44_room(n));
        }
        if n >= TOOM6.min(TOOM6_SQUARE) {
            step = step.max(toom66_room(n));
        }
        if n >= TOOM32 {
            step = step.max(toom32_room(n));
        }
        if n >= TOOM43 {
            step = step.max(toom43_room(n));
        }
        if n >= 2 * TOOM63.min(TOOM54) {
            // (Toom-6/3 at `n` twice the shorter number, whose parts are shorter than a quarter of `n`; Toom-5/4 at the longer one, its parts a fifth)
            step = step.max(toom8_room(n.div_ceil(4)));
        }
        if n >= 2 * TOOM42 - 1 {
            // (`toom42`'s three products, of a quarter of the longer number and one more, which is less than the shorter one, half of `n`)
            step = step.max(6 * n.div_ceil(2) + 6);
        }
        room += step;
        n = n.div_ceil(2);
    }
    room
}

/// `a·b`, neither empty.
pub(super) fn product(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if fft::takes(a, b) {
        let mut r = vec![0; a.len() + b.len()];
        fft::product_into(&mut r, a, b);
        super::trim(&mut r);
        return r;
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

/// `r = a·b`, or `r += a·b` for `MORE` where `r` has its limbs up to those that go above `b`'s, which are written: row after row, one for each limb of `b`, of a
/// length that the compiler knows. So a row has no loop, and what goes from one limb to the next stays in the processor's flag: its products' low halves plus the
/// high ones of those before them, and then the sum with the rows before.
#[inline(always)]
fn by_hand<const N: usize, const MORE: bool>(r: &mut [u64], a: &[u64; N], b: &[u64]) {
    let (r, high) = r.split_at_mut(b.len());
    // (what the rows so far have from the limb of the next one on)
    let mut sum = [0; N];
    for (r, &y) in r.iter_mut().zip(b) {
        let products = a.map(|x| x.carrying_mul(y, 0));
        let mut row = [0; N];
        let mut above;
        (row[0], above) = products[0].0.overflowing_add(if MORE { *r } else { 0 });
        for i in 1..N {
            (row[i], above) = products[i].0.carrying_add(products[i - 1].1, above);
        }
        let top = products[N - 1].1 + u64::from(above);
        (*r, above) = row[0].overflowing_add(sum[0]);
        for i in 1..N {
            (sum[i - 1], above) = row[i].carrying_add(sum[i], above);
        }
        sum[N - 1] = top + u64::from(above);
    }
    for (r, x) in high.iter_mut().zip(sum) {
        *r = x;
    }
}

/// [`by_hand`] for a `b` of up to eight limbs, whose products with one limb of `a` are a row; false for others.
#[inline(always)]
fn few<const MORE: bool>(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    match b.len() {
        1 => by_hand::<1, MORE>(r, b.first_chunk().unwrap(), a),
        2 => match a.first_chunk::<2>() {
            // (so often that the two rows get no loop either)
            Some(a) if r.len() == 4 => by_hand::<2, MORE>(r, b.first_chunk().unwrap(), a),
            _ => by_hand::<2, MORE>(r, b.first_chunk().unwrap(), a),
        },
        3 => by_hand::<3, MORE>(r, b.first_chunk().unwrap(), a),
        4 => by_hand::<4, MORE>(r, b.first_chunk().unwrap(), a),
        5 => by_hand::<5, MORE>(r, b.first_chunk().unwrap(), a),
        6 => by_hand::<6, MORE>(r, b.first_chunk().unwrap(), a),
        7 => by_hand::<7, MORE>(r, b.first_chunk().unwrap(), a),
        8 => by_hand::<8, MORE>(r, b.first_chunk().unwrap(), a),
        _ => return false,
    }
    true
}

/// `sum += x·y·β^0`, of the limbs that the rows before have there: `sum` has one limb more than `y`, 0 so far.
#[inline(always)]
fn add_row<const K: usize>(sum: &mut [u64], x: u64, y: &[u64; K]) {
    let products = y.map(|y| x.carrying_mul(y, 0));
    let mut row = [products[0].0; K];
    let mut above = false;
    for i in 1..K {
        (row[i], above) = products[i].0.carrying_add(products[i - 1].1, above);
    }
    let top = products[K - 1].1 + u64::from(above);
    above = false;
    for i in 0..K {
        (sum[i], above) = row[i].carrying_add(sum[i], above);
    }
    sum[K] = top + u64::from(above);
}

/// `r = a·a` in the way of [`by_hand`], for an `a` of `$n` limbs: the products of two different limbs once, in rows of `$k`, doubled, and each limb's
/// square.
macro_rules! square_by_hand {
    ($($name:ident $n:literal: $($k:literal)*;)*) => {$(
        #[inline(always)]
        fn $name(r: &mut [u64; 2 * $n], a: &[u64; $n]) {
            // (`cross[i]` is the limb `i + 1` of these products)
            let mut cross = [0; 2 * $n];
            let mut i = 0;
            $(
                add_row::<$k>(&mut cross[2 * i..], a[i], a[i + 1..].first_chunk().unwrap());
                i += 1;
            )*
            let _ = i;
            let (mut below, mut carry) = (0, false);
            for i in 0..$n {
                let (low, high) = a[i].carrying_mul(a[i], 0);
                let (x, y) = (if i == 0 { 0 } else { cross[2 * i - 1] }, cross[2 * i]);
                (r[2 * i], carry) = (x << 1 | below).carrying_add(low, carry);
                (r[2 * i + 1], carry) = (y << 1 | x >> 63).carrying_add(high, carry);
                below = y >> 63;
            }
        }
    )*}
}

square_by_hand! {
    square2 2: 1;
    square3 3: 2 1;
    square4 4: 3 2 1;
    square5 5: 4 3 2 1;
    square6 6: 5 4 3 2 1;
    square7 7: 6 5 4 3 2 1;
    square8 8: 7 6 5 4 3 2 1;
    square9 9: 8 7 6 5 4 3 2 1;
    square10 10: 9 8 7 6 5 4 3 2 1;
    square11 11: 10 9 8 7 6 5 4 3 2 1;
    square12 12: 11 10 9 8 7 6 5 4 3 2 1;
}

/// `$name(r, a)` for the length of `a`, or `$other`.
macro_rules! by_length {
    ($r:ident, $a:ident: $($n:literal $name:ident),*; $other:expr) => {
        match $a.len() {
            $($n => $name($r.first_chunk_mut().unwrap(), $a.first_chunk().unwrap()),)*
            _ => return $other,
        }
    };
}

/// [`few`] for a square, up to twelve limbs.
#[inline(always)]
fn few_squared(r: &mut [u64], a: &[u64]) -> bool {
    by_length!(r, a: 2 square2, 3 square3, 4 square4, 5 square5, 6 square6, 7 square7, 8 square8; some_squared(r, a));
    true
}

/// [`few_squared`] for more than eight limbs (out of line: the shorter ones have a frame of their own), and one.
#[inline(never)]
fn some_squared(r: &mut [u64], a: &[u64]) -> bool {
    by_length!(r, a: 9 square9, 10 square10, 11 square11, 12 square12; a.len() == 1 && few::<false>(r, a, a));
    true
}

/// `r = a·b` for `r` as long as both together, and `a` no shorter than `b`.
pub(super) fn product_into(r: &mut [u64], a: &[u64], b: &[u64]) {
    if fft::takes(a, b) {
        return fft::product_into(r, a, b);
    }
    write_short_product(r, a, b);
}

/// [`product_into`] without a transform.
#[inline]
fn write_short_product(r: &mut [u64], a: &[u64], b: &[u64]) {
    match b.len() {
        1 => times_limb(r, a, b[0]),
        // (from six limbs on: the shorter products don't pay for the question)
        6.. if !core::ptr::eq(a, b) && by_known_length(r, a, b) => {}
        _ => write_by_length(r, a, b),
    }
}

/// [`write_short_product`] for a `b` of two limbs or more, by the way for its length. (A function of its own: the loops of the shortest products need every
/// register that there is, and the loop for one limb beside them took one: products by 2 and 3 limbs then took 3 to 9% more time.)
#[inline(never)]
fn write_by_length(r: &mut [u64], a: &[u64], b: &[u64]) {
    let same = core::ptr::eq(a, b);
    if same && few_squared(r, a) {
        return;
    }
    if a.len() >= LONG && is_sparse(a, b) {
        return sparse(r, a, b);
    }
    if few::<false>(r, a, b) {
        return;
    }
    if b.len() < KARATSUBA && !same {
        return by_rows(r, a, b);
    }
    // (a square that takes no scratch)
    if same && a.len() < KARATSUBA_SQUARE {
        return square(r, a);
    }
    let mut t = vec![0; scratch(a.len().min(2 * b.len()))];
    multiply(r, a, b, &mut t);
}

/// `r = a·y`, for `r` one limb longer than `a` (GMP's `mpn_mul_1`): each limb's product with the high half of the one before. (Out of line: every product
/// passes the place that asks for it, and would save registers for this loop.)
#[inline(never)]
fn times_limb(r: &mut [u64], a: &[u64], y: u64) {
    let (r, top) = r.split_at_mut(a.len());
    let mut high = 0;
    for (r, &x) in r.iter_mut().zip(a) {
        (*r, high) = x.carrying_mul(y, high);
    }
    top[0] = high;
}

/// `r = a·b`, for `r` as long as both together, `a` no shorter than `b`, and [`scratch`] `t`.
#[inline(never)]
pub(super) fn multiply(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let same = core::ptr::eq(a, b);
    if same && a.len() < KARATSUBA_SQUARE {
        square(r, a);
    } else if !same && by_known_length(r, a, b) {
        // (that was all)
    } else if b.len() < KARATSUBA {
        by_rows(r, a, b);
    } else {
        in_parts(r, a, b, t);
    }
}

/// [`multiply`] for numbers long enough to be cut in parts, whose products are `multiply`'s again. (A function of its own: the short products, which are
/// most of a long one's, then don't pay for the registers and the room that these ways need, 2 to 3% of a product of 64 to 100 limbs.)
#[inline(never)]
fn in_parts(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let (n, m) = (a.len(), b.len());
    let same = core::ptr::eq(a, b);
    let fifth = n.div_ceil(5);
    if m >= TOOM54
        && m > 3 * fifth
        && m <= 4 * fifth
        && 4 * fifth < n
        && (m > 3 * n.div_ceil(4) || m >= TOOM54_BELOW)
    {
        toom54(r, a, b, t);
    } else if m > 3 * n.div_ceil(4) {
        // about one length, most often: as many parts of the one as of the other
        if m < if same { TOOM3_SQUARE } else { TOOM3 } {
            by_halves(r, a, b, t);
        } else if m < TOOM4 {
            toom3(r, a, b, t);
        } else if m < if same { TOOM6_SQUARE } else { TOOM6 } || m <= 5 * n.div_ceil(6) {
            toom44(r, a, b, t);
        } else {
            toom66(r, a, b, t);
        }
    } else if m <= n.div_ceil(2) {
        // (a quarter of `a` is then shorter than `b`, which has a top half)
        let from = if 20 * m >= 9 * n {
            TOOM42
        } else {
            TOOM42_LONGER
        };
        let toom42_fits = m >= from && 5 * m >= 2 * n;
        let sixth = n.div_ceil(6);
        let from63 = if toom42_fits { TOOM63_OVER_42 } else { TOOM63 };
        if m >= from63
            && m > 2 * sixth
            && 5 * sixth < n
            && (100 * m >= 37 * n || m >= TOOM63_NEAR_A_THIRD)
        {
            toom63(r, a, b, t);
        } else if toom42_fits {
            toom42(r, a, b, t);
        } else {
            by_pieces(r, a, b, t);
        }
    } else if m >= TOOM53 && 2 * m >= n + 14 && m <= 3 * n.div_ceil(5) {
        toom53(r, a, b, t);
    } else if m <= 2 * n.div_ceil(3) {
        match m >= TOOM32 && 2 * m >= n + 14 {
            true => toom32(r, a, b, t),
            false => by_halves(r, a, b, t),
        }
    } else {
        match m >= TOOM43 {
            true => toom43(r, a, b, t),
            false => by_halves(r, a, b, t),
        }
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

/// [`multiply`] by the products of the low halves, of the high halves, and of the halves' differences, for a `b` with a high half (GMP's manual,
/// "Karatsuba Multiplication"): the low half's product and the high half's are where they go, and the middle term is added with the sum of the first one's
/// high half and the second one's low half taken once (5 additions of a half's length where there would be 6).
#[inline(always)]
fn karatsuba(
    r: &mut [u64],
    a: &[u64],
    b: &[u64],
    same: bool,
    middle: &mut [u64],
    mut multiply: impl FnMut(&mut [u64], &[u64], &[u64]),
) {
    let h = a.len().div_ceil(2);
    let ((a0, a1), (b0, b1)) = (a.split_at(h), b.split_at(h));
    // whether the product of the differences is below 0
    let below = {
        let (x, rest) = r.split_at_mut(h);
        let below = distance(x, a0, a1);
        if same {
            multiply(middle, x, x);
            false
        } else {
            let y = &mut rest[..h];
            let below = below != distance(y, b0, b1);
            multiply(middle, x, y);
            below
        }
    };
    let (r0, r2) = r.split_at_mut(2 * h);
    multiply(r0, a0, b0);
    multiply(r2, a1, b1);
    // r0 = l0 + h0·β^h, r2 = l2 + h2·β^h; the product is l0 + (t + l0)·β^h + (t + h2)·β^2h + h2·β^3h ± middle·β^h, for t = h0 + l2
    let (l0, rest) = r.split_at_mut(h);
    let (h0, rest) = rest.split_at_mut(h);
    let (l2, h2) = rest.split_at_mut(h);
    let c1 = add_to(l2, h0);
    let c2 = sum(h0, l2, l0);
    let c3 = add_to(l2, h2);
    let up = add_to(l2, &[u64::from(c1) + u64::from(c2)]);
    if !h2.is_empty() {
        add_to(h2, &[u64::from(c1) + u64::from(c3) + u64::from(up)]);
    }
    match below {
        true => add_to(&mut r[h..], middle),
        false => sub_from(&mut r[h..], middle),
    };
}

/// [`multiply`] by [`karatsuba`], with scratch for the middle product and for what the three ask for themselves.
#[inline(never)]
fn by_halves(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let (middle, t) = t.split_at_mut(2 * a.len().div_ceil(2));
    let same = core::ptr::eq(a, b);
    karatsuba(r, a, b, same, middle, |r, a, b| multiply(r, a, b, t));
}

/// The values at 1, −1 and 2 of `a0 + a1·x + a2·x²`, for parts `a0` and `a1` of `k` limbs and `a2` of at most `k`, of `k + 1` limbs each, the one at −1 as its
/// absolute value: whether it's below 0. The one at 2 is twice the one at 1 and `a2`, less `a0`.
fn values(at: [&mut [u64]; 3], a: &[u64], k: usize) -> bool {
    let [one, minus_one, two] = at;
    let (a0, rest) = a.split_at(k);
    let (a1, a2) = rest.split_at(k);
    one[k] = u64::from(sum(&mut one[..k], a0, a2));
    difference(minus_one, one, a1);
    add_to(one, a1);
    two.copy_from_slice(one);
    add_to(two, a2);
    combined::<1, 0, MINUS>(two, a0);
    sign(minus_one)
}

/// [`multiply`] by the products of the values at 0, 1, −1, 2 and ∞ of the two polynomials that have the numbers' thirds as coefficients (GMP's points, its
/// manual's "Toom 3-Way Multiplication"), for a `b` with a high third. The coefficients of the product come from its values at 1, −1 and 2 by the steps of
/// M. Bodrato ("Towards Optimal Toom-Cook Multiplication for Univariate and Multivariate Polynomials in Characteristic 2 and 0", 2007), the sign of the
/// value at −1 taken in its first steps, so that what is halved or divided by 3 is above 0.
fn toom3(r: &mut [u64], a: &[u64], b: &[u64], t: &mut [u64]) {
    let k = a.len().div_ceil(3);
    let (w, same) = (2 * k + 2, core::ptr::eq(a, b));
    let (v1, t) = t.split_at_mut(w);
    let (vm1, t) = t.split_at_mut(w);
    let (v2, t) = t.split_at_mut(w);
    let below = {
        let (x, rest) = r.split_at_mut(k + 1);
        let (y, rest) = rest.split_at_mut(k + 1);
        let z = &mut rest[..k + 1];
        let below = values([&mut *x, &mut *y, &mut *z], a, k);
        if same {
            multiply(v1, x, x, t);
            multiply(vm1, y, y, t);
            multiply(v2, z, z, t);
            false
        } else {
            let (u, t) = t.split_at_mut(3 * (k + 1));
            let (ux, u) = u.split_at_mut(k + 1);
            let (uy, uz) = u.split_at_mut(k + 1);
            let below = below != values([&mut *ux, &mut *uy, &mut *uz], b, k);
            multiply(v1, x, ux, t);
            multiply(vm1, y, uy, t);
            multiply(v2, z, uz, t);
            below
        }
    };
    let (c0, high) = r.split_at_mut(2 * k);
    let (_, c4) = high.split_at_mut(2 * k);
    multiply(c0, &a[..k], &b[..k], t);
    multiply(c4, &a[2 * k..], &b[2 * k..], t);
    interpolate3(r, k, [v1, vm1, v2], below);
}

/// The coefficients of a product of five, `c0` to `c4`, from its values at 1, −1 and 2 (`2k + 2` limbs each; at −1 its absolute value, `below` it's
/// below 0), with `c0` and `c4` in their places in `r` (`k` limbs a part); and `r` the product.
pub(super) fn interpolate3(r: &mut [u64], k: usize, values: [&mut [u64]; 3], below: bool) {
    let [v1, vm1, v2] = values;
    let (c0, high) = r.split_at(2 * k);
    let (_, c4) = high.split_at(2 * k);
    // with c0, …, c4 the coefficients: v1 = c4 + c3 + c2 + c1 + c0, vm1 = ±(c4 − c3 + c2 − c1 + c0), v2 = 16c4 + 8c3 + 4c2 + 2c1 + c0
    // v2 = (v2 − W(−1))/3 = 5c4 + 3c3 + c2 + c1; v1 = (v1 − W(−1))/2 = c3 + c1; vm1 = c0 − W(−1) = −c4 + c3 − c2 + c1
    if below {
        add_to(v2, vm1);
        add_to(v1, vm1);
        add_to(vm1, c0);
    } else {
        sub_from(v2, vm1);
        sub_from(v1, vm1);
        combined::<0, 0, LESS>(vm1, c0);
    }
    exact::<0, 3>(v2);
    exact::<1, 1>(v1);
    // v2 = (v2 + vm1)/2 − 2c4 = 2c3 + c1; vm1 = v1 − vm1 − c4 = c2; v2 = c3; v1 = c1
    add_to(v2, vm1);
    exact::<1, 1>(v2);
    combined::<0, 1, MINUS>(v2, c4);
    combined::<0, 0, LESS>(vm1, v1);
    sub_from(vm1, c4);
    sub_from(v2, v1);
    sub_from(v1, v2);
    // the product: c0 and c4 are in their places, c2 goes into its own, c1 and c3 are added
    r[2 * k..4 * k].copy_from_slice(&vm1[..2 * k]);
    add_at(r, 4 * k, &vm1[2 * k..]);
    add_at(r, k, v1);
    add_at(r, 3 * k, v2);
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
    use super::super::{add_mag, cmp_mag, negate, norm, shl_mag, sub_mag};
    use super::*;
    use crate::random::Random;
    use core::cmp::Ordering::Less;

    /// A magnitude of `n` limbs: random, or with long runs of zeros and of ones.
    fn some_mag(r: &mut Random, n: usize) -> Vec<u64> {
        let kind = r.bits() % 3;
        let run = 1 + r.bits() % 40;
        let mut limb = 0;
        let mut v: Vec<u64> = (0..n)
            .map(|_| {
                if r.bits().is_multiple_of(run) || kind == 0 {
                    limb = match r.bits() % 4 {
                        0 if kind == 1 => 0,
                        1 if kind != 0 => u64::MAX,
                        _ => r.bits(),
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

    /// spec 010 FR2: products are the schoolbook's at and around every length where the algorithm
    /// changes, for numbers of like and of unlike lengths, squares, and all ones (the largest values
    /// that Toom's and Karatsuba's steps carry), of which the product is also known.
    #[test]
    fn products_are_the_schoolbooks() {
        let mut rng = Random::new(0x9216_d5d9_8979_fb1b);
        let edges = [
            6,
            HALVES,
            32,
            KARATSUBA,
            2 * KARATSUBA,
            KARATSUBA_SQUARE,
            TOOM3,
            TOOM3_SQUARE,
            2 * TOOM3,
            3 * TOOM3,
            TOOM4,
            4 * TOOM4 / 3,
            TOOM6,
            TOOM6_SQUARE,
            6 * TOOM6 / 5,
            2 * TOOM42,
            20 * TOOM42 / 9,
            2 * TOOM42_LONGER,
            5 * TOOM42_LONGER / 2,
            2 * TOOM32 - 14,
            3 * TOOM32 / 2,
            4 * TOOM43 / 3,
            3 * TOOM43 / 2,
            2 * TOOM53 - 14,
            5 * TOOM53 / 3,
            2 * TOOM63,
            3 * TOOM63,
            100 * TOOM63_NEAR_A_THIRD / 37,
            2 * TOOM63_OVER_42,
            5 * TOOM54 / 4,
            5 * TOOM54_BELOW / 3,
        ];
        let mut lengths: Vec<usize> = (1..=8).chain([13, 200, 350, 694, 1000]).collect();
        lengths.extend(edges.iter().flat_map(|&n| n - 2..=n + 2));
        for &n in &lengths {
            for m in [
                n,
                n - n / 9,
                5 * n.div_ceil(6) + 1,
                5 * n.div_ceil(6),
                3 * n.div_ceil(4) + 1,
                3 * n.div_ceil(4),
                2 * n.div_ceil(3) + 1,
                2 * n.div_ceil(3),
                3 * n.div_ceil(5) + 1,
                3 * n.div_ceil(5),
                (n + 14).div_ceil(2),
                (n + 14).div_ceil(2) - 1,
                n.div_ceil(2) + 1,
                n.div_ceil(2),
                (9 * n).div_ceil(20),
                (9 * n).div_ceil(20) - 1,
                (37 * n).div_ceil(100),
                (37 * n).div_ceil(100) - 1,
                2 * n.div_ceil(6) + 1,
                2 * n.div_ceil(6),
                4 * n.div_ceil(5),
                4 * n.div_ceil(5) + 1,
                (2 * n).div_ceil(5),
                (2 * n).div_ceil(5) - 1,
                n.div_ceil(3),
                1,
            ] {
                let m = m.clamp(1, n);
                for _ in 0..3 {
                    let (a, b) = (some_mag(&mut rng, n), some_mag(&mut rng, m));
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
            let a = some_mag(&mut rng, n);
            assert!(
                short_product(&a, &a) == by_school(&a, &a.clone()),
                "{n} squared"
            );
        }
    }

    /// `a·b` by the definition: each limb of one times each limb of the other, in 128 bits, all `a.len() + b.len()` limbs.
    fn by_definition(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut r = vec![0; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            let mut above = 0;
            for (j, &y) in b.iter().enumerate() {
                let t = u128::from(x) * u128::from(y) + u128::from(r[i + j]) + above;
                r[i + j] = t as u64;
                above = t >> 64;
            }
            r[i + b.len()] = above as u64;
        }
        r
    }

    /// spec 010 FR2: a product is right over room that held other numbers, as it is inside another product, and with the scratch that a caller gives: each
    /// way writes every limb of it. At the least and at the most lengths that each way takes, beside them where another one does, and squares (spec 014
    /// FR92 for the ways' proofs).
    #[test]
    fn products_over_room_that_held_numbers() {
        let mut rng = Random::new(0x6c1b_9f02_77d4_3a85);
        let mut shapes = vec![
            // Toom-4/2 for half and for 45% and 40% of the longer number, or pieces
            (2 * TOOM42, TOOM42),
            (2 * TOOM42, TOOM42 - 1),
            (20 * TOOM42 / 9, TOOM42),
            (20 * TOOM42 / 9 + 1, TOOM42),
            (5 * TOOM42_LONGER / 2, TOOM42_LONGER),
            (5 * TOOM42_LONGER / 2 + 1, TOOM42_LONGER),
            // Toom-3/2, or Karatsuba
            (2 * TOOM32 - 14, TOOM32),
            (2 * TOOM32 - 14, TOOM32 - 1),
            (2 * TOOM32 - 13, TOOM32),
            // Toom-5/3 and Toom-3/2
            (2 * TOOM53 - 14, TOOM53),
            (2 * TOOM53 - 14, TOOM53 - 1),
            (2 * TOOM53 - 13, TOOM53),
            // Toom-4/3 and Karatsuba
            (4 * TOOM43 / 3, TOOM43),
            (4 * TOOM43 / 3, TOOM43 - 1),
            // Toom-6/3 at half and near a third, and the ways beside it
            (2 * TOOM63, TOOM63),
            (2 * TOOM63, TOOM63 - 1),
            (100 * TOOM63_NEAR_A_THIRD / 37, TOOM63_NEAR_A_THIRD),
            (100 * TOOM63_NEAR_A_THIRD / 37, TOOM63_NEAR_A_THIRD - 1),
            (3 * TOOM63 - 6, TOOM63),
            (2 * TOOM63_OVER_42, TOOM63_OVER_42),
            (2 * TOOM63_OVER_42, TOOM63_OVER_42 - 1),
            // (and at two of the longer number's sixths exactly, where Toom-6/3 may not go: its shorter number would have no third part)
            (3 * TOOM63_NEAR_A_THIRD, TOOM63_NEAR_A_THIRD),
            (3 * TOOM63_NEAR_A_THIRD, TOOM63_NEAR_A_THIRD + 1),
            (3 * TOOM63_NEAR_A_THIRD + 6, TOOM63_NEAR_A_THIRD + 2),
            // Toom-5/4 at four fifths, above three quarters and below
            (5 * TOOM54 / 4, TOOM54),
            (5 * TOOM54 / 4, TOOM54 - 1),
            (5 * TOOM54_BELOW / 3 - 4, TOOM54_BELOW),
            (5 * TOOM54_BELOW / 3 - 4, TOOM54_BELOW - 1),
        ];
        for n in [100, 150, 300, TOOM4 + 20, 4 * TOOM4 / 3] {
            shapes.extend([
                (n, 3 * n.div_ceil(5)),
                (n, 3 * n.div_ceil(5) + 1),
                (n, 2 * n.div_ceil(3)),
                (n, 2 * n.div_ceil(3) + 1),
                (n, 3 * n.div_ceil(4)),
                (n, 3 * n.div_ceil(4) + 1),
                (n, n),
            ]);
        }
        for n in [6 * TOOM6 / 5, 6 * TOOM6 / 5 + 1, 4 * TOOM6 / 3] {
            shapes.extend([(n, 5 * n.div_ceil(6)), (n, 5 * n.div_ceil(6) + 1), (n, n)]);
        }
        for (n, m) in shapes {
            let (a, b) = (some_mag(&mut rng, n), some_mag(&mut rng, m));
            let mut t = vec![0x3333_3333_3333_3333; scratch(n.min(2 * m))];
            let mut r = vec![0x5555_5555_5555_5555; n + m];
            multiply(&mut r, &a, &b, &mut t);
            assert!(r == by_definition(&a, &b), "{n} and {m}");
            if n == m {
                r.fill(0x5555_5555_5555_5555);
                multiply(&mut r, &a, &a, &mut t);
                assert!(r == by_definition(&a, &a), "{n} squared");
            }
        }
    }

    /// spec 010 FR2: products and squares of two numbers of one length, by the way that `Nat.powMod` takes and by every number's own, and the square in rows at
    /// every length, are what the definition gives (each limb of one times each limb of the other, in 128 bits), over limbs that weren't 0: at every length
    /// that has a function of its own, and past the last one. Numbers whose halves are alike are among them, and those with one half of zeros.
    #[test]
    fn products_of_one_length_are_by_definition() {
        let mut rng = Random::new(0x2f3c_66a1_90d7_be45);
        for n in 1..=70 {
            for k in 0..if n <= 34 { 40 } else { 12 } {
                let mut number = || {
                    let mut x = some_mag(&mut rng, n);
                    let h = n.div_ceil(2);
                    match k {
                        0 => x.fill(u64::MAX),
                        // (the lower half and the higher one: equal, a limb apart, and the one or the other of zeros alone)
                        1 | 2 => x.copy_within(..n - h, h),
                        3 => x[..h].fill(0),
                        4 => x[h..].fill(0),
                        _ => {}
                    }
                    if k == 2 {
                        x[h / 2] ^= 1;
                    }
                    x
                };
                let (a, b) = (number(), number());
                let right = by_definition(&a, &b);
                let mut r = vec![0x5555_5555_5555_5555; 2 * n];
                of_one_length(&mut r, &a, &b);
                assert!(r == right, "{n} limbs");
                r.fill(0x5555_5555_5555_5555);
                write_short_product(&mut r, &a, &b);
                assert!(r == right, "{n} limbs, as every number");
                let mut room = vec![0x5555_5555_5555_5555; scratch(n)];
                r.fill(0x5555_5555_5555_5555);
                multiply(&mut r, &a, &b, &mut room);
                assert!(r == right, "{n} limbs, as a longer one's part");
                let square = by_definition(&a, &a);
                r.fill(0x5555_5555_5555_5555);
                of_one_length(&mut r, &a, &a);
                assert!(r == square, "{n} limbs squared");
                r.fill(0x5555_5555_5555_5555);
                square_rows(&mut r, &a);
                assert!(r == square, "{n} limbs squared in rows");
            }
        }
    }

    /// spec 010 FR2: the schoolbook's product, with what the shorter number has beside whole rows first, is what the definition gives: for every shorter
    /// length up to 18 limbs, none among them.
    #[test]
    fn products_by_rows_are_by_definition() {
        let mut rng = Random::new(0x71c8_02de_5b39_4a6f);
        for m in 0..=18 {
            for n in [m, m + 1, m + 5, 2 * m + 3, 40] {
                for _ in 0..8 {
                    let (a, b) = (some_mag(&mut rng, n), some_mag(&mut rng, m));
                    let mut r = vec![0x5555_5555_5555_5555; n + m];
                    by_rows(&mut r, &a, &b);
                    assert!(r == by_definition(&a, &b), "{n} by {m} limbs");
                }
            }
        }
    }

    /// spec 010 FR2: how far two numbers are apart, and which one is below: the longer one is below only where its limbs above the other one are 0, and then
    /// they're 0 in the answer; and it borrows from them where it has some.
    #[test]
    fn numbers_apart_go_by_their_order() {
        let mut rng = Random::new(0x5d0c_93b7_1ea4_6f28);
        for n in 1..=12 {
            for m in 1..=n {
                for k in 0..60 {
                    let mut a = some_mag(&mut rng, n);
                    let mut b = some_mag(&mut rng, m);
                    if k % 3 > 0 {
                        // (the longer one no longer by its value, and by a limb the larger one, the smaller one, or neither)
                        a[m..].fill(0);
                        a[..m].copy_from_slice(&b);
                        a[k % m] = a[k % m].wrapping_add([0, 1, u64::MAX][k / 3 % 3]);
                    }
                    if k % 5 == 0 {
                        b[m - 1] = 0;
                    }
                    let (x, y) = (norm(&a), norm(&b));
                    let right = match cmp_mag(x, y) {
                        Less => sub_mag(y, x),
                        _ => sub_mag(x, y),
                    };
                    let mut r = vec![0x5555_5555_5555_5555; n];
                    let below = distance(&mut r, &a, &b);
                    assert_eq!(below, cmp_mag(x, y) == Less, "{n} and {m} limbs");
                    assert_eq!(norm(&r), right, "{n} and {m} limbs");
                }
            }
        }
    }

    /// spec 010 FR2, spec 014 FR49: products of a number that is mostly zeros by a short one, with
    /// carries that go up past the short one's limbs, and at the edge of what counts as mostly.
    #[test]
    fn products_of_mostly_zeros() {
        let mut rng = Random::new(0x3c6e_f372_fe94_f82b);
        for n in [8, 9, 64, 129, 1000, 9519] {
            for m in [1, 2, 3, 13, SPARSE, SPARSE + 1] {
                for others in [1, n / 200 + 1, n / 8 - 1, n / 8, n / 8 + 1] {
                    let mut a = vec![0; n];
                    a[n - 1] = 1;
                    for _ in 0..others {
                        let at = rng.below(n);
                        a[at] = [u64::MAX, rng.bits()][at % 2];
                    }
                    for b in [vec![u64::MAX; m], some_mag(&mut rng, m)] {
                        assert!(short_product(&a, &b) == by_school(&a, &b), "{n} and {m}");
                    }
                }
            }
        }
        assert!(is_sparse(&[0, 0, 0, 0, 0, 0, 0, 0, 5], &[1, 2]));
        assert!(!is_sparse(&[0, 0, 0, 0, 0, 0, 0, 5], &[1, 2]));
    }

    /// spec 010 FR2: Toom's exact quotients by `2^S·D`, for each `D` that divides `β − 1` and each `S` that its steps take, are the quotients of
    /// multiples of numbers of every size, and `sign` gives the absolute value of a value below 0 and says that it is.
    #[test]
    fn exact_quotients_and_signs() {
        let mut rng = Random::new(0xd131_0ba6_98df_b5ac);
        for _ in 0..2000 {
            let n = 1 + rng.below(9);
            let mut q = some_mag(&mut rng, n);
            // (room for 120 times it, and for a sign; or the highest limb used, too)
            match rng.below(2) {
                0 => q.extend([0, 0]),
                _ => q.push(rng.bits() >> 8),
            }
            let times = |d: u64| {
                let mut x = by_school(&q, &[d]);
                x.resize(q.len(), 0);
                x
            };
            let mut x = times(3);
            exact::<0, 3>(&mut x);
            assert!(x == q, "{q:x?} by 3");
            let mut x = times(6);
            exact::<1, 3>(&mut x);
            assert!(x == q, "{q:x?} by 6");
            let mut x = times(24);
            exact::<3, 3>(&mut x);
            assert!(x == q, "{q:x?} by 24");
            let mut x = times(60);
            exact::<2, 15>(&mut x);
            assert!(x == q, "{q:x?} by 60");
            let mut x = times(2);
            exact::<1, 1>(&mut x);
            assert!(x == q, "{q:x?} by 2");
            for below in [false, true] {
                let mut y = q.clone();
                y.push(0);
                if below {
                    negate(&mut y);
                }
                let mut z = q.clone();
                z.push(0);
                assert!(sign(&mut y) == below && y == z, "{q:x?} {below}");
            }
        }
    }
}
