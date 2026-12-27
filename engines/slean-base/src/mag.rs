//! Arithmetic on the magnitudes of big numbers: little-endian `u64` limbs without leading zeros
//! (zero has none). Compiled code, the terms, the kernel and `Meta` compute with it, most of them by the
//! numbers of [`number`](crate::number) (spec 014 FR92). Lean computes with GMP in all of them; the
//! results are the same for every input (spec 010 FR2).

use core::cmp::Ordering as Ord;

mod bits;
mod decimal;
mod div;
mod fft;
mod gcd;
mod halves;
mod mul;
mod pow_mod;
mod sqrt;
mod toom;

pub use bits::{
    append_into, bits_at, count_ones, digits_by_bits, extract_into, hash_bits, keep_low, limbs_for,
    low_mag_into, neg_low, not_low, ones_above, reverse_into, rotate_into, shl_low_into,
    sub_low_into, trailing_zeros,
};
use div::{div_2by1, div_limb, reciprocal};

pub use decimal::{decimal_room, from_decimal, from_decimal_into, to_decimal, word_from_decimal};
pub use div::{
    div_mag_into, div_room, divrem_mag, divrem_mag_into, exact_mag_into, in_room, rem_limb,
    rem_mag_into,
};
pub use gcd::{gcd_limb, gcd_mag_into, gcd_room, gcd_wide};
pub use pow_mod::{pow_mod_into, pow_mod_mag};
pub use sqrt::{sqrt_mag, sqrt_mag_into};

/// Takes the leading zero limbs off.
#[inline]
pub fn trim(v: &mut Vec<u64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

/// `s` without its leading zero limbs.
fn norm(s: &[u64]) -> &[u64] {
    let mut n = s.len();
    while n > 0 && s[n - 1] == 0 {
        n -= 1;
    }
    &s[..n]
}

/// `f()`, out of line: the long way of a function whose short answers would save registers and take room on the stack for it.
#[inline(never)]
pub fn apart<T>(f: impl FnOnce() -> T) -> T {
    f()
}

/// The number with these limbs in 128 bits, where there are at most two of them. A `Nat` is an object from 2^63 on and an `Int` from 2^31 on (a count of
/// nanoseconds, a sum of money), and nearly all of these are that small: what's computed of them needs no limbs in memory of their own. The same comes
/// out as by their limbs (spec 010 FR2, `proofs/wide-ints`).
#[inline(always)]
pub fn wide_mag(m: &[u64]) -> Option<u128> {
    Some(match *m {
        [] => 0,
        [n] => n.into(),
        [low, high] => u128::from(high) << 64 | u128::from(low),
        _ => return None,
    })
}

/// The order of two magnitudes.
pub fn cmp_mag(a: &[u64], b: &[u64]) -> Ord {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ord::Equal
}

/// A number of at most `n` limbs that `f` writes into the room it's given, which has only zeros, and of which it says how many limbs it takes:
/// each function here is one that writes into room that its caller has, and what gives a `Vec` takes the room for it once.
fn made(n: usize, f: impl FnOnce(&mut [u64]) -> usize) -> Vec<u64> {
    let mut r = vec![0; n];
    let n = f(&mut r);
    r.truncate(n);
    r
}

pub fn add_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len().max(b.len()) + 1, |r| add_mag_into(a, b, r))
}

/// [`add_mag`] into `out` (at least `max(a, b) + 1` limbs): the result's length.
pub fn add_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let n = a.len();
    if sum(&mut out[..n], a, b) {
        out[n] = 1;
        return n + 1;
    }
    n
}

/// `a - b`, requires `a >= b`.
pub fn sub_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len(), |r| sub_mag_into(a, b, r))
}

/// [`sub_mag`] into `out` (at least `a.len()` limbs), `a >= b`: the result's length, without
/// leading zeros.
pub fn sub_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let out = &mut out[..a.len()];
    difference(out, a, b);
    norm(out).len()
}

/// [`sub_mag_into`] for any two numbers: none where `b` is the larger one.
#[inline(always)]
pub fn try_sub_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> Option<usize> {
    if b.len() > a.len() {
        return None;
    }
    let out = &mut out[..a.len()];
    let less = difference(out, a, b);
    (!less).then(|| norm(out).len())
}

/// So many limbs a turn of the loops below takes: what goes from one limb to the next stays in the processor's flag within a turn, and has to be
/// kept for the next one. (What a number has beside whole turns goes by itself first, and up to three turns of four.)
const TURN: usize = 16;

/// `r[i] = step(a[i], b[i], what came from below)` for slices of one length, from the lowest limb up: what goes above the last one. `step` is
/// `u64::carrying_add` or `u64::borrowing_sub`.
#[inline(always)]
fn row(r: &mut [u64], a: &[u64], b: &[u64], step: impl Fn(u64, u64, bool) -> (u64, bool)) -> bool {
    let k = r.len() % TURN;
    let ((r_low, r), (a_low, a), (b_low, b)) = (r.split_at_mut(k), a.split_at(k), b.split_at(k));
    let above = turns::<4>(r_low, a_low, b_low, false, &step);
    turns::<TURN>(r, a, b, above, &step)
}

/// [`row`], in turns of `N` limbs, for what comes from below them.
#[inline(always)]
fn turns<const N: usize>(
    r: &mut [u64],
    a: &[u64],
    b: &[u64],
    mut above: bool,
    step: &impl Fn(u64, u64, bool) -> (u64, bool),
) -> bool {
    let k = r.len() % N;
    let ((r_low, r), (a_low, a), (b_low, b)) = (r.split_at_mut(k), a.split_at(k), b.split_at(k));
    for ((r, &a), &b) in r_low.iter_mut().zip(a_low).zip(b_low) {
        (*r, above) = step(a, b, above);
    }
    let turns = r.as_chunks_mut::<N>().0.iter_mut();
    for ((r, a), b) in turns.zip(a.as_chunks::<N>().0).zip(b.as_chunks::<N>().0) {
        for i in 0..N {
            (r[i], above) = step(a[i], b[i], above);
        }
    }
    above
}

/// [`row`] for an `r` that is `a` itself.
#[inline(always)]
fn row_to(r: &mut [u64], b: &[u64], step: impl Fn(u64, u64, bool) -> (u64, bool)) -> bool {
    let k = r.len() % TURN;
    let ((r_low, r), (b_low, b)) = (r.split_at_mut(k), b.split_at(k));
    let above = turns_to::<4>(r_low, b_low, false, &step);
    turns_to::<TURN>(r, b, above, &step)
}

/// [`turns`] for an `r` that is `a` itself.
#[inline(always)]
fn turns_to<const N: usize>(
    r: &mut [u64],
    b: &[u64],
    mut above: bool,
    step: &impl Fn(u64, u64, bool) -> (u64, bool),
) -> bool {
    let k = r.len() % N;
    let ((r_low, r), (b_low, b)) = (r.split_at_mut(k), b.split_at(k));
    for (r, &b) in r_low.iter_mut().zip(b_low) {
        (*r, above) = step(*r, b, above);
    }
    let turns = r.as_chunks_mut::<N>().0.iter_mut();
    for (r, b) in turns.zip(b.as_chunks::<N>().0) {
        for i in 0..N {
            (r[i], above) = step(r[i], b[i], above);
        }
    }
    above
}

/// `r = step(a, 1)` where `above` says so, and on for as long as something goes above; the limbs past that are those of `a`. What goes above the last
/// one. `step` is `u64::overflowing_add` or `u64::overflowing_sub`.
#[inline(always)]
fn row_up(
    r: &mut [u64],
    a: &[u64],
    mut above: bool,
    step: impl Fn(u64, u64) -> (u64, bool),
) -> bool {
    let mut n = 0;
    while above && n < a.len() {
        (r[n], above) = step(a[n], 1);
        n += 1;
    }
    if n < a.len() {
        r[n..].copy_from_slice(&a[n..]);
    }
    above
}

/// [`row_up`] for an `r` that is `a` itself.
#[inline(always)]
fn row_up_to(r: &mut [u64], mut above: bool, step: impl Fn(u64, u64) -> (u64, bool)) -> bool {
    for r in r {
        if !above {
            break;
        }
        (*r, above) = step(*r, 1);
    }
    above
}

/// `r = a + b` of the length of `r`, that of `a`, for a `b` no longer: the carry out of it.
#[inline(always)]
fn sum(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let (r, r_high) = r.split_at_mut(b.len());
    let (a, a_high) = a.split_at(b.len());
    let carry = row(r, a, b, u64::carrying_add);
    row_up(r_high, a_high, carry, u64::overflowing_add)
}

/// `r += a`, for an `r` at least as long as `a`: the carry out of it.
#[inline(always)]
fn add_to(r: &mut [u64], a: &[u64]) -> bool {
    let (r, high) = r.split_at_mut(a.len());
    let carry = row_to(r, a, u64::carrying_add);
    row_up_to(high, carry, u64::overflowing_add)
}

/// `r -= a`, for an `r` at least as long as `a`: the borrow out of it.
#[inline(always)]
fn sub_from(r: &mut [u64], a: &[u64]) -> bool {
    let (r, high) = r.split_at_mut(a.len());
    let borrow = row_to(r, a, u64::borrowing_sub);
    row_up_to(high, borrow, u64::overflowing_sub)
}

/// `r = a - b` of the length of `r`, that of `a`, for a `b` no longer: the borrow out of it.
#[inline(always)]
fn difference(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let (r, r_high) = r.split_at_mut(b.len());
    let (a, a_high) = a.split_at(b.len());
    let borrow = row(r, a, b, u64::borrowing_sub);
    row_up(r_high, a_high, borrow, u64::overflowing_sub)
}

/// `r = a - r` for an `r` as long as `a` that is no greater: the result's length, without leading zeros.
pub fn sub_to(a: &[u64], r: &mut [u64]) -> usize {
    let r = &mut r[..a.len()];
    let borrow = row_to(r, a, |r, a, borrow| a.borrowing_sub(r, borrow));
    debug_assert!(!borrow);
    norm(r).len()
}

/// `r = -r`, modulo a power of `β`.
fn negate(r: &mut [u64]) {
    let mut carry = true;
    for r in r {
        (*r, carry) = (!*r).overflowing_add(u64::from(carry));
    }
}

/// `r += x·β^at`, for an `x` whose limbs past the end of `r` are 0.
pub fn add_at(r: &mut [u64], at: usize, x: &[u64]) {
    let r = &mut r[at..];
    let (x, past) = x.split_at(x.len().min(r.len()));
    debug_assert!(past.iter().all(|&x| x == 0));
    let carry = add_to(r, x);
    debug_assert!(!carry);
}

/// [`mul_mag`] into `out` (at least `a.len() + b.len()` limbs): the result's length, without
/// leading zeros. Nothing is allocated for a short number. (Inline: the runtime's product of two numbers calls it, and a call more costs a short
/// product 1.3 to 2 ns, 5 to 8% at 2 to 4 limbs.)
#[inline]
pub fn mul_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if b.is_empty() {
        return 0;
    }
    let out = &mut out[..a.len() + b.len()];
    mul::product_into(out, a, b);
    norm(out).len()
}

/// `a · b`.
pub fn mul_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    mul::product(a, b)
}

/// `r = a·2^k` for `k < 64` and an `r` as long as `a`: the bits that go above it. (Inlined into each caller: its loop is short, and a call costs a tenth
/// of it on a few limbs.)
#[inline(always)]
fn shl_into(r: &mut [u64], a: &[u64], k: u32) -> u64 {
    let (Some((&first, high)), Some(&last)) = (a.split_first(), a.last()) else {
        return 0;
    };
    if k == 0 {
        r.copy_from_slice(a);
        return 0;
    }
    r[0] = first << k;
    for ((r, &x), &below) in r[1..].iter_mut().zip(high).zip(a) {
        *r = x << k | below >> (64 - k);
    }
    last >> (64 - k)
}

/// `r = ⌊a / 2^k⌋` for `k < 64` and an `r` as long as `a`. (Inlined into each caller, as [`shl_into`] is: where the code generation units put it
/// out of line, a shift to the right of a few limbs and a quotient take a call more.)
#[inline(always)]
fn shr_into(r: &mut [u64], a: &[u64], k: u32) {
    let Some((&last, low)) = a.split_last() else {
        return;
    };
    if k == 0 {
        return r.copy_from_slice(a);
    }
    for ((r, &x), &above) in r.iter_mut().zip(low).zip(&a[1..]) {
        *r = x >> k | above << (64 - k);
    }
    r[low.len()] = last >> k;
}

/// `a · 2^k`.
pub fn shl_mag(a: &[u64], k: usize) -> Vec<u64> {
    made(shl_room(a, k), |r| shl_mag_into(a, k, r))
}

/// The most limbs that [`shl_mag`] can have.
pub fn shl_room(a: &[u64], k: usize) -> usize {
    if a.is_empty() {
        0
    } else {
        a.len() + k.div_ceil(64)
    }
}

/// [`shl_mag`] into `out` (at least [`shl_room`] limbs, all 0): the result's length.
pub fn shl_mag_into(a: &[u64], k: usize, out: &mut [u64]) -> usize {
    if a.is_empty() {
        return 0;
    }
    let (w, n) = (k / 64, k / 64 + a.len());
    let above = shl_into(&mut out[w..n], a, (k % 64) as u32);
    if above == 0 {
        return n;
    }
    out[n] = above;
    n + 1
}

/// `⌊a / 2^k⌋`.
pub fn shr_mag(a: &[u64], k: usize) -> Vec<u64> {
    made(a.len().saturating_sub(k / 64), |r| shr_mag_into(a, k, r))
}

/// [`shr_mag`] into `out` (at least the limbs of `a` that a shift by whole limbs leaves): the result's length.
pub fn shr_mag_into(a: &[u64], k: usize, out: &mut [u64]) -> usize {
    let a = a.get(k / 64..).unwrap_or_default();
    let out = &mut out[..a.len()];
    shr_into(out, a, (k % 64) as u32);
    norm(out).len()
}

/// `a &&& b`
pub fn and_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len().min(b.len()), |r| and_mag_into(a, b, r))
}

/// [`and_mag`] into `out` (at least as long as the shorter one): the result's length.
pub fn and_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let out = &mut out[..a.len().min(b.len())];
    for ((r, a), b) in out.iter_mut().zip(a).zip(b) {
        *r = a & b;
    }
    norm(out).len()
}

/// `a ||| b`
pub fn or_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len().max(b.len()), |r| or_mag_into(a, b, r))
}

/// [`or_mag`] into `out` (at least as long as the longer one): the result's length.
pub fn or_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    of_both(a, b, out, |a, b| a | b)
}

/// `a ^^^ b`
pub fn xor_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    made(a.len().max(b.len()), |r| xor_mag_into(a, b, r))
}

/// [`xor_mag`] into `out` (at least as long as the longer one): the result's length.
pub fn xor_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    of_both(a, b, out, |a, b| a ^ b)
}

/// `f` of the limbs of `a` and `b` into `out`, for an `f` that gives `x` of `x` and 0: the longer one's own limbs above those that both have.
#[inline(always)]
fn of_both(a: &[u64], b: &[u64], out: &mut [u64], f: impl Fn(u64, u64) -> u64) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let out = &mut out[..a.len()];
    let (low, high) = out.split_at_mut(b.len());
    for ((r, &a), &b) in low.iter_mut().zip(a).zip(b) {
        *r = f(a, b);
    }
    high.copy_from_slice(&a[b.len()..]);
    norm(out).len()
}

/// The bits of `a`, 0 for zero.
pub fn bit_length(a: &[u64]) -> usize {
    match a.last() {
        None => 0,
        Some(&top) => (a.len() - 1) * 64 + (64 - top.leading_zeros() as usize),
    }
}

/// Whether bit `i` of `a` is set: none is past its end.
pub fn bit(a: &[u64], i: usize) -> bool {
    a.get(i / 64).is_some_and(|l| l >> (i % 64) & 1 == 1)
}

/// `base ^ e`, zero to the zeroth power being one, as in Lean.
pub fn pow_mag(base: &[u64], e: usize) -> Vec<u64> {
    match e {
        // (a product comes in room of its own)
        2 if base.first().is_some_and(|&x| x != 0) => mul_mag(base, base),
        _ => made(pow_room(base, e), |out| pow_mag_into(base, e, out)),
    }
}

/// The most limbs that [`pow_mag`] can have, and one more: the limbs of two numbers whose product it is.
pub fn pow_room(base: &[u64], e: usize) -> usize {
    match log2_exact(base) {
        Some(k) => k * e / 64 + 1,
        None => (bit_length(base) * e).div_ceil(64) + 1,
    }
}

/// [`pow_mag`] into `out` (at least [`pow_room`] limbs, all 0): the result's length. The powers of two are taken out, however big, and come back as a shift;
/// what's odd is squared from the top bit of `e` on, so that every other product is one by the base, and each product takes the room of the one
/// before the last (as GMP's `mpz_pow_ui` does: "Powering Algorithms" in its manual). The last one goes to `out` itself where no twos come back.
pub fn pow_mag_into(base: &[u64], e: usize, out: &mut [u64]) -> usize {
    let base = norm(base);
    if base.is_empty() || e == 0 {
        out[0] = u64::from(e == 0);
        return usize::from(e == 0);
    }
    // (one square alone takes whole limbs of zeros out, and no others: that makes the number shorter, and no bit has to move)
    let twos = match twos(base) {
        k if e == 2 => k / 64 * 64,
        k => k,
    };
    let (word, moved);
    let odd = match (twos % 64, base) {
        (0, _) => &base[twos / 64..],
        // (a word's odd part in a word)
        (k, &[x]) => {
            word = [x >> k];
            &word[..]
        }
        _ => {
            moved = shr_mag(base, twos);
            &moved[..]
        }
    };
    if *odd == [1] {
        return shl_mag_into(odd, twos * e, out);
    }
    // the power for the bits of `e` from the bit `i` on: that of a word in two words for as long as these hold it
    let mut i = e.ilog2();
    let words;
    let first = match *odd {
        [x] => {
            let mut p = u128::from(x);
            while i > 0
                && let Some(square) = p.checked_mul(p)
                && let Some(q) =
                    square.checked_mul(if e >> (i - 1) & 1 == 1 { x.into() } else { 1 })
            {
                (p, i) = (q, i - 1);
            }
            words = [p as u64, (p >> 64) as u64];
            norm(&words)
        }
        _ => odd,
    };
    let mut left = i + (e & ((1 << i) - 1)).count_ones();
    match left {
        0 => return shl_mag_into(first, twos * e, out),
        1 if twos == 0 => return mul_mag_into(first, first, out),
        _ => {}
    }
    // (a power of the odd part, and a product of two that's to be one of them, whose lengths make at most two limbs more than it has)
    let room = bit_length(odd) * e / 64 + 3;
    in_room(2 * room, |both| {
        let (mut r, mut next) = both.split_at_mut(room);
        // `r`'s limbs, none before the first product
        let mut n = 0;
        while i > 0 {
            i -= 1;
            for by_base in [false, true] {
                if by_base && e >> i & 1 == 0 {
                    continue;
                }
                let a = if n == 0 { first } else { &r[..n] };
                let b = if by_base { odd } else { a };
                left -= 1;
                if left == 0 && twos == 0 {
                    return mul_mag_into(a, b, out);
                }
                n = mul_mag_into(a, b, next);
                core::mem::swap(&mut r, &mut next);
            }
        }
        shl_mag_into(&r[..n], twos * e, out)
    })
}

/// How often two divides `a`, which isn't 0.
fn twos(a: &[u64]) -> usize {
    let zeros = a.iter().take_while(|&&x| x == 0).count();
    64 * zeros + a[zeros].trailing_zeros() as usize
}

/// `k` where `a` is `2^k`.
pub fn log2_exact(a: &[u64]) -> Option<usize> {
    let (top, low) = a.split_last()?;
    let is = top.is_power_of_two() && low.iter().all(|&x| x == 0);
    is.then(|| 64 * low.len() + top.trailing_zeros() as usize)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR92: a power of zero or one, which have no odd part to square.
    #[test]
    fn powers_of_zero_and_one() {
        assert_eq!(pow_mag(&[], 0), vec![1]);
        assert_eq!(pow_mag(&[], 5), Vec::<u64>::new());
        assert_eq!(pow_mag(&[0, 0], 5), Vec::<u64>::new());
        assert_eq!(pow_mag(&[1], usize::MAX), vec![1]);
        for e in 0..40 {
            let right = vec![7u64.pow(3) << 10; 1].repeat(e);
            let right = right.iter().fold(vec![1], |r, &x| mul_mag(&r, &[x]));
            assert_eq!(pow_mag(&[7u64.pow(3) << 10], e), right);
        }
    }
}
