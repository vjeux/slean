//! Numbers of `w` bits, as `BitVec w` has them, and what's asked for bit by bit: what stays of a number below a bit, complements, bits turned round or
//! counted, digits that are bits. Each goes over the limbs once; `proofs/big-numbers` proves what comes out.

use super::{bit_length, norm, shl_into, shl_mag_into, shr_mag_into, sub_from, sub_mag_into};
use super::{cmp_mag, twos};
use core::cmp::Ordering;

/// How many limbs `w` bits take.
pub fn limbs_for(w: usize) -> usize {
    w.div_ceil(64)
}

/// `x mod 2^w` in the place of `x`: its length.
pub fn keep_low(x: &mut [u64], w: usize) -> usize {
    let n = x.len().min(w / 64);
    if let Some((top, above)) = x[n..].split_first_mut() {
        *top &= (1 << (w % 64)) - 1;
        above.fill(0);
    }
    norm(x).len()
}

/// `a mod 2^w` into `out` (at least as many limbs as `a` has, or as `2^w` has): its length.
pub fn low_mag_into(a: &[u64], w: usize, out: &mut [u64]) -> usize {
    let n = a.len().min(w / 64 + 1);
    out[..n].copy_from_slice(&a[..n]);
    keep_low(&mut out[..n], w)
}

/// `2^w - 1 - x mod 2^w` in the place of `x` (at least [`limbs_for`] of `w`): its length.
pub fn not_low(x: &mut [u64], w: usize) -> usize {
    for x in &mut x[..limbs_for(w)] {
        *x = !*x;
    }
    keep_low(x, w)
}

/// `-x mod 2^w` in the place of `x` (at least [`limbs_for`] of `w`): its length.
pub fn neg_low(x: &mut [u64], w: usize) -> usize {
    // (`2^w - 1 - (x - 1)`, and from 0 `2^w - 1 - (β^n - 1)`, which has nothing below the bit `w`)
    sub_from(x, &[1]);
    not_low(x, w)
}

/// `(x - y) mod 2^w` for two numbers of `w` bits, into `out` ([`limbs_for`] of `w`, all 0): its length.
pub fn sub_low_into(x: &[u64], y: &[u64], w: usize, out: &mut [u64]) -> usize {
    if cmp_mag(x, y) != Ordering::Less {
        return sub_mag_into(x, y, out);
    }
    sub_mag_into(y, x, out);
    neg_low(out, w)
}

/// `x·2^s mod 2^w` into `out` (one limb more than [`limbs_for`] of `w`, all 0): its length.
pub fn shl_low_into(x: &[u64], s: usize, w: usize, out: &mut [u64]) -> usize {
    // (nothing of `x` from the bit `w - s` on stays)
    let n = x.len().min(limbs_for(w.saturating_sub(s)));
    let n = shl_mag_into(&x[..n], s, out);
    keep_low(&mut out[..n], w)
}

/// The `w` bits of `x` from the bit `s` on into `out` (one limb more than [`limbs_for`] of `w`): the length.
pub fn extract_into(x: &[u64], s: usize, w: usize, out: &mut [u64]) -> usize {
    let n = x.len().min(limbs_for(s.saturating_add(w)));
    let n = shr_mag_into(&x[..n], s, out);
    keep_low(&mut out[..n], w)
}

/// `x·2^s + y` for a `y` below `2^s` and an `x` that isn't 0, into `out` ([`super::shl_room`], all 0): its length.
pub fn append_into(x: &[u64], y: &[u64], s: usize, out: &mut [u64]) -> usize {
    let n = shl_mag_into(x, s, out);
    for (out, y) in out.iter_mut().zip(y) {
        *out |= y;
    }
    n
}

/// The bits of `x` from the bit `low` on, and above them, at the bit `w - low`, its lowest `low`, into `out` ([`limbs_for`] of `w`, all 0), for an `x`
/// below `2^w`: its length. ([`super::shr_mag_into`] and [`shl_low_into`] in one room: they meet in one limb at most.)
pub fn rotate_into(x: &[u64], low: usize, w: usize, out: &mut [u64]) -> usize {
    shr_mag_into(x, low, out);
    let (at, n) = ((w - low) / 64, x.len().min(limbs_for(low)));
    if n > 0 {
        let below = out[at];
        let above = shl_into(&mut out[at..at + n], &x[..n], ((w - low) % 64) as u32);
        out[at] |= below;
        if let Some(out) = out.get_mut(at + n) {
            *out = above;
        }
    }
    keep_low(out, w)
}

/// `x mod 2^w` with 1 in the bits from there to the bit `v`, in the place of `x` (at least [`limbs_for`] of `v`): its length. (What a number below zero
/// is in more bits.)
pub fn ones_above(x: &mut [u64], w: usize, v: usize) -> usize {
    not_low(x, w);
    not_low(x, v)
}

/// The `w` bits of `x` the other way round into `out` ([`limbs_for`] of `w`, all 0): the length.
pub fn reverse_into(x: &[u64], w: usize, out: &mut [u64]) -> usize {
    // (`x` ends at the top of the room before it's turned round)
    shl_mag_into(x, out.len() * 64 - w, out);
    out.reverse();
    for x in out.iter_mut() {
        *x = x.reverse_bits();
    }
    norm(out).len()
}

/// How many bits of `x` are 1.
pub fn count_ones(x: &[u64]) -> usize {
    x.iter().map(|x| x.count_ones() as usize).sum()
}

/// How often two divides `x`; none for 0.
pub fn trailing_zeros(x: &[u64]) -> Option<usize> {
    let x = norm(x);
    (!x.is_empty()).then(|| twos(x))
}

/// The `k` bits of `x` from the bit `i` on, 0 past its end, for a `k` from 1 to 64.
pub fn bits_at(x: &[u64], i: usize, k: usize) -> u64 {
    let limb = |n| x.get(n).copied().unwrap_or(0);
    let (w, s) = (i / 64, i % 64);
    let below = limb(w) >> s;
    let above = if s == 0 { 0 } else { limb(w + 1) << (64 - s) };
    (below | above) & u64::MAX >> (64 - k)
}

/// The digits of `x` for the base `2^k` (`k` from 1 to 8), the highest one first: one 0 for 0.
pub fn digits_by_bits(x: &[u64], k: usize) -> Vec<u8> {
    let n = bit_length(x).div_ceil(k).max(1);
    (0..n).rev().map(|i| bits_at(x, k * i, k) as u8).collect()
}

/// The limbs that a number of `w` bits has, one at least, mixed from the highest one down, for the runtime's `hash` of a `BitVec` and bv_decide's. Of
/// the highest one past 64 bits only the bits below the bit `w` count (Lean's `setWidth` at each step), so a number too long for its width counts as
/// its remainder. One below zero, which `unsafe` code can make (spec 010 FR87), has its sign on each limb.
pub fn hash_bits(x: &[u64], w: usize, below_zero: bool) -> u64 {
    let n = limbs_for(w).max(1);
    let limb = |i| x.get(i).copied().unwrap_or(0);
    let signed = |x: u64| if below_zero { x.wrapping_neg() } else { x };
    let highest = match n {
        1 => limb(0),
        _ => limb(n - 1) & u64::MAX >> (63 - (w - 1) % 64),
    };
    (0..n - 1).rev().fold(signed(highest), |h, i| {
        crate::hash::mix_hash(signed(limb(i)), h)
    })
}
