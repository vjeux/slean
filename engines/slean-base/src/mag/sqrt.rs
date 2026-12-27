//! The square root of a magnitude, as GMP has it (its manual, "Square Root"): P. Zimmermann's "Karatsuba Square Root" (INRIA research report 3805,
//! 1999). The root of the upper half and what's left of it give the root's lower half by one division; one time in a while it's one too many. So a
//! root takes a division, a square and a root of half the length. `proofs/big-numbers` proves that what comes out is Lean's `Nat.sqrt`.

use super::gcd::wide;
use super::{add_to, bit_length, div_2by1, made, mul, reciprocal, sub_from};
use super::{shl_mag_into, shr_mag_into};

/// `⌊√a⌋`.
pub fn sqrt_mag(a: &[u64]) -> Vec<u64> {
    made(a.len().div_ceil(2), |out| sqrt_mag_into(a, out))
}

/// [`sqrt_mag`] into `out` (at least half as many limbs as `a`, rounded up, all 0): the result's length.
pub fn sqrt_mag_into(a: &[u64], out: &mut [u64]) -> usize {
    match *a {
        [] => return 0,
        [x] => {
            out[0] = x.isqrt();
            return 1;
        }
        [x, y] => {
            out[0] = wide(x, y).isqrt() as u64;
            return 1;
        }
        _ => {}
    }
    // the root of `4^c·a`, which has an even number of limbs and one of its top two bits, is that of `a` times `2^c` and what's below that
    let n = a.len().div_ceil(2);
    let c = (128 * n - bit_length(a)) / 2;
    let (mut few, mut more);
    let room = match n {
        0..=16 => {
            few = [0; 64];
            &mut few[..4 * n]
        }
        _ => {
            more = vec![0; 4 * n];
            &mut more[..]
        }
    };
    let (m, rest) = room.split_at_mut(2 * n);
    let (s, t) = rest.split_at_mut(n);
    shl_mag_into(a, 2 * c, m);
    root(s, m, t);
    shr_mag_into(s, c, out)
}

/// The root of `m`, twice as long as `s`, one of whose top two bits is set, into `s`. What's left takes the place of the lower half of `m`; it's at most
/// twice the root, so it can have a bit more: whether that's 1.
fn root(s: &mut [u64], m: &mut [u64], t: &mut [u64]) -> bool {
    let n = s.len();
    if let ([s], [m0, m1]) = (&mut *s, &mut *m) {
        let x = wide(*m0, *m1);
        let r = x.isqrt();
        let rest = x - r * r;
        (*s, *m0) = (r as u64, rest as u64);
        return rest >> 64 != 0;
    }
    let l = n / 2;
    let h = n - l;
    // `m = ((s1² + r1)·B + a1)·B + a0` for `B = β^l`
    let (q, s1) = s.split_at_mut(l);
    let one = root(s1, &mut m[2 * l..], t);
    // `r1·B + a1` by `2·s1`: by `s1`, whose top bit is set, and then by 2
    let x = &mut m[l..l + n];
    if one {
        sub_from(&mut x[l..], s1);
    }
    let twos = u64::from(one) + u64::from(divide(q, x, s1, t));
    let odd = q[0] & 1 == 1;
    halve(q, twos);
    let mut above = i32::from(odd && add_to(&mut x[..h], s1));
    // what's left, times `B`, and `a0`, without `q²`
    let (x, rest) = m.split_at_mut(n);
    let square = &mut rest[..2 * l];
    mul::product_into(square, q, q);
    above -= i32::from(sub_from(x, square));
    if twos == 2 {
        // `q = B`, whose limbs are 0: that's always one too many
        above -= i32::from(match &mut x[2 * l..] {
            [] => true,
            x => sub_from(x, &[1]),
        });
        q.fill(u64::MAX);
    } else if above < 0 {
        sub_from(s, &[1]);
    } else {
        return above > 0;
    }
    // with one less, the rest is `2·s + 1` more
    above += i32::from(add_to(x, s)) + i32::from(add_to(x, s)) + i32::from(add_to(x, &[1]));
    above > 0
}

/// `q = (above·β^n + q) / 2` for an `above` of at most 2, of which 2 is lost: a 1 above `q` then.
fn halve(q: &mut [u64], above: u64) {
    let mut from = above << 63;
    for x in q.iter_mut().rev() {
        (*x, from) = (*x >> 1 | from, *x << 63);
    }
}

/// The quotient of `u` by `d`, whose top bit is set, into `q`, as long as `u` is longer than `d`, and the remainder in the lowest limbs of `u`: whether
/// the quotient has a 1 above `q`. (The division in place, `div::divide`, leaves the quotient above the remainder, whence it's copied; `t` is its room.)
fn divide(q: &mut [u64], u: &mut [u64], d: &[u64], t: &mut [u64]) -> bool {
    if let ([q], [u0, u1], [d]) = (&mut *q, &mut *u, d) {
        let one = *u1 >= *d;
        let u1 = if one { *u1 - d } else { *u1 };
        (*q, *u0) = div_2by1(u1, *u0, *d, reciprocal(*d));
        return one;
    }
    let one = super::div::divide(u, d, &mut t[..super::div::scratch(d.len(), q.len())]);
    q.copy_from_slice(&u[d.len()..]);
    one
}

#[cfg(test)]
mod tests {
    use super::super::{add_mag, cmp_mag, mul_mag, shl_mag, sub_mag};
    use super::*;
    use crate::random::Random;
    use core::cmp::Ordering;

    /// spec 010 FR2: the root's square is no larger than the number, and the next one's is: of squares and of the numbers beside them, of numbers whose root's
    /// lower half is as large as it can be, and of random ones, at every length to 40 limbs and at some beyond.
    #[test]
    fn a_root_is_the_largest_whose_square_is_no_larger() {
        let mut rng = Random::new(0x5157);
        for case in 0..6000usize {
            let n = if case % 50 == 0 {
                40 + rng.below(300)
            } else {
                rng.below(41)
            };
            let mut a: Vec<u64> = (0..n).map(|_| rng.bits()).collect();
            let kind = rng.below(5);
            for x in &mut a {
                match kind {
                    0 => *x = u64::MAX,
                    1 if rng.chance(1, 2) => *x = 0,
                    2 if rng.chance(1, 2) => *x = u64::MAX,
                    _ => {}
                }
            }
            if let Some(top) = a.last_mut() {
                *top = (*top >> rng.below(64)).max(1);
            }
            let a = match rng.below(6) {
                0 => mul_mag(&a, &a),
                1 => add_mag(&mul_mag(&a, &a), &[1]),
                2 if n > 0 => sub_mag(&mul_mag(&a, &a), &[1]),
                // (`s² + 2·s`, the largest number with that root)
                3 => add_mag(&mul_mag(&a, &a), &shl_mag(&a, 1)),
                _ => a,
            };
            let s = sqrt_mag(&a);
            let next = add_mag(&s, &[1]);
            assert_ne!(s.last(), Some(&0));
            assert_ne!(cmp_mag(&mul_mag(&s, &s), &a), Ordering::Greater, "{a:?}");
            assert_eq!(
                cmp_mag(&mul_mag(&next, &next), &a),
                Ordering::Greater,
                "{a:?}"
            );
        }
    }
}
