//! Arithmetic on the magnitudes of big numbers: little-endian `u64` limbs without leading zeros
//! (zero has none). Compiled code, the terms, the kernel and `Meta` compute with it, most of them by the
//! numbers of [`number`](crate::number) (spec 014 FR92). Lean computes with GMP in all of them; the
//! results are the same for every input (spec 010 FR2).

use core::cmp::Ordering as Ord;

mod decimal;
mod div;
mod gcd;
mod mul;
mod ntt;

pub use decimal::{from_decimal, to_decimal};
pub use gcd::{gcd_mag, gcd_words};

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

pub fn add_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut r = vec![0u64; a.len().max(b.len()) + 1];
    let n = add_mag_into(a, b, &mut r);
    r.truncate(n);
    r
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
    let mut r = vec![0u64; a.len()];
    let n = sub_mag_into(a, b, &mut r);
    r.truncate(n);
    r
}

/// [`sub_mag`] into `out` (at least `a.len()` limbs), `a >= b`: the result's length, without
/// leading zeros.
pub fn sub_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let out = &mut out[..a.len()];
    difference(out, a, b);
    norm(out).len()
}

/// `r = a + b` of the length of `r`, that of `a`, for a `b` no longer: the carry out of it.
#[inline(always)]
fn sum(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let (r_low, r_high) = r.split_at_mut(b.len());
    let (a_low, a_high) = a.split_at(b.len());
    let mut carry = false;
    for ((r, &a), &b) in r_low.iter_mut().zip(a_low).zip(b) {
        (*r, carry) = a.carrying_add(b, carry);
    }
    for (r, &a) in r_high.iter_mut().zip(a_high) {
        (*r, carry) = a.overflowing_add(u64::from(carry));
    }
    carry
}

/// `r += a`, for an `r` at least as long as `a`: the carry out of it.
#[inline(always)]
fn add_to(r: &mut [u64], a: &[u64]) -> bool {
    let (low, high) = r.split_at_mut(a.len());
    let mut carry = false;
    for (r, &a) in low.iter_mut().zip(a) {
        (*r, carry) = r.carrying_add(a, carry);
    }
    for r in high {
        if !carry {
            break;
        }
        (*r, carry) = r.overflowing_add(1);
    }
    carry
}

/// `r -= a`, for an `r` at least as long as `a`: the borrow out of it.
#[inline(always)]
fn sub_from(r: &mut [u64], a: &[u64]) -> bool {
    let (low, high) = r.split_at_mut(a.len());
    let mut borrow = false;
    for (r, &a) in low.iter_mut().zip(a) {
        (*r, borrow) = r.borrowing_sub(a, borrow);
    }
    for r in high {
        if !borrow {
            break;
        }
        (*r, borrow) = r.overflowing_sub(1);
    }
    borrow
}

/// `r = a - b` of the length of `r`, that of `a`, for a `b` no longer: the borrow out of it.
#[inline(always)]
fn difference(r: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let (r_low, r_high) = r.split_at_mut(b.len());
    let (a_low, a_high) = a.split_at(b.len());
    let mut borrow = false;
    for ((r, &a), &b) in r_low.iter_mut().zip(a_low).zip(b) {
        (*r, borrow) = a.borrowing_sub(b, borrow);
    }
    for (r, &a) in r_high.iter_mut().zip(a_high) {
        (*r, borrow) = a.overflowing_sub(u64::from(borrow));
    }
    borrow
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
/// leading zeros. Nothing is allocated for a short number.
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

/// Divides by a single nonzero limb; returns (quotient, remainder).
pub fn divrem_limb(a: &[u64], d: u64) -> (Vec<u64>, u64) {
    let mut q = a.to_vec();
    let r = div_limb(&mut q, d);
    trim(&mut q);
    (q, r)
}

/// Divides `a` by a nonzero limb; the remainder. The divisor is normalized so that each step is a
/// [`div_2by1`] by its reciprocal.
fn div_limb(a: &mut [u64], d: u64) -> u64 {
    let s = d.leading_zeros();
    let d = d << s;
    let v = reciprocal(d);
    // the limbs of `a << s`, top one first (it is below `d`, so its quotient limb is zero)
    let mut r = match a.last() {
        Some(top) if s > 0 => top >> (64 - s),
        _ => 0,
    };
    for i in (0..a.len()).rev() {
        let below = if s > 0 && i > 0 {
            a[i - 1] >> (64 - s)
        } else {
            0
        };
        (a[i], r) = div_2by1(r, a[i] << s | below, d, v);
    }
    r >> s
}

/// `a mod d` for a nonzero limb `d`: [`divrem_limb`]'s steps, without a quotient.
pub fn rem_limb(a: &[u64], d: u64) -> u64 {
    let s = d.leading_zeros();
    let dn = d << s;
    let v = reciprocal(dn);
    let Some(&top) = a.last() else {
        return 0;
    };
    // the limbs of `a << s`, top one first
    if s == 0 {
        let r = a
            .iter()
            .rev()
            .fold(0, |r, &limb| div_2by1(r, limb, dn, v).1);
        return r;
    }
    let (mut r, mut above) = (top >> (64 - s), top << s);
    for &limb in a.iter().rev().skip(1) {
        r = div_2by1(r, above | (limb >> (64 - s)), dn, v).1;
        above = limb << s;
    }
    div_2by1(r, above, dn, v).1 >> s
}

/// `⌊(β² − 1) / d⌋ − β` for a normalized `d` (top bit set): the reciprocal [`div_2by1`] uses.
fn reciprocal(d: u64) -> u64 {
    // (`β² − 1 − β·d`, whose quotient fits a limb)
    (((!d as u128) << 64 | u64::MAX as u128) / d as u128) as u64
}

/// `(⌊(u1·β + u0) / d⌋, (u1·β + u0) mod d)` for a normalized `d` and `u1 < d`, by the
/// precomputed reciprocal `v` (Möller and Granlund, "Improved division by invariant integers",
/// Algorithm 4): two multiplications instead of a 128-bit division.
fn div_2by1(u1: u64, u0: u64, d: u64, v: u64) -> (u64, u64) {
    let q = (v as u128 * u1 as u128).wrapping_add(((u1 as u128) << 64) | u0 as u128);
    let mut q1 = ((q >> 64) as u64).wrapping_add(1);
    let q0 = q as u64;
    let mut r = u0.wrapping_sub(q1.wrapping_mul(d));
    if r > q0 {
        q1 = q1.wrapping_sub(1);
        r = r.wrapping_add(d);
    }
    if r >= d {
        q1 += 1;
        r -= d;
    }
    (q1, r)
}

/// `(⌊a / b⌋, a mod b)`; `b` nonzero. Short divisors and short quotients divide by Knuth's
/// algorithm D ([`divrem_school`]); long ones by Burnikel and Ziegler's recursive division over
/// [`mul_mag`] ([`div`]), subquadratic as GMP's `mpz_tdiv_qr` is in Lean.
pub fn divrem_mag(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if cmp_mag(a, b) == Ord::Less {
        return (Vec::new(), a.to_vec());
    }
    if b.len() == 1 {
        let (q, r) = divrem_limb(a, b[0]);
        return (q, if r == 0 { Vec::new() } else { vec![r] });
    }
    if div::subquadratic(a.len(), b.len()) {
        return div::divrem_large(a, b);
    }
    divrem_school(a, b)
}

/// Knuth's algorithm D for `a ≥ b` and a divisor of two limbs or more. Returns (quotient,
/// remainder).
fn divrem_school(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(b.len() >= 2 && cmp_mag(a, b) != Ord::Less);
    let n = b.len();
    let s = b[n - 1].leading_zeros();
    // both shifted for the divisor's top bit to be set, a short divisor without an allocation
    let (mut short, mut long) = ([0; div::BZ_THRESHOLD], Vec::new());
    let shifted: &mut [u64] = match short.get_mut(..n) {
        Some(b) => b,
        None => {
            long.resize(n, 0);
            &mut long
        }
    };
    shl_into(shifted, b, s);
    let b = &*shifted;
    let mut u = vec![0; a.len() + 1];
    u[a.len()] = shl_into(&mut u[..a.len()], a, s);
    let m = u.len() - n;
    let mut q = vec![0u64; m];
    let btop = b[n - 1];
    let bnext = b[n - 2];
    let v = reciprocal(btop);
    for j in (0..m).rev() {
        let (u2, u1, u0) = (u[j + n], u[j + n - 1], u[j + n - 2]);
        // D3: q̂ from the top two limbs (`u2 <= btop`), corrected by the next divisor limb
        let (mut qhat, mut rhat) = if u2 >= btop {
            (u64::MAX, u1 as u128 + btop as u128)
        } else {
            let (q, r) = div_2by1(u2, u1, btop, v);
            (q, r as u128)
        };
        while rhat < 1u128 << 64 && qhat as u128 * bnext as u128 > ((rhat << 64) | u0 as u128) {
            qhat -= 1;
            rhat += btop as u128;
        }
        // D4: u[j..=j+n] -= q̂ · b
        let above = mul::sub_mul(&mut u[j..j + n], b, qhat);
        if u2 < above {
            // D6: add back
            qhat -= 1;
            add_to(&mut u[j..j + n], b);
        }
        // (what is left is below `b`: no limb above it)
        q[j] = qhat;
    }
    trim(&mut q);
    u.truncate(n);
    let mut above = 0;
    if s > 0 {
        for x in u.iter_mut().rev() {
            (*x, above) = (*x >> s | above, *x << (64 - s));
        }
    }
    trim(&mut u);
    (q, u)
}

/// `r = a·2^k` for `k < 64` and an `r` as long as `a`: the bits that go above it.
fn shl_into(r: &mut [u64], a: &[u64], k: u32) -> u64 {
    if k == 0 {
        r.copy_from_slice(a);
        return 0;
    }
    let mut above = 0;
    for (r, &x) in r.iter_mut().zip(a) {
        (*r, above) = (x << k | above, x >> (64 - k));
    }
    above
}

/// `a · 2^k`.
pub fn shl_mag(a: &[u64], k: usize) -> Vec<u64> {
    if a.is_empty() {
        return Vec::new();
    }
    let (w, b) = (k / 64, (k % 64) as u32);
    let mut r = vec![0u64; w];
    if b == 0 {
        r.extend_from_slice(a);
    } else {
        let mut carry = 0u64;
        for &x in a {
            r.push((x << b) | carry);
            carry = x >> (64 - b);
        }
        if carry != 0 {
            r.push(carry);
        }
    }
    r
}

/// `⌊a / 2^k⌋`.
pub fn shr_mag(a: &[u64], k: usize) -> Vec<u64> {
    let (w, b) = (k / 64, (k % 64) as u32);
    if w >= a.len() {
        return Vec::new();
    }
    let a = &a[w..];
    let mut r = Vec::with_capacity(a.len());
    if b == 0 {
        r.extend_from_slice(a);
    } else {
        for i in 0..a.len() {
            let hi = if i + 1 < a.len() {
                a[i + 1] << (64 - b)
            } else {
                0
            };
            r.push((a[i] >> b) | hi);
        }
    }
    trim(&mut r);
    r
}

/// `a &&& b`
pub fn and_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut r: Vec<u64> = a.iter().zip(b).map(|(a, b)| a & b).collect();
    trim(&mut r);
    r
}

/// `a ||| b`
pub fn or_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut r = a.to_vec();
    r.iter_mut().zip(b).for_each(|(r, b)| *r |= b);
    r
}

/// `a ^^^ b`
pub fn xor_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut r = a.to_vec();
    r.iter_mut().zip(b).for_each(|(r, b)| *r ^= b);
    trim(&mut r);
    r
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

/// `base ^ e`: its odd part by repeated squaring, from the top bit of `e` on, so that every other product
/// is one by the base; and a shift for the powers of two, however big (as GMP's `mpz_pow_ui` does). Zero
/// to the zeroth power is one, as in Lean.
pub fn pow_mag(base: &[u64], e: usize) -> Vec<u64> {
    let Some(top) = e.checked_ilog2() else {
        return vec![1];
    };
    let Some(zeros) = base.iter().position(|&w| w != 0) else {
        return Vec::new();
    };
    let twos = 64 * zeros + base[zeros].trailing_zeros() as usize;
    let odd = shr_mag(base, twos);
    let mut r = odd.clone();
    for i in (0..top).rev() {
        r = mul_mag(&r, &r);
        if e >> i & 1 == 1 {
            r = mul_mag(&r, &odd);
        }
    }
    shl_mag(&r, twos * e)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A xorshift generator for the randomized checks below.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        /// A magnitude of up to `max` limbs, with runs of all-ones and zero limbs mixed in.
        fn mag(&mut self, max: usize) -> Vec<u64> {
            let n = 1 + (self.next() as usize) % max;
            let mut v: Vec<u64> = (0..n)
                .map(|_| match self.next() % 8 {
                    0 => 0,
                    1 => u64::MAX,
                    2 => 1u64 << (self.next() % 64),
                    _ => self.next(),
                })
                .collect();
            trim(&mut v);
            v
        }
    }

    /// spec 010 FR2: the Algorithm D refinements (reciprocal 2-by-1 division, limb borrow chains) and the
    /// single-limb path keep `a = q·b + r` with `r < b`.
    #[test]
    fn divrem_identity() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
        for _ in 0..4000 {
            let a = rng.mag(24);
            let b = rng.mag(12);
            if b.is_empty() {
                continue;
            }
            let (q, r) = divrem_mag(&a, &b);
            assert_eq!(cmp_mag(&r, &b), Ord::Less, "remainder below divisor");
            assert_eq!(add_mag(&mul_mag(&q, &b), &r), a, "a = q·b + r");
        }
    }

    /// spec 014 FR92: the remainder by one limb is [`divrem_limb`]'s, for divisors with and
    /// without leading zeros and numbers of no, one and more limbs.
    #[test]
    fn remainders_by_a_limb() {
        let mut rng = Rng(0x3f84d5b5b5470917);
        assert_eq!(rem_limb(&[], 5), 0);
        for i in 0..4000 {
            let a = rng.mag(9);
            let d = match i % 4 {
                0 => u64::MAX - rng.next() % 3,
                1 => 1 << (rng.next() % 64),
                _ => (rng.next() >> (rng.next() % 64)).max(1),
            };
            assert_eq!(rem_limb(&a, d), divrem_limb(&a, d).1, "{a:?} by {d}");
        }
    }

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
