//! Arithmetic on the magnitudes of big numbers: little-endian `u64` limbs without leading zeros
//! (zero has none). The runtime's `Nat` and `Int` compute with it, and so do the kernel and `Meta`
//! where num-bigint's algorithm is too slow for the numbers proofs have (`gcd`: spec 014 FR92).
//! Lean computes with GMP in all three; the results are the same for every input (spec 010 FR2).

use core::cmp::Ordering as Ord;

mod div;
mod gcd;
mod ntt;

pub use gcd::gcd_mag;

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
    let mut carry = 0u64;
    for i in 0..a.len() {
        let (s1, c1) = a[i].overflowing_add(if i < b.len() { b[i] } else { 0 });
        let (s2, c2) = s1.overflowing_add(carry);
        out[i] = s2;
        carry = (c1 | c2) as u64;
    }
    if carry != 0 {
        out[a.len()] = carry;
        a.len() + 1
    } else {
        a.len()
    }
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
    let mut borrow = 0u64;
    for i in 0..a.len() {
        let (d1, b1) = a[i].overflowing_sub(if i < b.len() { b[i] } else { 0 });
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = (b1 | b2) as u64;
    }
    let mut n = a.len();
    while n > 0 && out[n - 1] == 0 {
        n -= 1;
    }
    n
}

/// [`mul_mag`] into `out` (at least `a.len() + b.len()` limbs): the result's length, without
/// leading zeros. Below the Karatsuba threshold nothing is allocated.
pub fn mul_mag_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    if a.is_empty() || b.is_empty() {
        return 0;
    }
    let n = a.len() + b.len();
    if a.len().min(b.len()) < KARATSUBA_THRESHOLD {
        out[..n].fill(0);
        mul_school(a, b, &mut out[..n]);
    } else {
        let r = mul_mag(a, b);
        out[..r.len()].copy_from_slice(&r);
        out[r.len()..n].fill(0);
    }
    let mut k = n;
    while k > 0 && out[k - 1] == 0 {
        k -= 1;
    }
    k
}

fn mul_school(a: &[u64], b: &[u64], r: &mut [u64]) {
    for (i, &ai) in a.iter().enumerate() {
        if ai == 0 {
            continue;
        }
        let mut carry = 0u128;
        for (j, &bj) in b.iter().enumerate() {
            let t = ai as u128 * bj as u128 + r[i + j] as u128 + carry;
            r[i + j] = t as u64;
            carry = t >> 64;
        }
        let mut k = i + b.len();
        while carry != 0 {
            let t = r[k] as u128 + carry;
            r[k] = t as u64;
            carry = t >> 64;
            k += 1;
        }
    }
}

/// From this many limbs of the shorter number on, a product is Karatsuba's.
const KARATSUBA_THRESHOLD: usize = 32;

/// From this many limbs of the shorter number on, a product is made by a transform ([`ntt`]).
const NTT_THRESHOLD: usize = 2500;

/// `a · b`.
pub fn mul_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.len().min(b.len()) >= NTT_THRESHOLD {
        ntt::product(a, b)
    } else {
        mul_karatsuba(a, b)
    }
}

/// [`mul_mag`] by schoolbook below the threshold, by Karatsuba's step above it.
fn mul_karatsuba(a: &[u64], b: &[u64]) -> Vec<u64> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut r = vec![0u64; a.len() + b.len()];
    if a.len().min(b.len()) < KARATSUBA_THRESHOLD {
        mul_school(a, b, &mut r);
    } else {
        // Karatsuba on the low/high halves of the longer operand.
        let m = a.len().max(b.len()) / 2;
        let (a0, a1) = a.split_at(m.min(a.len()));
        let (b0, b1) = b.split_at(m.min(b.len()));
        let (mut a0, mut b0) = (a0.to_vec(), b0.to_vec());
        trim(&mut a0);
        trim(&mut b0);
        let z0 = mul_mag(&a0, &b0);
        let z2 = mul_mag(a1, b1);
        let z1 = mul_mag(&add_mag(&a0, a1), &add_mag(&b0, b1));
        let z1 = sub_mag(&sub_mag(&z1, &z0), &z2);
        add_into(&mut r, &z0, 0);
        add_into(&mut r, &z1, m);
        add_into(&mut r, &z2, 2 * m);
    }
    trim(&mut r);
    r
}

/// `r += x·β^shift`, for an `r` with room for the sum.
pub fn add_into(r: &mut [u64], x: &[u64], shift: usize) {
    let mut carry = 0u64;
    let mut i = 0;
    while i < x.len() || carry != 0 {
        let (s1, c1) = r[shift + i].overflowing_add(if i < x.len() { x[i] } else { 0 });
        let (s2, c2) = s1.overflowing_add(carry);
        r[shift + i] = s2;
        carry = (c1 | c2) as u64;
        i += 1;
    }
}

/// Divides by a single nonzero limb; returns (quotient, remainder). The divisor is normalized so
/// each step is a [`div_2by1`] by its reciprocal.
pub fn divrem_limb(a: &[u64], d: u64) -> (Vec<u64>, u64) {
    let s = d.leading_zeros();
    let dn = d << s;
    let v = reciprocal(dn);
    let n = a.len();
    let mut q = vec![0u64; n];
    // the limbs of `a << s`, top one first (it is below `dn`, so its quotient limb is zero)
    let mut r = if s == 0 || n == 0 {
        0
    } else {
        a[n - 1] >> (64 - s)
    };
    for i in (0..n).rev() {
        let limb = if s == 0 {
            a[i]
        } else {
            (a[i] << s) | if i > 0 { a[i - 1] >> (64 - s) } else { 0 }
        };
        let (qi, ri) = div_2by1(r, limb, dn, v);
        q[i] = qi;
        r = ri;
    }
    trim(&mut q);
    (q, r >> s)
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
    // the quotient lies in [β, 2β): its low limb is the quotient minus β
    (u128::MAX / d as u128) as u64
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
/// the Karatsuba [`mul_mag`] ([`div`]), subquadratic as GMP's `mpz_tdiv_qr` is in Lean.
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
    let s = b[b.len() - 1].leading_zeros();
    let b = shl_mag(b, s as usize);
    let mut u = shl_mag(a, s as usize);
    if u.len() == a.len() {
        u.push(0);
    }
    let n = b.len();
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
        let mut carry = 0u64;
        let mut borrow = false;
        for i in 0..n {
            let p = qhat as u128 * b[i] as u128 + carry as u128;
            carry = (p >> 64) as u64;
            let (t, o1) = u[i + j].overflowing_sub(p as u64);
            let (t, o2) = t.overflowing_sub(borrow as u64);
            u[i + j] = t;
            borrow = o1 | o2;
        }
        let (t, o1) = u[j + n].overflowing_sub(carry);
        let (t, o2) = t.overflowing_sub(borrow as u64);
        u[j + n] = t;
        if o1 | o2 {
            // D6: add back
            qhat -= 1;
            let mut c = false;
            for i in 0..n {
                let (s1, c1) = u[i + j].overflowing_add(b[i]);
                let (s2, c2) = s1.overflowing_add(c as u64);
                u[i + j] = s2;
                c = c1 | c2;
            }
            u[j + n] = u[j + n].wrapping_add(c as u64);
        }
        q[j] = qhat;
    }
    trim(&mut q);
    u.truncate(n);
    trim(&mut u);
    let r = shr_mag(&u, s as usize);
    (q, r)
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

/// The bits of `a`, 0 for zero.
pub fn bit_length(a: &[u64]) -> usize {
    match a.last() {
        None => 0,
        Some(&top) => (a.len() - 1) * 64 + (64 - top.leading_zeros() as usize),
    }
}

/// `base ^ e`: its odd part by repeated squaring, and a shift for the powers of two, however big
/// (as GMP's `mpz_pow_ui` does). Zero to the zeroth power is one, as in Lean.
pub fn pow_mag(base: &[u64], mut e: usize) -> Vec<u64> {
    let zeros = base.iter().take_while(|&&w| w == 0).count();
    if zeros == base.len() {
        return if e == 0 { vec![1] } else { Vec::new() };
    }
    let twos = 64 * zeros + base[zeros].trailing_zeros() as usize;
    let shift = twos * e;
    let mut result = vec![1u64];
    let mut b = shr_mag(base, twos);
    while e > 0 {
        if e & 1 == 1 {
            result = mul_mag(&result, &b);
        }
        e >>= 1;
        if e > 0 {
            b = mul_mag(&b, &b);
        }
    }
    trim(&mut result);
    shl_mag(&result, shift)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR2: Lean's Nat and Int results and bignum sizes.
    #[test]
    fn karatsuba_matches_schoolbook() {
        let a: Vec<u64> = (0..80)
            .map(|i| (i as u64).wrapping_mul(0x9e3779b97f4a7c15) | 1)
            .collect();
        let b: Vec<u64> = (0..70)
            .map(|i| (i as u64 + 7).wrapping_mul(0xbf58476d1ce4e5b9) | 1)
            .collect();
        let mut r = vec![0u64; a.len() + b.len()];
        mul_school(&a, &b, &mut r);
        trim(&mut r);
        assert_eq!(mul_mag(&a, &b), r);
        let (q, rem) = divrem_mag(&r, &b);
        assert_eq!(q, a);
        assert!(rem.is_empty());
    }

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
        assert_eq!(pow_mag(&[3], 5), vec![243]);
    }
}
