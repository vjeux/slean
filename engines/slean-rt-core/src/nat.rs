//! Arbitrary-precision `Nat` and `Int` (the `lean_nat_big_*` / `lean_int_big_*` functions).
//!
//! Big numbers are `LeanMPZ` objects laid out like Lean v4.37.0's GMP-based `mpz_object`
//! (`{header; int _mp_alloc; int _mp_size; mp_limb_t *_mp_d}`, sign in `_mp_size`), with the limbs
//! stored inline right after the object, which is also how compacted regions (.olean files) store
//! them. Semantics follow `src/runtime/object.cpp` and `src/runtime/mpz.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::frame::Owned;
use crate::lean::*;
use core::cmp::Ordering as Ord;
use core::ffi::{c_char, c_int, c_void};

mod div;

#[repr(C)]
pub struct mpz_object {
    pub m_header: lean_object,
    pub m_alloc: i32,
    pub m_size: i32,
    pub m_digits: *mut u64,
}

const MPZ_HEADER: usize = core::mem::size_of::<mpz_object>();

/// The length field of the object of a number of `n` 64-bit words (`m_size` and `m_alloc`, `int`s
/// as GMP's `_mp_size` and `_mp_alloc`). A number of more than 2^31 - 1 words has none, and a
/// length cut to 32 bits would make it another number: the process stops before there is one, as
/// Lean's does (GMP's `_mpz_realloc` raises `SIGFPE` past `INT_MAX` words). spec 010 FR66.
#[inline]
pub fn mpz_len(n: usize) -> i32 {
    #[cold]
    #[inline(never)]
    fn too_long() -> ! {
        crate::object::internal_panic(b"a number of more than 2^31 - 1 64-bit words (16 GiB)")
    }
    i32::try_from(n).unwrap_or_else(|_| too_long())
}

// ---------------------------------------------------------------------------------------------
// Magnitudes: little-endian u64 limbs without leading zeros.

fn trim(v: &mut Vec<u64>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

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

const KARATSUBA_THRESHOLD: usize = 32;

pub fn mul_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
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

fn add_into(r: &mut [u64], x: &[u64], shift: usize) {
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
fn divrem_limb(a: &[u64], d: u64) -> (Vec<u64>, u64) {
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

pub fn bit_length(a: &[u64]) -> usize {
    match a.last() {
        None => 0,
        Some(&top) => (a.len() - 1) * 64 + (64 - top.leading_zeros() as usize),
    }
}

// ---------------------------------------------------------------------------------------------
// Signed values

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Big {
    pub neg: bool,
    pub mag: Vec<u64>,
}

impl Big {
    pub fn from_u64(n: u64) -> Big {
        Big {
            neg: false,
            mag: if n == 0 { Vec::new() } else { vec![n] },
        }
    }
    pub fn from_i64(n: i64) -> Big {
        let mut b = Big::from_u64(n.unsigned_abs());
        b.neg = n < 0;
        b
    }
    fn new(neg: bool, mag: Vec<u64>) -> Big {
        let neg = neg && !mag.is_empty();
        Big { neg, mag }
    }
    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    pub fn add(&self, o: &Big) -> Big {
        if self.neg == o.neg {
            Big::new(self.neg, add_mag(&self.mag, &o.mag))
        } else {
            match cmp_mag(&self.mag, &o.mag) {
                Ord::Less => Big::new(o.neg, sub_mag(&o.mag, &self.mag)),
                _ => Big::new(self.neg, sub_mag(&self.mag, &o.mag)),
            }
        }
    }
    pub fn neg(&self) -> Big {
        Big::new(!self.neg, self.mag.clone())
    }
    pub fn sub(&self, o: &Big) -> Big {
        self.add(&o.neg())
    }
    pub fn mul(&self, o: &Big) -> Big {
        Big::new(self.neg != o.neg, mul_mag(&self.mag, &o.mag))
    }
    /// Truncated division and remainder (GMP's `tdiv_qr`); `o` nonzero.
    pub fn tdiv_qr(&self, o: &Big) -> (Big, Big) {
        let (q, r) = divrem_mag(&self.mag, &o.mag);
        (Big::new(self.neg != o.neg, q), Big::new(self.neg, r))
    }
    /// The order of two integers (`mpz_cmp`).
    #[allow(clippy::should_implement_trait)]
    pub fn cmp(&self, o: &Big) -> Ord {
        match (self.neg, o.neg) {
            (false, true) => Ord::Greater,
            (true, false) => Ord::Less,
            (false, false) => cmp_mag(&self.mag, &o.mag),
            (true, true) => cmp_mag(&o.mag, &self.mag),
        }
    }
    /// Low 64 bits of the two's complement representation (`mpz_fdiv_r_2exp(.., 64)`).
    pub fn mod64(&self) -> u64 {
        let lo = self.mag.first().copied().unwrap_or(0);
        if self.neg { lo.wrapping_neg() } else { lo }
    }
    pub fn to_decimal(&self) -> String {
        let mut s = if self.neg {
            String::from("-")
        } else {
            String::new()
        };
        s.push_str(&mag_to_decimal(&self.mag));
        s
    }
}

const TEN19: u64 = 10_000_000_000_000_000_000;

/// Numbers of at most this many limbs convert to and from decimal limb by limb (quadratic, but
/// faster than the recursive split below this size).
const DECIMAL_SPLIT_LIMBS: usize = 32;

/// `10^(19·2^k)` for `k = 0, 1, ...` while the previous power has at most `limbs` limbs: the
/// divisors and multipliers of the recursive decimal conversions.
fn decimal_powers(limbs: usize) -> Vec<Vec<u64>> {
    let mut p = vec![vec![TEN19]];
    while p.last().unwrap().len() <= limbs {
        let last = p.last().unwrap();
        p.push(mul_mag(last, last));
    }
    p
}

/// The decimal digits of `a`, limb by limb: repeated division by `10^19` (quadratic).
fn mag_to_decimal_simple(a: &[u64], out: &mut String, pad: usize) {
    let mut chunks = Vec::new();
    let mut cur = a.to_vec();
    while !cur.is_empty() {
        let (q, r) = divrem_limb(&cur, TEN19);
        chunks.push(r);
        cur = q;
    }
    let mut s = match chunks.last() {
        Some(c) => c.to_string(),
        None => String::new(),
    };
    for c in chunks.iter().rev().skip(1) {
        s.push_str(&format!("{c:019}"));
    }
    for _ in s.len()..pad {
        out.push('0');
    }
    out.push_str(&s);
}

/// The decimal digits of `a < 10^(19·2^k)` (`pow[k]`), padded with zeros to `19·2^k` digits when
/// `pad`: the high half (`a / pow[k-1]`) then the low half, each recursively (subquadratic: one
/// Burnikel-Ziegler division per level).
fn mag_to_decimal_rec(a: &[u64], k: usize, pow: &[Vec<u64>], pad: bool, out: &mut String) {
    let width = 19usize << k;
    if a.len() <= DECIMAL_SPLIT_LIMBS || k == 0 {
        mag_to_decimal_simple(a, out, if pad { width } else { 0 });
        return;
    }
    let (q, r) = divrem_mag(a, &pow[k - 1]);
    if q.is_empty() && !pad {
        mag_to_decimal_rec(&r, k - 1, pow, false, out);
    } else {
        mag_to_decimal_rec(&q, k - 1, pow, pad, out);
        mag_to_decimal_rec(&r, k - 1, pow, true, out);
    }
}

/// `a` in decimal (as GMP's `mpz_get_str(.., 10)`), in subquadratic time for big numbers
/// (Lean's #17071: divide-and-conquer by powers of ten).
pub fn mag_to_decimal(a: &[u64]) -> String {
    if a.is_empty() {
        return "0".into();
    }
    let mut out = String::with_capacity(a.len() * 20);
    if a.len() <= DECIMAL_SPLIT_LIMBS {
        mag_to_decimal_simple(a, &mut out, 0);
        return out;
    }
    let pow = decimal_powers(a.len());
    // the smallest k with a < 10^(19·2^k)
    let k = pow
        .iter()
        .position(|p| cmp_mag(a, p) == Ord::Less)
        .unwrap_or(pow.len() - 1);
    mag_to_decimal_rec(a, k, &pow, false, &mut out);
    out
}

/// Parses an optionally signed decimal number (as GMP's `mpz_set_str(.., 10)` for valid input),
/// in subquadratic time for long ones (Lean's #17071: the halves recursively, joined by one
/// Karatsuba multiplication by a power of ten).
pub fn parse_decimal(s: &[u8]) -> Big {
    let (neg, digits) = match s.first() {
        Some(b'-') => (true, &s[1..]),
        _ => (false, s),
    };
    let mut mag = if digits.len() <= 19 * DECIMAL_SPLIT_LIMBS {
        parse_decimal_simple(digits)
    } else {
        let pow = decimal_powers(digits.len() / 19 / 2);
        parse_decimal_rec(digits, &pow)
    };
    trim(&mut mag);
    Big::new(neg, mag)
}

/// The value of `digits`: its high part times `10^(19·2^k)` plus its low `19·2^k` digits, for
/// the largest such split below half its length.
fn parse_decimal_rec(digits: &[u8], pow: &[Vec<u64>]) -> Vec<u64> {
    if digits.len() <= 19 * DECIMAL_SPLIT_LIMBS {
        return parse_decimal_simple(digits);
    }
    let mut k = 0;
    while k + 1 < pow.len() && (19usize << (k + 1)) < digits.len() {
        k += 1;
    }
    let (hi, lo) = digits.split_at(digits.len() - (19usize << k));
    let mut v = mul_mag(&parse_decimal_rec(hi, pow), &pow[k]);
    let lo = parse_decimal_rec(lo, pow);
    if v.len() < lo.len() {
        v.resize(lo.len(), 0);
    }
    v.push(0);
    add_into(&mut v, &lo, 0);
    trim(&mut v);
    v
}

/// The value of `digits`, 19 digits at a time (quadratic).
fn parse_decimal_simple(digits: &[u8]) -> Vec<u64> {
    let mut mag: Vec<u64> = Vec::new();
    for chunk in digits.chunks(19) {
        let mut v = 0u64;
        let mut mul = 1u64;
        for &d in chunk {
            v = v * 10 + (d - b'0') as u64;
            mul *= 10;
        }
        // mag = mag * mul + v
        let mut carry = v as u128;
        for x in mag.iter_mut() {
            let t = *x as u128 * mul as u128 + carry;
            *x = t as u64;
            carry = t >> 64;
        }
        if carry != 0 {
            mag.push(carry as u64);
        }
    }
    trim(&mut mag);
    mag
}

// ---------------------------------------------------------------------------------------------
// MPZ objects

/// # Safety
/// `o` is a live big-number object that outlives `'a`.
#[inline(always)]
pub unsafe fn mpz_limbs<'a>(o: *mut lean_object) -> &'a [u64] {
    unsafe {
        let m = o as *mut mpz_object;
        core::slice::from_raw_parts((*m).m_digits, (*m).m_size.unsigned_abs() as usize)
    }
}

/// # Safety
/// `o` is a live big-number object.
#[inline(always)]
pub unsafe fn mpz_is_neg(o: *mut lean_object) -> bool {
    unsafe { (*(o as *mut mpz_object)).m_size < 0 }
}

/// # Safety
/// `o` is a live big-number object.
pub unsafe fn mpz_value(o: *mut lean_object) -> Big {
    unsafe {
        Big {
            neg: mpz_is_neg(o),
            mag: mpz_limbs(o).to_vec(),
        }
    }
}

/// The header of a heap MPZ object: Lean's heap `mpz_object` keeps its limbs in GMP's memory, so
/// its `m_cs_sz` (what `lean_object_byte_size` and `lean_object_data_byte_size` report) is
/// `sizeof(mpz_object)` whatever the value, while a compacted one (.olean) records
/// `sizeof(mpz_object) + 8 * limbs`. `lean_sharecommon_eq` compares those sizes first, so it never
/// unifies a heap bignum with an .olean one; sharing, and the heartbeats of code that compares
/// shared terms, depend on it (Lean's `ShareCommon.shareCommon'` of a declaration with a big
/// literal: tests/elab/trivial_uint.lean).
///
/// # Safety
/// `o` is a fresh object of at least `MPZ_HEADER` bytes being initialized, which nothing else
/// references yet.
#[inline(always)]
unsafe fn set_heap_mpz_header(o: *mut lean_object) {
    unsafe {
        lean_set_st_header(o, LeanMPZ as u32, 0);
        (*o).m_cs_sz = MPZ_HEADER as u16;
    }
}

/// Allocates an MPZ object for a nonzero value with limbs inline (a zero is a scalar: callers pass
/// none). Counts one heartbeat, like Lean's `alloc_mpz` (one small-object allocation; GMP's limb
/// allocation does not count).
pub fn alloc_mpz(b: &Big) -> lean_obj_res {
    // SAFETY: a fresh allocation of the object's size, whose header, sign, size and inline digits
    // are written before it is returned.
    unsafe {
        let n = b.mag.len();
        let len = mpz_len(n);
        let sz = MPZ_HEADER + 8 * n;
        let o = if sz <= LEAN_MAX_SMALL_OBJECT_SIZE {
            // fits: a small object's size (checked above)
            lean_alloc_small_object(sz as u32)
        } else {
            crate::alloc::lean_inc_heartbeat();
            lean_alloc_object(sz)
        };
        set_heap_mpz_header(o);
        let m = o as *mut mpz_object;
        (*m).m_alloc = len;
        (*m).m_size = if b.neg { -len } else { len };
        (*m).m_digits = (o as *mut u8).add(MPZ_HEADER) as *mut u64;
        core::ptr::copy_nonoverlapping(b.mag.as_ptr(), (*m).m_digits, n);
        o
    }
}

/// # Safety
/// `o` came from `alloc_mpz`, is referenced no more and was not freed before.
pub unsafe fn free_mpz(o: *mut lean_object) {
    unsafe {
        let sz = MPZ_HEADER + 8 * (*(o as *mut mpz_object)).m_alloc as usize;
        if sz <= LEAN_MAX_SMALL_OBJECT_SIZE {
            lean_free_small_object(o)
        } else {
            crate::alloc::dealloc(o, sz)
        }
    }
}

/// What an `mpz_t` of GMP's points to (`__mpz_struct`): `size`'s sign is the number's, its magnitude
/// the limbs in use.
#[repr(C)]
pub struct mpz_struct {
    alloc: c_int,
    size: c_int,
    limbs: *mut u64,
}

/// `lean_gmp.h`'s `lean_alloc_mpz`: a big-number object of `v`'s value, for C code that computes with
/// GMP. As with Lean's, a value a scalar holds is the caller's to box.
///
/// # Safety
/// `v` is an initialized `mpz_t` (read only).
#[abi]
pub unsafe extern "C-unwind" fn lean_alloc_mpz(v: *const mpz_struct) -> lean_obj_res {
    // SAFETY: the caller's: `size` limbs are there.
    unsafe {
        let n = (*v).size.unsigned_abs() as usize;
        let mag = if n == 0 {
            Vec::new()
        } else {
            core::slice::from_raw_parts((*v).limbs, n).to_vec()
        };
        alloc_mpz(&Big {
            neg: (*v).size < 0,
            mag,
        })
    }
}

/// GMP's functions for a number's memory, as `mp_get_memory_functions` gives them.
type GmpAllocate = unsafe extern "C" fn(usize) -> *mut c_void;
type GmpReallocate = unsafe extern "C" fn(*mut c_void, usize, usize) -> *mut c_void;

/// The two of the GMP the program links, where a symbol lookup finds it; else those GMP starts with
/// (`malloc` and `realloc`), which a program changes with `mp_set_memory_functions` alone.
fn gmp_memory() -> (GmpAllocate, GmpReallocate) {
    unsafe extern "C" fn allocate(n: usize) -> *mut c_void {
        // SAFETY: a request for memory.
        unsafe { libc::malloc(n) }
    }
    unsafe extern "C" fn reallocate(p: *mut c_void, _: usize, n: usize) -> *mut c_void {
        // SAFETY: a block of `malloc`'s, the caller's (GMP's own default).
        unsafe { libc::realloc(p, n) }
    }
    type Get = unsafe extern "C" fn(
        *mut Option<GmpAllocate>,
        *mut Option<GmpReallocate>,
        *mut Option<unsafe extern "C" fn(*mut c_void, usize)>,
    );
    // SAFETY: a question about a symbol's address.
    let get = unsafe { crate::os::lookup_process_symbol(c"__gmp_get_memory_functions") };
    let (mut a, mut r) = (None, None);
    if !get.is_null() {
        // SAFETY: GMP's function of that name, which stores through the pointers that are not null.
        unsafe {
            core::mem::transmute::<*mut c_void, Get>(get)(&mut a, &mut r, core::ptr::null_mut());
        }
    }
    (a.unwrap_or(allocate), r.unwrap_or(reallocate))
}

/// `lean_gmp.h`'s `lean_extract_mpz_value`: sets `v` to the big number `o`'s value (`mpz_set`).
///
/// # Safety
/// `o` is a live big-number object (borrowed) and `v` an initialized `mpz_t`.
#[abi]
pub unsafe extern "C-unwind" fn lean_extract_mpz_value(o: b_lean_obj_arg, v: *mut mpz_struct) {
    // SAFETY: the caller's; `v`'s block has room for `alloc` limbs, none of its own when that is 0
    // (`mpz_init`'s), and grows by GMP's functions.
    unsafe {
        let limbs = mpz_limbs(o);
        let len = mpz_len(limbs.len());
        if (*v).alloc < len {
            let (allocate, reallocate) = gmp_memory();
            let bytes = 8 * limbs.len();
            let block = match (*v).alloc {
                0 => allocate(bytes),
                old => reallocate((*v).limbs as *mut c_void, 8 * old as usize, bytes),
            };
            if block.is_null() {
                crate::object::lean_internal_panic_out_of_memory();
            }
            (*v).limbs = block as *mut u64;
            (*v).alloc = len;
        }
        core::ptr::copy_nonoverlapping(limbs.as_ptr(), (*v).limbs, limbs.len());
        (*v).size = if mpz_is_neg(o) { -len } else { len };
    }
}

/// `b` as a `Nat` object: a scalar when small, else a big number.
pub fn big_to_nat(b: &Big) -> lean_obj_res {
    if b.mag.len() <= 1 && b.mag.first().copied().unwrap_or(0) as usize <= LEAN_MAX_SMALL_NAT {
        lean_box(b.mag.first().copied().unwrap_or(0) as usize)
    } else {
        alloc_mpz(b)
    }
}

/// `b` as an `Int` object: a scalar when small, else a big number.
pub fn big_to_int(b: &Big) -> lean_obj_res {
    if b.mag.len() <= 1 {
        let m = b.mag.first().copied().unwrap_or(0);
        let v = if b.neg { -(m as i128) } else { m as i128 };
        if LEAN_MIN_SMALL_INT as i128 <= v && v <= LEAN_MAX_SMALL_INT as i128 {
            return lean_box(v as i32 as u32 as usize);
        }
    }
    alloc_mpz(b)
}

/// The value of a `Nat` (scalar or big).
///
/// # Safety
/// `o` is a scalar or a live big-number object (a `Nat`, borrowed).
pub unsafe fn nat_value(o: b_lean_obj_arg) -> Big {
    unsafe {
        if lean_is_scalar(o) {
            Big::from_u64(lean_unbox(o) as u64)
        } else {
            mpz_value(o)
        }
    }
}

/// The value of an `Int` (scalar or big).
///
/// # Safety
/// `o` is a scalar or a live big-number object (an `Int`, borrowed).
pub unsafe fn int_value(o: b_lean_obj_arg) -> Big {
    unsafe {
        if lean_is_scalar(o) {
            Big::from_i64(lean_scalar_to_int64(o))
        } else {
            mpz_value(o)
        }
    }
}

/// # Safety
/// `n` is a live big-number object (borrowed).
pub unsafe fn nat_to_usize_or_oom(n: b_lean_obj_arg) -> usize {
    unsafe {
        let l = mpz_limbs(n);
        if l.len() > 1 {
            lean_internal_panic_out_of_memory();
        }
        l.first().copied().unwrap_or(0) as usize
    }
}

/// Converts a `Nat` to `size_t`, consuming it; panics (out of memory) if it does not fit.
///
/// # Safety
/// `n` is an owned `Nat`, released here.
pub unsafe fn lean_nat_to_size_t(n: lean_obj_arg) -> usize {
    unsafe {
        if lean_is_scalar(n) {
            lean_unbox(n)
        } else {
            let sz = nat_to_usize_or_oom(n);
            lean_dec(n);
            sz
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Allocation-free operand access and result construction (the hot paths below avoid `Big`).

// ---------------------------------------------------------------------------------------------
// Nat

/// The value of a decimal literal of at most 20 digits that fits a `u64`, else `None`.
fn parse_u64_decimal(s: &[u8]) -> Option<u64> {
    if s.is_empty() || s.len() > 20 {
        return None;
    }
    s.iter().try_fold(0u64, |v, &d| {
        d.is_ascii_digit()
            .then_some(())
            .and_then(|()| v.checked_mul(10)?.checked_add((d - b'0') as u64))
    })
}

/// A `Nat` literal from its decimal digits (compiled code's big literals): one below 2^64 directly
/// (Lean #16015's fast path), longer ones through the big-number parser.
///
/// # Safety
/// `n` is a NUL-terminated string of decimal digits, and the runtime's allocator is set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_cstr_to_nat(n: *const c_char) -> lean_obj_res {
    unsafe {
        let s = core::ffi::CStr::from_ptr(n).to_bytes();
        match parse_u64_decimal(s) {
            Some(v) => lean_uint64_to_nat(v),
            None => big_to_nat(&parse_decimal(s)),
        }
    }
}

/// `base ^ e` for a `base` of 1 or more: its odd part by repeated squaring, and a shift for the powers of
/// two, however big (as GMP's `mpz_pow_ui` does).
pub fn pow_mag(base: &[u64], mut e: usize) -> Vec<u64> {
    let zeros = base.iter().take_while(|&&w| w == 0).count();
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

/// `gcd a b` of magnitudes: Lehmer's algorithm (Knuth, TAOCP vol. 2, 4.5.2, Algorithm L; HAC
/// 14.57). The top word of `x` and the same bits of `y` run single-precision Euclid while its
/// quotients are certain (Collins' condition, [`lehmer_simulate`]); the steps then apply to the
/// full numbers as two linear combinations, in one pass into reused buffers. When no quotient is certain, a full division step. Single-limb
/// Euclid finishes.
pub fn gcd_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (mut x, mut y) = if cmp_mag(a, b) == Ord::Less {
        (b.to_vec(), a.to_vec())
    } else {
        (a.to_vec(), b.to_vec())
    };
    let (mut nx, mut ny) = (
        Vec::with_capacity(x.len() + 1),
        Vec::with_capacity(x.len() + 1),
    );
    // invariant: x >= y
    while y.len() > 1 {
        let (u0, u1, v0, v1, even) = lehmer_simulate(&x, &y);
        if v0 == 0 {
            let r = divrem_mag(&x, &y).1;
            x = core::mem::replace(&mut y, r);
        } else {
            // even: x' = u0·x - v0·y, y' = v1·y - u1·x; odd: the signs swap
            if even {
                lin_comb_into(&x, u0, &y, v0, &mut nx);
                lin_comb_into(&y, v1, &x, u1, &mut ny);
            } else {
                lin_comb_into(&y, v0, &x, u0, &mut nx);
                lin_comb_into(&x, u1, &y, v1, &mut ny);
            }
            core::mem::swap(&mut x, &mut nx);
            core::mem::swap(&mut y, &mut ny);
        }
    }
    let Some(&y0) = y.first() else {
        return x;
    };
    // `gcd x y0 = gcd y0 (x % y0)`, then single-limb Euclid
    let mut r = 0u128;
    for i in (0..x.len()).rev() {
        r = ((r << 64) | x[i] as u128) % y0 as u128;
    }
    let (mut u, mut v) = (y0, r as u64);
    while v != 0 {
        (u, v) = (v, u % v);
    }
    vec![u]
}

/// Lehmer's steps on the top bits of `x` (two limbs or more) and the same bits of `y` (`y <= x`),
/// with Collins' stopping condition (Jebelean, "Improving the multiprecision Euclidean
/// algorithm", 1993, 4.2), one division a step: the cosequences `(u0, u1, v0, v1)` of the quotients
/// known to be the full numbers' too, and whether their count is even (the signs: even,
/// `x' = u0·x - v0·y` and `y' = v1·y - u1·x`; odd, the opposite). `v0 == 0` when no quotient is
/// known. Two words of precision from three limbs on (double-digit Lehmer: about 64 bits of
/// reduction a step of the full numbers, the cosequences still one word each), else one (as Go's
/// `math/big` `lehmerSimulate`).
fn lehmer_simulate(x: &[u64], y: &[u64]) -> (u64, u64, u64, u64, bool) {
    if x.len() >= 3 {
        return lehmer_simulate2(x, y);
    }
    let (n, m) = (x.len(), y.len());
    let h = x[n - 1].leading_zeros();
    let top = |hi: u64, lo: u64| {
        if h == 0 {
            hi
        } else {
            (hi << h) | (lo >> (64 - h))
        }
    };
    let mut a1 = top(x[n - 1], x[n - 2]);
    let mut a2 = match n - m {
        0 => top(y[n - 1], y[n - 2]),
        1 => top(0, y[n - 2]),
        _ => 0,
    };
    let mut even = false;
    let (mut u0, mut u1, mut u2) = (0u64, 1u64, 0u64);
    let (mut v0, mut v1, mut v2) = (0u64, 0u64, 1u64);
    while a2 >= v2 && a1 - a2 >= v1 + v2 {
        let (q, r) = small_divrem(a1, a2);
        (a1, a2) = (a2, r);
        (u0, u1, u2) = (u1, u2, u1 + q * u2);
        (v0, v1, v2) = (v1, v2, v1 + q * v2);
        even = !even;
    }
    (u0, u1, v0, v1, even)
}

/// [`lehmer_simulate`] with two words of precision: the top 128 bits of `x` (three limbs or more)
/// and the same bits of `y`. A step whose cosequences would leave a word is not taken.
fn lehmer_simulate2(x: &[u64], y: &[u64]) -> (u64, u64, u64, u64, bool) {
    let n = x.len();
    let h = x[n - 1].leading_zeros();
    let limb = |v: &[u64], i: usize| v.get(i).copied().unwrap_or(0);
    let window = |v: &[u64]| -> u128 {
        let (hi, mid, lo) = (limb(v, n - 1), limb(v, n - 2), limb(v, n - 3));
        let (w1, w0) = if h == 0 {
            (hi, mid)
        } else {
            ((hi << h) | (mid >> (64 - h)), (mid << h) | (lo >> (64 - h)))
        };
        ((w1 as u128) << 64) | w0 as u128
    };
    let (mut a1, mut a2) = (window(x), window(y));
    let mut even = false;
    let (mut u0, mut u1, mut u2) = (0u64, 1u64, 0u64);
    let (mut v0, mut v1, mut v2) = (0u64, 0u64, 1u64);
    while a2 >= v2 as u128 && a1 - a2 >= v1 as u128 + v2 as u128 {
        let (q, r) = small_divrem128(a1, a2);
        // `c1 + q·c2` while it fits a word (a quotient of more than a word never does)
        let Ok(q) = u64::try_from(q) else {
            break;
        };
        let next = |c1: u64, c2: u64| {
            let s = c2 as u128 * q as u128 + c1 as u128;
            (s >> 64 == 0).then_some(s as u64)
        };
        let (Some(nu), Some(nv)) = (next(u1, u2), next(v1, v2)) else {
            break;
        };
        (a1, a2) = (a2, r);
        (u0, u1, u2) = (u1, u2, nu);
        (v0, v1, v2) = (v1, v2, nv);
        even = !even;
    }
    (u0, u1, v0, v1, even)
}

/// [`small_divrem`] on two words: subtractions for the quotients 1 to 8 (about 83% of steps; a
/// two-word division is a library call), a word division when both fit one.
#[inline(always)]
fn small_divrem128(a: u128, b: u128) -> (u128, u128) {
    let mut r = a - b;
    for q in 1..8 {
        if r < b {
            return (q, r);
        }
        r -= b;
    }
    if r < b {
        return (8, r);
    }
    match (u64::try_from(a), u64::try_from(b)) {
        (Ok(a), Ok(b)) => ((a / b) as u128, (a % b) as u128),
        _ => (a / b, a % b),
    }
}

/// `(a / b, a % b)` for `a >= b > 0`: a subtraction for the quotients 1 to 3 (Gauss–Kuzmin: about
/// 68% of a Euclidean algorithm's steps), a division above.
#[inline(always)]
fn small_divrem(a: u64, b: u64) -> (u64, u64) {
    let r = a - b;
    if r < b {
        return (1, r);
    }
    let r = r - b;
    if r < b {
        return (2, r);
    }
    let r = r - b;
    if r < b {
        return (3, r);
    }
    (a / b, a % b)
}

/// `pm·pv - nm·nv` into `out` (cleared first), a nonnegative difference as Lehmer's steps make
/// (`pv` and `nv` of any lengths): one pass, the carries of the two products and the borrow in
/// registers.
fn lin_comb_into(pv: &[u64], pm: u64, nv: &[u64], nm: u64, out: &mut Vec<u64>) {
    let n = pv.len().max(nv.len());
    let m = pv.len().min(nv.len());
    out.clear();
    out.resize(n + 1, 0);
    let (mut cp, mut cn, mut borrow) = (0u64, 0u64, false);
    let mut step = |p: u64, q: u64| -> u64 {
        let s = pm as u128 * p as u128 + cp as u128;
        let t = nm as u128 * q as u128 + cn as u128;
        cp = (s >> 64) as u64;
        cn = (t >> 64) as u64;
        let (d, o1) = (s as u64).overflowing_sub(t as u64);
        let (d, o2) = d.overflowing_sub(borrow as u64);
        borrow = o1 | o2;
        d
    };
    let (head, tail) = out.split_at_mut(m);
    for ((o, &p), &q) in head.iter_mut().zip(&pv[..m]).zip(&nv[..m]) {
        *o = step(p, q);
    }
    let tail = &mut tail[..n - m];
    if pv.len() > m {
        for (o, &p) in tail.iter_mut().zip(&pv[m..]) {
            *o = step(p, 0);
        }
    } else {
        for (o, &q) in tail.iter_mut().zip(&nv[m..]) {
            *o = step(0, q);
        }
    }
    out[n] = cp.wrapping_sub(cn).wrapping_sub(borrow as u64);
    trim(out);
}

// ---------------------------------------------------------------------------------------------
// Int

/// # Safety
/// `n` is a NUL-terminated decimal string (with an optional `-`), and the runtime's allocator is
/// set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_cstr_to_int(n: *const c_char) -> lean_obj_res {
    unsafe { big_to_int(&parse_decimal(core::ffi::CStr::from_ptr(n).to_bytes())) }
}

/// # Safety
/// The runtime's allocator is set up.
#[inline(always)]
unsafe fn big_int_to_int_raw(n: i32) -> lean_obj_res {
    alloc_mpz(&Big::from_i64(n as i64))
}

// ---------------------------------------------------------------------------------------------
// Fixed-width conversions

#[cfg(test)]
mod tests {
    use super::*;

    fn big(s: &str) -> Big {
        parse_decimal(s.as_bytes())
    }

    /// spec 010 FR3: Lean's float operations and printing.
    #[test]
    fn decimal_roundtrip() {
        for s in [
            "0",
            "1",
            "18446744073709551616",
            "-123456789012345678901234567890",
            "340282366920938463463374607431768211455",
        ] {
            assert_eq!(big(s).to_decimal(), s);
        }
    }

    /// spec 010 FR2 (Lean #16015): a literal below 2^64 parses directly, with the value of the
    /// big-number parser; others are left to it.
    #[test]
    fn u64_literals_parse_directly() {
        for s in [
            "0",
            "7",
            "9223372036854775807",
            "9223372036854775808",
            "18446744073709551615",
            "00000000000000000001",
        ] {
            assert_eq!(
                parse_u64_decimal(s.as_bytes()).map(|v| Big::from_u64(v).mag),
                Some(parse_decimal(s.as_bytes()).mag),
                "{s}"
            );
        }
        for s in [
            "18446744073709551616",
            "100000000000000000000",
            "",
            "12a",
            "-1",
            "000000000000000000001",
        ] {
            assert_eq!(parse_u64_decimal(s.as_bytes()), None, "{s}");
        }
    }

    /// spec 010 FR2 (Lean #16098): the into-buffer forms the big-number entries use give the
    /// allocating forms' results.
    #[test]
    fn into_buffer_forms_match() {
        let mut x = 0x2545_f491_4f6c_dd1du64;
        let mut rnd = move || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        for (la, lb) in [
            (0, 0),
            (1, 0),
            (1, 1),
            (2, 1),
            (5, 3),
            (31, 31),
            (32, 33),
            (40, 7),
            (70, 64),
        ] {
            let mut a: Vec<u64> = (0..la).map(|_| rnd()).collect();
            let mut b: Vec<u64> = (0..lb).map(|_| rnd()).collect();
            trim(&mut a);
            trim(&mut b);
            let mut out = vec![u64::MAX; la + lb + 1];
            let n = add_mag_into(&a, &b, &mut out);
            assert_eq!(&out[..n], &add_mag(&a, &b)[..], "add {la} {lb}");
            let n = mul_mag_into(&a, &b, &mut out);
            assert_eq!(&out[..n], &mul_mag(&a, &b)[..], "mul {la} {lb}");
            let (hi, lo) = if cmp_mag(&a, &b) == Ord::Less {
                (&b, &a)
            } else {
                (&a, &b)
            };
            let n = sub_mag_into(hi, lo, &mut out);
            assert_eq!(&out[..n], &sub_mag(hi, lo)[..], "sub {la} {lb}");
            assert_eq!(sub_mag_into(hi, hi, &mut out), 0);
        }
    }

    /// spec 010 FR2 (Lean #17071): the subquadratic decimal conversions give the strings and values
    /// of the quadratic ones, at every size and across their split points.
    #[test]
    fn decimal_conversions_are_exact_at_every_size() {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut rnd = move || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        for limbs in [1, 2, 31, 32, 33, 64, 65, 100, 257, 1000, 2500] {
            let mut a: Vec<u64> = (0..limbs).map(|_| rnd()).collect();
            trim(&mut a);
            let mut want = String::new();
            mag_to_decimal_simple(&a, &mut want, 0);
            let got = mag_to_decimal(&a);
            assert_eq!(got, want, "{limbs} limbs");
            assert_eq!(parse_decimal(got.as_bytes()).mag, a, "{limbs} limbs");
            assert_eq!(parse_decimal_simple(got.as_bytes()), a, "{limbs} limbs");
        }
        // powers of ten, their predecessors and zero runs: every chunk boundary
        for e in [19 * 32, 19 * 32 + 1, 19 * 64, 19 * 128 + 7, 6000] {
            for s in [
                format!("1{}", "0".repeat(e)),
                "9".repeat(e),
                format!("1{}1", "0".repeat(e)),
                format!("12{}34{}5", "0".repeat(e / 2), "0".repeat(e / 3)),
            ] {
                let v = parse_decimal(s.as_bytes());
                assert_eq!(v.mag, parse_decimal_simple(s.as_bytes()));
                assert_eq!(mag_to_decimal(&v.mag), s);
            }
        }
        assert_eq!(parse_decimal(b"-0000123").to_decimal(), "-123");
    }

    /// spec 010 FR2: Lean's Nat and Int results and bignum sizes.
    #[test]
    fn arithmetic() {
        let a = big("123456789012345678901234567890123456789");
        let b = big("987654321098765432109876543210");
        assert_eq!(
            a.mul(&b).to_decimal(),
            "121932631137021795226185032733744855963362292333223746380111126352690"
        );
        let (q, r) = a.tdiv_qr(&b);
        assert_eq!(q.to_decimal(), "124999998");
        assert_eq!(r.to_decimal(), "850308642085030864208626543209");
        assert_eq!(a.sub(&a).to_decimal(), "0");
        assert_eq!(big("-7").tdiv_qr(&big("2")).1.to_decimal(), "-1");
    }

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

    /// Binary gcd (Stein), independent of division: the reference for `gcd_mag`.
    fn gcd_binary(a: &[u64], b: &[u64]) -> Vec<u64> {
        let tz = |v: &[u64]| -> usize {
            let i = v.iter().position(|&l| l != 0).unwrap();
            i * 64 + v[i].trailing_zeros() as usize
        };
        if a.is_empty() {
            return b.to_vec();
        }
        if b.is_empty() {
            return a.to_vec();
        }
        let k = tz(a).min(tz(b));
        let mut x = shr_mag(a, tz(a));
        let mut y = shr_mag(b, tz(b));
        loop {
            if cmp_mag(&x, &y) == Ord::Less {
                core::mem::swap(&mut x, &mut y);
            }
            x = sub_mag(&x, &y);
            if x.is_empty() {
                return shl_mag(&y, k);
            }
            x = shr_mag(&x, tz(&x));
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

    /// spec 010 FR2: Lehmer's gcd agrees with binary gcd, on random inputs and on inputs with a large common
    /// factor (the Lehmer steps' linear combinations included).
    #[test]
    fn gcd_matches_binary_gcd() {
        let mut rng = Rng(0x2545f4914f6cdd1d);
        for i in 0..1500 {
            let mut a = rng.mag(20);
            let mut b = rng.mag(20);
            if i % 2 == 0 {
                let c = rng.mag(8);
                a = mul_mag(&a, &c);
                b = mul_mag(&b, &c);
            }
            assert_eq!(gcd_mag(&a, &b), gcd_binary(&a, &b));
            assert_eq!(gcd_mag(&b, &a), gcd_binary(&a, &b));
        }
        // longer numbers (many Lehmer steps, the cosequences at their largest) and consecutive
        // Fibonacci numbers times small factors (every quotient 1: the longest runs of steps)
        for i in 0..40 {
            let (mut a, mut b) = (rng.mag(120), rng.mag(120));
            if i % 4 == 0 {
                let c = rng.mag(30);
                a = mul_mag(&a, &c);
                b = mul_mag(&b, &c);
            }
            assert_eq!(gcd_mag(&a, &b), gcd_binary(&a, &b));
        }
        let (mut f0, mut f1) = (vec![0u64], vec![1u64]);
        for _ in 0..3000 {
            let f2 = add_mag(&f0, &f1);
            f0 = core::mem::replace(&mut f1, f2);
        }
        trim(&mut f0);
        for k in [1u64, 3, 1 << 40, u64::MAX] {
            let (a, b) = (mul_mag(&f0, &[k]), mul_mag(&f1, &[k]));
            assert_eq!(gcd_mag(&a, &b), gcd_binary(&a, &b));
        }
    }

    /// Heap bignums report Lean's heap `mpz_object` size, so `lean_sharecommon_eq` unifies two
    /// heap bignums of equal value but never a heap one with a compacted (.olean) one, as in Lean.
    #[cfg(feature = "abi")]
    /// spec 010 FR2: Lean's Nat and Int results and bignum sizes.
    #[test]
    fn heap_mpz_sizes_like_lean() {
        // SAFETY: fresh MPZ objects from `alloc_mpz`, read while live and freed once at the end.
        unsafe {
            let a = alloc_mpz(&big("18446744073709551616"));
            let b = alloc_mpz(&big("18446744073709551616"));
            assert_eq!(crate::object::lean_object_byte_size(a), 24);
            assert_eq!(crate::object::lean_object_data_byte_size(a), 24);
            assert_eq!(crate::sharecommon::lean_sharecommon_eq(a, b), 1);
            // A compacted bignum records 24 + 8 * limbs (two limbs here).
            let c = alloc_mpz(&big("18446744073709551616"));
            (*c).m_cs_sz = 24 + 8 * 2;
            assert_eq!(crate::sharecommon::lean_sharecommon_eq(a, c), 0);
            assert_eq!(
                crate::sharecommon::lean_sharecommon_hash(a),
                crate::sharecommon::lean_sharecommon_hash(c)
            );
            for o in [a, b, c] {
                free_mpz(o);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Entries implemented in slean-rt-std on lean-obj's safe API (`export!`'s `native` form, with
// slean-rt's `abi` feature), declared here for lean.h's inline arithmetic (lean_data.rs) and for
// Rust code that calls them by these names.

unsafe extern "C-unwind" {
    /// `Literal.natHash` of a big number (Lean v4.37; lean.h's `lean_nat_hash`).
    pub fn lean_nat_big_hash(a: b_lean_obj_arg) -> u64;
}

unsafe extern "C-unwind" {
    pub fn lean_big_usize_to_nat(n: usize) -> lean_obj_res;
    pub fn lean_big_uint64_to_nat(n: u64) -> lean_obj_res;
    pub fn lean_nat_big_succ(a: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_add(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_sub(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_mul(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_overflow_mul(a1: usize, a2: usize) -> lean_obj_res;
    pub fn lean_nat_big_div(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_div_exact(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_mod(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool;
    pub fn lean_nat_big_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool;
    pub fn lean_nat_big_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool;
    pub fn lean_nat_big_land(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_lor(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_xor(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_shiftl(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_big_shiftr(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_pow(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_powmod(b: b_lean_obj_arg, e: b_lean_obj_arg, m: b_lean_obj_arg)
    -> lean_obj_res;
    pub fn lean_nat_gcd(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_log2(a: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_nat_size_in_bytes(a: b_lean_obj_arg) -> usize;
    pub fn lean_big_int_to_nat(a: lean_obj_arg) -> lean_obj_res;
    pub fn lean_big_size_t_to_int(n: usize) -> lean_obj_res;
    pub fn lean_big_int64_to_int(n: i64) -> lean_obj_res;
    pub fn lean_int_big_neg(a: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_add(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_sub(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_mul(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_div(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_div_exact(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_mod(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_ediv(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_emod(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_int_big_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool;
    pub fn lean_int_big_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool;
    pub fn lean_int_big_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool;
    pub fn lean_int_big_nonneg(a: b_lean_obj_arg) -> bool;
    pub fn lean_uint8_of_big_nat(a: b_lean_obj_arg) -> u8;
    pub fn lean_uint16_of_big_nat(a: b_lean_obj_arg) -> u16;
    pub fn lean_uint32_of_big_nat(a: b_lean_obj_arg) -> u32;
    pub fn lean_uint64_of_big_nat(a: b_lean_obj_arg) -> u64;
    pub fn lean_usize_of_big_nat(a: b_lean_obj_arg) -> usize;
    pub fn lean_int8_of_big_int(a: b_lean_obj_arg) -> i8;
    pub fn lean_int16_of_big_int(a: b_lean_obj_arg) -> i16;
    pub fn lean_int32_of_big_int(a: b_lean_obj_arg) -> i32;
    pub fn lean_int64_of_big_int(a: b_lean_obj_arg) -> i64;
    pub fn lean_isize_of_big_int(a: b_lean_obj_arg) -> isize;
}

impl Owned {
    /// [`lean_big_int_to_int`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn big_int_to_int(n: i32) -> Owned {
        // SAFETY: the objects as `lean_big_int_to_int`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe { Owned::from_raw(big_int_to_int_raw(n)) }
    }
}

#[abi(frame)]
pub fn lean_big_int_to_int(n: i32) -> Owned {
    Owned::big_int_to_int(n)
}
