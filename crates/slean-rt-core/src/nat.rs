//! Arbitrary-precision `Nat` and `Int` (the `lean_nat_big_*` / `lean_int_big_*` functions).
//!
//! Big numbers are `LeanMPZ` objects laid out like Lean v4.36.0's GMP-based `mpz_object`
//! (`{header; int _mp_alloc; int _mp_size; mp_limb_t *_mp_d}`, sign in `_mp_size`), with the limbs
//! stored inline right after the object, which is also how compacted regions (.olean files) store
//! them. Semantics follow `src/runtime/object.cpp` and `src/runtime/mpz.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::lean::*;
use core::cmp::Ordering as Ord;
use core::ffi::c_char;

#[repr(C)]
pub struct mpz_object {
    pub m_header: lean_object,
    pub m_alloc: i32,
    pub m_size: i32,
    pub m_digits: *mut u64,
}

const MPZ_HEADER: usize = core::mem::size_of::<mpz_object>();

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
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut r = Vec::with_capacity(a.len() + 1);
    let mut carry = 0u64;
    for i in 0..a.len() {
        let (s1, c1) = a[i].overflowing_add(if i < b.len() { b[i] } else { 0 });
        let (s2, c2) = s1.overflowing_add(carry);
        r.push(s2);
        carry = (c1 | c2) as u64;
    }
    if carry != 0 {
        r.push(carry);
    }
    r
}

/// `a - b`, requires `a >= b`.
pub fn sub_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut r = Vec::with_capacity(a.len());
    let mut borrow = 0u64;
    for i in 0..a.len() {
        let (d1, b1) = a[i].overflowing_sub(if i < b.len() { b[i] } else { 0 });
        let (d2, b2) = d1.overflowing_sub(borrow);
        r.push(d2);
        borrow = (b1 | b2) as u64;
    }
    trim(&mut r);
    r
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

/// Divides by a single nonzero limb; returns (quotient, remainder).
fn divrem_limb(a: &[u64], d: u64) -> (Vec<u64>, u64) {
    let mut q = vec![0u64; a.len()];
    let mut r = 0u128;
    for i in (0..a.len()).rev() {
        let cur = (r << 64) | a[i] as u128;
        q[i] = (cur / d as u128) as u64;
        r = cur % d as u128;
    }
    trim(&mut q);
    (q, r as u64)
}

/// Knuth's algorithm D; `b` nonzero. Returns (quotient, remainder).
pub fn divrem_mag(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if cmp_mag(a, b) == Ord::Less {
        return (Vec::new(), a.to_vec());
    }
    if b.len() == 1 {
        let (q, r) = divrem_limb(a, b[0]);
        return (q, if r == 0 { Vec::new() } else { vec![r] });
    }
    let s = b[b.len() - 1].leading_zeros();
    let b = shl_mag(b, s as usize);
    let mut u = shl_mag(a, s as usize);
    if u.len() == a.len() {
        u.push(0);
    }
    let n = b.len();
    let m = u.len() - n;
    let mut q = vec![0u64; m];
    let btop = b[n - 1] as u128;
    let bnext = b[n - 2] as u128;
    for j in (0..m).rev() {
        let num = ((u[j + n] as u128) << 64) | u[j + n - 1] as u128;
        let mut qhat = num / btop;
        let mut rhat = num % btop;
        while qhat >= 1u128 << 64 || qhat * bnext > ((rhat << 64) | u[j + n - 2] as u128) {
            qhat -= 1;
            rhat += btop;
            if rhat >= 1u128 << 64 {
                break;
            }
        }
        // u[j..j+n+1] -= qhat * b
        let mut borrow = 0i128;
        let mut carry = 0u128;
        for i in 0..n {
            let p = qhat * b[i] as u128 + carry;
            carry = p >> 64;
            let t = u[i + j] as i128 - (p as u64) as i128 + borrow;
            u[i + j] = t as u64;
            borrow = t >> 64;
        }
        let t = u[j + n] as i128 - carry as i128 + borrow;
        u[j + n] = t as u64;
        if t < 0 {
            // add back
            qhat -= 1;
            let mut c = 0u128;
            for i in 0..n {
                let s = u[i + j] as u128 + b[i] as u128 + c;
                u[i + j] = s as u64;
                c = s >> 64;
            }
            u[j + n] = u[j + n].wrapping_add(c as u64);
        }
        q[j] = qhat as u64;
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

pub fn mag_to_decimal(a: &[u64]) -> String {
    if a.is_empty() {
        return "0".into();
    }
    let mut chunks = Vec::new();
    let mut cur = a.to_vec();
    while !cur.is_empty() {
        let (q, r) = divrem_limb(&cur, TEN19);
        chunks.push(r);
        cur = q;
    }
    let mut s = chunks.last().unwrap().to_string();
    for c in chunks.iter().rev().skip(1) {
        s.push_str(&format!("{c:019}"));
    }
    s
}

/// Parses an optionally signed decimal number (as GMP's `mpz_set_str(.., 10)` for valid input).
pub fn parse_decimal(s: &[u8]) -> Big {
    let (neg, digits) = match s.first() {
        Some(b'-') => (true, &s[1..]),
        _ => (false, s),
    };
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
    Big::new(neg, mag)
}

// ---------------------------------------------------------------------------------------------
// MPZ objects

#[inline(always)]
pub unsafe fn mpz_limbs<'a>(o: *mut lean_object) -> &'a [u64] {
    unsafe {
        let m = o as *mut mpz_object;
        core::slice::from_raw_parts((*m).m_digits, (*m).m_size.unsigned_abs() as usize)
    }
}

#[inline(always)]
pub unsafe fn mpz_is_neg(o: *mut lean_object) -> bool {
    unsafe { (*(o as *mut mpz_object)).m_size < 0 }
}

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
#[inline(always)]
unsafe fn set_heap_mpz_header(o: *mut lean_object) {
    unsafe {
        lean_set_st_header(o, LeanMPZ as u32, 0);
        (*o).m_cs_sz = MPZ_HEADER as u16;
    }
}

/// Allocates an MPZ object for a nonzero value with limbs inline. Counts one heartbeat, like
/// Lean's `alloc_mpz` (one small-object allocation; GMP's limb allocation does not count).
pub unsafe fn alloc_mpz(b: &Big) -> lean_obj_res {
    unsafe {
        let n = b.mag.len();
        let sz = MPZ_HEADER + 8 * n;
        let o = if sz <= LEAN_MAX_SMALL_OBJECT_SIZE {
            lean_alloc_small_object(sz as u32)
        } else {
            crate::alloc::lean_inc_heartbeat();
            lean_alloc_object(sz)
        };
        set_heap_mpz_header(o);
        let m = o as *mut mpz_object;
        (*m).m_alloc = n as i32;
        (*m).m_size = if b.neg { -(n as i32) } else { n as i32 };
        (*m).m_digits = (o as *mut u8).add(MPZ_HEADER) as *mut u64;
        core::ptr::copy_nonoverlapping(b.mag.as_ptr(), (*m).m_digits, n);
        o
    }
}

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

pub unsafe fn big_to_nat(b: &Big) -> lean_obj_res {
    unsafe {
        if b.mag.len() <= 1 && b.mag.first().copied().unwrap_or(0) as usize <= LEAN_MAX_SMALL_NAT {
            lean_box(b.mag.first().copied().unwrap_or(0) as usize)
        } else {
            alloc_mpz(b)
        }
    }
}

pub unsafe fn big_to_int(b: &Big) -> lean_obj_res {
    unsafe {
        if b.mag.len() <= 1 {
            let m = b.mag.first().copied().unwrap_or(0);
            let v = if b.neg { -(m as i128) } else { m as i128 };
            if LEAN_MIN_SMALL_INT as i128 <= v && v <= LEAN_MAX_SMALL_INT as i128 {
                return lean_box(v as i32 as u32 as usize);
            }
        }
        alloc_mpz(b)
    }
}

/// The value of a `Nat` (scalar or big).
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
pub unsafe fn int_value(o: b_lean_obj_arg) -> Big {
    unsafe {
        if lean_is_scalar(o) {
            Big::from_i64(lean_scalar_to_int64(o))
        } else {
            mpz_value(o)
        }
    }
}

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

#[abi]
pub unsafe extern "C-unwind" fn lean_cstr_to_nat(n: *const c_char) -> lean_obj_res {
    unsafe { big_to_nat(&parse_decimal(core::ffi::CStr::from_ptr(n).to_bytes())) }
}

pub fn pow_mag(base: &[u64], mut e: usize) -> Vec<u64> {
    let mut result = vec![1u64];
    let mut b = base.to_vec();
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
    result
}

pub fn gcd_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (mut a, mut b) = (a.to_vec(), b.to_vec());
    while !b.is_empty() {
        let r = divrem_mag(&a, &b).1;
        a = b;
        b = r;
    }
    a
}

// ---------------------------------------------------------------------------------------------
// Int

#[abi]
pub unsafe extern "C-unwind" fn lean_cstr_to_int(n: *const c_char) -> lean_obj_res {
    unsafe { big_to_int(&parse_decimal(core::ffi::CStr::from_ptr(n).to_bytes())) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_big_int_to_int(n: i32) -> lean_obj_res {
    unsafe { alloc_mpz(&Big::from_i64(n as i64)) }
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

    /// Heap bignums report Lean's heap `mpz_object` size, so `lean_sharecommon_eq` unifies two
    /// heap bignums of equal value but never a heap one with a compacted (.olean) one, as in Lean.
    #[cfg(feature = "abi")]
    /// spec 010 FR2: Lean's Nat and Int results and bignum sizes.
    #[test]
    fn heap_mpz_sizes_like_lean() {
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
