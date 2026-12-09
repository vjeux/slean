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

fn bitop_mag(a: &[u64], b: &[u64], op: fn(u64, u64) -> u64) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut r: Vec<u64> = (0..n)
        .map(|i| op(*a.get(i).unwrap_or(&0), *b.get(i).unwrap_or(&0)))
        .collect();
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

/// The limbs of a `Nat` without copying; a scalar uses `buf`.
#[inline(always)]
unsafe fn nat_limbs<'a>(o: b_lean_obj_arg, buf: &'a mut [u64; 1]) -> &'a [u64] {
    unsafe {
        if lean_is_scalar(o) {
            buf[0] = lean_unbox(o) as u64;
            if buf[0] == 0 { &[] } else { &buf[..] }
        } else {
            mpz_limbs(o)
        }
    }
}

/// Sign and limbs of an `Int` without copying; a scalar uses `buf`.
#[inline(always)]
unsafe fn int_parts<'a>(o: b_lean_obj_arg, buf: &'a mut [u64; 1]) -> (bool, &'a [u64]) {
    unsafe {
        if lean_is_scalar(o) {
            let v = lean_scalar_to_int64(o);
            buf[0] = v.unsigned_abs();
            (v < 0, if buf[0] == 0 { &[] } else { &buf[..] })
        } else {
            (mpz_is_neg(o), mpz_limbs(o))
        }
    }
}

fn trimmed(mut m: &[u64]) -> &[u64] {
    while let Some((&0, rest)) = m.split_last() {
        m = rest;
    }
    m
}

/// An MPZ object for a nonzero, trimmed magnitude (one heartbeat, like Lean's `alloc_mpz`).
unsafe fn alloc_mpz_limbs(neg: bool, mag: &[u64]) -> lean_obj_res {
    unsafe {
        let n = mag.len();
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
        (*m).m_size = if neg { -(n as i32) } else { n as i32 };
        (*m).m_digits = (o as *mut u8).add(MPZ_HEADER) as *mut u64;
        core::ptr::copy_nonoverlapping(mag.as_ptr(), (*m).m_digits, n);
        o
    }
}

/// A `Nat` from a magnitude: boxed when it fits, else an MPZ object.
unsafe fn nat_of_limbs(mag: &[u64]) -> lean_obj_res {
    let mag = trimmed(mag);
    unsafe {
        match mag {
            [] => lean_box(0),
            [x] if *x as usize <= LEAN_MAX_SMALL_NAT => lean_box(*x as usize),
            _ => alloc_mpz_limbs(false, mag),
        }
    }
}

/// An `Int` from sign and magnitude: boxed when it fits in 32 bits, else an MPZ object.
unsafe fn int_of_limbs(neg: bool, mag: &[u64]) -> lean_obj_res {
    let mag = trimmed(mag);
    unsafe {
        if mag.len() <= 1 {
            let m = mag.first().copied().unwrap_or(0) as i128;
            let v = if neg { -m } else { m };
            if LEAN_MIN_SMALL_INT as i128 <= v && v <= LEAN_MAX_SMALL_INT as i128 {
                return lean_box(v as i32 as u32 as usize);
            }
        }
        alloc_mpz_limbs(neg && !mag.is_empty(), mag)
    }
}

/// Runs `f` on a zeroed scratch buffer of `n` limbs (on the stack when small).
#[inline(always)]
fn with_buf<R>(n: usize, f: impl FnOnce(&mut [u64]) -> R) -> R {
    if n <= 64 {
        let mut buf = [0u64; 64];
        f(&mut buf[..n])
    } else {
        let mut v = vec![0u64; n];
        f(&mut v)
    }
}

/// `out = a + b`; `out.len() >= max(len) + 1`. Returns the used length.
fn add_to(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut carry = 0u64;
    for i in 0..a.len() {
        let (s1, c1) = a[i].overflowing_add(if i < b.len() { b[i] } else { 0 });
        let (s2, c2) = s1.overflowing_add(carry);
        out[i] = s2;
        carry = (c1 | c2) as u64;
    }
    out[a.len()] = carry;
    a.len() + 1
}

/// `out = a - b` for `a >= b`; `out.len() >= a.len()`. Returns the used length.
fn sub_to(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let mut borrow = 0u64;
    for i in 0..a.len() {
        let (d1, b1) = a[i].overflowing_sub(if i < b.len() { b[i] } else { 0 });
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = (b1 | b2) as u64;
    }
    a.len()
}

/// `a * b` as a `Nat`/`Int` magnitude, then `k` builds the result.
fn mul_then<R>(a: &[u64], b: &[u64], k: impl FnOnce(&[u64]) -> R) -> R {
    if a.is_empty() || b.is_empty() {
        return k(&[]);
    }
    if a.len().min(b.len()) < KARATSUBA_THRESHOLD {
        with_buf(a.len() + b.len(), |out| {
            mul_school(a, b, out);
            k(out)
        })
    } else {
        k(&mul_mag(a, b))
    }
}

/// Signed magnitude addition: `(sa, a) + (sb, b)`.
unsafe fn int_add_parts(sa: bool, a: &[u64], sb: bool, b: &[u64]) -> lean_obj_res {
    unsafe {
        if sa == sb {
            with_buf(a.len().max(b.len()) + 1, |out| {
                let n = add_to(a, b, out);
                int_of_limbs(sa, &out[..n])
            })
        } else if cmp_mag(a, b) == Ord::Less {
            with_buf(b.len(), |out| {
                let n = sub_to(b, a, out);
                int_of_limbs(sb, &out[..n])
            })
        } else {
            with_buf(a.len(), |out| {
                let n = sub_to(a, b, out);
                int_of_limbs(sa, &out[..n])
            })
        }
    }
}

/// Low 64 bits of an MPZ in two's complement (`mpz_fdiv_r_2exp(.., 64)`).
#[inline(always)]
unsafe fn mpz_mod64(o: b_lean_obj_arg) -> u64 {
    unsafe {
        let lo = mpz_limbs(o).first().copied().unwrap_or(0);
        if mpz_is_neg(o) { lo.wrapping_neg() } else { lo }
    }
}

// ---------------------------------------------------------------------------------------------
// Nat

#[abi]
pub unsafe extern "C-unwind" fn lean_cstr_to_nat(n: *const c_char) -> lean_obj_res {
    unsafe { big_to_nat(&parse_decimal(core::ffi::CStr::from_ptr(n).to_bytes())) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_big_usize_to_nat(n: usize) -> lean_obj_res {
    unsafe { big_to_nat(&Big::from_u64(n as u64)) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_big_uint64_to_nat(n: u64) -> lean_obj_res {
    unsafe { big_to_nat(&Big::from_u64(n)) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_succ(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        let x = mpz_limbs(a);
        with_buf(x.len() + 1, |out| {
            let n = add_to(x, &[1], out);
            nat_of_limbs(&out[..n])
        })
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_add(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let (mut b1, mut b2) = ([0], [0]);
        let (x, y) = (nat_limbs(a1, &mut b1), nat_limbs(a2, &mut b2));
        with_buf(x.len().max(y.len()) + 1, |out| {
            let n = add_to(x, y, out);
            nat_of_limbs(&out[..n])
        })
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_sub(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        // As Lean: a scalar is below any big number (big numbers are normalized, except ones a
        // crafted .olean holds, which then subtract as in Lean).
        if lean_is_scalar(a1) {
            return lean_box(0);
        }
        if lean_is_scalar(a2) {
            // `mpz_to_nat(mpz_value(a1) - a2)`, negative for a big `a1` below `a2`
            let r = mpz_value(a1).sub(&Big::from_u64(lean_unbox(a2) as u64));
            return if r.neg { alloc_mpz(&r) } else { big_to_nat(&r) };
        }
        let (mut b1, mut b2) = ([0], [0]);
        let (x, y) = (nat_limbs(a1, &mut b1), nat_limbs(a2, &mut b2));
        if cmp_mag(x, y) == Ord::Less {
            lean_box(0)
        } else {
            with_buf(x.len(), |out| {
                let n = sub_to(x, y, out);
                nat_of_limbs(&out[..n])
            })
        }
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_mul(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let (mut b1, mut b2) = ([0], [0]);
        let (x, y) = (nat_limbs(a1, &mut b1), nat_limbs(a2, &mut b2));
        mul_then(x, y, |m| nat_of_limbs(m))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_overflow_mul(a1: usize, a2: usize) -> lean_obj_res {
    let p = (a1 as u128) * (a2 as u128);
    unsafe { nat_of_limbs(&[p as u64, (p >> 64) as u64]) }
}

/// Quotient and remainder of a magnitude by one nonzero limb, quotient into `q`.
fn divrem_limb_to(a: &[u64], d: u64, q: &mut [u64]) -> u64 {
    let mut r = 0u128;
    for i in (0..a.len()).rev() {
        let cur = (r << 64) | a[i] as u128;
        q[i] = (cur / d as u128) as u64;
        r = cur % d as u128;
    }
    r as u64
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_div(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a2) && lean_unbox(a2) == 0 {
            return a2;
        }
        let (mut b1, mut b2) = ([0], [0]);
        let (x, y) = (nat_limbs(a1, &mut b1), nat_limbs(a2, &mut b2));
        if cmp_mag(x, y) == Ord::Less {
            return lean_box(0);
        }
        if y.len() == 1 {
            return with_buf(x.len(), |q| {
                divrem_limb_to(x, y[0], q);
                nat_of_limbs(q)
            });
        }
        nat_of_limbs(&divrem_mag(x, y).0)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_div_exact(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe { lean_nat_big_div(a1, a2) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_mod(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) {
            return a1;
        }
        if lean_is_scalar(a2) && lean_unbox(a2) == 0 {
            lean_inc(a1);
            return a1;
        }
        let (mut b1, mut b2) = ([0], [0]);
        let (x, y) = (nat_limbs(a1, &mut b1), nat_limbs(a2, &mut b2));
        if cmp_mag(x, y) == Ord::Less {
            // As Lean (`mpz_to_nat(a1 % a2)`): a new number, not `a1` itself (one allocation and
            // a heartbeat; sharing shows in later comparisons).
            return nat_of_limbs(x);
        }
        if y.len() == 1 {
            let r = with_buf(x.len(), |q| divrem_limb_to(x, y[0], q));
            return nat_of_limbs(&[r]);
        }
        nat_of_limbs(&divrem_mag(x, y).1)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe {
        if lean_is_scalar(a1) || lean_is_scalar(a2) {
            return false;
        }
        mpz_limbs(a1) == mpz_limbs(a2)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    // As Lean, a scalar is below any big number: big numbers are normalized, except ones a
    // crafted .olean holds, which compare as Lean compares them.
    unsafe {
        if lean_is_scalar(a1) {
            return true;
        }
        if lean_is_scalar(a2) {
            return false;
        }
        cmp_mag(mpz_limbs(a1), mpz_limbs(a2)) != Ord::Greater
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    // as `lean_nat_big_le`
    unsafe {
        if lean_is_scalar(a1) {
            return true;
        }
        if lean_is_scalar(a2) {
            return false;
        }
        cmp_mag(mpz_limbs(a1), mpz_limbs(a2)) == Ord::Less
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_land(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        big_to_nat(&Big::new(
            false,
            bitop_mag(&nat_value(a1).mag, &nat_value(a2).mag, |x, y| x & y),
        ))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_lor(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        big_to_nat(&Big::new(
            false,
            bitop_mag(&nat_value(a1).mag, &nat_value(a2).mag, |x, y| x | y),
        ))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_xor(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        big_to_nat(&Big::new(
            false,
            bitop_mag(&nat_value(a1).mag, &nat_value(a2).mag, |x, y| x ^ y),
        ))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_shiftl(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_unbox(a1) == 0 {
            return lean_box(0);
        }
        if !lean_is_scalar(a2) || lean_unbox(a2) > u32::MAX as usize {
            lean_internal_panic(c"Nat.shiftl exponent is too big".as_ptr());
        }
        big_to_nat(&Big::new(
            false,
            shl_mag(&nat_value(a1).mag, lean_unbox(a2)),
        ))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_big_shiftr(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(a2) {
            return lean_box(0);
        }
        let a = nat_value(a1);
        let s = lean_unbox(a2);
        if s > u32::MAX as usize {
            let log2 = bit_length(&a.mag).saturating_sub(1);
            if log2 >= s {
                lean_internal_panic(c"Nat.shiftr exponent is too big".as_ptr());
            }
            return lean_box(0);
        }
        big_to_nat(&Big::new(false, shr_mag(&a.mag, s)))
    }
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

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_pow(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(a2) || lean_unbox(a2) > u32::MAX as usize {
            if lean_is_scalar(a1) {
                match lean_unbox(a1) {
                    0 => return lean_box(0),
                    1 => return lean_box(1),
                    _ => {}
                }
            }
            lean_internal_panic(c"Nat.pow exponent is too big".as_ptr());
        }
        let e = lean_unbox(a2);
        let b = nat_value(a1);
        if b.is_zero() {
            return lean_box(if e == 0 { 1 } else { 0 });
        }
        big_to_nat(&Big::new(false, pow_mag(&b.mag, e)))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_powmod(
    b: b_lean_obj_arg,
    e: b_lean_obj_arg,
    m: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(m) && lean_unbox(m) == 0 {
            return lean_nat_pow(b, e);
        }
        let m = nat_value(m).mag;
        let mut base = divrem_mag(&nat_value(b).mag, &m).1;
        let e = nat_value(e).mag;
        let mut result = divrem_mag(&[1], &m).1;
        for i in 0..bit_length(&e) {
            if (e[i / 64] >> (i % 64)) & 1 == 1 {
                result = divrem_mag(&mul_mag(&result, &base), &m).1;
            }
            base = divrem_mag(&mul_mag(&base, &base), &m).1;
        }
        big_to_nat(&Big::new(false, result))
    }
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

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_gcd(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a1) && lean_is_scalar(a2) {
            let (mut x, mut y) = (lean_unbox(a1), lean_unbox(a2));
            while y != 0 {
                (x, y) = (y, x % y);
            }
            return lean_box(x);
        }
        big_to_nat(&Big::new(
            false,
            gcd_mag(&nat_value(a1).mag, &nat_value(a2).mag),
        ))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_log2(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe {
        if lean_is_scalar(a) {
            let n = lean_unbox(a);
            return lean_box(if n == 0 {
                0
            } else {
                (usize::BITS - 1 - n.leading_zeros()) as usize
            });
        }
        lean_box(bit_length(mpz_limbs(a)) - 1)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_nat_size_in_bytes(a: b_lean_obj_arg) -> usize {
    unsafe {
        if lean_is_scalar(a) {
            8
        } else {
            mpz_limbs(a).len() * 8
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Int

#[abi]
pub unsafe extern "C-unwind" fn lean_big_int_to_nat(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let v = mpz_value(a);
        lean_dec(a);
        big_to_nat(&v)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_cstr_to_int(n: *const c_char) -> lean_obj_res {
    unsafe { big_to_int(&parse_decimal(core::ffi::CStr::from_ptr(n).to_bytes())) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_big_int_to_int(n: i32) -> lean_obj_res {
    unsafe { alloc_mpz(&Big::from_i64(n as i64)) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_big_size_t_to_int(n: usize) -> lean_obj_res {
    unsafe { alloc_mpz(&Big::from_u64(n as u64)) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_big_int64_to_int(n: i64) -> lean_obj_res {
    unsafe { big_to_int(&Big::from_i64(n)) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_neg(a: b_lean_obj_arg) -> lean_obj_res {
    unsafe { int_of_limbs(!mpz_is_neg(a), mpz_limbs(a)) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_add(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let (mut b1, mut b2) = ([0], [0]);
        let ((s1, x), (s2, y)) = (int_parts(a1, &mut b1), int_parts(a2, &mut b2));
        int_add_parts(s1, x, s2, y)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_sub(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let (mut b1, mut b2) = ([0], [0]);
        let ((s1, x), (s2, y)) = (int_parts(a1, &mut b1), int_parts(a2, &mut b2));
        int_add_parts(s1, x, !s2, y)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_mul(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let (mut b1, mut b2) = ([0], [0]);
        let ((s1, x), (s2, y)) = (int_parts(a1, &mut b1), int_parts(a2, &mut b2));
        mul_then(x, y, |m| int_of_limbs(s1 != s2, m))
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_div(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let d = int_value(a2);
        if d.is_zero() {
            return a2;
        }
        big_to_int(&int_value(a1).tdiv_qr(&d).0)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_div_exact(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe { lean_int_big_div(a1, a2) }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_mod(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let d = int_value(a2);
        if d.is_zero() {
            lean_inc(a1);
            return a1;
        }
        big_to_int(&int_value(a1).tdiv_qr(&d).1)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_ediv(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let d = int_value(a2);
        if d.is_zero() {
            return a2;
        }
        let (mut q, r) = int_value(a1).tdiv_qr(&d);
        if r.neg {
            q = if !d.neg {
                q.sub(&Big::from_u64(1))
            } else {
                q.add(&Big::from_u64(1))
            };
        }
        big_to_int(&q)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_emod(
    a1: b_lean_obj_arg,
    a2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let d = int_value(a2);
        if d.is_zero() {
            lean_inc(a1);
            return a1;
        }
        let (_, mut r) = int_value(a1).tdiv_qr(&d);
        if r.neg {
            r = if !d.neg { r.add(&d) } else { r.sub(&d) };
        }
        big_to_int(&r)
    }
}

/// Signed comparison of sign-magnitude values (an empty magnitude is zero, whatever its sign).
fn cmp_int(sa: bool, a: &[u64], sb: bool, b: &[u64]) -> Ord {
    match (sa && !a.is_empty(), sb && !b.is_empty()) {
        (false, true) => Ord::Greater,
        (true, false) => Ord::Less,
        (false, false) => cmp_mag(a, b),
        (true, true) => cmp_mag(b, a),
    }
}

unsafe fn int_cmp_objs(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> Ord {
    unsafe {
        let (mut b1, mut b2) = ([0], [0]);
        let ((s1, x), (s2, y)) = (int_parts(a1, &mut b1), int_parts(a2, &mut b2));
        cmp_int(s1, x, s2, y)
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_eq(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    // As Lean, a scalar never equals a big number (big numbers are normalized).
    unsafe {
        if lean_is_scalar(a1) || lean_is_scalar(a2) {
            return false;
        }
        int_cmp_objs(a1, a2) == Ord::Equal
    }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_le(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { int_cmp_objs(a1, a2) != Ord::Greater }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_lt(a1: b_lean_obj_arg, a2: b_lean_obj_arg) -> bool {
    unsafe { int_cmp_objs(a1, a2) == Ord::Less }
}

#[abi]
pub unsafe extern "C-unwind" fn lean_int_big_nonneg(a: b_lean_obj_arg) -> bool {
    unsafe { !mpz_is_neg(a) }
}

// ---------------------------------------------------------------------------------------------
// Fixed-width conversions

#[abi]
pub unsafe extern "C-unwind" fn lean_uint8_of_big_nat(a: b_lean_obj_arg) -> u8 {
    unsafe { mpz_mod64(a) as u8 }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_uint16_of_big_nat(a: b_lean_obj_arg) -> u16 {
    unsafe { mpz_mod64(a) as u16 }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_uint32_of_big_nat(a: b_lean_obj_arg) -> u32 {
    unsafe { mpz_mod64(a) as u32 }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_uint64_of_big_nat(a: b_lean_obj_arg) -> u64 {
    unsafe { mpz_mod64(a) }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_usize_of_big_nat(a: b_lean_obj_arg) -> usize {
    unsafe { mpz_limbs(a).first().copied().unwrap_or(0) as usize }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_int8_of_big_int(a: b_lean_obj_arg) -> i8 {
    unsafe { mpz_mod64(a) as u8 as i8 }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_int16_of_big_int(a: b_lean_obj_arg) -> i16 {
    unsafe { mpz_mod64(a) as u16 as i16 }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_int32_of_big_int(a: b_lean_obj_arg) -> i32 {
    unsafe { mpz_mod64(a) as u32 as i32 }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_int64_of_big_int(a: b_lean_obj_arg) -> i64 {
    unsafe { mpz_mod64(a) as i64 }
}
#[abi]
pub unsafe extern "C-unwind" fn lean_isize_of_big_int(a: b_lean_obj_arg) -> isize {
    unsafe { mpz_mod64(a) as i64 as isize }
}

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

/// The allocation-free entry points against `Big` arithmetic, on random operands mixing scalars
/// and MPZ objects of various sizes and signs.
#[cfg(all(test, feature = "abi"))]
mod differential {
    use super::*;

    fn rng(s: &mut u64) -> u64 {
        *s ^= *s << 13;
        *s ^= *s >> 7;
        *s ^= *s << 17;
        *s
    }

    fn rand_big(s: &mut u64, neg_ok: bool) -> Big {
        let n = match rng(s) % 6 {
            0 => 0,
            1 | 2 => 1,
            3 => 2,
            4 => 1 + (rng(s) % 8) as usize,
            _ => 30 + (rng(s) % 50) as usize,
        };
        let mut mag: Vec<u64> = (0..n)
            .map(|_| match rng(s) % 4 {
                0 => 0,
                1 => u64::MAX,
                _ => rng(s),
            })
            .collect();
        if rng(s) % 3 == 0 && !mag.is_empty() {
            mag[0] %= 1000;
            mag.truncate(1);
        }
        trim(&mut mag);
        let neg = neg_ok && rng(s) % 2 == 0 && !mag.is_empty();
        Big::new(neg, mag)
    }

    /// spec 010 FR2: Lean's Nat and Int results and bignum sizes.
    #[test]
    fn nat_ops_match_big() {
        let mut s = 0x1234_5678_9abc_def1u64;
        for _ in 0..20_000 {
            let (x, y) = (rand_big(&mut s, false), rand_big(&mut s, false));
            unsafe {
                let (a, b) = (big_to_nat(&x), big_to_nat(&y));
                if lean_is_scalar(a) && lean_is_scalar(b) {
                    continue;
                }
                let check = |r: lean_obj_res, want: Big, what: &str| {
                    assert!(
                        nat_value(r) == want,
                        "{what}: {} {}",
                        x.to_decimal(),
                        y.to_decimal()
                    );
                    lean_dec(r);
                };
                check(lean_nat_big_add(a, b), x.add(&y), "add");
                check(lean_nat_big_mul(a, b), x.mul(&y), "mul");
                let d = if cmp_mag(&x.mag, &y.mag) == Ord::Less {
                    Big::new(false, vec![])
                } else {
                    x.sub(&y)
                };
                check(lean_nat_big_sub(a, b), d, "sub");
                if !y.is_zero() {
                    let (q, r) = x.tdiv_qr(&y);
                    check(lean_nat_big_div(a, b), q, "div");
                    check(lean_nat_big_mod(a, b), r, "mod");
                }
                assert_eq!(lean_nat_big_lt(a, b), x.cmp(&y) == Ord::Less, "lt");
                assert_eq!(lean_nat_big_le(a, b), x.cmp(&y) != Ord::Greater, "le");
                assert_eq!(lean_nat_big_eq(a, b), x == y, "eq");
                if !lean_is_scalar(a) {
                    check(lean_nat_big_succ(a), x.add(&Big::from_u64(1)), "succ");
                    assert_eq!(lean_uint64_of_big_nat(a), x.mod64(), "uint64_of");
                }
                lean_dec(a);
                lean_dec(b);
            }
        }
    }

    /// spec 010 FR2: Lean's Nat and Int results and bignum sizes.
    #[test]
    fn int_ops_match_big() {
        let mut s = 0x0fed_cba9_8765_4321u64;
        for _ in 0..20_000 {
            let (x, y) = (rand_big(&mut s, true), rand_big(&mut s, true));
            unsafe {
                let (a, b) = (big_to_int(&x), big_to_int(&y));
                if lean_is_scalar(a) && lean_is_scalar(b) {
                    continue;
                }
                let check = |r: lean_obj_res, want: Big, what: &str| {
                    assert!(
                        int_value(r) == want,
                        "{what}: {} {}",
                        x.to_decimal(),
                        y.to_decimal()
                    );
                    lean_dec(r);
                };
                check(lean_int_big_add(a, b), x.add(&y), "add");
                check(lean_int_big_sub(a, b), x.sub(&y), "sub");
                check(lean_int_big_mul(a, b), x.mul(&y), "mul");
                assert_eq!(lean_int_big_lt(a, b), x.cmp(&y) == Ord::Less, "lt");
                assert_eq!(lean_int_big_le(a, b), x.cmp(&y) != Ord::Greater, "le");
                assert_eq!(lean_int_big_eq(a, b), x == y, "eq");
                if !lean_is_scalar(a) {
                    check(lean_int_big_neg(a), x.neg(), "neg");
                    assert_eq!(lean_int64_of_big_int(a), x.mod64() as i64, "int64_of");
                }
                lean_dec(a);
                lean_dec(b);
            }
        }
    }

    /// spec 010 FR2: Lean's Nat and Int results and bignum sizes.
    #[test]
    fn overflow_mul_and_usize_repr() {
        unsafe {
            for (a, b) in [
                (usize::MAX, usize::MAX),
                (1 << 63, 2),
                (3, 1 << 62),
                (0, usize::MAX),
            ] {
                let r = lean_nat_overflow_mul(a, b);
                let want = Big::from_u64(a as u64).mul(&Big::from_u64(b as u64));
                assert!(nat_value(r) == want);
                lean_dec(r);
            }
            for n in [0usize, 7, 10, 99, 100, 12345, usize::MAX] {
                let s = crate::string::lean_string_of_usize(n);
                assert_eq!(lean_string_bytes(s), n.to_string().as_bytes());
                assert_eq!(lean_string_len(s), n.to_string().len());
                lean_dec(s);
            }
        }
    }
}
