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
use slean_base::mag::{add_into, divrem_limb, trim};

// The arithmetic on magnitudes (little-endian `u64` limbs without leading zeros), which the kernel
// computes with too.
pub use slean_base::mag::{
    add_mag, add_mag_into, bit_length, cmp_mag, divrem_mag, gcd_mag, mul_mag, mul_mag_into,
    pow_mag, shl_mag, shr_mag, sub_mag, sub_mag_into,
};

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
