//! Arbitrary-precision `Nat` and `Int` (the `lean_nat_big_*` / `lean_int_big_*` functions).
//!
//! Big numbers are `LeanMPZ` objects laid out like Lean v4.37.0's GMP-based `mpz_object`
//! (`{header; int _mp_alloc; int _mp_size; mp_limb_t *_mp_d}`, sign in `_mp_size`), with the limbs
//! stored inline right after the object, which is also how compacted regions (.olean files) store
//! them. Semantics follow `src/runtime/object.cpp` and `src/runtime/mpz.cpp` (Lean 4, Apache 2.0).

use crate::abi;
use crate::frame::Owned;
use crate::lean::*;
use core::ffi::{c_char, c_int, c_void};
use slean_base::number::{Integer, Natural};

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
// MPZ objects

/// # Safety
/// `o` is a live big-number object.
#[inline(always)]
pub unsafe fn mpz_is_neg(o: *mut lean_object) -> bool {
    unsafe { (*(o as *mut mpz_object)).m_size < 0 }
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

/// Allocates an MPZ object with limbs inline (none for a zero, which is an object only where Lean's runtime doesn't look at
/// the number). Counts one heartbeat, like Lean's `alloc_mpz` (one small-object allocation; GMP's limb
/// allocation does not count).
pub fn alloc_mpz(neg: bool, limbs: &[u64]) -> lean_obj_res {
    // SAFETY: a fresh allocation of the object's size, whose header, sign, size and inline digits
    // are written before it is returned.
    unsafe {
        let n = limbs.len();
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
        (*m).m_size = if neg { -len } else { len };
        (*m).m_digits = (o as *mut u8).add(MPZ_HEADER) as *mut u64;
        core::ptr::copy_nonoverlapping(limbs.as_ptr(), (*m).m_digits, n);
        o
    }
}

/// The object of a number that is being computed, with room for its limbs where they stay. (Computed elsewhere, a long number would take its
/// memory twice.) It counts as Lean's `alloc_mpz` once it's a number; one that's dropped before counts nothing.
pub struct Room(*mut mpz_object);

impl Room {
    /// Room for `n` limbs, all 0.
    pub fn new(n: usize) -> Room {
        // SAFETY: a fresh block of the object's size, whose header and fields are written, and whose limbs are all made 0, before anything reads
        // them. Nobody else has it.
        unsafe {
            let len = mpz_len(n);
            let o = lean_alloc_object(MPZ_HEADER + 8 * n);
            set_heap_mpz_header(o);
            let m = o as *mut mpz_object;
            (*m).m_alloc = len;
            (*m).m_size = len;
            (*m).m_digits = (o as *mut u8).add(MPZ_HEADER) as *mut u64;
            core::ptr::write_bytes((*m).m_digits, 0, n);
            Room(m)
        }
    }

    pub fn limbs(&mut self) -> &mut [u64] {
        // SAFETY: the object's `m_alloc` limbs, initialized by `new`, which this alone has.
        unsafe { core::slice::from_raw_parts_mut((*self.0).m_digits, (*self.0).m_alloc as usize) }
    }

    /// The number that the lowest `n` limbs are, of which the last one isn't 0, with that sign.
    pub fn number(self, neg: bool, n: usize) -> lean_obj_res {
        let m = core::mem::ManuallyDrop::new(self).0;
        crate::alloc::lean_inc_heartbeat();
        // SAFETY: the object that `self` had alone and leaves to the caller, with its first `n` limbs as its value.
        unsafe {
            let len = mpz_len(n);
            assert!(len <= (*m).m_alloc, "a number is no longer than its room");
            (*m).m_size = if neg { -len } else { len };
        }
        m as lean_obj_res
    }
}

impl Drop for Room {
    fn drop(&mut self) {
        // SAFETY: `new`'s object, which nobody else has. (`number` takes it out of here first.)
        unsafe { free_mpz(self.0 as *mut lean_object) }
    }
}

/// The number `o` says the size in its header that Lean's compactor writes, its limbs counted in: it's one that an import has made, and
/// [`set_heap_mpz_header`] says who sees that.
///
/// # Safety
/// `o` came from `alloc_mpz`, and only the caller has it. (One out of a [`Room`] can have room for more limbs than it has.)
pub unsafe fn mark_mpz_imported(o: *mut lean_object) {
    unsafe {
        let limbs = (*(o as *mut mpz_object)).m_size.unsigned_abs() as usize;
        // (its lowest 16 bits, as the compactor's own header has them)
        (*o).m_cs_sz = (MPZ_HEADER + 8 * limbs) as u16;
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
        let limbs = if n == 0 {
            &[]
        } else {
            core::slice::from_raw_parts((*v).limbs, n)
        };
        alloc_mpz((*v).size < 0, limbs)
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
    let get = slean_os::objects::symbol(c"__gmp_get_memory_functions");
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

/// `n` as a `Nat` object: a scalar when small, else a big number.
fn nat_object(n: &Natural) -> lean_obj_res {
    match n.to_usize() {
        Some(n) if n <= LEAN_MAX_SMALL_NAT => lean_box(n),
        _ => alloc_mpz(false, n.limbs()),
    }
}

/// `n` as an `Int` object: a scalar when small, else a big number.
fn int_object(n: &Integer) -> lean_obj_res {
    if let Some(m) = n.magnitude().to_u32() {
        let v = if n.is_below_zero() {
            -i64::from(m)
        } else {
            i64::from(m)
        };
        if (LEAN_MIN_SMALL_INT as i64..=LEAN_MAX_SMALL_INT as i64).contains(&v) {
            return lean_box(v as i32 as u32 as usize);
        }
    }
    alloc_mpz(n.is_below_zero(), n.magnitude().limbs())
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
// Nat

/// spec 010 FR89: the number that `text` says in decimal, as GMP's `mpz_set_str` reads it: spaces, tabs and line breaks
/// before it, between its digits and after it say nothing, but none may follow its `-`. What is no number is 0.
fn number_as_gmp(text: &[u8]) -> Integer {
    let is_space = |c: &u8| matches!(c, b' ' | b'\t'..=b'\r');
    let start = text.iter().position(|c| !is_space(c));
    let text = &text[start.unwrap_or(text.len())..];
    let (below_zero, text) = match text {
        [b'-', rest @ ..] => (true, rest),
        _ => (false, text),
    };
    if text.first().is_some_and(is_space) {
        return Integer::ZERO;
    }
    let digits: Vec<u8> = text.iter().copied().filter(|c| !is_space(c)).collect();
    Integer::new(
        below_zero,
        Natural::from_decimal(&digits).unwrap_or_default(),
    )
}

/// A `Nat` literal from its decimal digits (compiled code's big literals, and what C code read somewhere). A number below
/// zero is one here too, as in Lean's runtime (spec 010 FR87).
///
/// # Safety
/// `n` is a NUL-terminated string, and the runtime's allocator is set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_cstr_to_nat(n: *const c_char) -> lean_obj_res {
    // SAFETY: the caller's.
    let i = number_as_gmp(unsafe { core::ffi::CStr::from_ptr(n) }.to_bytes());
    match i.is_below_zero() {
        true => alloc_mpz(true, i.magnitude().limbs()),
        false => nat_object(i.magnitude()),
    }
}

// ---------------------------------------------------------------------------------------------
// Int

/// An `Int` from its decimal text ([`number_as_gmp`]).
///
/// # Safety
/// `n` is a NUL-terminated string, and the runtime's allocator is set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_cstr_to_int(n: *const c_char) -> lean_obj_res {
    // SAFETY: the caller's.
    int_object(&number_as_gmp(
        unsafe { core::ffi::CStr::from_ptr(n) }.to_bytes(),
    ))
}

/// # Safety
/// The runtime's allocator is set up.
#[inline(always)]
unsafe fn big_int_to_int_raw(n: i32) -> lean_obj_res {
    alloc_mpz(n < 0, &[u64::from(n.unsigned_abs())])
}

// ---------------------------------------------------------------------------------------------
// Fixed-width conversions

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR89: what C code gives `lean_cstr_to_nat` and `lean_cstr_to_int`, a line that it read for one, is read as
    /// GMP reads it. (The values are those of a program that asks stock Lean's library.)
    #[test]
    fn a_number_s_text_is_read_as_gmp_reads_it() {
        for (text, number) in [
            ("5", "5"),
            ("12 3", "123"),
            (" 5", "5"),
            ("5\n", "5"),
            ("\t5\r\n", "5"),
            ("-5", "-5"),
            (" -5 ", "-5"),
            ("- 5", "0"),
            ("-0", "0"),
            ("", "0"),
            (" ", "0"),
            ("-", "0"),
            ("12x", "0"),
            ("0x10", "0"),
            ("+7", "0"),
            ("007", "7"),
            ("1_000", "0"),
            ("1 8446744073709551616", "18446744073709551616"),
            ("-18446744073709551616", "-18446744073709551616"),
        ] {
            assert_eq!(
                number_as_gmp(text.as_bytes()).to_string(),
                number,
                "{text:?}"
            );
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
            let a = alloc_mpz(false, &[0, 1]);
            let b = alloc_mpz(false, &[0, 1]);
            assert_eq!(crate::object::lean_object_byte_size(a), 24);
            assert_eq!(crate::object::lean_object_data_byte_size(a), 24);
            assert_eq!(crate::sharecommon::lean_sharecommon_eq(a, b), 1);
            // A compacted bignum records 24 + 8 * limbs (two limbs here).
            let c = alloc_mpz(false, &[0, 1]);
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

#[abi]
unsafe extern "C-unwind" {
    /// `Literal.natHash` of a big number (Lean v4.37; lean.h's `lean_nat_hash`).
    pub fn lean_nat_big_hash(a: b_lean_obj_arg) -> u64;
}

#[abi]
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
