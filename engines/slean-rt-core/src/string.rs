//! Strings and UTF-8. Ported from `src/runtime/object.cpp` (strings) and `src/runtime/utf8.cpp`
//! (Lean 4, Apache 2.0). Lean strings are NUL-terminated UTF-8 with cached byte size and length.

use crate::abi;
use crate::frame::Owned;
use crate::lean::*;
use core::ffi::c_char;

pub fn get_utf8_size(c: u8) -> usize {
    if c & 0x80 == 0 {
        1
    } else if c & 0xE0 == 0xC0 {
        2
    } else if c & 0xF0 == 0xE0 {
        3
    } else if c & 0xF8 == 0xF0 {
        4
    } else if c & 0xFC == 0xF8 {
        5
    } else if c & 0xFE == 0xFC {
        6
    } else {
        1
    }
}

/// Writes the UTF-8 encoding of `c` at `d`, returns the number of bytes (1..=4).
///
/// # Safety
/// `d` points to 4 writable bytes.
#[inline(always)]
pub unsafe fn encode_utf8(c: u32, d: *mut u8) -> usize {
    unsafe {
        if c < 0x80 {
            *d = c as u8;
            1
        } else if c < 0x800 {
            *d = (0xc0 | (c >> 6)) as u8;
            *d.add(1) = (0x80 | (c & 0x3f)) as u8;
            2
        } else if c < 0x10000 {
            *d = (0xe0 | (c >> 12)) as u8;
            *d.add(1) = (0x80 | ((c >> 6) & 0x3f)) as u8;
            *d.add(2) = (0x80 | (c & 0x3f)) as u8;
            3
        } else {
            *d = (0xf0 | (c >> 18)) as u8;
            *d.add(1) = (0x80 | ((c >> 12) & 0x3f)) as u8;
            *d.add(2) = (0x80 | ((c >> 6) & 0x3f)) as u8;
            *d.add(3) = (0x80 | (c & 0x3f)) as u8;
            4
        }
    }
}

/// The UTF-8 encoding of `c` ([`encode_utf8`]'s bytes, any `u32` accepted), and its length.
pub fn encode_utf8_array(c: u32) -> ([u8; 4], usize) {
    if c < 0x80 {
        ([c as u8, 0, 0, 0], 1)
    } else if c < 0x800 {
        (
            [(0xc0 | (c >> 6)) as u8, (0x80 | (c & 0x3f)) as u8, 0, 0],
            2,
        )
    } else if c < 0x10000 {
        (
            [
                (0xe0 | (c >> 12)) as u8,
                (0x80 | ((c >> 6) & 0x3f)) as u8,
                (0x80 | (c & 0x3f)) as u8,
                0,
            ],
            3,
        )
    } else {
        (
            [
                (0xf0 | (c >> 18)) as u8,
                (0x80 | ((c >> 12) & 0x3f)) as u8,
                (0x80 | ((c >> 6) & 0x3f)) as u8,
                (0x80 | (c & 0x3f)) as u8,
            ],
            4,
        )
    }
}

pub fn push_unicode_scalar(s: &mut Vec<u8>, c: u32) {
    let (buf, n) = encode_utf8_array(c);
    s.extend_from_slice(&buf[..n]);
}

/// # Safety
/// `str` is a NUL-terminated byte string.
#[abi]
pub unsafe extern "C-unwind" fn lean_utf8_strlen(str: *const c_char) -> usize {
    unsafe {
        let mut p = str as *const u8;
        let mut r = 0;
        while *p != 0 {
            r += 1;
            p = p.add(get_utf8_size(*p));
        }
        r
    }
}

/// # Safety
/// `str` points to `sz` readable bytes.
#[abi]
pub unsafe extern "C-unwind" fn lean_utf8_n_strlen(str: *const c_char, sz: usize) -> usize {
    utf8_strlen(unsafe { core::slice::from_raw_parts(str as *const u8, sz) })
}

/// The number of UTF-8 scalars in `s`, by their first bytes (`utf8_strlen`).
pub fn utf8_strlen(s: &[u8]) -> usize {
    let (mut r, mut i) = (0, 0);
    while i < s.len() {
        r += 1;
        i += get_utf8_size(s[i]);
    }
    r
}

/// Decodes the scalar at `i`, advancing `i`; an invalid byte decodes as itself (`next_utf8`).
pub fn next_utf8(s: &[u8], i: &mut usize) -> u32 {
    let mut r = 0;
    if let Some(n) = utf8_get_core(s, *i, &mut r) {
        *i += n;
        r
    } else {
        let c = s[*i] as u32;
        *i += 1;
        c
    }
}

fn validate_utf8_one(s: &[u8], pos: &mut usize) -> bool {
    let size = s.len();
    let c = s[*pos] as u32;
    if c & 0x80 == 0 {
        *pos += 1;
    } else if c & 0xe0 == 0xc0 {
        if *pos + 1 >= size {
            return false;
        }
        let c1 = s[*pos + 1] as u32;
        if c1 & 0xc0 != 0x80 {
            return false;
        }
        let r = ((c & 0x1f) << 6) | (c1 & 0x3f);
        if r < 0x80 {
            return false;
        }
        *pos += 2;
    } else if c & 0xf0 == 0xe0 {
        if *pos + 2 >= size {
            return false;
        }
        let (c1, c2) = (s[*pos + 1] as u32, s[*pos + 2] as u32);
        if c1 & 0xc0 != 0x80 || c2 & 0xc0 != 0x80 {
            return false;
        }
        let r = ((c & 0x0f) << 12) | ((c1 & 0x3f) << 6) | (c2 & 0x3f);
        if r < 0x800 || (0xD800..=0xDFFF).contains(&r) {
            return false;
        }
        *pos += 3;
    } else if c & 0xf8 == 0xf0 {
        if *pos + 3 >= size {
            return false;
        }
        let (c1, c2, c3) = (s[*pos + 1] as u32, s[*pos + 2] as u32, s[*pos + 3] as u32);
        if c1 & 0xc0 != 0x80 || c2 & 0xc0 != 0x80 || c3 & 0xc0 != 0x80 {
            return false;
        }
        let r = ((c & 0x07) << 18) | ((c1 & 0x3f) << 12) | ((c2 & 0x3f) << 6) | (c3 & 0x3f);
        if !(0x10000..=0x10FFFF).contains(&r) {
            return false;
        }
        *pos += 4;
    } else {
        return false;
    }
    true
}

/// Validates `s[pos..]`, counting scalars in `i`; on failure `pos` is the offending position.
pub fn validate_utf8(s: &[u8], pos: &mut usize, i: &mut usize) -> bool {
    while *pos < s.len() {
        if !validate_utf8_one(s, pos) {
            return false;
        }
        *i += 1;
    }
    true
}

// ---------------------------------------------------------------------------------------------
// Construction

/// # Safety
/// `s` points to `sz` readable bytes of valid UTF-8 text with `len` scalars, and the runtime's
/// allocator is set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_mk_string_unchecked(
    s: *const c_char,
    sz: usize,
    len: usize,
) -> lean_obj_res {
    // SAFETY: the function's contract.
    unsafe {
        let rsz = sz + 1;
        let r = lean_alloc_string(rsz, rsz, len);
        core::ptr::copy_nonoverlapping(s as *const u8, lean_string_wcstr(r), sz);
        *lean_string_wcstr(r).add(sz) = 0;
        r
    }
}

/// # Safety
/// `s` is valid UTF-8 text with `len` scalars, and the runtime's allocator is set up.
pub unsafe fn mk_string_unchecked(s: &[u8], len: usize) -> lean_obj_res {
    unsafe { lean_mk_string_unchecked(s.as_ptr() as *const c_char, s.len(), len) }
}

fn mk_string_lossy_recover(s: &[u8], mut pos: usize, mut i: usize) -> lean_obj_res {
    let mut out = s[..pos].to_vec();
    let mut start = pos;
    while pos < s.len() {
        if !validate_utf8_one(s, &mut pos) {
            out.extend_from_slice(&s[start..pos]);
            out.extend_from_slice("\u{fffd}".as_bytes());
            loop {
                pos += 1;
                if !(pos < s.len() && (s[pos] & 0xc0) == 0x80) {
                    break;
                }
            }
            start = pos;
        }
        i += 1;
    }
    out.extend_from_slice(&s[start..pos]);
    // SAFETY: `out` is valid UTF-8 (each invalid sequence was replaced by U+FFFD) of `i` scalars.
    unsafe { mk_string_unchecked(&out, i) }
}

pub fn mk_string_from_bytes(s: &[u8]) -> lean_obj_res {
    let (mut pos, mut i) = (0, 0);
    if validate_utf8(s, &mut pos, &mut i) {
        unsafe { mk_string_unchecked(&s[..pos], i) }
    } else {
        mk_string_lossy_recover(s, pos, i)
    }
}

pub fn mk_string(s: &str) -> lean_obj_res {
    // SAFETY: a `&str` is valid UTF-8, of `chars().count()` scalars.
    unsafe { mk_string_unchecked(s.as_bytes(), s.chars().count()) }
}

/// # Safety
/// `s` points to `sz` readable bytes, and the runtime's allocator is set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_mk_string_from_bytes(
    s: *const c_char,
    sz: usize,
) -> lean_obj_res {
    unsafe { mk_string_from_bytes(core::slice::from_raw_parts(s as *const u8, sz)) }
}

/// # Safety
/// `s` points to `sz` readable bytes of valid UTF-8 text, and the runtime's allocator is set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_mk_string_from_bytes_unchecked(
    s: *const c_char,
    sz: usize,
) -> lean_obj_res {
    unsafe { lean_mk_string_unchecked(s, sz, lean_utf8_n_strlen(s, sz)) }
}

/// # Safety
/// `s` is a NUL-terminated byte string, and the runtime's allocator is set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_mk_string(s: *const c_char) -> lean_obj_res {
    unsafe { lean_mk_string_from_bytes(s, libc::strlen(s)) }
}

/// # Safety
/// `s` is a NUL-terminated ASCII string, and the runtime's allocator is set up.
#[abi]
pub unsafe extern "C-unwind" fn lean_mk_ascii_string_unchecked(s: *const c_char) -> lean_obj_res {
    unsafe {
        let len = libc::strlen(s);
        lean_mk_string_unchecked(s, len, len)
    }
}

// ---------------------------------------------------------------------------------------------
// Copying and appending

/// # Safety
/// `s` is a live string object.
unsafe fn check_string_linearity(s: b_lean_obj_arg) {
    unsafe {
        if lean_string_is_marked_linear(s) && std::env::var_os("LEAN_ABORT_ON_NONLINEAR").is_some()
        {
            lean_internal_panic(
                c"string marked by `String.markLinear` was used non-linearly".as_ptr(),
            );
        }
    }
}

/// # Safety
/// `s` is an owned string object (released here) and `cap` is at least its size.
#[inline(always)]
unsafe fn copy_string_raw(s: lean_obj_arg, cap: usize) -> lean_obj_res {
    unsafe {
        let sz = lean_string_size(s);
        let r = lean_alloc_string(sz, cap, lean_string_len(s));
        if lean_string_is_marked_linear(s) {
            lean_string_mark_linear_core(r);
        }
        core::ptr::copy_nonoverlapping(lean_string_cstr(s), lean_string_wcstr(r), sz);
        lean_dec_ref(s);
        r
    }
}

/// # Safety
/// `s` is an owned string object (released here) and `cap` is at least its size.
#[inline(always)]
unsafe fn copy_string_nonlinear_raw(s: lean_obj_arg, cap: usize) -> lean_obj_res {
    unsafe {
        check_string_linearity(s);
        lean_copy_string(s, cap)
    }
}

// ---------------------------------------------------------------------------------------------
// Comparison and hashing

// `String.Slice`: (str, startInclusive, endExclusive).
// ---------------------------------------------------------------------------------------------
// Characters and positions

/// Decodes a valid scalar at `i` (with `i < s.len()`); returns its byte length.
#[inline(always)]
fn utf8_get_core(s: &[u8], i: usize, result: &mut u32) -> Option<usize> {
    let size = s.len();
    let c = s[i] as u32;
    if c & 0x80 == 0 {
        *result = c;
        return Some(1);
    }
    if c & 0xe0 == 0xc0 && i + 1 < size {
        let r = ((c & 0x1f) << 6) | (s[i + 1] as u32 & 0x3f);
        if r >= 0x80 {
            *result = r;
            return Some(2);
        }
    }
    if c & 0xf0 == 0xe0 && i + 2 < size {
        let r = ((c & 0x0f) << 12) | ((s[i + 1] as u32 & 0x3f) << 6) | (s[i + 2] as u32 & 0x3f);
        if r >= 0x800 && !(0xD800..=0xDFFF).contains(&r) {
            *result = r;
            return Some(3);
        }
    }
    if c & 0xf8 == 0xf0 && i + 3 < size {
        let r = ((c & 0x07) << 18)
            | ((s[i + 1] as u32 & 0x3f) << 12)
            | ((s[i + 2] as u32 & 0x3f) << 6)
            | (s[i + 3] as u32 & 0x3f);
        if (0x10000..=0x10FFFF).contains(&r) {
            *result = r;
            return Some(4);
        }
    }
    None
}

/// # Safety
/// `str` points to `size` readable bytes and `i` is below `size`.
#[abi]
pub unsafe extern "C-unwind" fn lean_string_utf8_get_fast_cold(
    str: *const u8,
    i: usize,
    size: usize,
    _c: u8,
) -> u32 {
    // SAFETY: the function's contract.
    unsafe {
        let b = core::slice::from_raw_parts(str, size);
        let mut r = 0;
        if utf8_get_core(b, i, &mut r).is_some() {
            r
        } else {
            lean_char_default_value()
        }
    }
}

/// `String.get!`'s panic for an invalid position: the default character.
fn utf8_get_panic() -> u32 {
    crate::object::panic_with(
        crate::frame::Owned::boxed(0),
        "Error: invalid `String.Pos` at `String.get!`",
    );
    lean_char_default_value()
}

/// `String.get! s i`: the character at byte position `i`, a panic (the default character) where
/// none starts.
#[abi(frame)]
pub fn lean_string_utf8_get_bang(
    s: crate::frame::Borrowed<'_>,
    i0: crate::frame::Borrowed<'_>,
) -> u32 {
    let Some(i) = i0.small_nat() else {
        return utf8_get_panic();
    };
    let b = s.str_bytes().expect("a String");
    if i >= b.len() {
        return utf8_get_panic();
    }
    let mut r = 0;
    if utf8_get_core(b, i, &mut r).is_some() {
        r
    } else {
        utf8_get_panic()
    }
}

// ---------------------------------------------------------------------------------------------
// Entries implemented in slean-rt-std on lean-obj's safe API (`export!`'s `native` form, with
// slean-rt's `abi` feature), declared here for the runtime's own callers and for Rust code that
// calls them by these names.

unsafe extern "C-unwind" {
    pub fn lean_string_from_utf8_unchecked(a: lean_obj_arg) -> lean_obj_res;
    pub fn lean_string_validate_utf8(a: b_lean_obj_arg) -> u8;
    // Ownership flipped in v4.36: borrowed (`b_lean_obj_arg`) in <= v4.35, owned (`lean_obj_arg`)
    // in >= v4.36 (spec 036 FR3).
    pub fn lean_string_to_utf8(s: lean_obj_arg) -> lean_obj_res;
    pub fn lean_string_data(s: lean_obj_arg) -> lean_obj_res;
    pub fn lean_string_push_cold(s: lean_obj_arg, c: u32) -> lean_obj_res;
    pub fn lean_string_append(s1: lean_obj_arg, s2: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_string_eq_cold(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> bool;
    pub fn lean_string_lt(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> bool;
    /// Constructor indices of `Ordering`: lt = 0, eq = 1, gt = 2.
    pub fn lean_string_compare(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> u8;
    pub fn lean_string_hash(s: b_lean_obj_arg) -> u64;
    pub fn lean_string_of_usize(n: usize) -> lean_obj_res;
    pub fn lean_string_memcmp(
        s1: b_lean_obj_arg,
        s2: b_lean_obj_arg,
        lstart: b_lean_obj_arg,
        rstart: b_lean_obj_arg,
        len: b_lean_obj_arg,
    ) -> u8;
    pub fn lean_string_utf8_get(s: b_lean_obj_arg, i0: b_lean_obj_arg) -> u32;
    pub fn lean_string_utf8_next(s: b_lean_obj_arg, i0: b_lean_obj_arg) -> lean_obj_res;
    pub safe fn lean_string_utf8_next_fast_cold(i: usize, c: u8) -> lean_obj_res;
    pub fn lean_string_is_valid_pos(s: b_lean_obj_arg, i0: b_lean_obj_arg) -> u8;
    pub fn lean_string_utf8_extract(
        s: b_lean_obj_arg,
        b0: b_lean_obj_arg,
        e0: b_lean_obj_arg,
    ) -> lean_obj_res;
    pub fn lean_string_utf8_prev(s: b_lean_obj_arg, i0: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_string_utf8_set(s: lean_obj_arg, i0: b_lean_obj_arg, c: u32) -> lean_obj_res;
    pub fn lean_slice_hash(s: b_lean_obj_arg) -> u64;
    pub fn lean_slice_dec_lt(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> u8;
    pub fn lean_string_mk(cs: lean_obj_arg) -> lean_obj_res;
    pub fn lean_string_utf8_get_opt(s: b_lean_obj_arg, i0: b_lean_obj_arg) -> lean_obj_res;
    pub fn lean_string_utf8_extract_fast(
        s: b_lean_obj_arg,
        b0: b_lean_obj_arg,
        e0: b_lean_obj_arg,
    ) -> lean_obj_res;
}

impl Owned {
    /// [`lean_copy_string`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn copy_string(self, cap: usize) -> Owned {
        // SAFETY: the objects as `lean_copy_string`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe { Owned::from_raw(copy_string_raw(self.into_raw(), cap)) }
    }

    /// [`lean_copy_string_nonlinear`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn copy_string_nonlinear(self, cap: usize) -> Owned {
        // SAFETY: the objects as `lean_copy_string_nonlinear`'s Lean signature declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe { Owned::from_raw(copy_string_nonlinear_raw(self.into_raw(), cap)) }
    }
}

/// # Safety
/// `s` is an owned string object (released here) and `cap` is at least its size.
#[abi(frame)]
pub fn lean_copy_string(s: Owned, cap: usize) -> Owned {
    s.copy_string(cap)
}

/// # Safety
/// `s` is an owned string object (released here) and `cap` is at least its size.
#[abi(frame)]
#[inline(never)]
pub fn lean_copy_string_nonlinear(s: Owned, cap: usize) -> Owned {
    s.copy_string_nonlinear(cap)
}
