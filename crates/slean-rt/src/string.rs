//! Strings and UTF-8. Ported from `src/runtime/object.cpp` (strings) and `src/runtime/utf8.cpp`
//! (Lean 4, Apache 2.0). Lean strings are NUL-terminated UTF-8 with cached byte size and length.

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

#[inline(always)]
fn is_utf8_first_byte(c: u8) -> bool {
    c & 0x80 == 0 || c & 0xe0 == 0xc0 || c & 0xf0 == 0xe0 || c & 0xf8 == 0xf0
}

/// Writes the UTF-8 encoding of `c` at `d`, returns the number of bytes (1..=4).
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

pub fn push_unicode_scalar(s: &mut Vec<u8>, c: u32) {
    let mut buf = [0u8; 4];
    let n = unsafe { encode_utf8(c, buf.as_mut_ptr()) };
    s.extend_from_slice(&buf[..n]);
}

#[unsafe(no_mangle)]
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_utf8_n_strlen(str: *const c_char, sz: usize) -> usize {
    unsafe {
        let p = str as *const u8;
        let (mut r, mut i) = (0, 0);
        while i < sz {
            r += 1;
            i += get_utf8_size(*p.add(i));
        }
        r
    }
}

pub fn utf8_strlen(s: &[u8]) -> usize {
    unsafe { lean_utf8_n_strlen(s.as_ptr() as *const c_char, s.len()) }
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_mk_string_unchecked(
    s: *const c_char,
    sz: usize,
    len: usize,
) -> lean_obj_res {
    unsafe {
        let rsz = sz + 1;
        let r = lean_alloc_string(rsz, rsz, len);
        core::ptr::copy_nonoverlapping(s as *const u8, lean_string_wcstr(r), sz);
        *lean_string_wcstr(r).add(sz) = 0;
        r
    }
}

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
    unsafe { mk_string_unchecked(&out, i) }
}

pub unsafe fn mk_string_from_bytes(s: &[u8]) -> lean_obj_res {
    let (mut pos, mut i) = (0, 0);
    if validate_utf8(s, &mut pos, &mut i) {
        unsafe { mk_string_unchecked(&s[..pos], i) }
    } else {
        mk_string_lossy_recover(s, pos, i)
    }
}

pub unsafe fn mk_string(s: &str) -> lean_obj_res {
    unsafe { mk_string_unchecked(s.as_bytes(), s.chars().count()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_mk_string_from_bytes(
    s: *const c_char,
    sz: usize,
) -> lean_obj_res {
    unsafe { mk_string_from_bytes(core::slice::from_raw_parts(s as *const u8, sz)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_mk_string_from_bytes_unchecked(
    s: *const c_char,
    sz: usize,
) -> lean_obj_res {
    unsafe { lean_mk_string_unchecked(s, sz, lean_utf8_n_strlen(s, sz)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_mk_string(s: *const c_char) -> lean_obj_res {
    unsafe { lean_mk_string_from_bytes(s, libc::strlen(s)) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_mk_ascii_string_unchecked(s: *const c_char) -> lean_obj_res {
    unsafe {
        let len = libc::strlen(s);
        lean_mk_string_unchecked(s, len, len)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_from_utf8_unchecked(a: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let r = lean_mk_string_from_bytes_unchecked(
            lean_sarray_cptr(a) as *const c_char,
            lean_sarray_size(a),
        );
        lean_dec(a);
        r
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_validate_utf8(a: b_lean_obj_arg) -> u8 {
    let (mut pos, mut i) = (0, 0);
    unsafe {
        validate_utf8(
            core::slice::from_raw_parts(lean_sarray_cptr(a), lean_sarray_size(a)),
            &mut pos,
            &mut i,
        ) as u8
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_to_utf8(s: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let sz = lean_string_size(s) - 1;
        let r = lean_alloc_sarray(1, sz, sz);
        core::ptr::copy_nonoverlapping(lean_string_cstr(s), lean_sarray_cptr(r), sz);
        lean_dec(s);
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Copying and appending

unsafe fn string_ensure_capacity(o: lean_obj_arg, extra: usize) -> lean_obj_res {
    unsafe {
        let sz = lean_string_size(o);
        let cap = lean_string_capacity(o);
        if sz + extra > cap {
            let new_o = lean_alloc_string(sz, cap + sz + extra, lean_string_len(o));
            if lean_string_is_marked_linear(o) {
                lean_string_mark_linear_core(new_o);
            }
            core::ptr::copy_nonoverlapping(lean_string_cstr(o), lean_string_wcstr(new_o), sz);
            crate::alloc::dealloc(o, lean_string_byte_size(o));
            new_o
        } else {
            o
        }
    }
}

fn check_string_linearity(s: b_lean_obj_arg) {
    unsafe {
        if lean_string_is_marked_linear(s) && std::env::var_os("LEAN_ABORT_ON_NONLINEAR").is_some()
        {
            lean_internal_panic(
                c"string marked by `String.markLinear` was used non-linearly".as_ptr(),
            );
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_copy_string(s: lean_obj_arg, cap: usize) -> lean_obj_res {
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

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C-unwind" fn lean_copy_string_nonlinear(
    s: lean_obj_arg,
    cap: usize,
) -> lean_obj_res {
    check_string_linearity(s);
    unsafe { lean_copy_string(s, cap) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_push_cold(s: lean_obj_arg, c: u32) -> lean_obj_res {
    unsafe {
        let sz = lean_string_size(s);
        let r = if !lean_is_exclusive(s) {
            lean_copy_string_nonlinear(s, (sz + 5) * 2)
        } else {
            string_ensure_capacity(s, 5)
        };
        lean_string_push(r, c)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_append(
    s1: lean_obj_arg,
    s2: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let sz1 = lean_string_size(s1);
        let sz2 = lean_string_size(s2);
        let new_len = lean_string_len(s1) + lean_string_len(s2);
        let new_sz = sz1 + sz2 - 1;
        let r = if !lean_is_exclusive(s1) {
            lean_copy_string_nonlinear(s1, new_sz * 2)
        } else {
            string_ensure_capacity(s1, sz2 - 1)
        };
        core::ptr::copy_nonoverlapping(
            lean_string_cstr(s2),
            lean_string_wcstr(r).add(sz1 - 1),
            sz2 - 1,
        );
        let o = lean_to_string(r);
        (*o).m_size = new_sz;
        (*o).m_length = new_len;
        *lean_string_wcstr(r).add(new_sz - 1) = 0;
        r
    }
}

// ---------------------------------------------------------------------------------------------
// Comparison and hashing

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_eq_cold(
    s1: b_lean_obj_arg,
    s2: b_lean_obj_arg,
) -> bool {
    unsafe {
        let n = lean_string_size(s1);
        core::slice::from_raw_parts(lean_string_cstr(s1), n)
            == core::slice::from_raw_parts(lean_string_cstr(s2), n)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_lt(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> bool {
    unsafe { lean_string_bytes(s1) < lean_string_bytes(s2) }
}

/// Constructor indices of `Ordering`: lt = 0, eq = 1, gt = 2.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_compare(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> u8 {
    unsafe { (lean_string_bytes(s1).cmp(lean_string_bytes(s2)) as i8 + 1) as u8 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_hash(s: b_lean_obj_arg) -> u64 {
    unsafe { crate::hash::hash_str(lean_string_bytes(s), 11) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_of_usize(n: usize) -> lean_obj_res {
    unsafe { mk_string(&n.to_string()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_memcmp(
    s1: b_lean_obj_arg,
    s2: b_lean_obj_arg,
    lstart: b_lean_obj_arg,
    rstart: b_lean_obj_arg,
    len: b_lean_obj_arg,
) -> u8 {
    unsafe {
        let n = lean_unbox(len);
        let l = core::slice::from_raw_parts(lean_string_cstr(s1).add(lean_unbox(lstart)), n);
        let r = core::slice::from_raw_parts(lean_string_cstr(s2).add(lean_unbox(rstart)), n);
        (l == r) as u8
    }
}

/// `String.Slice`: (str, startInclusive, endExclusive).
unsafe fn slice_bytes<'a>(slice: b_lean_obj_arg) -> &'a [u8] {
    unsafe {
        let s = lean_ctor_get(slice, 0);
        let start = lean_unbox(lean_ctor_get(slice, 1));
        let end = lean_unbox(lean_ctor_get(slice, 2));
        core::slice::from_raw_parts(lean_string_cstr(s).add(start), end - start)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_slice_hash(s: b_lean_obj_arg) -> u64 {
    unsafe { crate::hash::hash_str(slice_bytes(s), 11) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_slice_dec_lt(s1: b_lean_obj_arg, s2: b_lean_obj_arg) -> u8 {
    unsafe { (slice_bytes(s1) < slice_bytes(s2)) as u8 }
}

// ---------------------------------------------------------------------------------------------
// Characters and positions

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_mk(cs: lean_obj_arg) -> lean_obj_res {
    unsafe {
        let mut s = Vec::new();
        let mut o = cs;
        let mut len = 0;
        while !lean_is_scalar(o) {
            push_unicode_scalar(&mut s, lean_unbox_uint32(lean_ctor_get(o, 0)));
            o = lean_ctor_get(o, 1);
            len += 1;
        }
        lean_dec(cs);
        mk_string_unchecked(&s, len)
    }
}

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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_get(s: b_lean_obj_arg, i0: b_lean_obj_arg) -> u32 {
    unsafe {
        if !lean_is_scalar(i0) {
            return lean_char_default_value();
        }
        let i = lean_unbox(i0);
        let b = lean_string_bytes(s);
        if i >= b.len() {
            return lean_char_default_value();
        }
        let mut r = 0;
        if utf8_get_core(b, i, &mut r).is_some() {
            r
        } else {
            lean_char_default_value()
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_get_fast_cold(
    str: *const u8,
    i: usize,
    size: usize,
    _c: u8,
) -> u32 {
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

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_get_opt(
    s: b_lean_obj_arg,
    i0: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(i0) {
            return lean_box(0);
        }
        let i = lean_unbox(i0);
        let b = lean_string_bytes(s);
        if i >= b.len() {
            return lean_box(0);
        }
        let mut r = 0;
        if utf8_get_core(b, i, &mut r).is_some() {
            let o = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(o, 0, lean_box_uint32(r));
            o
        } else {
            lean_box(0)
        }
    }
}

unsafe fn utf8_get_panic() -> u32 {
    unsafe {
        lean_panic_fn(
            lean_box(0),
            mk_string("Error: invalid `String.Pos` at `String.get!`"),
        )
    };
    lean_char_default_value()
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_get_bang(
    s: b_lean_obj_arg,
    i0: b_lean_obj_arg,
) -> u32 {
    unsafe {
        if !lean_is_scalar(i0) {
            return utf8_get_panic();
        }
        let i = lean_unbox(i0);
        let b = lean_string_bytes(s);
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
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_next(
    s: b_lean_obj_arg,
    i0: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(i0) {
            return lean_nat_add(i0, lean_box(1));
        }
        let i = lean_unbox(i0);
        let b = lean_string_bytes(s);
        if i >= b.len() {
            return lean_usize_to_nat(i + 1);
        }
        let c = b[i];
        lean_box(
            i + if c & 0x80 == 0 {
                1
            } else if c & 0xe0 == 0xc0 {
                2
            } else if c & 0xf0 == 0xe0 {
                3
            } else if c & 0xf8 == 0xf0 {
                4
            } else {
                1
            },
        )
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn lean_string_utf8_next_fast_cold(i: usize, c: u8) -> lean_obj_res {
    lean_box(
        i + if c & 0xe0 == 0xc0 {
            2
        } else if c & 0xf0 == 0xe0 {
            3
        } else if c & 0xf8 == 0xf0 {
            4
        } else {
            1
        },
    )
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_is_valid_pos(
    s: b_lean_obj_arg,
    i0: b_lean_obj_arg,
) -> u8 {
    unsafe {
        if !lean_is_scalar(i0) {
            return 0;
        }
        let i = lean_unbox(i0);
        let b = lean_string_bytes(s);
        if i > b.len() {
            return 0;
        }
        if i == b.len() {
            return 1;
        }
        is_utf8_first_byte(b[i]) as u8
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_extract_fast(
    s: b_lean_obj_arg,
    b0: b_lean_obj_arg,
    e0: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let (b, e) = (lean_unbox(b0), lean_unbox(e0));
        if b >= e {
            return mk_string_unchecked(b"", 0);
        }
        lean_mk_string_from_bytes_unchecked(lean_string_cstr(s).add(b) as *const c_char, e - b)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_extract(
    s: b_lean_obj_arg,
    b0: b_lean_obj_arg,
    e0: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        let b = if lean_is_scalar(b0) {
            lean_unbox(b0)
        } else {
            usize::MAX
        };
        let mut e = if lean_is_scalar(e0) {
            lean_unbox(e0)
        } else {
            usize::MAX
        };
        let str = lean_string_bytes(s);
        let sz = str.len();
        if b >= e || b >= sz {
            return mk_string_unchecked(b"", 0);
        }
        if !is_utf8_first_byte(str[b]) {
            return mk_string_unchecked(b"", 0);
        }
        if e > sz {
            e = sz;
        }
        if e < sz && !is_utf8_first_byte(str[e]) {
            e = sz;
        }
        lean_mk_string_from_bytes_unchecked(str.as_ptr().add(b) as *const c_char, e - b)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_prev(
    s: b_lean_obj_arg,
    i0: b_lean_obj_arg,
) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(i0) {
            return lean_nat_sub(i0, lean_box(1));
        }
        let mut i = lean_unbox(i0);
        let str = lean_string_bytes(s);
        if i == 0 {
            return lean_box(0);
        } else if i > str.len() {
            return lean_box(i - 1);
        }
        i -= 1;
        while !is_utf8_first_byte(str[i]) {
            i -= 1;
        }
        lean_box(i)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn lean_string_utf8_set(
    s: lean_obj_arg,
    i0: b_lean_obj_arg,
    c: u32,
) -> lean_obj_res {
    unsafe {
        if !lean_is_scalar(i0) {
            return s;
        }
        let i = lean_unbox(i0);
        let sz = lean_string_size(s) - 1;
        if i >= sz {
            return s;
        }
        let cur = *lean_string_cstr(s).add(i);
        if cur < 128 && c < 128 {
            let r = lean_string_ensure_exclusive(s);
            *lean_string_wcstr(r).add(i) = c as u8;
            return r;
        }
        if !is_utf8_first_byte(cur) {
            return s;
        }
        if !lean_is_exclusive(s) {
            check_string_linearity(s);
        }
        let mut new_s = lean_string_bytes(s).to_vec();
        let len = lean_string_len(s);
        let marked = lean_string_is_marked_linear(s);
        lean_dec(s);
        let old_sz = match cur {
            c if c & 0x80 == 0 => 1,
            c if c & 0xe0 == 0xc0 => 2,
            c if c & 0xf0 == 0xe0 => 3,
            c if c & 0xf8 == 0xf0 => 4,
            _ => 1,
        };
        let mut enc = Vec::new();
        push_unicode_scalar(&mut enc, c);
        let end = (i + old_sz).min(new_s.len());
        new_s.splice(i..end, enc);
        let r = mk_string_unchecked(&new_s, len);
        if marked {
            lean_string_mark_linear_core(r);
        }
        r
    }
}
