//! Strings and UTF-8 positions. Ported from `src/runtime/object.cpp` (strings) and
//! `src/runtime/utf8.cpp` of Lean v4.36.0 (Copyright Microsoft Corporation, Apache 2.0), as
//! slean-rt had them (engines/slean-rt/src/string.rs). Lean strings are UTF-8 with a cached
//! character count; positions are byte offsets (`String.Pos.Raw`, represented as its `Nat`), and a
//! position that is past the end, inside a character or too big for a `usize` is handled exactly
//! as Lean's runtime handles it.

use lean_obj::{LByteArray, LString, Nat};

/// `lean_char_default_value`: `'A'`, the character an invalid position reads as.
pub const CHAR_DEFAULT: u32 = 'A' as u32;

/// The byte width `String.next` steps over at a byte (`1` for a byte no character starts with).
#[inline(always)]
pub fn utf8_width(c: u8) -> usize {
    if c & 0x80 == 0 {
        1
    } else if c & 0xe0 == 0xc0 {
        2
    } else if c & 0xf0 == 0xe0 {
        3
    } else if c & 0xf8 == 0xf0 {
        4
    } else {
        1
    }
}

/// Whether a character can start at a byte.
#[inline(always)]
pub fn is_utf8_first_byte(c: u8) -> bool {
    c & 0x80 == 0 || c & 0xe0 == 0xc0 || c & 0xf0 == 0xe0 || c & 0xf8 == 0xf0
}

/// The valid scalar at `i < s.len()` and its byte width; `None` for an invalid sequence
/// (`utf8_get_core`).
#[inline(always)]
pub fn decode_at(s: &[u8], i: usize) -> Option<(u32, usize)> {
    let size = s.len();
    let c = s[i] as u32;
    if c & 0x80 == 0 {
        return Some((c, 1));
    }
    if c & 0xe0 == 0xc0 && i + 1 < size {
        let r = ((c & 0x1f) << 6) | (s[i + 1] as u32 & 0x3f);
        if r >= 0x80 {
            return Some((r, 2));
        }
    }
    if c & 0xf0 == 0xe0 && i + 2 < size {
        let r = ((c & 0x0f) << 12) | ((s[i + 1] as u32 & 0x3f) << 6) | (s[i + 2] as u32 & 0x3f);
        if r >= 0x800 && !(0xD800..=0xDFFF).contains(&r) {
            return Some((r, 3));
        }
    }
    if c & 0xf8 == 0xf0 && i + 3 < size {
        let r = ((c & 0x07) << 18)
            | ((s[i + 1] as u32 & 0x3f) << 12)
            | ((s[i + 2] as u32 & 0x3f) << 6)
            | (s[i + 3] as u32 & 0x3f);
        if (0x10000..=0x10FFFF).contains(&r) {
            return Some((r, 4));
        }
    }
    None
}

/// One sequence of `validate_utf8`, advancing `pos`.
fn validate_one(s: &[u8], pos: &mut usize) -> bool {
    let size = s.len();
    let c = s[*pos] as u32;
    let cont = |b: u8| b & 0xc0 == 0x80;
    if c & 0x80 == 0 {
        *pos += 1;
    } else if c & 0xe0 == 0xc0 {
        if *pos + 1 >= size || !cont(s[*pos + 1]) {
            return false;
        }
        if ((c & 0x1f) << 6) | (s[*pos + 1] as u32 & 0x3f) < 0x80 {
            return false;
        }
        *pos += 2;
    } else if c & 0xf0 == 0xe0 {
        if *pos + 2 >= size || !cont(s[*pos + 1]) || !cont(s[*pos + 2]) {
            return false;
        }
        let r =
            ((c & 0x0f) << 12) | ((s[*pos + 1] as u32 & 0x3f) << 6) | (s[*pos + 2] as u32 & 0x3f);
        if r < 0x800 || (0xD800..=0xDFFF).contains(&r) {
            return false;
        }
        *pos += 3;
    } else if c & 0xf8 == 0xf0 {
        if *pos + 3 >= size || !cont(s[*pos + 1]) || !cont(s[*pos + 2]) || !cont(s[*pos + 3]) {
            return false;
        }
        let r = ((c & 0x07) << 18)
            | ((s[*pos + 1] as u32 & 0x3f) << 12)
            | ((s[*pos + 2] as u32 & 0x3f) << 6)
            | (s[*pos + 3] as u32 & 0x3f);
        if !(0x10000..=0x10FFFF).contains(&r) {
            return false;
        }
        *pos += 4;
    } else {
        return false;
    }
    true
}

/// `validate_utf8`: `Ok(characters)` for valid UTF-8, else `Err(offending position)`.
pub fn validate_utf8(s: &[u8]) -> Result<usize, usize> {
    let (mut pos, mut n) = (0, 0);
    while pos < s.len() {
        if !validate_one(s, &mut pos) {
            return Err(pos);
        }
        n += 1;
    }
    Ok(n)
}

/// The string of bytes Lean has proved valid (`String.fromUTF8`, extraction at valid positions).
fn from_valid(bytes: &[u8]) -> LString {
    LString::new(std::str::from_utf8(bytes).expect("Lean string bytes are valid UTF-8"))
}

/// `String.validateUTF8 a` (`lean_string_validate_utf8`).
pub fn validate_utf8_array(a: &LByteArray) -> bool {
    validate_utf8(a.as_slice()).is_ok()
}

/// `String.fromUTF8 a h` (`lean_string_from_utf8_unchecked`).
pub fn from_utf8_unchecked(a: LByteArray) -> LString {
    from_valid(a.as_slice())
}

/// `lean_decode_lossy_utf8` (v4.35.0 `Lean.Shell.lean` / `runtime/object.cpp`, spec 036 FR3):
/// matches `lean_mk_string_lossy_recover` — where decoding fails at a byte, that byte and every
/// continuation byte (`0x80..=0xBF`) immediately after it become one `�` (U+FFFD).
pub fn decode_lossy_utf8(a: &LByteArray) -> LString {
    let b = a.as_slice();
    let mut out = String::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        match std::str::from_utf8(&b[i..]) {
            Ok(s) => {
                out.push_str(s);
                break;
            }
            Err(e) => {
                let valid = e.valid_up_to();
                out.push_str(std::str::from_utf8(&b[i..i + valid]).unwrap_or_default());
                out.push('\u{FFFD}');
                i += valid + 1;
                while i < b.len() && b[i] & 0xC0 == 0x80 {
                    i += 1;
                }
            }
        }
    }
    LString::new(&out)
}

/// `lean_get_max_ctor_scalars_size` (`lean.h`'s `LEAN_MAX_CTOR_SCALARS_SIZE = 1024`; spec 036
/// FR3): `Lean.IR.Checker`'s `getMaxCtorScalarsSize`, which v4.34's compiled checker calls at its
/// module's initialization (the v4.34 `leanchecker` aborted without it); exported on <= v4.34 only,
/// slean-core's checker ports export it from v4.35.
pub fn get_max_ctor_scalars_size(_u: lean_obj::Obj) -> Nat {
    Nat::small(1024)
}

/// `lean_get_max_ctor_tag` (<= v4.35 `lean.h`, `LeanMaxCtorTag = 243`; spec 036 FR3).
pub fn get_max_ctor_tag(_u: lean_obj::Obj) -> Nat {
    Nat::small(243)
}

/// `lean_get_usize_size` (<= v4.35 `lean.h`, `sizeof(size_t)`; spec 036 FR3).
pub fn get_usize_size(_u: lean_obj::Obj) -> Nat {
    Nat::small(std::mem::size_of::<usize>())
}

/// `String.toUTF8 s` (`lean_string_to_utf8`, owned in >= v4.36).
pub fn to_utf8(s: LString) -> LByteArray {
    LByteArray::from_slice(s.as_bytes())
}

/// `String.toUTF8 s` (`lean_string_to_utf8`, borrowed in <= v4.35; spec 036 FR3).
pub fn to_utf8_borrowed(s: &LString) -> LByteArray {
    LByteArray::from_slice(s.as_bytes())
}

/// `String.data s` (`lean_string_data`, <= v4.35; spec 036 FR3): owned `String` to `List Char`.
pub fn data(s: LString) -> lean_types::List<lean_types::Boxed<u32>> {
    use lean_types::prelude::*;
    let mut list = lean_types::List::nil();
    for c in s.as_str().chars().rev() {
        list = lean_types::List::cons(lean_types::Boxed::new(c as u32), list);
    }
    list
}

/// `String.push s c` (`lean_string_push`).
pub fn push(s: LString, c: u32) -> LString {
    s.push(char::from_u32(c).expect("a Lean `Char` is a Unicode scalar value"))
}

/// `String.append s t` (`lean_string_append`).
pub fn append(s: LString, t: &LString) -> LString {
    s.append_string(t)
}

/// `s == t` (`lean_string_eq`'s out-of-line part, which its inline part calls once the sizes
/// agree; any two strings here): by whole words, the last one overlapping the one before, without
/// a `bcmp` call, since the strings compared are mostly short (name components: `Name.beq` of two
/// equal names, from different modules' regions, compares every component, 400,000 times in an
/// image-less `import Lean`).
pub fn eq(s: &LString, t: &LString) -> bool {
    let (a, b) = (s.as_bytes(), t.as_bytes());
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let w8 = |x: &[u8], i: usize| u64::from_ne_bytes(x[i..i + 8].try_into().unwrap_or([0; 8]));
    let w4 = |x: &[u8], i: usize| u32::from_ne_bytes(x[i..i + 4].try_into().unwrap_or([0; 4]));
    if n >= 8 {
        let mut i = 0;
        while i + 8 < n {
            if w8(a, i) != w8(b, i) {
                return false;
            }
            i += 8;
        }
        w8(a, n - 8) == w8(b, n - 8)
    } else if n >= 4 {
        w4(a, 0) == w4(b, 0) && w4(a, n - 4) == w4(b, n - 4)
    } else {
        // Three bytes at most: the first, the middle and the last are all of them.
        n == 0 || a[0] == b[0] && a[n / 2] == b[n / 2] && a[n - 1] == b[n - 1]
    }
}

/// `s < t` (`lean_string_lt`): bytewise, which is the order of the scalar values.
pub fn lt(s: &LString, t: &LString) -> bool {
    s.as_bytes() < t.as_bytes()
}

/// `compare s t` (`lean_string_compare`): the constructor index of `Ordering` (lt 0, eq 1, gt 2).
pub fn compare(s: &LString, t: &LString) -> u8 {
    (s.as_bytes().cmp(t.as_bytes()) as i8 + 1) as u8
}

/// `hash s` (`lean_string_hash`).
pub fn hash(s: &LString) -> u64 {
    slean_rt_core::hash::hash_str(s.as_bytes(), 11)
}

/// `toString n` for a `USize` (`lean_string_of_usize`).
pub fn of_usize(n: usize) -> LString {
    // The digits two at a time from a table into a buffer on the stack, as Lean's runtime does
    // (`std::to_string`, then `mk_ascii_string_unchecked`): `n.to_string()` allocated a Rust
    // string through the formatting machinery, and freed it, for every `Nat.repr` of a small
    // number, and `LString::new` checked and counted its characters.
    const PAIRS: &[u8; 200] = b"0001020304050607080910111213141516171819\
        2021222324252627282930313233343536373839\
        4041424344454647484950515253545556575859\
        6061626364656667686970717273747576777879\
        8081828384858687888990919293949596979899";
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    let mut n = n;
    while n >= 100 {
        let r = (n % 100) * 2;
        n /= 100;
        i -= 2;
        buf[i..i + 2].copy_from_slice(&PAIRS[r..r + 2]);
    }
    if n >= 10 {
        let r = n * 2;
        i -= 2;
        buf[i..i + 2].copy_from_slice(&PAIRS[r..r + 2]);
    } else {
        i -= 1;
        // fits: a digit
        buf[i] = b'0' + n as u8;
    }
    LString::from_ascii(&buf[i..])
}

/// `String.mk cs` (`lean_string_mk`).
pub fn mk(cs: impl IntoIterator<Item = u32>) -> LString {
    let s: String = cs
        .into_iter()
        .map(|c| char::from_u32(c).expect("a Lean `Char` is a Unicode scalar value"))
        .collect();
    LString::new(&s)
}

/// The position `i` as a `usize`, if it is one.
fn small(i: &Nat) -> Option<usize> {
    i.to_small()
}

// A loop over a string calls `get` and `next` or `prev` for each character. They are inlined into
// their C entries, whose arguments then stay in registers, and an ASCII character is read there.

/// `String.Pos.Raw.get s i` (`lean_string_utf8_get`): the default character at an invalid
/// position.
#[inline(always)]
pub fn utf8_get(s: &LString, i: &Nat) -> u32 {
    let b = s.as_bytes();
    match small(i) {
        Some(i) if i < b.len() && b[i] < 0x80 => u32::from(b[i]),
        Some(i) if i < b.len() => utf8_get_fast_cold(b, i),
        _ => CHAR_DEFAULT,
    }
}

/// `String.Pos.Raw.get? s i` (`lean_string_utf8_get_opt`).
pub fn utf8_get_opt(s: &LString, i: &Nat) -> Option<u32> {
    let b = s.as_bytes();
    let i = small(i)?;
    if i >= b.len() {
        return None;
    }
    decode_at(b, i).map(|(c, _)| c)
}

/// `String.Pos.Raw.get'`'s slow path (`lean_string_utf8_get_fast_cold`): `i` is a valid
/// position before the end and the byte there is not ASCII.
#[inline(never)]
pub fn utf8_get_fast_cold(s: &[u8], i: usize) -> u32 {
    decode_at(s, i).map_or(CHAR_DEFAULT, |(c, _)| c)
}

/// `String.Pos.Raw.next s i` (`lean_string_utf8_next`): past the end, `i + 1`.
#[inline(always)]
pub fn utf8_next(s: &LString, i: &Nat) -> Nat {
    let b = s.as_bytes();
    match small(i) {
        Some(i) if i < b.len() => Nat::small(i + utf8_width(b[i])),
        _ => next_past_end(i.clone()),
    }
}

#[cold]
#[inline(never)]
fn next_past_end(i: Nat) -> Nat {
    i.add(&Nat::small(1))
}

/// `String.Pos.Raw.next'`'s slow path (`lean_string_utf8_next_fast_cold`): the byte `c` at `i`
/// is not ASCII.
pub fn utf8_next_fast_cold(i: usize, c: u8) -> usize {
    i + if c & 0xe0 == 0xc0 {
        2
    } else if c & 0xf0 == 0xe0 {
        3
    } else if c & 0xf8 == 0xf0 {
        4
    } else {
        1
    }
}

/// [`utf8_next_fast_cold`] as the Nat `lean_string_utf8_next_fast_cold` returns.
pub fn utf8_next_fast_cold_nat(i: usize, c: u8) -> Nat {
    Nat::small(utf8_next_fast_cold(i, c))
}

/// `String.Pos.Raw.prev s i` (`lean_string_utf8_prev`).
#[inline(always)]
pub fn utf8_prev(s: &LString, i: &Nat) -> Nat {
    let b = s.as_bytes();
    match small(i) {
        Some(i) if i > 0 && i <= b.len() && b[i - 1] < 0x80 => Nat::small(i - 1),
        _ => prev_wide(b, i.clone()),
    }
}

/// [`utf8_prev`] at a position that does not follow an ASCII character.
#[inline(never)]
fn prev_wide(b: &[u8], i: Nat) -> Nat {
    let Some(mut i) = small(&i) else {
        return i.sub(&Nat::small(1));
    };
    if i == 0 {
        return Nat::small(0);
    }
    if i > b.len() {
        return Nat::small(i - 1);
    }
    i -= 1;
    while !is_utf8_first_byte(b[i]) {
        i -= 1;
    }
    Nat::small(i)
}

/// `String.Pos.Raw.isValid s i` (`lean_string_is_valid_pos`).
#[inline(always)]
pub fn is_valid_pos(s: &LString, i: &Nat) -> bool {
    let b = s.as_bytes();
    match small(i) {
        Some(i) if i < b.len() => is_utf8_first_byte(b[i]),
        Some(i) => i == b.len(),
        None => false,
    }
}

/// `String.Pos.Raw.extract s b e` (`lean_string_utf8_extract`): empty unless `b` starts a
/// character before `e` and the end; an `e` inside a character or past the end extracts to the
/// end. Also `String.extract`'s (`lean_string_utf8_extract_fast`), whose positions are valid: they
/// pass these checks, and the bytes between them are the result.
pub fn utf8_extract(s: &LString, b: &Nat, e: &Nat) -> LString {
    match extracted(s, b, e) {
        Some((b, e)) => s.part(b, e),
        None => LString::new(""),
    }
}

/// The text [`utf8_extract`] copies.
pub fn utf8_extract_str<'a>(s: &'a LString, b: &Nat, e: &Nat) -> &'a str {
    extracted(s, b, e).map_or("", |(b, e)| &s.as_str()[b..e])
}

/// The bounds of the text [`utf8_extract`] copies, `None` for none.
#[inline(always)]
fn extracted(s: &LString, b: &Nat, e: &Nat) -> Option<(usize, usize)> {
    let text = s.as_str();
    // (with a position too big for a `usize`, all of it: v4.34 takes one for the end)
    let (Some(b), Some(e)) = (small(b), small(e)) else {
        return Some((0, text.len()));
    };
    if b >= e || b >= text.len() || !text.is_char_boundary(b) {
        return None;
    }
    Some((
        b,
        if text.is_char_boundary(e) {
            e
        } else {
            text.len()
        },
    ))
}

/// `String.Pos.Raw.set s i c` (`lean_string_utf8_set`): unchanged at an invalid position.
#[inline(always)]
pub fn utf8_set(s: LString, i: &Nat, c: u32) -> LString {
    let b = s.as_bytes();
    match small(i) {
        Some(i) if i < b.len() && b[i] < 128 && c < 128 => {
            // in place when exclusive (fits: under 128)
            s.set_ascii_byte(i, c as u8)
        }
        Some(i) if i < b.len() && is_utf8_first_byte(b[i]) => set_wide(s, i, c),
        _ => s,
    }
}

/// [`utf8_set`] of a character at `i` when the new one or the old one is not ASCII.
#[inline(never)]
fn set_wide(s: LString, i: usize, c: u32) -> LString {
    let c = char::from_u32(c).expect("a Lean `Char` is a Unicode scalar value");
    s.set_char(i, c)
}

/// `String.memcmp`-style comparison of `len` bytes at `lstart` in `s1` and `rstart` in `s2`
/// (`lean_string_memcmp`; the positions are valid, so small).
pub fn memcmp(s1: &LString, s2: &LString, lstart: &Nat, rstart: &Nat, len: &Nat) -> bool {
    let (l, r, n) = (
        small(lstart).expect("a valid position"),
        small(rstart).expect("a valid position"),
        small(len).expect("a valid length"),
    );
    s1.as_bytes()[l..l + n] == s2.as_bytes()[r..r + n]
}

/// The order of `len` bytes at `lstart` in `s1` and `rstart` in `s2`, as `memcmp` (object.cpp's
/// `string_memcmp_core`; the positions are valid, so small).
fn memcmp_order(
    s1: &LString,
    s2: &LString,
    lstart: &Nat,
    rstart: &Nat,
    len: &Nat,
) -> std::cmp::Ordering {
    let (l, r, n) = (
        small(lstart).expect("a valid position"),
        small(rstart).expect("a valid position"),
        small(len).expect("a valid length"),
    );
    s1.as_bytes()[l..l + n].cmp(&s2.as_bytes()[r..r + n])
}

/// Whether those bytes of `s1` come before those of `s2` (`lean_string_memcmp_lt`, Lean v4.37).
pub fn memcmp_lt(s1: &LString, s2: &LString, lstart: &Nat, rstart: &Nat, len: &Nat) -> bool {
    memcmp_order(s1, s2, lstart, rstart, len).is_lt()
}

/// Their order as an `Ordering` constructor index, lt 0, eq 1, gt 2 (`lean_string_memcmp_compare`,
/// Lean v4.37).
pub fn memcmp_compare(s1: &LString, s2: &LString, lstart: &Nat, rstart: &Nat, len: &Nat) -> u8 {
    match memcmp_order(s1, s2, lstart, rstart, len) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}

/// `hash` of a `String.Slice`'s bytes (`lean_slice_hash`).
pub fn slice_hash(bytes: &[u8]) -> u64 {
    slean_rt_core::hash::hash_str(bytes, 11)
}

/// `String.Pos.Raw.get? s i` as the `Option Char` object `lean_string_utf8_get_opt` returns.
pub fn utf8_get_opt_obj(s: &LString, i: &Nat) -> lean_types::Option<lean_types::Boxed<u32>> {
    use lean_types::prelude::*;
    lean_types::Option::from_option(utf8_get_opt(s, i).map(lean_types::Boxed::new))
}

/// `String.mk cs` (`lean_string_mk`) from the `List Char` object.
pub fn mk_list(cs: lean_types::List<lean_types::Boxed<u32>>) -> LString {
    use lean_types::prelude::*;
    mk(cs.iter().map(|c| c.get()))
}

/// A position of a string in memory, which is always a scalar.
fn in_memory(n: &Nat) -> usize {
    n.to_small()
        .expect("a position inside a string fits a scalar")
}

/// The bytes of a `String.Slice` (`str` between `startInclusive` and `endExclusive`).
fn slice_bytes(s: &lean_types::init::data::string::defs::Slice) -> &[u8] {
    use lean_types::init::data::string::defs::{SliceApi, StringPosApi};
    use lean_types::init::prelude::PosRawApi;
    let (start, end) = (
        in_memory(s.start_inclusive().offset().byte_idx()),
        in_memory(s.end_exclusive().offset().byte_idx()),
    );
    &s.str().as_bytes()[start..end]
}

/// `hash` of a `String.Slice` (`lean_slice_hash`): its bytes hashed as a string's.
pub fn slice_hash_obj(s: &lean_types::init::data::string::defs::Slice) -> u64 {
    slice_hash(slice_bytes(s))
}

/// `<` on `String.Slice`s (`lean_slice_dec_lt`): their bytes compared lexicographically.
pub fn slice_dec_lt(
    a: &lean_types::init::data::string::defs::Slice,
    b: &lean_types::init::data::string::defs::Slice,
) -> bool {
    slice_bytes(a) < slice_bytes(b)
}

#[cfg(test)]
mod eq_tests {
    /// spec 010 FR11: `String` of a machine-word number (`lean_string_of_usize`) is its decimal
    /// digits, at every digit count and at each one's bounds.
    #[test]
    fn of_usize_is_the_decimal_digits() {
        let mut ns = vec![0usize, 1, 9, usize::MAX, usize::MAX - 1];
        let mut p = 1usize;
        while let Some(q) = p.checked_mul(10) {
            ns.extend([p - 1, p, p + 1, q - 1]);
            p = q;
        }
        ns.extend([p - 1, p, p + 1]);
        for n in ns {
            assert_eq!(super::of_usize(n).as_str(), n.to_string(), "{n}");
        }
    }

    use super::*;

    /// spec 010 FR11: string equality, read by whole words, agrees with comparing the bytes at
    /// every length up to five words and for a difference at every position (the first, the last,
    /// and those of the overlapping last word), multi-byte characters included.
    #[test]
    fn equality_sees_a_difference_at_every_position() {
        for len in 0..=40usize {
            let base: String = (0..len)
                .map(|i| char::from(b'a' + (i % 26) as u8))
                .collect();
            let s = LString::new(&base);
            assert!(eq(&s, &LString::new(&base)), "equal strings of {len} bytes");
            for at in 0..len {
                let mut other = base.clone().into_bytes();
                other[at] = b'Z';
                let t = LString::new(std::str::from_utf8(&other).unwrap());
                assert!(!eq(&s, &t), "a difference at byte {at} of {len}");
            }
            if len > 0 {
                assert!(
                    !eq(&s, &LString::new(&base[1..])),
                    "lengths {len} and {}",
                    len - 1
                );
            }
        }
        let (a, b) = (LString::new("αβγ.δ₁"), LString::new("αβγ.δ₂"));
        assert!(eq(&a, &LString::new("αβγ.δ₁")));
        assert!(!eq(&a, &b));
    }
}
