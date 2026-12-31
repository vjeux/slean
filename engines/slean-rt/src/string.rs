//! Strings and UTF-8 positions. Ported from `src/runtime/object.cpp` (strings) and
//! `src/runtime/utf8.cpp` of Lean v4.36.0 (Copyright Microsoft Corporation, Apache 2.0), as
//! slean-rt had them (engines/slean-rt/src/string.rs). Lean strings are UTF-8 with a cached
//! character count; positions are byte offsets (`String.Pos.Raw`, represented as its `Nat`), and a
//! position that is past the end, inside a character or too big for a `usize` is handled exactly
//! as Lean's runtime handles it. So is a string whose bytes are no UTF-8, and a `Char` that is none (spec
//! 010 FR84): a false proof, `unsafe` code or C code makes them, and everything here goes by the bytes.

use lean_obj::{LByteArray, LString, Nat};
use slean_base::utf8;

/// `lean_char_default_value`: `'A'`, the character an invalid position reads as.
pub const CHAR_DEFAULT: u32 = 'A' as u32;

/// `String.validateUTF8 a` (`lean_string_validate_utf8`).
pub fn validate_utf8_array(a: &LByteArray) -> bool {
    std::str::from_utf8(a.as_slice()).is_ok()
}

/// `String.fromUTF8 a h` (`lean_string_from_utf8_unchecked`): the bytes as they are, whatever `h` says of them.
pub fn from_utf8_unchecked(a: LByteArray) -> LString {
    LString::from_bytes(a.as_slice())
}

/// `lean_decode_lossy_utf8` (v4.35.0 `Lean.Shell.lean` / `runtime/object.cpp`, spec 036 FR3):
/// matches `lean_mk_string_lossy_recover` — where decoding fails at a byte, that byte and every
/// continuation byte (`0x80..=0xBF`) immediately after it become one `�` (U+FFFD).
pub fn decode_lossy_utf8(a: &LByteArray) -> LString {
    LString::new(&utf8::lossy(a.as_slice()))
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

/// `String.data s` (`lean_string_data`, <= v4.35; spec 036 FR3): owned `String` to `List Char`. A byte that no character
/// starts with is one of its own there (`utf8_decode` of `utf8.cpp`, spec 010 FR84).
pub fn data(s: LString) -> lean_types::List<lean_types::Boxed<u32>> {
    use lean_types::prelude::*;
    let (bytes, mut chars, mut i) = (s.as_bytes(), Vec::new(), 0);
    while i < bytes.len() {
        let (c, n) = utf8::decode(bytes, i).unwrap_or((u32::from(bytes[i]), 1));
        chars.push(lean_types::Boxed::new(c));
        i += n;
    }
    lean_types::List::from_vec(chars)
}

/// `String.push s c` (`lean_string_push`), where `c` may be a number that is no character.
#[inline]
pub fn push(s: LString, c: u32) -> LString {
    match char::from_u32(c) {
        Some(c) => s.push(c),
        None => {
            let (bytes, n) = utf8::encode(c);
            s.push_bytes(&bytes[..n], false)
        }
    }
}

/// `String.append s t` (`lean_string_append`).
#[inline]
pub fn append(s: LString, t: &LString) -> LString {
    s.append_string(t)
}

/// `s == t` (`lean_string_eq`'s out-of-line part, which its inline part calls once the sizes
/// agree; any two strings here): by whole words, the last one overlapping the one before, without
/// a `bcmp` call, since the strings compared are mostly short (name components: `Name.beq` of two
/// equal names, from different modules' regions, compares every component, 400,000 times in an
/// image-less `import Lean`).
#[inline]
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
#[inline]
pub fn lt(s: &LString, t: &LString) -> bool {
    s.as_bytes() < t.as_bytes()
}

/// `compare s t` (`lean_string_compare`): the constructor index of `Ordering` (lt 0, eq 1, gt 2).
#[inline]
pub fn compare(s: &LString, t: &LString) -> u8 {
    (s.as_bytes().cmp(t.as_bytes()) as i8 + 1) as u8
}

/// `hash s` (`lean_string_hash`).
#[inline]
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

/// `String.mk cs` (`lean_string_mk`), where some may be numbers that are no characters.
pub fn mk(cs: impl IntoIterator<Item = u32>) -> LString {
    let mut s = Vec::new();
    for c in cs {
        match u8::try_from(c) {
            // (most are, and any other one takes a call of `memmove`)
            Ok(ascii) if ascii.is_ascii() => s.push(ascii),
            _ => slean_rt_core::string::push_unicode_scalar(&mut s, c),
        }
    }
    LString::from_bytes(&s)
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

/// The characters of `s`, and the byte where each starts, as the loops of Lean's own functions find them ([`utf8_get`], [`utf8_next`]): of a text those of the text. Where `s` is none
/// (spec 010 FR84), each is as long as its first byte says, whatever comes after that, and an `A` where none starts.
pub fn characters(s: &LString) -> impl Iterator<Item = (usize, char)> + '_ {
    let (b, mut i) = (s.as_bytes(), 0);
    std::iter::from_fn(move || {
        let (at, first) = (i, *b.get(i)?);
        i += utf8::width(first);
        let c = if first < 0x80 {
            u32::from(first)
        } else {
            utf8_get_fast_cold(b, at)
        };
        Some((at, char::from_u32(c).unwrap_or('A')))
    })
}

/// The text of [`characters`]: what a loop of Lean's own makes that puts each of them into a new string.
pub fn read(s: &LString) -> std::borrow::Cow<'_, str> {
    match s.is_text() {
        true => s.as_str().into(),
        false => characters(s).map(|x| x.1).collect::<String>().into(),
    }
}

/// `String.Pos.Raw.get? s i` (`lean_string_utf8_get_opt`).
pub fn utf8_get_opt(s: &LString, i: &Nat) -> Option<u32> {
    let b = s.as_bytes();
    let i = small(i)?;
    if i >= b.len() {
        return None;
    }
    utf8::decode(b, i).map(|(c, _)| c)
}

/// `String.Pos.Raw.get'`'s slow path (`lean_string_utf8_get_fast_cold`): `i` is a valid
/// position before the end and the byte there is not ASCII.
#[inline(never)]
pub fn utf8_get_fast_cold(s: &[u8], i: usize) -> u32 {
    utf8::decode(s, i).map_or(CHAR_DEFAULT, |(c, _)| c)
}

/// `String.Pos.Raw.next s i` (`lean_string_utf8_next`): past the end, `i + 1`.
#[inline(always)]
pub fn utf8_next(s: &LString, i: &Nat) -> Nat {
    let b = s.as_bytes();
    match small(i) {
        Some(i) if i < b.len() => Nat::small(i + utf8::width(b[i])),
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
    i + utf8::width(c)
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
    while !utf8::starts(b[i]) {
        if i == 0 {
            // No character starts before it: Lean's runtime steps in front of the string, to -1, and boxes that.
            return Nat::small(usize::MAX >> 1);
        }
        i -= 1;
    }
    Nat::small(i)
}

/// `String.Pos.Raw.isValid s i` (`lean_string_is_valid_pos`).
#[inline(always)]
pub fn is_valid_pos(s: &LString, i: &Nat) -> bool {
    let b = s.as_bytes();
    match small(i) {
        Some(i) if i < b.len() => utf8::starts(b[i]),
        Some(i) => i == b.len(),
        None => false,
    }
}

/// `String.Pos.Raw.extract s b e` (`lean_string_utf8_extract`): empty unless `b` starts a
/// character before `e` and the end; an `e` inside a character or past the end extracts to the
/// end.
#[inline]
pub fn utf8_extract(s: &LString, b: &Nat, e: &Nat) -> LString {
    match extracted(s, b, e) {
        Some((b, e)) => s.part(b, e),
        None => LString::new(""),
    }
}

/// `String.extract s b e` (`lean_string_utf8_extract_fast`): the bytes between two positions, which a proof says are
/// valid. Where they are inside a character the cut goes through it, as in Lean's runtime; what is past the end, which
/// that one reads too, isn't there.
#[inline]
pub fn utf8_extract_fast(s: &LString, b: &Nat, e: &Nat) -> LString {
    let n = s.as_bytes().len();
    let at = |p: &Nat| small(p).unwrap_or(usize::MAX).min(n);
    let (b, e) = (at(b), at(e));
    if b < e {
        s.part(b, e)
    } else {
        LString::new("")
    }
}

/// The text [`utf8_extract`] copies.
pub fn utf8_extract_str<'a>(s: &'a LString, b: &Nat, e: &Nat) -> &'a str {
    extracted(s, b, e).map_or("", |(b, e)| s.text_between(b, e))
}

/// The bounds of the text [`utf8_extract`] copies, `None` for none.
#[inline(always)]
fn extracted(s: &LString, b: &Nat, e: &Nat) -> Option<(usize, usize)> {
    let text = s.as_bytes();
    // (a position too big for a `usize` is past the end)
    let b = small(b)?;
    let e = small(e).unwrap_or(usize::MAX);
    if b >= e || b >= text.len() || !utf8::starts(text[b]) {
        return None;
    }
    let cut = |e: usize| text.get(e).is_some_and(|&c| utf8::starts(c));
    Some((b, if cut(e) { e } else { text.len() }))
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
        Some(i) if i < b.len() && utf8::starts(b[i]) => set_wide(s, i, c),
        _ => s,
    }
}

/// [`utf8_set`] of a character at `i` when the new one or the old one is not ASCII.
#[inline(never)]
fn set_wide(s: LString, i: usize, c: u32) -> LString {
    let (bytes, n) = utf8::encode(c);
    s.set_char(i, &bytes[..n], char::from_u32(c).is_some())
}

/// The `len` bytes at `start` in `s`, or those there are: a proof says that they are there (Lean's runtime reads on).
fn bytes_at<'a>(s: &'a LString, start: &Nat, len: &Nat) -> &'a [u8] {
    let rest = small(start).and_then(|at| s.as_bytes().get(at..));
    let rest = rest.unwrap_or_default();
    &rest[..small(len).unwrap_or(usize::MAX).min(rest.len())]
}

/// `String.memcmp`-style comparison of `len` bytes at `lstart` in `s1` and `rstart` in `s2`
/// (`lean_string_memcmp`).
#[inline]
pub fn memcmp(s1: &LString, s2: &LString, lstart: &Nat, rstart: &Nat, len: &Nat) -> bool {
    bytes_at(s1, lstart, len) == bytes_at(s2, rstart, len)
}

/// The order of `len` bytes at `lstart` in `s1` and `rstart` in `s2`, as `memcmp` (object.cpp's
/// `string_memcmp_core`).
fn memcmp_order(
    s1: &LString,
    s2: &LString,
    lstart: &Nat,
    rstart: &Nat,
    len: &Nat,
) -> std::cmp::Ordering {
    bytes_at(s1, lstart, len).cmp(bytes_at(s2, rstart, len))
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

/// The bytes of a `String.Slice` (`str` between `startInclusive` and `endExclusive`), or those there are.
pub fn slice_bytes(s: &lean_types::init::data::string::defs::Slice) -> &[u8] {
    use lean_types::init::data::string::defs::{SliceApi, StringPosApi};
    use lean_types::init::prelude::PosRawApi;
    let bytes = s.str().as_bytes();
    let at = |p: &lean_types::init::data::string::defs::StringPos| {
        let at = small(p.offset().byte_idx()).unwrap_or(usize::MAX);
        at.min(bytes.len())
    };
    let (start, end) = (at(s.start_inclusive()), at(s.end_exclusive()));
    bytes.get(start..end).unwrap_or_default()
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

    /// spec 010 FR11: `String.mk` gives the bytes that pushing its characters one by one gives, at each end of what so many bytes can say, for numbers that are no characters as well, and wherever such
    /// ones stand among ASCII.
    #[test]
    fn a_string_of_characters_is_what_pushing_them_gives() {
        // (the last number that so many bytes can say, the one before and the one behind it, and the ends of those that are no characters)
        let last = [0x7F, 0x7FF, 0xD7FF, 0xDFFF, 0xFFFF, 0x10_FFFF, u32::MAX - 1];
        let ends: Vec<u32> = last
            .iter()
            .flat_map(|n| [n - 1, *n, n + 1])
            .chain([0, 0x41])
            .collect();
        let one_by_one = |cs: &[u32]| {
            let mut bytes = Vec::new();
            for &c in cs {
                slean_rt_core::string::push_unicode_scalar(&mut bytes, c);
            }
            bytes
        };
        let mut all: Vec<Vec<u32>> = vec![vec![], ends.clone(), vec![0x61; 1000]];
        for c in ends {
            let some = [&[c][..], &[0x61, c], &[c, 0x61], &[0x61, c, 0x7F, c, 0x61]];
            all.extend(some.map(<[u32]>::to_vec));
        }
        for cs in all {
            assert_eq!(
                mk(cs.iter().copied()).as_bytes(),
                one_by_one(&cs),
                "{cs:x?}"
            );
        }
        assert_eq!(mk([0x61, 0xE9, 0x20AC, 0x1_D11E]).as_str(), "aé€𝄞");
    }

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
