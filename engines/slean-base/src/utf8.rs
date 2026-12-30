//! Which bytes a character has: UTF-8 as Lean's runtime reads and writes it, once for all of slean. Ported from
//! `src/runtime/utf8.cpp` and `lean_string_utf8_get_core` (`src/runtime/object.cpp`) of Lean v4.36.0 (Copyright Microsoft
//! Corporation, Apache 2.0). A Rust `str` needs none of this but where Lean asks about one position; the runtime has
//! texts that nobody checked too (a C string, a `Char` made by unsafe code), and answers for those as Lean's does.

use std::borrow::Cow;

/// Whether a character can start with the byte `c` (`is_utf8_first_byte`).
#[inline(always)]
pub fn starts(c: u8) -> bool {
    c & 0x80 == 0 || c & 0xe0 == 0xc0 || c & 0xf0 == 0xe0 || c & 0xf8 == 0xf0
}

/// The bytes of a character that starts with `c`; 1 where none does (`String.next`'s step). (A loop over a text waits
/// for this one: as branches, which the processor guesses, it takes a fifth of the time of a table over plain ASCII.)
#[inline(always)]
pub fn width(c: u8) -> usize {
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

/// The character at `i` and its bytes, `None` where none starts, or it is cut short, or `s` has ended
/// (`lean_string_utf8_get_core`). Whether the bytes after the first belong to it isn't asked, as Lean's doesn't.
#[inline(always)]
pub fn decode(s: &[u8], i: usize) -> Option<(u32, usize)> {
    let c = u32::from(*s.get(i)?);
    if c & 0x80 == 0 {
        return Some((c, 1));
    }
    let next = |k: usize| s.get(i + k).map(|&b| u32::from(b & 0x3f));
    if c & 0xe0 == 0xc0
        && let Some(c1) = next(1)
    {
        let r = (c & 0x1f) << 6 | c1;
        if r >= 0x80 {
            return Some((r, 2));
        }
    }
    if c & 0xf0 == 0xe0
        && let (Some(c1), Some(c2)) = (next(1), next(2))
    {
        let r = (c & 0x0f) << 12 | c1 << 6 | c2;
        if r >= 0x800 && !(0xD800..=0xDFFF).contains(&r) {
            return Some((r, 3));
        }
    }
    if c & 0xf8 == 0xf0
        && let (Some(c1), Some(c2), Some(c3)) = (next(1), next(2), next(3))
    {
        let r = (c & 0x07) << 18 | c1 << 12 | c2 << 6 | c3;
        if (0x10000..=0x10FFFF).contains(&r) {
            return Some((r, 4));
        }
    }
    None
}

/// The bytes of the character `c` and how many they are, whatever number it is (`push_unicode_scalar`).
#[inline(always)]
pub fn encode(c: u32) -> ([u8; 4], usize) {
    // (fits: six bits, and what the first byte has room for)
    let next = |shift: u32| 0x80 | (c >> shift & 0x3F) as u8;
    match c {
        0..0x80 => ([c as u8, 0, 0, 0], 1),
        0x80..0x800 => ([0xC0 | (c >> 6) as u8, next(0), 0, 0], 2),
        0x800..0x10000 => ([0xE0 | (c >> 12) as u8, next(6), next(0), 0], 3),
        _ => (
            [0xF0 | (c >> 18 & 0x07) as u8, next(12), next(6), next(0)],
            4,
        ),
    }
}

/// [`encode`] as `String.push` writes it (`lean_string_push` of `lean.h`): of a number past the last character its first
/// byte keeps bits that [`encode`]'s doesn't.
pub fn encode_pushed(c: u32) -> ([u8; 4], usize) {
    let (mut bytes, n) = encode(c);
    if n == 4 {
        // (cut to a byte, as in C)
        bytes[0] = 0xF0 | (c >> 18) as u8;
    }
    (bytes, n)
}

/// spec 010 FR84: the text that slean's own code reads where a string's bytes `s` may be none: as long as they are, each
/// byte that belongs to no character an `A`, which is what `String.get` gives there (`Inhabited Char`), so that a position
/// in the string is one in the text. (Two strings can read alike: nothing is told by it.)
pub fn read(s: &[u8]) -> Cow<'_, str> {
    if let Ok(text) = std::str::from_utf8(s) {
        return Cow::Borrowed(text);
    }
    let mut text = String::with_capacity(s.len());
    for part in s.utf8_chunks() {
        text.push_str(part.valid());
        text.extend(part.invalid().iter().map(|_| 'A'));
    }
    Cow::Owned(text)
}

/// The text of the bytes `s`: where they are no UTF-8, one `\u{fffd}` stands for the first wrong byte and all after it
/// that no character starts with (`lean_mk_string_from_bytes`, `String.fromUTF8Lossy`). Rust's own `from_utf8_lossy` puts
/// one for each part that a character could have started with: three for `ED A0 80`.
pub fn lossy(s: &[u8]) -> Cow<'_, str> {
    let (mut rest, mut out) = (s, String::new());
    loop {
        match std::str::from_utf8(rest) {
            Ok(text) if out.is_empty() => return Cow::Borrowed(text),
            Ok(text) => {
                out.push_str(text);
                return Cow::Owned(out);
            }
            Err(e) => {
                let (text, wrong) = rest.split_at(e.valid_up_to());
                // (all of it is UTF-8)
                out.push_str(std::str::from_utf8(text).unwrap_or_default());
                out.push(char::REPLACEMENT_CHARACTER);
                let next = wrong.iter().skip(1).position(|&b| b & 0xC0 != 0x80);
                rest = next.map_or(&[], |n| &wrong[n + 1..]);
            }
        }
    }
}

/// The UTF-16 that libuv makes of a name on Windows (`uv_wtf8_to_utf16`, libuv 1.52.1), if it takes it: UTF-8, half of a character that UTF-16 has in two,
/// and a character in more bytes than it needs.
pub fn wtf8(name: &[u8]) -> Option<Vec<u16>> {
    let mut units = Vec::with_capacity(name.len());
    let mut bytes = name.iter().copied();
    while let Some(first) = bytes.next() {
        let (more, mask) = match first {
            0..=0x7f => (0, 0x7f),
            0xc2..=0xdf => (1, 0x7ff),
            0xe0..=0xef => (2, 0xffff),
            0xf0..=0xf4 => (3, 0x1f_ffff),
            _ => return None,
        };
        let mut c = u32::from(first);
        for _ in 0..more {
            let next = bytes.next().filter(|b| b & 0xc0 == 0x80)?;
            c = c << 6 | u32::from(next & 0x3f);
        }
        // (fits: 16 bits, or one half with ten)
        match c & mask {
            0x11_0000.. => return None,
            c @ 0x1_0000.. => {
                let c = c - 0x1_0000;
                units.extend([0xd800 | (c >> 10) as u16, 0xdc00 | (c & 0x3ff) as u16]);
            }
            c => units.push(c as u16),
        }
    }
    Some(units)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR11: every character comes back from its bytes, which are those that Rust's own library writes; and a
    /// first byte says how many they are.
    #[test]
    fn every_character_comes_back_from_its_bytes() {
        let mut buf = [0; 4];
        for c in '\0'..=char::MAX {
            let text = c.encode_utf8(&mut buf).as_bytes();
            let (bytes, n) = encode(u32::from(c));
            assert_eq!(&bytes[..n], text, "{c:?}");
            assert_eq!(decode(text, 0), Some((u32::from(c), n)), "{c:?}");
            assert_eq!((width(text[0]), starts(text[0])), (n, true), "{c:?}");
            assert!(text[1..].iter().all(|&b| !starts(b)), "{c:?}");
        }
    }

    /// spec 010 FR11: what is no character, by hand: a byte that none starts with, one that is cut short, one written
    /// with more bytes than it needs, half of a pair, one past the last.
    #[test]
    fn what_is_no_character_is_none() {
        let none: [&[u8]; 12] = [
            &[0x80],
            &[0xBF, 0x80],
            &[0xF8, 0x88, 0x80, 0x80, 0x80],
            &[0xFF],
            &[0xC3],
            &[0xE2, 0x88],
            &[0xF0, 0x9D, 0x94],
            &[0xC1, 0xBF],
            &[0xE0, 0x9F, 0xBF],
            &[0xED, 0xA0, 0x80],
            &[0xF0, 0x8F, 0xBF, 0xBF],
            &[0xF4, 0x90, 0x80, 0x80],
        ];
        for s in none {
            assert_eq!(decode(s, 0), None, "{s:X?}");
        }
        // (Lean's doesn't look whether the second byte belongs to the first)
        assert_eq!(decode(&[0xC3, 0x29], 0), Some((0xE9, 2)));
    }

    /// spec 010 FR11: what stands for bytes that are no UTF-8, by hand (`strings_are_as_in_stock_lean` asks stock Lean of
    /// many more).
    #[test]
    fn bytes_that_are_no_text() {
        let of: [(&[u8], &str); 8] = [
            (b"", ""),
            ("a\u{e9}\u{2200}".as_bytes(), "a\u{e9}\u{2200}"),
            (b"\xED\xA0\x80A", "\u{fffd}A"),
            (b"\xF0\x90\x80A", "\u{fffd}A"),
            (b"a\xE2\x82b", "a\u{fffd}b"),
            (b"\xC3", "\u{fffd}"),
            (b"\x80\x80x\xF4\x90\x80\x80", "\u{fffd}x\u{fffd}"),
            (b"\xFF\xFE", "\u{fffd}\u{fffd}"),
        ];
        for (bytes, text) in of {
            assert_eq!(lossy(bytes), text, "{bytes:X?}");
        }
        assert!(matches!(lossy(b"abc"), Cow::Borrowed(_)));
    }

    /// spec 010 FR84: libuv's reading of a name on Windows, which is no text's: its own `uv__wtf8_decode1`, byte by byte.
    #[test]
    fn a_name_is_what_libuv_reads() {
        let units = |bytes: &[u8]| wtf8(bytes);
        for text in [
            "",
            "a.lean",
            "é/ℝ/𝔸",
            "\u{7f}\u{80}\u{7ff}\u{800}\u{ffff}\u{10000}\u{10ffff}",
        ] {
            assert_eq!(units(text.as_bytes()), Some(text.encode_utf16().collect()));
        }
        // half of a character, two halves, and characters in more bytes than they need
        assert_eq!(units(&[0xed, 0xa0, 0x80, b'a']), Some(vec![0xd800, 0x61]));
        let halves = [0xed, 0xa0, 0xb4, 0xed, 0xb4, 0x9e];
        assert_eq!(units(&halves), Some("\u{1d11e}".encode_utf16().collect()));
        assert_eq!(units(&[0xe0, 0x81, 0x81]), Some(vec![0x41]));
        assert_eq!(units(&[0xf0, 0x80, 0x81, 0x81]), Some(vec![0x41]));
        // a byte that begins none, one that goes on with none, one cut off, and a number past the last
        for bad in [
            &[0xff][..],
            &[0x80],
            &[0xc1, 0x81],
            &[0xe2, 0x82, 0x61],
            &[0xe2, 0x82],
            &[0xf4, 0x90, 0x80, 0x80],
            &[0xf5, 0x80, 0x80, 0x80],
        ] {
            assert_eq!(units(bad), None, "{bad:x?}");
        }
    }
}
