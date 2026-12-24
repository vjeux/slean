//! Port of Lake's `Lake.Util.String` (`src/lake/Lake/Util/String.lean`): ASCII padding and hex
//! strings. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};

/// What a loop over `s` by `get'` and `next'` reads from the byte `at` on, which may be inside a character: where the next one
/// starts, and what is read before it. Each byte that is inside one is the default character, `A`, and the next place is a byte on.
pub(crate) fn from_a_place(s: &str, at: usize) -> (usize, String) {
    let start = (at..s.len()).find(|&i| s.is_char_boundary(i));
    let start = start.unwrap_or(s.len()).max(at);
    (start, "A".repeat(start - at))
}

/// `len - s.lengthAssumingAscii`: `lengthAssumingAscii` is the byte size, and the subtraction
/// truncates. A `len` too big for a `u64` asks for more padding than memory holds, as in Lean.
fn pad_count(s: &str, len: &Nat) -> usize {
    let len = len.to_u64().unwrap_or(u64::MAX);
    usize::try_from(len)
        .unwrap_or(usize::MAX)
        .saturating_sub(s.len())
}

/// `Lake.lpadAscii s c len := "".pushn c (len - s.lengthAssumingAscii) ++ s`.
#[lean_obj::lean_export("Lake.lpadAscii", boxed)]
pub fn lpad_ascii(s: &LString, c: char, len: &Nat) -> LString {
    let s = s.as_str();
    let mut out: String = std::iter::repeat_n(c, pad_count(s, len)).collect();
    out.push_str(s);
    LString::new(&out)
}

/// `Lake.rpadAscii s c len := s.pushn c (len - s.lengthAssumingAscii)`.
#[lean_obj::lean_export("Lake.rpadAscii", boxed)]
pub fn rpad_ascii(s: LString, c: char, len: &Nat) -> LString {
    let pad: String = std::iter::repeat_n(c, pad_count(s.as_str(), len)).collect();
    s.append(&pad)
}

/// `Lake.zpad n len := lpadAscii (toString n) '0' len`.
#[lean_obj::lean_export("Lake.zpad", boxed)]
pub fn zpad(n: Nat, len: &Nat) -> LString {
    lpad_ascii(&LString::new(&n.to_string()), '0', len)
}

/// `isHex`, with Lake's branches as written: a byte up to `'9'` must be a digit, one up to `'f'`
/// a lower-case letter `a`-`f`, and the `'F'` branch after them is unreachable, so upper-case
/// letters are not hex.
pub fn is_hex(s: &[u8]) -> bool {
    s.iter().all(|&c| {
        if c <= 57 {
            48 <= c
        } else if c <= 102 {
            97 <= c
        } else {
            false
        }
    })
}

/// `Lake.isHex`.
#[lean_obj::lean_export("Lake.isHex", boxed)]
pub fn is_hex_string(s: &LString) -> bool {
    is_hex(s.as_bytes())
}

/// `lowerHexUInt64` on a `u64`: its 16 lower-case hex digits.
pub fn lower_hex_u64(n: u64) -> String {
    format!("{n:016x}")
}

/// `Lake.lowerHexUInt64`.
#[lean_obj::lean_export("Lake.lowerHexUInt64", boxed)]
pub fn lower_hex_uint64(n: u64) -> LString {
    LString::new(&lower_hex_u64(n))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn is_hex_matches_lake() {
        // `Lake.isHex` on these, evaluated by Lean v4.36.0 (upper case is not hex there).
        for (s, expected) in [
            ("0123456789abcdef", true),
            ("", true),
            ("ABC", false),
            ("abcg", false),
            ("12 3", false),
            ("ff00", true),
        ] {
            assert_eq!(is_hex(s.as_bytes()), expected, "{s}");
        }
    }

    #[test]
    fn lower_hex_matches_lake() {
        assert_eq!(lower_hex_u64(0x0123456789abcdef), "0123456789abcdef");
        assert_eq!(lower_hex_u64(0), "0000000000000000");
        assert_eq!(lower_hex_u64(u64::MAX), "ffffffffffffffff");
    }
}

/// `_private.Lake.Util.String.0.Lake.lowerHexByte n`: the ASCII byte of a hexadecimal digit.
#[lean_obj::lean_export("_private.Lake.Util.String.0.Lake.lowerHexByte", boxed)]
pub fn lower_hex_byte(n: u8) -> u8 {
    if n <= 9 {
        n.wrapping_add(48)
    } else {
        n.wrapping_add(87)
    }
}

/// `_private.Lake.Util.String.0.Lake.lowerHexChar n`.
#[lean_obj::lean_export("_private.Lake.Util.String.0.Lake.lowerHexChar", boxed)]
pub fn lower_hex_char(n: u8) -> char {
    char::from(lower_hex_byte(n))
}
