//! Which characters are what, as Lean says: `src/Init/Data/Char/Basic.lean` and `src/Init/Meta/Defs.lean` of Lean v4.36.0
//! (Copyright Microsoft Corporation, Apache 2.0). Rust's own `is_alphabetic` and `is_whitespace` know more letters and more
//! white space, so a name or a token that they let through isn't one in Lean.

/// A character, or its number where a port has that. (No byte: half of a character's would pass for a letter.)
pub trait Character: Copy {
    fn number(self) -> u32;
}

impl Character for char {
    #[inline(always)]
    fn number(self) -> u32 {
        u32::from(self)
    }
}

impl Character for u32 {
    #[inline(always)]
    fn number(self) -> u32 {
        self
    }
}

/// `Lean.isLetterLike`: Greek but `λ`, `Π` and `Σ`, Coptic, the letters of mathematics and those of Latin-1 and Latin
/// Extended-A.
pub fn is_letter_like(c: impl Character) -> bool {
    match c.number() {
        0x3bb | 0x3a0 | 0x3a3 | 0xd7 | 0xf7 => false,
        0x3b1..=0x3c9 | 0x391..=0x3a9 | 0x3ca..=0x3fb => true,
        0x1f00..=0x1ffe | 0x2100..=0x214f | 0x1d49c..=0x1d59f => true,
        0xc0..=0xff | 0x100..=0x17f => true,
        _ => false,
    }
}

/// `Lean.isSubScriptAlnum`: a digit or a letter written as a subscript.
pub fn is_sub_script_alnum(c: impl Character) -> bool {
    matches!(
        c.number(),
        0x2080..=0x2089 | 0x2090..=0x209c | 0x1d62..=0x1d6a | 0x2c7c
    )
}

/// `Lean.isIdFirst`: what a name's part may start with.
#[inline]
pub fn is_id_first(c: impl Character) -> bool {
    match c.number() {
        // (fits: under 128)
        c @ 0..0x80 => is_id_first_ascii(c as u8),
        c => is_letter_like(c),
    }
}

/// `Lean.isIdRest`: what may follow in it.
#[inline]
pub fn is_id_rest(c: impl Character) -> bool {
    match c.number() {
        c @ 0..0x80 => is_id_rest_ascii(c as u8),
        c => is_letter_like(c) || is_sub_script_alnum(c),
    }
}

/// `Lean.isIdFirstAscii`: [`is_id_first`] of an ASCII character, false for any other character's byte.
#[inline]
pub fn is_id_first_ascii(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}

/// `Lean.isIdRestAscii`: [`is_id_rest`] of an ASCII character, false for any other character's byte.
#[inline]
pub fn is_id_rest_ascii(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b'_' | b'\'' | b'!' | b'?')
}

/// `Char.isWhitespace`: a space, a tab, a carriage return or a newline, and no other.
#[inline]
pub fn is_whitespace(c: impl Character) -> bool {
    matches!(c.number(), 0x20 | 0x09 | 0x0d | 0x0a)
}

/// `String.trimAscii`: `s` without the white space at its ends ([`is_whitespace`]).
pub fn trim_ascii(s: &str) -> &str {
    s.trim_matches(is_whitespace)
}

/// `String.trimAsciiStart`.
pub fn trim_ascii_start(s: &str) -> &str {
    s.trim_start_matches(is_whitespace)
}

/// `String.trimAsciiEnd`.
pub fn trim_ascii_end(s: &str) -> &str {
    s.trim_end_matches(is_whitespace)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: the letters of a name at the ends of each range, by hand from Lean's text; `Rust` has more.
    /// (`tests/lean/parser/letters_of_names.lean` asks stock Lean of every character.)
    #[test]
    fn letters_of_names() {
        for c in [
            'a', 'Z', '_', 'α', 'ω', 'Ω', 'Ϻ', 'ℕ', '𝔸', 'é', 'ÿ', 'Ā', 'ſ',
        ] {
            assert!(is_id_first(c) && is_id_rest(c), "{c}");
        }
        for c in ['0', '\'', '!', '?', '₀', '₉', 'ₐ', 'ᵢ', 'ⱼ'] {
            assert!(!is_id_first(c) && is_id_rest(c), "{c}");
        }
        for c in ['λ', 'Π', 'Σ', '×', '÷', '«', 'ƀ', 'я', '中', '.', ' ', '´'] {
            assert!(!is_id_first(c) && !is_id_rest(c), "{c}");
        }
        for b in 0x80..=0xff {
            assert!(!is_id_first_ascii(b) && !is_id_rest_ascii(b), "{b:x}");
        }
    }

    /// spec 002 FR29: Lean's white space is four characters, and Rust's has more.
    #[test]
    fn white_space_is_four_characters() {
        let all = ('\0'..=char::MAX).filter(|&c| is_whitespace(c));
        assert!(all.eq(['\t', '\n', '\r', ' ']));
        assert_eq!(trim_ascii(" \t\r\n\u{c}a \u{a0}\n"), "\u{c}a \u{a0}");
        assert_eq!(trim_ascii_start(" a "), "a ");
        assert_eq!(trim_ascii_end(" a "), " a");
    }
}
