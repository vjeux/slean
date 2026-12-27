//! spec 031 FR99, spec 032 FR11: how many columns a text takes for an editor, which counts them in UTF-16 units: two for a
//! character past U+FFFF, one for any other. The one place that knows it; Lean's own functions
//! (`Lean/Data/Lsp/Utf16.lean`, slean-lean's `lsp_utf16`) go over texts with it, with numbers of any size.

/// The columns of `c`.
pub const fn columns(c: char) -> u64 {
    c.len_utf16() as u64
}

/// The columns of `text`.
pub fn columns_of(text: &str) -> u64 {
    columns_of_bytes(text.as_bytes())
}

/// The columns of the characters that begin in `bytes`, a part of a UTF-8 text: one for each byte that begins a character, and one more where
/// that has four. So the columns of a text are those of its parts, wherever it's cut.
pub fn columns_of_bytes(bytes: &[u8]) -> u64 {
    // (by few enough that a byte holds their number: the compiler makes that many comparisons at once)
    let columns = |part: &[u8]| -> u8 {
        part.iter()
            .map(|&b| u8::from(b & 0xC0 != 0x80) + u8::from(b >= 0xF0))
            .sum()
    };
    bytes.chunks(64).map(|part| u64::from(columns(part))).sum()
}

/// The bytes and the columns of the character at the byte `i` of the UTF-8 text `s` (`i < s.len()`), as
/// `String.Pos.Raw.get` reads it: where none starts, the default character `'A'`, one of each.
///
/// ASCII is a branch of its own, which the processor predicts: with a width computed from the byte
/// each step of a walk waits for the one before, 6 times slower on ASCII text.
#[inline(always)]
pub fn char_at(s: &[u8], i: usize) -> (usize, u64) {
    let c = s[i];
    if c.is_ascii() {
        return (1, 1);
    }
    match c {
        0xF0.. => (4, 2),
        0xE0.. => (3, 1),
        0xC0.. => (2, 1),
        _ => (1, 1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 032 FR11: a character past U+FFFF has two columns, which the bytes it begins with say too.
    #[test]
    fn a_surrogate_pair_is_two_columns() {
        for (c, bytes, is) in [
            ('a', 1, 1),
            ('\u{7f}', 1, 1),
            ('é', 2, 1),
            ('∀', 3, 1),
            ('\u{ffff}', 3, 1),
            ('\u{10000}', 4, 2),
            ('𝔸', 4, 2),
            ('\u{10ffff}', 4, 2),
        ] {
            assert_eq!(columns(c), is, "{c:?}");
            assert_eq!(char_at(c.to_string().as_bytes(), 0), (bytes, is), "{c:?}");
        }
        assert_eq!(columns_of("𝔸 → ℝ, a"), 9);
        assert_eq!(columns_of(""), 0);
        // (a text is as wide as its parts, wherever it's cut)
        let long = "a𝔸é∀\u{ffff}\u{10ffff}\n".repeat(40);
        assert_eq!(columns_of(&long), long.chars().map(columns).sum());
        for cut in 0..=long.len() {
            let (a, b) = long.as_bytes().split_at(cut);
            assert_eq!(columns_of_bytes(a) + columns_of_bytes(b), columns_of(&long));
        }
        // (in the middle of a character)
        assert_eq!(char_at("∀".as_bytes(), 1), (1, 1));
    }
}
