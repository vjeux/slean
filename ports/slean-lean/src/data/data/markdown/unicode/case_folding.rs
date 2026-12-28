//! Lean/Data/Markdown/Unicode/CaseFolding.lean (Lean v4.37.0, Apache 2.0).
//!
//! Unicode full case folding (the entries with status `C` and `F` in Unicode 18.0.0's
//! `CaseFolding.txt`) for ASCII, the Latin-1 Supplement and the Greek and Coptic blocks, and for
//! every character elsewhere whose folding consists of characters from those blocks, such as `Ÿ`,
//! `ẞ`, the Kelvin sign and the ligature `ﬁ`. Every other character folds to itself. The
//! characters are written as escapes, named in the comments.

use lean_obj::{LString, Nat};
use lean_types::prelude::*;
use slean_init::core_data::init::prelude::char_of_nat;

type LOption<T> = lean_types::Option<T>;

fn some(s: &str) -> LOption<LString> {
    LOption::some(LString::new(s))
}

fn none() -> LOption<LString> {
    LOption::none()
}

/// `between c lo hi`: whether `c` is between `lo` and `hi`, inclusive.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CaseFolding.0.Lean.Markdown.between",
    boxed
)]
pub fn between(c: char, lo: char, hi: char) -> bool {
    lo <= c && c <= hi
}

/// `shifted c n`: the character `n` code points after `c`, as a string.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CaseFolding.0.Lean.Markdown.shifted",
    boxed
)]
pub fn shifted(c: char, n: &Nat) -> LString {
    let d = char_of_nat(&Nat::small(c as usize).add(n));
    LString::new(d.encode_utf8(&mut [0; 4]))
}

/// `fold? c`: the folding of `c`, when it is not `c` itself. The character is located by its
/// block of 256 code points and, within the Greek and Coptic block, by its row of 16, so that a
/// lookup is a few comparisons; the groups follow `CaseFolding.txt`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CaseFolding.0.Lean.Markdown.fold?",
    boxed
)]
pub fn fold_q(c: char) -> LOption<LString> {
    match (c as u32) >> 8 {
        0x00 => fold_q_latin1(c),
        0x01 => match c {
            '\u{0178}' => some("\u{00FF}"), // `Ÿ` to `ÿ`
            '\u{017F}' => some("s"),        // `ſ`
            _ => none(),
        },
        0x03 => fold_q_greek(c),
        // `ẞ`
        0x1E if c == '\u{1E9E}' => some("ss"),
        0x1F => fold_q_polytonic(c),
        0x21 => match c {
            '\u{2126}' => some("\u{03C9}"), // the Ohm sign, to `ω`
            '\u{212A}' => some("k"),        // the Kelvin sign
            '\u{212B}' => some("\u{00E5}"), // the Angstrom sign, to `å`
            _ => none(),
        },
        0xFB => fold_q_ligatures(c),
        // U+1DF95 in Latin Extended-G, the historical ligature of long `ſ` and `s` that became
        // `ß` (`LATIN SMALL LIGATURE LONG S WITH DESCENDER S`).
        0x1DF if c == '\u{1DF95}' => some("ss"),
        _ => none(),
    }
}

/// `fold?.latin1 c`: Latin-1 Supplement: `À` to `Þ` fold 32 code points up, except for the
/// multiplication sign between `Ö` and `Ø`; the micro sign folds to Greek `μ`; and `ß` folds to
/// `ss`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CaseFolding.0.Lean.Markdown.fold?.latin1",
    boxed
)]
pub fn fold_q_latin1(c: char) -> LOption<LString> {
    // `À` to `Ö`, `Ø` to `Þ`
    if between(c, '\u{00C0}', '\u{00D6}') || between(c, '\u{00D8}', '\u{00DE}') {
        return LOption::some(shifted(c, &Nat::small(0x20)));
    }
    match c {
        '\u{00B5}' => some("\u{03BC}"), // the micro sign, to `μ`
        '\u{00DF}' => some("ss"),       // `ß`
        _ => none(),
    }
}

/// `fold?.greek c`: Greek and Coptic, by row of 16 code points.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CaseFolding.0.Lean.Markdown.fold?.greek",
    boxed
)]
pub fn fold_q_greek(c: char) -> LOption<LString> {
    match (c as u32) >> 4 {
        // The combining iota subscript folds to `ι`.
        0x34 if c == '\u{0345}' => some("\u{03B9}"),
        // The archaic letters at the start of the block.
        0x37 => match c {
            '\u{0370}' => some("\u{0371}"), // `Ͱ` to `ͱ`
            '\u{0372}' => some("\u{0373}"), // `Ͳ` to `ͳ`
            '\u{0376}' => some("\u{0377}"), // `Ͷ` to `ͷ`
            '\u{037F}' => some("\u{03F3}"), // `Ϳ` to `ϳ`
            _ => none(),
        },
        // The accented capitals.
        0x38 => match c {
            '\u{0386}' => some("\u{03AC}"), // `Ά` to `ά`
            '\u{0388}' => some("\u{03AD}"), // `Έ` to `έ`
            '\u{0389}' => some("\u{03AE}"), // `Ή` to `ή`
            '\u{038A}' => some("\u{03AF}"), // `Ί` to `ί`
            '\u{038C}' => some("\u{03CC}"), // `Ό` to `ό`
            '\u{038E}' => some("\u{03CD}"), // `Ύ` to `ύ`
            '\u{038F}' => some("\u{03CE}"), // `Ώ` to `ώ`
            _ => none(),
        },
        // The alphabet `Α` to `Ϋ` folds 32 code points up, with a gap after `Ρ`, and `ΐ` folds
        // to the bare vowel followed by the combining diaeresis and acute accent.
        0x39 | 0x3A => {
            if between(c, '\u{0391}', '\u{03A1}') || between(c, '\u{03A3}', '\u{03AB}') {
                LOption::some(shifted(c, &Nat::small(0x20)))
            } else if c == '\u{0390}' {
                some("\u{03B9}\u{0308}\u{0301}")
            } else {
                none()
            }
        }
        // `ΰ`
        0x3B if c == '\u{03B0}' => some("\u{03C5}\u{0308}\u{0301}"),
        // Final sigma, and the kai symbol.
        0x3C => match c {
            '\u{03C2}' => some("\u{03C3}"), // `ς` to `σ`
            '\u{03CF}' => some("\u{03D7}"), // `Ϗ` to `ϗ`
            _ => none(),
        },
        // The archaic and Coptic letters `Ϙ` to `Ϯ` are in upper and lower pairs, and the rows
        // also hold symbol variants of letters.
        0x3D | 0x3E => {
            if between(c, '\u{03D8}', '\u{03EE}') && (c as u32) % 2 == 0 {
                LOption::some(shifted(c, &Nat::small(1)))
            } else {
                match c {
                    '\u{03D0}' => some("\u{03B2}"), // `ϐ` to `β`
                    '\u{03D1}' => some("\u{03B8}"), // `ϑ` to `θ`
                    '\u{03D5}' => some("\u{03C6}"), // `ϕ` to `φ`
                    '\u{03D6}' => some("\u{03C0}"), // `ϖ` to `π`
                    _ => none(),
                }
            }
        }
        // More symbol variants, and `Ͻ`, `Ͼ` and `Ͽ`, which fold to the lunate sigmas near the
        // start of the block.
        0x3F => match c {
            '\u{03F0}' => some("\u{03BA}"), // `ϰ` to `κ`
            '\u{03F1}' => some("\u{03C1}"), // `ϱ` to `ρ`
            '\u{03F4}' => some("\u{03B8}"), // `ϴ` to `θ`
            '\u{03F5}' => some("\u{03B5}"), // `ϵ` to `ε`
            '\u{03F7}' => some("\u{03F8}"), // `Ϸ` to `ϸ`
            '\u{03F9}' => some("\u{03F2}"), // `Ϲ` to `ϲ`
            '\u{03FA}' => some("\u{03FB}"), // `Ϻ` to `ϻ`
            '\u{03FD}' => some("\u{037B}"), // `Ͻ` to `ͻ`
            '\u{03FE}' => some("\u{037C}"), // `Ͼ` to `ͼ`
            '\u{03FF}' => some("\u{037D}"), // `Ͽ` to `ͽ`
            _ => none(),
        },
        _ => none(),
    }
}

/// `fold?.polytonic c`: Greek Extended: the letters with iota subscript fold to the vowel
/// followed by `ι`, and the prosgegrammeni folds to `ι`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CaseFolding.0.Lean.Markdown.fold?.polytonic",
    boxed
)]
pub fn fold_q_polytonic(c: char) -> LOption<LString> {
    match c {
        '\u{1FB3}' | '\u{1FBC}' => some("\u{03B1}\u{03B9}"), // `ᾳ`, `ᾼ` to `αι`
        '\u{1FB4}' => some("\u{03AC}\u{03B9}"),              // `ᾴ` to `άι`
        '\u{1FC3}' | '\u{1FCC}' => some("\u{03B7}\u{03B9}"), // `ῃ`, `ῌ` to `ηι`
        '\u{1FC4}' => some("\u{03AE}\u{03B9}"),              // `ῄ` to `ήι`
        '\u{1FF3}' | '\u{1FFC}' => some("\u{03C9}\u{03B9}"), // `ῳ`, `ῼ` to `ωι`
        '\u{1FF4}' => some("\u{03CE}\u{03B9}"),              // `ῴ` to `ώι`
        '\u{1FBE}' => some("\u{03B9}"),                      // the prosgegrammeni, to `ι`
        _ => none(),
    }
}

/// `fold?.ligatures c`: Alphabetic Presentation Forms: the Latin ligatures fold to their letters.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Unicode.CaseFolding.0.Lean.Markdown.fold?.ligatures",
    boxed
)]
pub fn fold_q_ligatures(c: char) -> LOption<LString> {
    match c {
        '\u{FB00}' => some("ff"),              // `ﬀ`
        '\u{FB01}' => some("fi"),              // `ﬁ`
        '\u{FB02}' => some("fl"),              // `ﬂ`
        '\u{FB03}' => some("ffi"),             // `ﬃ`
        '\u{FB04}' => some("ffl"),             // `ﬄ`
        '\u{FB05}' | '\u{FB06}' => some("st"), // `ﬅ`, `ﬆ`
        _ => none(),
    }
}

/// `pushCaseFolded out c`: `out` with the Unicode full case folding of `c` appended, for ASCII,
/// the Latin-1 Supplement and Greek and Coptic blocks, and the other characters whose foldings are
/// drawn from them; any other character is appended unchanged.
#[lean_obj::lean_export("Lean.Markdown.pushCaseFolded", boxed)]
pub fn push_case_folded(out: LString, c: char) -> LString {
    // The micro sign U+00B5 is the first character past ASCII with a folding, so below it the
    // folding is ASCII lowercasing (`Char.toLower`).
    if (c as u32) < 0xB5 {
        return out.push(c.to_ascii_lowercase());
    }
    match fold_q(c).get() {
        Some(folded) => out.append(folded.as_str()),
        None => out.push(c),
    }
}

/// `caseFold c`: the Unicode full case folding of `c` for ASCII, the Latin-1 Supplement and
/// Greek and Coptic blocks, and the other characters whose foldings are drawn from them; for any
/// other character, `String.singleton c`.
#[lean_obj::lean_export("Lean.Markdown.caseFold", boxed)]
pub fn case_fold(c: char) -> LString {
    push_case_folded(LString::new(""), c)
}
