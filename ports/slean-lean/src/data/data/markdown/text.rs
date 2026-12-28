//! Lean/Data/Markdown/Text.lean (Lean v4.37.0, Apache 2.0).
//!
//! Text-level decoding: backslash escapes and character references (CommonMark §2.4 and §2.5).
//! The inline parser recognizes both as inline elements of paragraph text; link destinations,
//! link titles and info strings are not parsed as inlines, so their consumers decode them with
//! `decodeText`.

use super::lines::{char_at, pos_at, pos_offset, slice_bytes, subslice_bytes, subslice_copy};
use crate::data::data::html::{named_character_reference_q, numeric_character_reference_q};
use lean_obj::{LString, Nat};
use lean_types::Prod;
use lean_types::init::data::string::defs::SliceApi;
use lean_types::init::data::string::defs::{Slice, SlicePos, StringPos};
use lean_types::init::data::string::subslice::Subslice;
use lean_types::init::data::string::subslice::SubsliceApi;
use lean_types::init::prelude::PosRaw;
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;

/// `isAsciiControl c`: whether `c` is an ASCII control character (CommonMark §2.1), U+0000 to
/// U+001F, or U+007F.
#[lean_obj::lean_export("Lean.Markdown.isAsciiControl", boxed)]
pub fn is_ascii_control(c: char) -> bool {
    (c as u32) < 0x20 || c as u32 == 0x7F
}

/// `isAsciiPunctuation c`: whether `c` is in CommonMark's ASCII punctuation,
/// ``!"#$%&'()*+,-./:;<=>?@[\]^_`{|}~``, the only characters a backslash escape consumes.
#[lean_obj::lean_export("Lean.Markdown.isAsciiPunctuation", boxed)]
pub fn is_ascii_punctuation(c: char) -> bool {
    matches!(c as u32, 33..=47 | 58..=64 | 91..=96 | 123..=126)
}

/// `characterReference? body`: the text that the character reference `&body;` denotes
/// (CommonMark §2.5). Named references are those of HTML; a decimal reference (`#` and one to
/// seven digits) or a hexadecimal one (`#x` or `#X` and one to six hex digits) denotes a code
/// point, and the code point zero, surrogates and values above U+10FFFF decode to U+FFFD.
#[lean_obj::lean_export("Lean.Markdown.characterReference?", boxed)]
pub fn character_reference_q(s: Slice, body: &Subslice) -> LOption<LString> {
    LOption::from_option(character_reference(&s, body))
}

fn character_reference(s: &Slice, body: &Subslice) -> Option<LString> {
    let text = subslice_bytes(s, body);
    // The longest HTML entity name has 31 characters and a numeric body has at most 8, so a
    // longer body is rejected before it is copied for the lookup (`(text.drop 31).front?`).
    if text
        .iter()
        .filter(|&&b| slean_base::utf8::starts(b))
        .nth(31)
        .is_some()
    {
        return None;
    }
    let str = subslice_copy(s, body);
    if text.first() != Some(&b'#') {
        return named_character_reference_q(str).get().cloned();
    }
    let is_hex = matches!(text.get(1), Some(b'x' | b'X'));
    let (prefix, digits) = if is_hex { (2, 6) } else { (1, 7) };
    if str.utf8_len().saturating_sub(prefix) > digits {
        return None;
    }
    let n = numeric_character_reference_q(&str).get()?.to_u64();
    // `n != 0 && n.isValidChar`
    let c = n
        .filter(|&n| n != 0 && (n < 0xD800 || (0xDFFF < n && n < 0x110000)))
        .and_then(|n| char::from_u32(n as u32))
        .unwrap_or('\u{FFFD}');
    Some(LString::new(c.encode_utf8(&mut [0; 4])))
}

/// `isCharacterReferenceChar c`: whether `c` can occur in the body of a character reference,
/// which consists of ASCII letters, digits and `#`.
#[lean_obj::lean_export("Lean.Markdown.isCharacterReferenceChar", boxed)]
pub fn is_character_reference_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '#'
}

/// The largest number of characters between the `&` and the `;` of a character reference: the
/// longest named reference, `CounterClockwiseContourIntegral`, has 31, and a numeric one at most
/// 8 (`#` and up to 7 decimal digits, or `#x` and up to 6 hexadecimal digits).
const MAX_CHARACTER_REFERENCE_LENGTH: usize = 31;

/// `maxCharacterReferenceLength`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Markdown.Text.0.Lean.Markdown.maxCharacterReferenceLength",
    module = "Lean.Data.Markdown.Text"
)]
pub fn max_character_reference_length() -> Nat {
    Nat::small(MAX_CHARACTER_REFERENCE_LENGTH)
}

/// `decodeCharacterReference? i`: the character reference whose `&` is immediately before `i`,
/// decoded, with the position after its `;`.
#[lean_obj::lean_export("Lean.Markdown.decodeCharacterReference?")]
pub fn decode_character_reference_q(s: Slice, i: SlicePos) -> LOption<Prod<LString, SlicePos>> {
    LOption::from_option(
        decode_character_reference(&s, &i).map(|(value, after)| Prod::new(value, pos_at(after))),
    )
}

/// `decodeCharacterReference? i` on `s`: the decoded text and the offset after the `;`.
pub fn decode_character_reference(s: &Slice, i: &SlicePos) -> Option<(LString, usize)> {
    let b = slice_bytes(s);
    let mut j = pos_offset(i);
    let mut len = 0;
    while j < b.len() {
        let (c, next) = char_at(b, j);
        if c == ';' {
            let body = if pos_offset(i) <= j {
                Subslice::mk(i.clone(), pos_at(j))
            } else {
                Subslice::mk(i.clone(), i.clone())
            };
            return Some((character_reference(s, &body)?, next));
        }
        if !is_character_reference_char(c) || len >= MAX_CHARACTER_REFERENCE_LENGTH {
            return None;
        }
        len += 1;
        j = next;
    }
    None
}

/// `decodeText text`: `text` with its backslash escapes and character references decoded, as
/// CommonMark decodes link destinations, link titles and the info strings of fenced code blocks.
#[lean_obj::lean_export("Lean.Markdown.decodeText")]
pub fn decode_text(text: LString) -> LString {
    // `text.toSlice`
    let size = text.as_bytes().len();
    let at = |i: usize| StringPos::mk(PosRaw::mk(Nat::small(i)));
    let s = Slice::mk(text, at(0), at(size));
    let b = slice_bytes(&s);
    let mut out = LString::new("");
    let mut i = 0;
    while i < b.len() {
        let (c, j) = char_at(b, i);
        if c == '\\' && j < b.len() && is_ascii_punctuation(char_at(b, j).0) {
            let (d, k) = char_at(b, j);
            out = out.push(d);
            i = k;
        } else if c == '&' {
            match decode_character_reference(&s, &pos_at(j)) {
                Some((value, after)) => {
                    out = out.append(value.as_str());
                    i = after;
                }
                None => {
                    out = out.push(c);
                    i = j;
                }
            }
        } else {
            out = out.push(c);
            i = j;
        }
    }
    out
}
