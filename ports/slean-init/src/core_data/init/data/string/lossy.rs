//! Init/Data/String/Lossy.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::LString;

/// `String.fromUTF8Lossy b`: the characters `b` encodes in UTF-8, where decoding fails at a byte
/// (`ByteArray.utf8DecodeChar?`: a stray continuation byte, a truncated sequence, an overlong
/// encoding, a surrogate or a code point past U+10FFFF), that byte and every continuation byte
/// right after it (`skipContinuationBytes`) become one `\u{fffd}`.
pub fn from_utf8_lossy(b: &[u8]) -> LString {
    LString::new(&slean_base::utf8::lossy(b))
}
