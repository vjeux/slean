//! Init/Data/String/Lossy.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use lean_obj::LString;

/// `String.fromUTF8Lossy b`: the characters `b` encodes in UTF-8, where decoding fails at a byte
/// (`ByteArray.utf8DecodeChar?`: a stray continuation byte, a truncated sequence, an overlong
/// encoding, a surrogate or a code point past U+10FFFF), that byte and every continuation byte
/// right after it (`skipContinuationBytes`) become one `�` (U+FFFD). Rust's
/// `String::from_utf8_lossy` replaces each maximal invalid subpart instead (`ED A0 80`: three `�`
/// where Lean gives one).
pub fn from_utf8_lossy_str(b: &[u8]) -> String {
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
                // the prefix is valid UTF-8 (`valid_up_to`)
                out.push_str(std::str::from_utf8(&b[i..i + valid]).unwrap_or_default());
                out.push('\u{FFFD}');
                i += valid + 1;
                // `skipContinuationBytes b (i + 1)`
                while i < b.len() && b[i] & 0xC0 == 0x80 {
                    i += 1;
                }
            }
        }
    }
    out
}

/// `String.fromUTF8Lossy b` as a Lean string ([`from_utf8_lossy_str`]).
pub fn from_utf8_lossy(b: &[u8]) -> LString {
    LString::new(&from_utf8_lossy_str(b))
}
