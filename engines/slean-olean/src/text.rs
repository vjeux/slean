//! spec 014 FR11: an export's strings (names' components, nine in ten of them ASCII) as text,
//! an ASCII string without UTF-8 validation's per-byte loop.
#![allow(unsafe_code)]

/// `b` as text when every byte is ASCII, checked a word at a time; `None` otherwise (UTF-8
/// validation then decides).
#[inline(always)]
pub(crate) fn ascii(b: &[u8]) -> Option<&str> {
    const HIGH: u64 = 0x8080_8080_8080_8080;
    let (words, rest) = b.as_chunks::<8>();
    let mut high = words.iter().fold(0u64, |h, w| h | u64::from_le_bytes(*w));
    for &c in rest {
        high |= u64::from(c);
    }
    // SAFETY: every byte is below 0x80 (no high bit in any word or byte), and ASCII is UTF-8.
    (high & HIGH == 0).then(|| unsafe { std::str::from_utf8_unchecked(b) })
}
