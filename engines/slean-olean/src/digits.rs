//! spec 014 FR11: the JSON numbers of an export's application and binder lines, read sixteen
//! bytes at a time with SSE4.1 on builds that target it (the Arena builds with
//! `-C target-cpu=native`); [`crate::ndjson`]'s fast path reads them a word at a time otherwise.
#![allow(unsafe_code)]

/// The number written by the 1 to 16 digits at `w[i..]` (no leading zero, no 17th digit after
/// them) and its digit count; `None` for anything else, or when `w` holds fewer than 17 bytes
/// from `i`.
#[cfg(all(target_arch = "x86_64", target_feature = "sse4.1"))]
#[inline(always)]
pub(crate) fn number<const N: usize>(w: &[u8; N], i: usize) -> Option<(u64, usize)> {
    let (lo, hi) = words(w, i)?;
    // SAFETY: this build targets SSE4.1 (the `cfg` above), so the processor running it has it.
    let (v, n) = unsafe { digits16(lo, hi) };
    accept(w, i, v, n)
}

/// The sixteen bytes at `w[i..]` as two words, the first byte in the low byte of the first.
#[cfg(all(target_arch = "x86_64", any(test, target_feature = "sse4.1")))]
#[inline(always)]
fn words<const N: usize>(w: &[u8; N], i: usize) -> Option<(u64, u64)> {
    let lo = u64::from_le_bytes(*w.get(i..)?.first_chunk::<8>()?);
    let hi = u64::from_le_bytes(*w.get(i + 8..)?.first_chunk::<8>()?);
    Some((lo, hi))
}

/// `(v, n)` when the `n` digits at `w[i..]`, which write `v`, are a JSON number [`number`]
/// reads: some digits, no leading zero, no 17th digit.
#[cfg(all(target_arch = "x86_64", any(test, target_feature = "sse4.1")))]
#[inline(always)]
fn accept<const N: usize>(w: &[u8; N], i: usize, v: u64, n: usize) -> Option<(u64, usize)> {
    // The least value `n` digits without a leading zero write: below it, the first digit is a
    // zero (no digits at all reads as zero, below every bound).
    const LEAST: [u64; 17] = {
        let mut t = [0u64; 17];
        t[0] = 1;
        let mut k = 2;
        while k <= 16 {
            t[k] = 10u64.pow(k as u32 - 1);
            k += 1;
        }
        t
    };
    if v < LEAST[n] || (n == 16 && w.get(i + 16)?.is_ascii_digit()) {
        return None;
    }
    Some((v, n))
}

/// The digits at the start of the sixteen bytes `lo`, `hi` (the first in the low byte of `lo`):
/// the number they write and how many there are (16 when every byte is one). A plain function
/// rather than a `#[target_feature]` one, so that it inlines into the fast path's loops.
///
/// # Safety
///
/// The processor has SSE4.1.
#[cfg(all(target_arch = "x86_64", any(test, target_feature = "sse4.1")))]
#[inline(always)]
unsafe fn digits16(lo: u64, hi: u64) -> (u64, usize) {
    use std::arch::x86_64::*;
    // SAFETY: the caller's guarantee; the intrinsics read and write no memory.
    unsafe {
        let d = _mm_sub_epi8(
            _mm_set_epi64x(hi as i64, lo as i64),
            _mm_set1_epi8(b'0' as i8),
        );
        // A byte is a digit when, less '0', it is at most 9 (unsigned).
        let digits = _mm_movemask_epi8(_mm_cmpeq_epi8(_mm_min_epu8(d, _mm_set1_epi8(9)), d)) as u32;
        let n = (!digits).trailing_zeros() as usize;
        // The digits moved to the end of the sixteen bytes, zeros before them: byte `p` takes
        // byte `p + n - 16`, and a negative index zeroes it.
        let right = _mm_shuffle_epi8(
            d,
            _mm_add_epi8(
                _mm_setr_epi8(
                    -16, -15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1,
                ),
                _mm_set1_epi8(n as i8),
            ),
        );
        // Pairs of digits, then groups of four, then the two halves of eight.
        let pairs = _mm_maddubs_epi16(
            right,
            _mm_setr_epi8(10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1),
        );
        let quads = _mm_madd_epi16(pairs, _mm_setr_epi16(100, 1, 100, 1, 100, 1, 100, 1));
        let quads = _mm_packus_epi32(quads, quads);
        let halves = _mm_madd_epi16(
            quads,
            _mm_setr_epi16(10000, 1, 10000, 1, 10000, 1, 10000, 1),
        );
        let top = _mm_cvtsi128_si32(halves) as u32 as u64;
        let bottom = _mm_extract_epi32::<1>(halves) as u32 as u64;
        (top * 100_000_000 + bottom, n)
    }
}

#[cfg(all(test, target_arch = "x86_64"))]
mod tests {
    /// [`super::number`] behind a check of the processor, so that builds which do not target
    /// SSE4.1 test it too.
    fn number<const N: usize>(w: &[u8; N], i: usize) -> Option<(u64, usize)> {
        assert!(std::arch::is_x86_feature_detected!("sse4.1"));
        let (lo, hi) = super::words(w, i)?;
        // SAFETY: the processor has SSE4.1 (checked above).
        let (v, n) = unsafe { super::digits16(lo, hi) };
        super::accept(w, i, v, n)
    }

    /// spec 014 FR11: the SIMD read gives every number of 1 to 16 digits (each digit count, each
    /// first digit, every digit in every place) wherever it starts, and refuses a leading zero, a
    /// 17th digit, a start that is not a digit and a window too short, as the word-at-a-time read
    /// does.
    #[test]
    fn reads_numbers_of_every_length() {
        for n in 1..=16usize {
            for first in 0..10usize {
                let s: String = (0..n)
                    .map(|k| {
                        let d = if k == 0 {
                            first.max(1)
                        } else {
                            (k * 7 + first) % 10
                        };
                        char::from(b'0' + d as u8)
                    })
                    .collect();
                for at in [0usize, 3, 9] {
                    let mut w = [b' '; 48];
                    w[at..at + n].copy_from_slice(s.as_bytes());
                    w[at + n] = b',';
                    assert_eq!(number(&w, at), Some((s.parse().unwrap(), n)), "{s} at {at}");
                }
            }
        }
        let read = |t: &str| {
            let mut w = [b'}'; 40];
            w[..t.len()].copy_from_slice(t.as_bytes());
            number(&w, 0)
        };
        assert_eq!(read("0,"), Some((0, 1)));
        assert_eq!(read("9999999999999999}"), Some((9_999_999_999_999_999, 16)));
        assert_eq!(read("07,"), None);
        assert_eq!(read("0123456789,"), None);
        assert_eq!(read(",7"), None);
        assert_eq!(read("12345678901234567,"), None);
        assert_eq!(number(&[b'1'; 16], 0), None, "fewer than 17 bytes");
    }
}
