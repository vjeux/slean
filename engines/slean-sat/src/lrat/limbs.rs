//! Numbers past 64 bits as Lean keeps them: little-endian 64-bit limbs, no leading zero limb.

use slean_base::mag;

/// The number with the decimal digits `digits`.
pub(super) fn from_decimal(digits: &[u8]) -> Box<[u64]> {
    mag::from_decimal(digits).unwrap_or_default().into()
}

/// `n - 1` for `n` not 0.
pub(super) fn pred(n: &[u64]) -> Vec<u64> {
    mag::sub_mag(n, &[1])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 028 FR1: a literal past 64 bits is the number its digits say, leading zeros or not, and the
    /// atom below it.
    #[test]
    fn a_literal_past_64_bits_is_read_whole() {
        let n = |s: &str| from_decimal(s.as_bytes()).to_vec();
        assert_eq!(n("0"), []);
        assert_eq!(n("9223372036854775808"), [1 << 63]);
        assert_eq!(n("18446744073709551615"), [u64::MAX]);
        assert_eq!(n("18446744073709551616"), [0, 1]);
        assert_eq!(n("00000000000000000000000018446744073709551616"), [0, 1]);
        assert_eq!(n("340282366920938463463374607431768211456"), [0, 0, 1]);
        assert_eq!(pred(&[0, 1]), [u64::MAX]);
        assert_eq!(pred(&[0, 0, 1]), [u64::MAX, u64::MAX]);
        assert_eq!(pred(&[5, 7]), [4, 7]);
        assert_eq!(pred(&[1]), []);
    }
}
