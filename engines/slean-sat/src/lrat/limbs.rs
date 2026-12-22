//! Numbers past 64 bits as Lean keeps them: little-endian 64-bit limbs, no leading zero limb.

/// The number with the decimal digits `digits`.
pub(super) fn from_decimal(digits: &[u8]) -> Box<[u64]> {
    let mut limbs: Vec<u64> = Vec::new();
    // Nineteen digits at a time: their value fits a limb.
    for chunk in digits.chunks(19) {
        let (mut carry, mut scale) = (0u64, 1u64);
        for d in chunk {
            carry = carry * 10 + u64::from(d - b'0');
            scale *= 10;
        }
        for l in &mut limbs {
            let n = u128::from(*l) * u128::from(scale) + u128::from(carry);
            // the low and the high half
            (*l, carry) = (n as u64, (n >> 64) as u64);
        }
        if carry != 0 {
            limbs.push(carry);
        }
    }
    limbs.into()
}

/// `n - 1` for `n` not 0.
pub(super) fn pred(n: &[u64]) -> Vec<u64> {
    let mut limbs = n.to_vec();
    for l in &mut limbs {
        let (less, borrow) = l.overflowing_sub(1);
        *l = less;
        if !borrow {
            break;
        }
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    limbs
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
