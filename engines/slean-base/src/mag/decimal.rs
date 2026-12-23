//! Magnitudes in decimal, and back. Lean prints and reads numbers with GMP's `mpz_get_str` and
//! `mpz_set_str`, whose time grows little faster than the digits; so does this one's (Lean's #17071):
//! a long number is halved by a power of ten, and each half taken by itself.

use super::{add_at, cmp_mag, div_limb, divrem_mag, mul_mag, trim};
use core::cmp::Ordering as Ord;
use core::fmt::Write as _;

/// So many digits a limb always holds, and the power of ten above them.
const DIGITS: usize = 19;
const TEN19: u64 = 10_000_000_000_000_000_000;

/// Numbers of at most this many limbs are taken apart, and put together, 19 digits at a time.
const SHORT: usize = 32;

/// `10^(19·2^k)` for `k` from 0 on, up to the first power of more than `limbs` limbs.
fn powers(limbs: usize) -> Vec<Vec<u64>> {
    let mut powers = vec![vec![TEN19]];
    while let Some(last) = powers.last()
        && last.len() <= limbs
    {
        powers.push(mul_mag(last, last));
    }
    powers
}

/// `a` in decimal.
pub fn to_decimal(a: &[u64]) -> String {
    let mut out = String::with_capacity(20 * a.len() + 1);
    if a.len() <= SHORT {
        write_short(&mut out, a, 0);
        return out;
    }
    let powers = powers(a.len());
    // the least `k` with `a < 10^(19·2^k)`
    let k = powers.iter().take_while(|p| cmp_mag(a, p) != Ord::Less);
    write(&mut out, a, k.count(), &powers, false);
    out
}

/// Writes `a < 10^(19·2^k)`, with zeros in front of it up to `19·2^k` digits where `all` are wanted.
fn write(out: &mut String, a: &[u64], k: usize, powers: &[Vec<u64>], all: bool) {
    if a.len() <= SHORT || k == 0 {
        return write_short(out, a, if all { DIGITS << k } else { 0 });
    }
    let (high, low) = divrem_mag(a, &powers[k - 1]);
    let all_low = all || !high.is_empty();
    if all_low {
        write(out, &high, k - 1, powers, all);
    }
    write(out, &low, k - 1, powers, all_low);
}

/// Writes `a`, with zeros in front of it up to `width` digits.
fn write_short(out: &mut String, a: &[u64], width: usize) {
    let (mut a, mut parts) = (a.to_vec(), Vec::new());
    while !a.is_empty() {
        parts.push(div_limb(&mut a, TEN19));
        trim(&mut a);
    }
    let top = parts.pop().unwrap_or(0).to_string();
    let zeros = width.saturating_sub(top.len() + DIGITS * parts.len());
    out.extend(core::iter::repeat_n('0', zeros));
    out.push_str(&top);
    for part in parts.iter().rev() {
        // (a `String` takes whatever is written)
        let _ = write!(out, "{part:019}");
    }
}

/// The number that `digits` say in decimal, if there are at most 19: `None` if there are more or none, or another byte than
/// a digit.
#[inline]
pub fn word_from_decimal(digits: &[u8]) -> Option<u64> {
    if !(1..=DIGITS).contains(&digits.len()) {
        return None;
    }
    let more = |n: u64, d: &u8| d.is_ascii_digit().then(|| 10 * n + u64::from(d - b'0'));
    digits.iter().try_fold(0, more)
}

/// The number that `digits` say in decimal: `None` if there is none, or another byte than a digit.
pub fn from_decimal(digits: &[u8]) -> Option<Vec<u64>> {
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let powers = powers(digits.len() / DIGITS / 2);
    let mut a = read(digits, &powers);
    trim(&mut a);
    Some(a)
}

/// [`from_decimal`], with zeros above the number's limbs maybe.
fn read(digits: &[u8], powers: &[Vec<u64>]) -> Vec<u64> {
    let n = digits.len();
    if n <= DIGITS * SHORT {
        return read_short(digits);
    }
    // the longest low part of `19·2^k` digits that leaves a high one
    let k = (1..powers.len()).take_while(|k| DIGITS << k < n).count();
    let (high, low) = digits.split_at(n - (DIGITS << k));
    let mut a = mul_mag(&trimmed(read(high, powers)), &powers[k]);
    let low = trimmed(read(low, powers));
    a.resize(a.len().max(low.len()) + 1, 0);
    add_at(&mut a, 0, &low);
    a
}

fn trimmed(mut a: Vec<u64>) -> Vec<u64> {
    trim(&mut a);
    a
}

/// [`read`] a limb's digits at a time.
fn read_short(digits: &[u8]) -> Vec<u64> {
    let value = |part: &[u8]| part.iter().fold(0, |n, d| 10 * n + u64::from(d - b'0'));
    let (first, rest) = digits.split_at(digits.len() % DIGITS);
    let mut a = vec![value(first)];
    for part in rest.as_chunks::<DIGITS>().0 {
        // a·10^19 + part
        let mut above = value(part);
        for x in &mut a {
            (*x, above) = x.carrying_mul(TEN19, above);
        }
        if above > 0 {
            a.push(above);
        }
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR2 (Lean's #17071): a number's digits, taken half by half, are those taken a limb at a
    /// time, and say the number again, at every size and across the places where it is halved; zeros in
    /// front of digits change nothing.
    #[test]
    fn decimals_are_exact_at_every_size() {
        let mut rng = crate::random::Random::new(0x9e37_79b9_7f4a_7c15);
        let mut numbers: Vec<Vec<u64>> = [1, 2, 31, 32, 33, 64, 65, 100, 257, 1000, 2500]
            .iter()
            .map(|&n| (0..n).map(|_| rng.bits()).collect())
            .collect();
        // powers of ten and their neighbours, and long runs of zeros
        for e in [
            18,
            19,
            20,
            19 * 32,
            19 * 32 + 1,
            19 * 64,
            19 * 128 + 7,
            6000,
        ] {
            for digits in [
                format!("1{}", "0".repeat(e)),
                "9".repeat(e),
                format!("1{}1", "0".repeat(e)),
                format!("12{}34{}5", "0".repeat(e / 2), "0".repeat(e / 3)),
            ] {
                let a = trimmed(read_short(digits.as_bytes()));
                assert_eq!(to_decimal(&a), digits);
                numbers.push(a);
            }
        }
        for a in numbers.into_iter().map(trimmed) {
            let mut digits = String::new();
            write_short(&mut digits, &a, 0);
            assert_eq!(to_decimal(&a), digits, "{} limbs", a.len());
            for zeros in [0, 1, 19, 700] {
                let digits = format!("{}{digits}", "0".repeat(zeros));
                assert_eq!(trimmed(read_short(digits.as_bytes())), a);
                assert_eq!(from_decimal(digits.as_bytes()), Some(a.clone()));
            }
        }
    }

    /// spec 010 FR2: small numbers against the compiler's, and what is no number.
    #[test]
    fn decimals_of_two_limbs() {
        for n in [
            0,
            7,
            u128::from(u64::MAX),
            1 << 64,
            10u128.pow(19),
            10u128.pow(38),
            u128::MAX,
        ] {
            let a = trimmed(vec![n as u64, (n >> 64) as u64]);
            assert_eq!(to_decimal(&a), n.to_string());
            assert_eq!(from_decimal(n.to_string().as_bytes()), Some(a));
        }
        for no in ["", "-1", "+1", "1_0", " 1", "1 ", "0x1", "١"] {
            assert_eq!(from_decimal(no.as_bytes()), None, "{no:?}");
            assert_eq!(word_from_decimal(no.as_bytes()), None, "{no:?}");
        }
    }

    /// spec 010 FR2: up to 19 digits, which a word always holds, are the number that they are as a long number's; more
    /// aren't read so, zeros in front of them or not.
    #[test]
    fn a_word_s_digits_are_the_number_s() {
        for len in 1..=25 {
            for digits in ["0", "1", "9", "0000000001234567890"].map(|d| d.repeat(len)) {
                let digits = &digits[..len];
                let word = word_from_decimal(digits.as_bytes());
                let long = from_decimal(digits.as_bytes()).expect("digits");
                assert_eq!(word.is_some(), len <= DIGITS, "{digits}");
                assert_eq!(
                    word.map(|n| trimmed(vec![n])),
                    word.map(|_| long),
                    "{digits}"
                );
            }
        }
    }
}
