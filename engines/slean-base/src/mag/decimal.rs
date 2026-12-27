//! Magnitudes in decimal, and back. Lean prints and reads numbers with GMP's `mpz_get_str` and
//! `mpz_set_str`, whose time grows little faster than the digits; so does this one's (Lean's #17071),
//! in GMP's way (its manual, "Radix Conversion" under "Algorithms"): a short number is taken apart by 10^19, the largest power of ten that a limb
//! holds, and put together so; a long one is halved by a square of a square of it, and each half taken by itself.
//! That what comes out is what Lean defines is proved in `proofs/big-numbers`.

use super::{add_at, div_limb, divrem_mag, made, mul_mag, trim};

/// So many digits a limb always holds, and the power of ten above them.
const DIGITS: usize = 19;
const TEN19: u64 = 10_000_000_000_000_000_000;

/// Numbers of at most this many limbs are taken apart, and put together, 19 digits at a time.
const SHORT: usize = 32;

/// `10^(19·2^k)` for one `k`, as `limbs·β^zeros`: as many of its bits as it has digits are 0, three tenths of them, and what's divided by it or
/// multiplied goes without the limbs that they fill.
struct Power {
    limbs: Vec<u64>,
    zeros: usize,
}

impl Power {
    fn squared(&self) -> Power {
        let mut limbs = mul_mag(&self.limbs, &self.limbs);
        let none = limbs.iter().take_while(|&&x| x == 0).count();
        limbs.drain(..none);
        Power {
            limbs,
            zeros: 2 * self.zeros + none,
        }
    }

    /// The quotient and the remainder of `a` by it.
    fn divide(&self, a: &[u64]) -> (Vec<u64>, Vec<u64>) {
        let Some((low, high)) = a.split_at_checked(self.zeros) else {
            return (Vec::new(), a.to_vec());
        };
        let (q, rest) = divrem_mag(high, &self.limbs);
        let mut r = low.to_vec();
        r.extend_from_slice(&rest);
        trim(&mut r);
        (q, r)
    }

    /// `a` times it, and `b` more, for a `b` below it.
    fn times_and(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut r = vec![0; self.zeros];
        r.extend_from_slice(&mul_mag(a, &self.limbs));
        r.resize(r.len().max(b.len()) + 1, 0);
        add_at(&mut r, 0, b);
        trim(&mut r);
        r
    }
}

/// `10^(19·2^k)` for `k` from 0 on, as long as `more` says so of the number of limbs of the last one.
fn powers(more: impl Fn(usize) -> bool) -> Vec<Power> {
    let mut powers = vec![Power {
        limbs: vec![TEN19],
        zeros: 0,
    }];
    while let Some(last) = powers.last()
        && more(last.limbs.len() + last.zeros)
    {
        powers.push(last.squared());
    }
    powers
}

/// `a` in decimal.
pub fn to_decimal(a: &[u64]) -> String {
    let mut out = Vec::with_capacity(20 * a.len() + 1);
    if a.len() <= SHORT {
        write_short(&mut out, a, 0);
    } else {
        // (a power of `n` limbs is at least β^(n - 1), so `a` is below the square of the last one)
        let powers = powers(|n| 2 * n < a.len() + 2);
        write(&mut out, a, powers.len(), &powers, false);
    }
    String::from_utf8(out).expect("digits")
}

/// Writes `a < 10^(19·2^k)`, with zeros in front of it up to `19·2^k` digits where `all` are wanted.
fn write(out: &mut Vec<u8>, a: &[u64], k: usize, powers: &[Power], all: bool) {
    if a.len() <= SHORT || k == 0 {
        return write_short(out, a, if all { DIGITS << k } else { 0 });
    }
    let (high, low) = powers[k - 1].divide(a);
    let all_low = all || !high.is_empty();
    if all_low {
        write(out, &high, k - 1, powers, all);
    }
    write(out, &low, k - 1, powers, all_low);
}

/// Writes `a`, of at most [`SHORT`] limbs, with zeros in front of it up to `width` digits: 19 digits after 19, from the lowest ones up.
fn write_short(out: &mut Vec<u8>, a: &[u64], width: usize) {
    let mut limbs = [0; SHORT];
    let mut n = a.len();
    limbs[..n].copy_from_slice(a);
    // (`β^32 < 10^(20·32)`, and 19 divides 20·32 - 13)
    let mut digits = [b'0'; 20 * SHORT];
    let mut at = digits.len();
    while n > 0 {
        let part = div_limb(&mut limbs[..n], TEN19);
        n -= usize::from(limbs[n - 1] == 0);
        at -= DIGITS;
        write_part(&mut digits[at..], part);
    }
    let zeros = digits[at..].iter().take_while(|&&d| d == b'0').count();
    let digits = match &digits[at + zeros..] {
        [] if width == 0 => b"0",
        digits => digits,
    };
    out.resize(out.len() + width.saturating_sub(digits.len()), b'0');
    out.extend_from_slice(digits);
}

/// The two digits of each number below 100.
const PAIRS: [[u8; 2]; 100] = {
    let mut pairs = [[0; 2]; 100];
    let mut n = 0;
    while n < 100 {
        pairs[n] = [b'0' + n as u8 / 10, b'0' + n as u8 % 10];
        n += 1;
    }
    pairs
};

/// Writes the 19 digits of `n < 10^19` to the beginning of `out`, two at a time.
fn write_part(out: &mut [u8], mut n: u64) {
    let (first, pairs) = out[..DIGITS].split_at_mut(1);
    for pair in pairs.as_chunks_mut::<2>().0.iter_mut().rev() {
        *pair = PAIRS[(n % 100) as usize];
        n /= 100;
    }
    first[0] = b'0' + n as u8;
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
    let n = decimal_room(digits)?;
    Some(made(n, |out| from_decimal_into(digits, out)))
}

/// The most limbs that the number can have which `digits` say in decimal: `None` if there's no digit, or another byte.
pub fn decimal_room(digits: &[u8]) -> Option<usize> {
    let is_number = !digits.is_empty() && digits.iter().all(u8::is_ascii_digit);
    is_number.then_some(digits.len() / DIGITS + 1)
}

/// [`from_decimal`] of digits alone into `out` (at least [`decimal_room`] limbs, all 0): the number's length.
pub fn from_decimal_into(digits: &[u8], out: &mut [u64]) -> usize {
    let n = digits.len();
    if n <= DIGITS * SHORT {
        return read_short(digits, out);
    }
    // (all but the last one have at most half of the digits)
    let powers = powers(|limbs| 2 * DIGITS * limbs < n);
    let a = read(digits, &powers);
    out[..a.len()].copy_from_slice(&a);
    a.len()
}

fn read(digits: &[u8], powers: &[Power]) -> Vec<u64> {
    let n = digits.len();
    if n <= DIGITS * SHORT {
        return made(n / DIGITS + 1, |out| read_short(digits, out));
    }
    // the longest low part of `19·2^k` digits that leaves a high one
    let k = (1..powers.len()).take_while(|k| DIGITS << k < n).count();
    let (high, low) = digits.split_at(n - (DIGITS << k));
    powers[k].times_and(&read(high, powers), &read(low, powers))
}

/// [`from_decimal_into`] a limb's digits at a time.
fn read_short(digits: &[u8], out: &mut [u64]) -> usize {
    let value = |part: &[u8]| part.iter().fold(0, |n, d| 10 * n + u64::from(d - b'0'));
    let (first, parts) = digits.split_at(digits.len() % DIGITS);
    out[0] = value(first);
    let mut n = usize::from(out[0] > 0);
    for part in parts.as_chunks::<DIGITS>().0 {
        // out·10^19 + part
        let mut above = value(part);
        for x in &mut out[..n] {
            (*x, above) = x.carrying_mul(TEN19, above);
        }
        if above > 0 {
            out[n] = above;
            n += 1;
        }
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;

    fn trimmed(mut a: Vec<u64>) -> Vec<u64> {
        trim(&mut a);
        a
    }

    fn by_parts(digits: &[u8]) -> Vec<u64> {
        made(digits.len() / DIGITS + 1, |out| read_short(digits, out))
    }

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
                let a = by_parts(digits.as_bytes());
                assert_eq!(to_decimal(&a), digits);
                numbers.push(a);
            }
        }
        for a in numbers.into_iter().map(trimmed) {
            // (every 19 digits by themselves)
            let (mut rest, mut parts) = (a.clone(), Vec::new());
            while !rest.is_empty() {
                parts.push(format!("{:019}", div_limb(&mut rest, TEN19)));
                trim(&mut rest);
            }
            parts.reverse();
            let digits = parts.concat();
            let digits = digits.trim_start_matches('0');
            assert_eq!(to_decimal(&a), digits, "{} limbs", a.len());
            for zeros in [0, 1, 19, 700] {
                let digits = format!("{}{digits}", "0".repeat(zeros));
                assert_eq!(by_parts(digits.as_bytes()), a);
                assert_eq!(from_decimal(digits.as_bytes()), Some(a.clone()));
            }
        }
    }

    /// spec 010 FR2: 19 digits two at a time are those that Rust writes.
    #[test]
    fn a_part_has_its_19_digits() {
        let mut rng = crate::random::Random::new(19);
        let ends = (0..19).flat_map(|k| [10u64.pow(k), 10u64.pow(k) - 1, 10u64.pow(k) + 1]);
        for n in ends.chain((0..10_000).map(|i| (rng.bits() % TEN19) >> (i % 64))) {
            let mut out = [0; DIGITS + 1];
            write_part(&mut out, n);
            assert_eq!(out[..DIGITS], *format!("{n:019}").as_bytes());
            assert_eq!(out[DIGITS], 0);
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
