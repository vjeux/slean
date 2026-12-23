//! Numbers of any size, as Lean's `Nat` and `Int` are, and a word for each number of a proof.

use slean_base::hash::table::FxHashMap;
use slean_base::mag;

/// A Lean `Nat`: a 64-bit number, or one by its little-endian limbs (no leading zero limb).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nat<'a> {
    Small(u64),
    Big(&'a [u64]),
}

/// A Lean `Int`: a number, or its sign and its magnitude's limbs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Int<'a> {
    Small(i64),
    Big { positive: bool, limbs: &'a [u64] },
}

impl Nat<'_> {
    /// The same number, by its limbs only where it takes more than one.
    pub(super) fn normal(self) -> Self {
        match self {
            Nat::Big([]) => Nat::Small(0),
            Nat::Big(&[n]) => Nat::Small(n),
            n => n,
        }
    }
}

/// The numbers of a proof that aren't words themselves. A number below 2^62 is its own word, and one from there on has the
/// next word that is free, the same wherever the number is. So two words are the same where the numbers are, and one of a
/// small number is less than one of a big number. A literal's word is that of its number, with its sign.
#[derive(Clone, Debug, Default)]
pub struct Numbers {
    big: Vec<Box<[u64]>>,
    words: FxHashMap<Box<[u64]>, u64>,
}

/// The first word of a [`Numbers`]' own.
pub(super) const OWN: u64 = 1 << 62;

impl Numbers {
    /// The word of `n`.
    #[inline]
    pub fn word(&mut self, n: Nat<'_>) -> u64 {
        match n {
            Nat::Small(n) if n < OWN => n,
            n => self.own(n),
        }
    }

    #[cold]
    fn own(&mut self, n: Nat<'_>) -> u64 {
        let limbs: Box<[u64]> = match n.normal() {
            Nat::Small(n) if n < OWN => return n,
            Nat::Small(n) => [n].into(),
            Nat::Big(limbs) => limbs.into(),
        };
        let next = OWN + self.big.len() as u64;
        let word = *self.words.entry(limbs.clone()).or_insert(next);
        if word == next {
            self.big.push(limbs);
        }
        word
    }

    /// The word of the literal `i`.
    #[inline]
    pub fn literal(&mut self, i: Int<'_>) -> i64 {
        // (a word is less than 2^63)
        let (positive, word) = match i {
            Int::Small(i) => (i > 0, self.word(Nat::Small(i.unsigned_abs()))),
            Int::Big { positive, limbs } => (positive, self.word(Nat::Big(limbs))),
        };
        if positive {
            word as i64
        } else {
            -(word as i64)
        }
    }

    /// The number that `word` is for.
    #[inline]
    pub fn nat(&self, word: u64) -> Nat<'_> {
        match word.checked_sub(OWN) {
            None => Nat::Small(word),
            Some(i) => Nat::Big(&self.big[i as usize]).normal(),
        }
    }

    /// The literal that `word` is for.
    #[inline]
    pub fn int(&self, word: i64) -> Int<'_> {
        match word.unsigned_abs().checked_sub(OWN) {
            None => Int::Small(word),
            Some(i) => Int::Big {
                positive: word > 0,
                limbs: &self.big[i as usize],
            },
        }
    }
}

/// The limbs of the number with the decimal digits `digits`.
pub(super) fn from_decimal(digits: &[u8]) -> Vec<u64> {
    mag::from_decimal(digits).unwrap_or_default()
}

/// `n - 1` for `n` not 0.
pub(super) fn pred(n: &[u64]) -> Vec<u64> {
    mag::sub_mag(n, &[1])
}

/// `n + 1`.
pub(super) fn succ(n: &[u64]) -> Vec<u64> {
    mag::add_mag(n, &[1])
}

/// The eight decimal digits of `x`, below 10^8, one in each byte and the first in the lowest: halves of four digits, then of
/// two, then of one, each quotient by a multiplication that is exact for so small a number.
#[inline]
fn eight_digits(x: u64) -> u64 {
    let fours = x / 10_000 | (x % 10_000) << 32;
    let hundreds = (fours * 10_486) >> 20 & 0x7f_0000_007f;
    let twos = hundreds | (fours - hundreds * 100) << 16;
    let tens = (twos * 103) >> 10 & 0x000f_000f_000f_000f;
    tens | (twos - tens * 10) << 8
}

/// Appends `n` in decimal.
#[inline]
pub(super) fn push(s: &mut Vec<u8>, n: Nat<'_>) {
    match n {
        Nat::Small(n) => push_u64(s, n),
        Nat::Big(limbs) => s.extend_from_slice(mag::to_decimal(limbs).as_bytes()),
    }
}

/// Appends `x` in decimal.
#[inline]
pub(super) fn push_u64(s: &mut Vec<u8>, x: u64) {
    if x >= E8 {
        push_u64_long(s, x);
        return;
    }
    let digits = eight_digits(x);
    // (0 has one digit)
    let leading = (digits.trailing_zeros() / 8).min(7);
    let end = s.len() + 8 - leading as usize;
    s.extend_from_slice(&((digits | ZEROS) >> (leading * 8)).to_le_bytes());
    s.truncate(end);
}

/// [`push_u64`] for more than eight digits.
#[cold]
fn push_u64_long(s: &mut Vec<u8>, x: u64) {
    push_u64(s, x / E8);
    s.extend_from_slice(&(eight_digits(x % E8) | ZEROS).to_le_bytes());
}

const E8: u64 = 100_000_000;
const ZEROS: u64 = u64::from_le_bytes(*b"00000000");

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 028 FR1: a literal past 64 bits is the number its digits say, leading zeros or not, and the
    /// atom below it.
    #[test]
    fn a_literal_past_64_bits_is_read_whole() {
        let n = |s: &str| from_decimal(s.as_bytes());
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
        assert_eq!(succ(&[u64::MAX, u64::MAX]), [0, 0, 1]);
        assert_eq!(succ(&[5, 7]), [6, 7]);
    }

    /// spec 028 FR4: a number of any size has one word, and that word is for it.
    #[test]
    fn a_word_is_for_one_number() {
        let mut ns = Numbers::default();
        let decimal = [
            "0",
            "1",
            "4611686018427387903",
            "4611686018427387904",
            "9223372036854775807",
            "9223372036854775808",
            "18446744073709551615",
            "18446744073709551616",
            "184467440737095516160000000000000000001",
        ];
        let words = decimal.map(|d| ns.word(Nat::Big(&from_decimal(d.as_bytes()))));
        assert_eq!(words[..3], [0, 1, OWN - 1]);
        assert_eq!(
            words[3..],
            [OWN, OWN + 1, OWN + 2, OWN + 3, OWN + 4, OWN + 5]
        );
        for (d, w) in decimal.iter().zip(words) {
            assert_eq!(ns.word(Nat::Big(&from_decimal(d.as_bytes()))), w, "{d}");
            let mut text = Vec::new();
            push(&mut text, ns.nat(w));
            assert_eq!(text, d.as_bytes());
        }
        assert_eq!(ns.word(Nat::Small(u64::MAX)), words[6]);
        assert_eq!(ns.literal(Int::Small(-7)), -7);
        assert_eq!(ns.literal(Int::Small(i64::MIN)), -(words[5] as i64));
        let least = Int::Big {
            positive: false,
            limbs: &[1 << 63],
        };
        assert_eq!(ns.int(-(words[5] as i64)), least);
    }

    /// spec 028 FR4: numbers are printed as Rust prints them: every one of up to four digits, and those around each power of
    /// ten and of two.
    #[test]
    fn numbers_print_in_decimal() {
        let powers = (0..20).map(|d| 10u64.pow(d)).chain((0..64).map(|b| 1 << b));
        let around = |n: u64| (0..100).flat_map(move |d| [n.wrapping_sub(d), n.wrapping_add(d)]);
        for n in (0..10_000).chain(powers.flat_map(around)) {
            let mut text = b"x".to_vec();
            push_u64(&mut text, n);
            assert_eq!(text, format!("x{n}").as_bytes());
        }
    }
}
