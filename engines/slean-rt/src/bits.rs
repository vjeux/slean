//! Functions that Lean defines in Lean over `Nat` and `Int` as bits: `BitVec`'s, the shifts of `Int` and the digits of a number (spec 010 FR111). Lean's
//! definitions make `2 ^ w` for each sum of two `BitVec w`, and go bit by bit for others; these go over the limbs once. A `BitVec w` is its number, below
//! `2 ^ w`.
//!
//! Compiled code calls these in the place of Lean's own code, and runs that code where one of them has no answer: for a `w` that ends the process, since
//! `2 ^ w` has no room, for a number of more than `w` bits, which `sorry`, an axiom or `unsafe` code can make a `BitVec w` of (`⟨300, sorry⟩`), and for
//! one that isn't as Lean makes them (spec 010 FR87). Those that always answer give what Lean's own code does for these, too.

use crate::nat::{is_leans, mag, number};
use lean_obj::{Int, Nat};
use lean_types::{Boxed, BoxedApi as _, List, ListApi as _, Prod, ProdApi as _};
use slean_base::mag::{
    add_mag_into, append_into, bit, bit_length, bits_at, cmp_mag, count_ones, digits_by_bits,
    extract_into, hash_bits, keep_low, limbs_for, low_mag_into, mul_mag_into, neg_low, not_low,
    ones_above, reverse_into, rotate_into, shl_low_into, shl_mag_into, shl_room, shr_mag_into,
    sub_low_into, sub_mag_into, to_decimal, trailing_zeros,
};
use std::cmp::Ordering;

/// A width that `2 ^ w` has room for.
fn width(w: &Nat) -> Option<usize> {
    w.to_small().filter(|&w| w <= u32::MAX as usize)
}

/// The limbs of a number of `w` bits, a boxed one's in `word`.
#[inline(always)]
fn vector<'a>(w: usize, x: &'a Nat, word: &'a mut [u64; 1]) -> Option<&'a [u64]> {
    let n = number(x, word);
    (n.is_leans() && bit_length(n.limbs) <= w).then_some(n.limbs)
}

/// Whether `x` is a number of `w` bits.
fn has_bits(w: usize, x: &Nat) -> bool {
    is_leans(x) && x.bits() <= w as u64
}

fn word(x: &[u64]) -> u64 {
    x.first().copied().unwrap_or(0)
}

/// The number whose bits below the bit `w` are those of `n`, for a `w` of at most 64.
fn low_word(n: u64, w: usize) -> Nat {
    Nat::from_u64(n & u64::MAX.unbounded_shr(64 - w as u32))
}

/// `BitVec.ofNat w n` (`slean_bit_vec_of_nat`): `n mod 2^w`.
pub fn of_nat(w: &Nat, n: &Nat) -> Option<Nat> {
    let w = width(w)?;
    if !is_leans(n) {
        return None;
    }
    if n.bits() <= w as u64 {
        return Some(n.clone());
    }
    let x = mag(n);
    if w <= 64 {
        return Some(low_word(word(&x), w));
    }
    Some(Nat::written(x.len().min(w / 64 + 1), |o| {
        low_mag_into(&x, w, o)
    }))
}

/// `BitVec.add x y` (`slean_bit_vec_add`).
pub fn add(w: &Nat, x: &Nat, y: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let (mut v, mut u) = ([0], [0]);
    let (x, y) = (vector(w, x, &mut v)?, vector(w, y, &mut u)?);
    if w <= 64 {
        return Some(low_word(word(&x).wrapping_add(word(&y)), w));
    }
    Some(Nat::written(x.len().max(y.len()) + 1, |o| {
        let n = add_mag_into(&x, &y, o);
        keep_low(&mut o[..n], w)
    }))
}

/// `BitVec.sub x y` (`slean_bit_vec_sub`).
pub fn sub(w: &Nat, x: &Nat, y: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let (mut v, mut u) = ([0], [0]);
    let (x, y) = (vector(w, x, &mut v)?, vector(w, y, &mut u)?);
    if w <= 64 {
        return Some(low_word(word(&x).wrapping_sub(word(&y)), w));
    }
    Some(Nat::written(limbs_for(w), |o| sub_low_into(&x, &y, w, o)))
}

/// `BitVec.mul x y` (`slean_bit_vec_mul`).
pub fn mul(w: &Nat, x: &Nat, y: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let (mut v, mut u) = ([0], [0]);
    let (x, y) = (vector(w, x, &mut v)?, vector(w, y, &mut u)?);
    if w <= 64 {
        return Some(low_word(word(&x).wrapping_mul(word(&y)), w));
    }
    Some(Nat::written(x.len() + y.len(), |o| {
        let n = mul_mag_into(&x, &y, o);
        keep_low(&mut o[..n], w)
    }))
}

/// `BitVec.neg x` (`slean_bit_vec_neg`).
pub fn neg(w: &Nat, x: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let mut v = [0];
    let x = vector(w, x, &mut v)?;
    if w <= 64 {
        return Some(low_word(word(&x).wrapping_neg(), w));
    }
    Some(Nat::written(limbs_for(w), |o| {
        o[..x.len()].copy_from_slice(&x);
        neg_low(o, w)
    }))
}

/// `BitVec.not x` (`slean_bit_vec_not`).
pub fn not(w: &Nat, x: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let mut v = [0];
    let x = vector(w, x, &mut v)?;
    if w <= 64 {
        return Some(low_word(!word(&x), w));
    }
    Some(Nat::written(limbs_for(w), |o| {
        o[..x.len()].copy_from_slice(&x);
        not_low(o, w)
    }))
}

/// `BitVec.allOnes w` (`slean_bit_vec_all_ones`).
pub fn all_ones(w: &Nat) -> Option<Nat> {
    not(w, &Nat::small(0))
}

/// `BitVec.msb x` (`slean_bit_vec_msb`).
pub fn msb(w: &Nat, x: &Nat) -> bool {
    w.to_small().is_some_and(|w| w != 0 && x.bit(w - 1))
}

/// `BitVec.toInt x` (`slean_bit_vec_to_int`).
pub fn to_int(w: &Nat, x: &Nat) -> Option<Int> {
    let below_zero = msb(w, x);
    let w = width(w)?;
    let mut v = [0];
    let x = vector(w, x, &mut v)?;
    Some(Int::written(below_zero, x.len(), |o| {
        o.copy_from_slice(&x);
        match below_zero {
            true => neg_low(o, w),
            false => x.len(),
        }
    }))
}

/// `BitVec.ofInt w i` (`slean_bit_vec_of_int`): `i mod 2^w`.
pub fn of_int(w: &Nat, i: &Int) -> Option<Nat> {
    let w = width(w)?;
    let (below_zero, m) = crate::nat::signed_mag(i);
    if w <= 64 {
        let m = word(&m);
        let n = if below_zero { m.wrapping_neg() } else { m };
        return Some(low_word(n, w));
    }
    Some(Nat::written(w / 64 + 1, |o| {
        let n = low_mag_into(&m, w, o);
        if below_zero { neg_low(o, w) } else { n }
    }))
}

/// `BitVec.slt x y` (`slean_bit_vec_slt`).
pub fn slt(w: &Nat, x: &Nat, y: &Nat) -> bool {
    signed_cmp(w, x, y) == Ordering::Less
}

/// `BitVec.sle x y` (`slean_bit_vec_sle`).
pub fn sle(w: &Nat, x: &Nat, y: &Nat) -> bool {
    signed_cmp(w, x, y) != Ordering::Greater
}

/// The order of two numbers of `w` bits whose highest one is a sign: of two with the same one, that of the numbers.
fn signed_cmp(w: &Nat, x: &Nat, y: &Nat) -> Ordering {
    let (mut v, mut u) = ([0], [0]);
    let (p, q) = (number(x, &mut v), number(y, &mut u));
    let fits = |m: &[u64]| w.to_small().is_none_or(|w| bit_length(m) <= w);
    if p.below_zero || q.below_zero || !fits(p.limbs) || !fits(q.limbs) {
        return as_int(w, x).cmp(&as_int(w, y));
    }
    let sign = |m: &[u64]| w.to_small().is_some_and(|w| w != 0 && bit(m, w - 1));
    sign(q.limbs)
        .cmp(&sign(p.limbs))
        .then_with(|| cmp_mag(p.limbs, q.limbs))
}

/// `BitVec.toInt` in Lean's own steps, for a number of more than `w` bits.
#[cold]
fn as_int(w: &Nat, x: &Nat) -> Int {
    let above = crate::nat::shiftl(&Nat::small(1), w);
    match crate::nat::shiftl(x, &Nat::small(1)) < above {
        true => Int::of_nat(x),
        false => Int::of_nat(x).sub(&Int::of_nat(&above)),
    }
}

/// `BitVec.shiftLeft x s` (`slean_bit_vec_shift_left`).
pub fn shift_left(w: &Nat, x: &Nat, s: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let mut v = [0];
    let x = vector(w, x, &mut v)?;
    let Some(s) = s.to_small().filter(|&s| s < w) else {
        return Some(Nat::small(0));
    };
    if w <= 64 {
        return Some(low_word(word(&x) << s, w));
    }
    Some(Nat::written(limbs_for(w) + 1, |o| {
        shl_low_into(&x, s, w, o)
    }))
}

/// `BitVec.sshiftRight x s` (`slean_bit_vec_sshift_right`): the sign comes in from above.
pub fn sshift_right(w: &Nat, x: &Nat, s: &Nat) -> Option<Nat> {
    let below_zero = msb(w, x);
    let w = width(w)?;
    let mut v = [0];
    let x = vector(w, x, &mut v)?;
    let s = s.cut().min(w);
    Some(Nat::written(limbs_for(w), |o| {
        let n = shr_mag_into(&x, s, o);
        if below_zero {
            ones_above(o, w - s, w)
        } else {
            n
        }
    }))
}

/// `BitVec.extractLsb' start len x` (`slean_bit_vec_extract`): the `len` bits from the bit `start` on.
pub fn extract(start: &Nat, len: &Nat, x: &Nat) -> Option<Nat> {
    let len = width(len)?;
    if !is_leans(x) {
        return None;
    }
    let Some(start) = start.to_small().filter(|&s| (s as u64) < x.bits()) else {
        return Some(Nat::small(0));
    };
    let x = mag(x);
    if len <= 64 {
        return Some(match len {
            0 => Nat::small(0),
            _ => Nat::from_u64(bits_at(&x, start, len)),
        });
    }
    let room = (x.len() - start / 64).min(limbs_for(len) + 1);
    Some(Nat::written(room, |o| extract_into(&x, start, len, o)))
}

/// `BitVec.append x y` (`slean_bit_vec_append`) for a `y` of `m` bits: `x·2^m + y`.
pub fn append(m: &Nat, x: &Nat, y: &Nat) -> Option<Nat> {
    if x.bits() == 0 {
        return is_leans(y).then(|| y.clone());
    }
    let m = width(m)?;
    let mut u = [0];
    let y = vector(m, y, &mut u)?;
    if !is_leans(x) {
        return None;
    }
    let x = mag(x);
    Some(Nat::written(shl_room(&x, m), |o| append_into(&x, &y, m, o)))
}

/// `BitVec.signExtend v x` (`slean_bit_vec_sign_extend`).
pub fn sign_extend(w: &Nat, v: &Nat, x: &Nat) -> Option<Nat> {
    if v <= w {
        return of_nat(v, x);
    }
    let below_zero = msb(w, x);
    let (w, v) = (width(w)?, width(v)?);
    if !below_zero {
        return has_bits(w, x).then(|| x.clone());
    }
    let mut word = [0];
    let x = vector(w, x, &mut word)?;
    Some(Nat::written(limbs_for(v), |o| {
        o[..x.len()].copy_from_slice(x);
        ones_above(o, w, v)
    }))
}

/// `BitVec.rotateLeft x n` (`slean_bit_vec_rotate_left`).
pub fn rotate_left(w: &Nat, x: &Nat, n: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let n = remainder(n, w)?;
    rotate(w, x, w - n)
}

/// `BitVec.rotateRight x n` (`slean_bit_vec_rotate_right`).
pub fn rotate_right(w: &Nat, x: &Nat, n: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let n = remainder(n, w)?;
    rotate(w, x, n)
}

/// `n mod w`; none for a rotation of no bits at all, whose answer Lean's own code has.
fn remainder(n: &Nat, w: usize) -> Option<usize> {
    n.to_small()?.checked_rem(w)
}

/// `x` with its lowest `low` bits above the others.
fn rotate(w: usize, x: &Nat, low: usize) -> Option<Nat> {
    let mut v = [0];
    let x = vector(w, x, &mut v)?;
    if w <= 64 {
        let n = word(x);
        let turned = n.unbounded_shr(low as u32) | n.unbounded_shl((w - low) as u32);
        return Some(low_word(turned, w));
    }
    Some(Nat::written(limbs_for(w), |o| rotate_into(x, low, w, o)))
}

/// `BitVec.reverse x` (`slean_bit_vec_reverse`).
pub fn reverse(w: &Nat, x: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let mut v = [0];
    let x = vector(w, x, &mut v)?;
    if x.is_empty() {
        return Some(Nat::small(0));
    }
    Some(Nat::written(limbs_for(w), |o| reverse_into(&x, w, o)))
}

/// `BitVec.clz x` (`slean_bit_vec_clz`): how many of its highest bits are 0.
pub fn clz(w: &Nat, x: &Nat) -> Option<Nat> {
    let w = width(w)?;
    let mut word = [0];
    let x = vector(w, x, &mut word)?;
    Some(Nat::small(w - bit_length(x)))
}

/// `BitVec.ctz x` (`slean_bit_vec_ctz`): how many of its lowest bits are 0.
pub fn ctz(w: &Nat, x: &Nat) -> Option<Nat> {
    let w = width(w)?;
    Some(Nat::small(
        trailing_zeros(vector(w, x, &mut [0])?).unwrap_or(w),
    ))
}

/// `BitVec.cpop x` (`slean_bit_vec_cpop`): how many of its bits are 1.
pub fn cpop(w: &Nat, x: &Nat) -> Option<Nat> {
    let w = width(w)?;
    Some(Nat::small(count_ones(vector(w, x, &mut [0])?)))
}

/// `BitVec.hash x` (`slean_bit_vec_hash`): its limbs mixed from the highest one down.
pub fn hash(w: &Nat, x: &Nat) -> u64 {
    let (below_zero, x) = (x.is_below_zero(), mag(x));
    let Some(w) = w.to_small() else {
        // (Lean's own code comes to the end of the stack there: it calls itself for each 64 bits)
        slean_rt_core::object::internal_panic(b"BitVec.hash: the width is too big");
    };
    hash_bits(&x, w, below_zero)
}

/// `BitVec.adc x y c` (`slean_bit_vec_adc`): whether the sum with `c` goes past `w` bits, and what stays of it.
pub fn adc(w: &Nat, x: &Nat, y: &Nat, c: bool) -> Option<Prod<Boxed<bool>, Nat>> {
    let bits = width(w)?;
    let (mut v, mut u) = ([0], [0]);
    let (a, b) = (vector(bits, x, &mut v)?, vector(bits, y, &mut u)?);
    let mut s = vec![0; a.len().max(b.len()) + 2];
    let n = add_mag_into(&a, &b, &mut s);
    let mut t = vec![0; n + 1];
    let n = add_mag_into(&s[..n], &[u64::from(c)][..usize::from(c)], &mut t);
    let past = slean_base::mag::bit_length(&t[..n]) > bits;
    let n = keep_low(&mut t[..n], bits);
    Some(Prod::new(Boxed::new(past), Nat::from_limbs(&t[..n])))
}

/// `Nat.toDigits base n` (`slean_nat_to_digits`), for the bases 2, 4, 8, 10 and 16. (A `Char` is its number.)
pub fn to_digits(base: &Nat, n: &Nat) -> Option<List<Boxed<u32>>> {
    if n.is_below_zero() {
        return None;
    }
    let n = mag(n);
    let chars: String = match base.to_small()? {
        10 => to_decimal(&n),
        b @ (2 | 4 | 8 | 16) => {
            let digits = digits_by_bits(&n, b.trailing_zeros() as usize);
            digits.into_iter().map(digit).collect()
        }
        _ => return None,
    };
    Some(List::from_vec(
        chars.bytes().map(|c| Boxed::new(c.into())).collect(),
    ))
}

/// `Nat.digitChar` of a number below 16.
fn digit(d: u8) -> char {
    char::from_digit(d.into(), 16).unwrap_or('*')
}

/// `Nat.nextPowerOfTwo n` (`slean_nat_next_power_of_two`).
pub fn next_power_of_two(n: &Nat) -> Option<Nat> {
    if !is_leans(n) {
        return None;
    }
    let x = mag(n);
    match slean_base::mag::log2_exact(&x) {
        Some(_) => Some(n.clone()),
        None => Some(crate::nat::shiftl(
            &Nat::small(1),
            &Nat::small(n.bits() as usize),
        )),
    }
}

/// `Int.shiftLeft i s` (`slean_int_shift_left`): `i·2^s`.
pub fn int_shift_left(i: &Int, s: &Nat) -> Option<Int> {
    let (below_zero, m) = crate::nat::signed_mag(i);
    let s = width(s)?;
    Some(Int::written(below_zero, shl_room(&m, s), |o| {
        shl_mag_into(&m, s, o)
    }))
}

/// `Int.shiftRight i s` (`slean_int_shift_right`): `⌊i / 2^s⌋`.
pub fn int_shift_right(i: &Int, s: &Nat) -> Option<Int> {
    let (below_zero, m) = crate::nat::signed_mag(i);
    let s = width(s)?;
    // (below zero that's away from zero where a bit is lost)
    let up = below_zero && trailing_zeros(&m).is_some_and(|t| t < s);
    Some(Int::written(
        below_zero,
        m.len().saturating_sub(s / 64) + 1,
        |o| {
            let n = shr_mag_into(&m, s, o);
            if up { up_by_one(o, n) } else { n }
        },
    ))
}

/// One more than the number in the lowest `n` limbs of `o`, which has one limb more at least: its length.
pub(crate) fn up_by_one(o: &mut [u64], n: usize) -> usize {
    for (i, x) in o.iter_mut().enumerate() {
        let above;
        (*x, above) = x.overflowing_add(1);
        if !above {
            return n.max(i + 1);
        }
    }
    n
}

/// `Int.not i` (`slean_int_not`): `-i - 1`.
pub fn int_not(i: &Int) -> Int {
    let (below_zero, m) = crate::nat::signed_mag(i);
    match below_zero {
        true => Int::written(false, m.len(), |o| sub_mag_into(&m, &[1], o)),
        false => Int::written(true, m.len() + 1, |o| add_mag_into(&m, &[1], o)),
    }
}

/// `Int.trailingZeros i` (`slean_int_trailing_zeros`), 0 for 0.
pub fn int_trailing_zeros(i: &Int) -> Nat {
    Nat::small(trailing_zeros(&crate::nat::signed_mag(i).1).unwrap_or(0))
}

/// `Int.sign i` (`slean_int_sign`).
pub fn int_sign(i: &Int) -> Int {
    let (below_zero, m) = crate::nat::signed_mag(i);
    Int::from_i64(match (m.is_empty(), below_zero) {
        (true, _) => 0,
        (_, true) => -1,
        (_, false) => 1,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::random::Random;
    use std::fmt::Write as _;

    fn told(n: &Nat) -> String {
        mag(n).iter().map(|d| format!(" {d}")).collect()
    }

    fn told_int(i: &Int) -> String {
        let (below_zero, m) = crate::nat::signed_mag(i);
        let digits: String = m.iter().map(|d| format!(" {d}")).collect();
        format!("{}{digits}", if below_zero { "-" } else { "+" })
    }

    /// A number of `w` bits: a random one, or one with long runs of 0 or 1, or a power of two or one beside it.
    fn number(r: &mut Random, w: usize) -> Nat {
        let mut v: Vec<u64> = (0..limbs_for(w)).map(|_| r.bits()).collect();
        match r.below(6) {
            0 => v.fill(u64::MAX),
            1 => v.fill(0),
            2 => v
                .iter_mut()
                .for_each(|x| *x = if r.chance(1, 2) { 0 } else { u64::MAX }),
            3 => v
                .iter_mut()
                .for_each(|x| *x &= if r.chance(1, 2) { 0 } else { u64::MAX }),
            _ => {}
        }
        if w > 0 && r.chance(1, 4) {
            let i = r.below(w);
            v[i / 64] ^= 1 << (i % 64);
        }
        let n = keep_low(&mut v, w);
        Nat::from_limbs(&v[..n])
    }

    /// spec 010 FR111, spec 006 FR19: each function here gives, limb for limb, what the functions give that `proofs/big-numbers` proves to be Lean's own
    /// definitions, and what these definitions give themselves, compiled by stock Lean: widths of 0 to 700 bits, and numbers of all kinds.
    #[test]
    fn bits_are_the_proved_ones() {
        let mut trace = String::new();
        let mut tell = |op: &str, w: usize, x: String, b: String, r: String| {
            writeln!(trace, "{op},{w}{x},{b},{r}").unwrap();
        };
        let some = |n: Option<Nat>| told(&n.expect("an answer"));
        for case in 0..2500 {
            let r = &mut Random::of_case(5, case);
            let w = match r.below(6) {
                0 => r.below(20),
                1 => 64 * r.below(8),
                2 => 60 + r.below(10),
                3 => 124 + r.below(8),
                _ => r.below(700),
            };
            let width = Nat::small(w);
            let (x, y) = (number(r, w), number(r, w));
            let k = match r.below(4) {
                0 => *r.pick(&[0, 1, w.saturating_sub(1), w, w + 1, 63, 64, 65, 128]),
                _ => r.below(w + 70),
            };
            let count = Nat::small(k);
            let two: [(&str, fn(&Nat, &Nat, &Nat) -> Option<Nat>); 3] =
                [("vec add", add), ("vec sub", sub), ("vec mul", mul)];
            for (op, f) in two {
                tell(op, w, told(&x), told(&y), some(f(&width, &x, &y)));
            }
            let one: [(&str, fn(&Nat, &Nat) -> Option<Nat>); 6] = [
                ("vec neg", neg),
                ("vec not", not),
                ("vec reverse", reverse),
                ("vec clz", clz),
                ("vec ctz", ctz),
                ("vec cpop", cpop),
            ];
            for (op, f) in one {
                tell(op, w, told(&x), String::new(), some(f(&width, &x)));
            }
            let shifts: [(&str, fn(&Nat, &Nat, &Nat) -> Option<Nat>); 4] = [
                ("vec shl", shift_left),
                ("vec sshr", sshift_right),
                ("vec rotl", rotate_left),
                ("vec rotr", rotate_right),
            ];
            for (op, f) in shifts {
                if let Some(n) = f(&width, &x, &count) {
                    tell(op, w, told(&x), k.to_string(), told(&n));
                } else {
                    assert_eq!(w, 0, "{op}");
                }
            }
            tell(
                "vec ones",
                w,
                String::new(),
                String::new(),
                some(all_ones(&width)),
            );
            let long = number(r, w + k);
            tell(
                "vec ofNat",
                w,
                told(&long),
                String::new(),
                some(of_nat(&width, &long)),
            );
            let i = Int::from_parts(r.chance(1, 2), &mag(&long));
            tell(
                "vec ofInt",
                w,
                format!(" {}", told_int(&i)),
                String::new(),
                some(of_int(&width, &i)),
            );
            let int = to_int(&width, &x).expect("an answer");
            tell("vec toInt", w, told(&x), String::new(), told_int(&int));
            tell(
                "vec extract",
                w,
                told(&long),
                k.to_string(),
                some(extract(&count, &width, &long)),
            );
            tell(
                "vec append",
                w,
                told(&long),
                told(&x),
                some(append(&width, &long, &x)),
            );
            tell(
                "vec extend",
                w,
                told(&x),
                k.to_string(),
                some(sign_extend(&width, &count, &x)),
            );
            for (op, f) in [
                ("vec slt", slt as fn(&Nat, &Nat, &Nat) -> bool),
                ("vec sle", sle),
            ] {
                let y = if r.chance(1, 4) { &x } else { &y };
                tell(
                    op,
                    w,
                    told(&x),
                    told(y),
                    format!(" {}", u8::from(f(&width, &x, y))),
                );
            }
            tell(
                "vec msb",
                w,
                told(&x),
                String::new(),
                format!(" {}", u8::from(msb(&width, &x))),
            );
            tell(
                "vec hash",
                w,
                told(&x),
                String::new(),
                format!(" {}", hash(&width, &x)),
            );
            let c = r.chance(1, 2);
            let sum = adc(&width, &x, &y, c).expect("an answer");
            let sum = format!(" {}{}", u8::from(sum.fst().get()), told(sum.snd()));
            tell(
                if c { "vec adc 1" } else { "vec adc 0" },
                w,
                told(&x),
                told(&y),
                sum,
            );
            tell(
                "nat power",
                0,
                told(&long),
                String::new(),
                some(next_power_of_two(&long)),
            );
            let base = *r.pick(&[2usize, 4, 8, 10, 16]);
            let digits = to_digits(&Nat::small(base), &long).expect("an answer");
            let digits = digits
                .iter()
                .map(|c| char::from_u32(c.get()).expect("a character"));
            tell(
                "nat digits",
                base,
                told(&long),
                String::new(),
                digits.collect(),
            );
            let shifts: [(&str, fn(&Int, &Nat) -> Option<Int>); 2] =
                [("int shl", int_shift_left), ("int shr", int_shift_right)];
            for (op, f) in shifts {
                tell(
                    op,
                    k,
                    format!(" {}", told_int(&i)),
                    String::new(),
                    told_int(&f(&i, &count).expect("an answer")),
                );
            }
            tell(
                "int not",
                0,
                format!(" {}", told_int(&i)),
                String::new(),
                told_int(&int_not(&i)),
            );
            tell(
                "int sign",
                0,
                format!(" {}", told_int(&i)),
                String::new(),
                told_int(&int_sign(&i)),
            );
            let twos = Int::from_parts(
                true,
                &mag(&append(&count, &long, &Nat::small(0)).expect("an answer")),
            );
            tell(
                "int zeros",
                0,
                format!(" {}", told_int(&twos)),
                String::new(),
                told(&int_trailing_zeros(&twos)),
            );
        }
        let (theorems, said) = slean_test_env::tied("big-numbers", &trace);
        assert!(theorems.len() >= 60, "{theorems:?}");
        println!("{said}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
    }
}
