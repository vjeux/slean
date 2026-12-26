//! Powers modulo a number (`Nat.powMod`). Lean's are GMP's, which divides at the beginning alone and takes several digits of the
//! exponent at once; so does this, by a way for each kind of modulus:
//!
//! - a word: the rest of a product of two words by the word's reciprocal ([`modulo_word`]);
//! - an odd number: P. Montgomery's ("Modular Multiplication Without Trial Division", 1985), which brings a product back to the
//!   modulus' length by products alone, from its lowest limb up ([`Odd`]);
//! - an even number: by its odd part and by its power of two, and then the one number that is like both ([`modulo_even`]);
//! - from [`LONG`] limbs on: a division for each product ([`Long`]), whose time grows less than Montgomery's.
//!
//! Everything works in room that's taken once. `proofs/PowersModulo.lean` proves that each way gives `b ^ e % m`, whatever the
//! numbers are.

use super::mul::{add_mul, of_one_length, product_into};
use super::{
    add_mag, add_to, bit, bit_length, cmp_mag, div_2by1, divrem_mag, mul_mag, norm, reciprocal,
    rem_limb, shr_mag, sub_from, sum, trim,
};
use core::cmp::Ordering::Less;

/// From this many limbs of the modulus on, each product is divided by it.
const LONG: usize = 400;

/// `b ^ e % m`, for an `m` above 0.
pub fn pow_mod_mag(b: &[u64], e: &[u64], m: &[u64]) -> Vec<u64> {
    let (b, e, m) = (norm(b), norm(e), norm(m));
    let mut r = match *m {
        [m] => vec![modulo_word(b, e, m)],
        _ if e.is_empty() => vec![1],
        _ if m.len() >= LONG => power::<0>(&Long(m), &rest(b, m), e),
        [low, ..] if low % 2 == 0 => modulo_even(b, e, m),
        // (where the compiler knows the length, a power takes down to a half of the time; those of nine limbs are P-521's)
        [_, _] => modulo_odd::<2>(b, e, m),
        [_, _, _] => modulo_odd::<3>(b, e, m),
        [_, _, _, _] => modulo_odd::<4>(b, e, m),
        [_, _, _, _, _] => modulo_odd::<5>(b, e, m),
        [_, _, _, _, _, _] => modulo_odd::<6>(b, e, m),
        [_, _, _, _, _, _, _] => modulo_odd::<7>(b, e, m),
        [_, _, _, _, _, _, _, _] => modulo_odd::<8>(b, e, m),
        [_, _, _, _, _, _, _, _, _] => modulo_odd::<9>(b, e, m),
        _ => modulo_odd::<0>(b, e, m),
    };
    trim(&mut r);
    r
}

/// `a % m`, as long as `m`.
fn rest(a: &[u64], m: &[u64]) -> Vec<u64> {
    let mut r = divrem_mag(a, m).1;
    r.resize(m.len(), 0);
    r
}

/// [`pow_mod_mag`] modulo a word above 0.
fn modulo_word(b: &[u64], e: &[u64], m: u64) -> u64 {
    // (a number `x` is `x·2^s` here, modulo `m·2^s`, whose top bit is set)
    let s = m.leading_zeros();
    let d = m << s;
    let v = reciprocal(d);
    let times = |x: u64, y: u64| {
        let (low, high) = (x >> s).carrying_mul(y, 0);
        div_2by1(high, low, d, v).1
    };
    let (b, one) = (rem_limb(b, m) << s, (1 % m) << s);
    let digits = (0..bit_length(e)).rev();
    digits.fold(one, |r, i| {
        let r = times(r, r);
        if bit(e, i) { times(r, b) } else { r }
    }) >> s
}

/// [`pow_mod_mag`] for an `e` above 0 and an even `m`: from the power `y` modulo its odd part and `z` modulo its power of two,
/// `y + odd·q` for the `q` that makes it `z` there.
fn modulo_even(b: &[u64], e: &[u64], m: &[u64]) -> Vec<u64> {
    let zeros = m.iter().take_while(|&&x| x == 0).count();
    let twos = 64 * zeros + m[zeros].trailing_zeros() as usize;
    let (odd, n) = (shr_mag(m, twos), twos.div_ceil(64));
    let mut x = b[..b.len().min(n)].to_vec();
    x.resize(n, 0);
    let y = pow_mod_mag(b, e, &odd);
    let z = match n {
        1 => power::<1>(&Twos, &x, e),
        _ => power::<0>(&Twos, &x, e),
    };
    let mut q = y[..y.len().min(n)].to_vec();
    q.resize(n, 0);
    sub_from(&mut q, &z);
    take_to_zero(&mut q, &odd);
    q[n - 1] &= u64::MAX >> (64 * n - twos);
    trim(&mut q);
    add_mag(&y, &mul_mag(&odd, &q))
}

/// Puts in the place of `t` what times `m`, an odd number, takes it to 0 modulo `β^n`, for the `n` limbs of `t`: `-t/m`.
fn take_to_zero(t: &mut [u64], m: &[u64]) {
    // of an `x` that is `1/m` in so many digits, `x·(2 - x·m)` is in twice as many; `m` itself is in three
    let inverse = (0..5).fold(m[0], |x, _| {
        x.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(m[0])))
    });
    for i in 0..t.len() {
        let q = t[i].wrapping_mul(inverse.wrapping_neg());
        let end = t.len().min(i + m.len());
        let above = add_mul(&mut t[i..end], &m[..end - i], &[q]);
        if end < t.len() {
            add_to(&mut t[end..], &above);
        }
        t[i] = q;
    }
}

/// Numbers modulo one, of so many limbs, in a form in which they can be multiplied.
trait Modulo {
    /// `r`, in this form, from the product `t` of two that are in it. `t` is twice as long as `r`, and nobody needs it after.
    fn reduce(&self, r: &mut [u64], t: &mut [u64]);
}

/// Modulo a power of `β`: what is below it.
struct Twos;

impl Modulo for Twos {
    fn reduce(&self, r: &mut [u64], t: &mut [u64]) {
        r.copy_from_slice(&t[..r.len()]);
    }
}

/// Modulo any number: the rest of a division.
struct Long<'a>(&'a [u64]);

impl Modulo for Long<'_> {
    fn reduce(&self, r: &mut [u64], t: &mut [u64]) {
        r.copy_from_slice(&rest(norm(t), self.0));
    }
}

/// Modulo an odd number `m` of `n` limbs, a number `x` as any one of `n` limbs that's `x·β^n` modulo `m`. (`N`: that length, or 0 where
/// the compiler doesn't know it.)
struct Odd<'a, const N: usize> {
    m: &'a [u64],
    /// `-1/m`, modulo `β^4`.
    inverse: [u64; 4],
}

impl<const N: usize> Odd<'_, N> {
    #[inline(always)]
    fn m(&self) -> &[u64] {
        if N > 0 { &self.m[..N] } else { self.m }
    }

    /// Adds to `t` what times `m` makes `W` limbs of it 0, those from `i` on, and puts in their place what goes above limb `i + n`.
    #[inline(always)]
    fn clear<const W: usize>(&self, t: &mut [u64], i: usize) {
        let t = &mut t[i..i + self.m().len()];
        let mut q = [0; W];
        for j in 0..W {
            add_mul(&mut q[j..], &self.inverse[..W - j], &[t[j]]);
        }
        let above = add_mul(t, self.m(), &q);
        t[..W].copy_from_slice(&above);
    }
}

impl<const N: usize> Modulo for Odd<'_, N> {
    /// `r = t/β^n` modulo `m`: `t` and a multiple of `m`, without the `n` lowest limbs, which are 0.
    #[inline(always)]
    fn reduce(&self, r: &mut [u64], t: &mut [u64]) {
        let n = self.m().len();
        let t = &mut t[..2 * n];
        let mut i = 0;
        while i + 4 <= n {
            self.clear::<4>(t, i);
            i += 4;
        }
        match n - i {
            1 => self.clear::<1>(t, i),
            2 => self.clear::<2>(t, i),
            3 => self.clear::<3>(t, i),
            _ => {}
        }
        let (above, t) = t.split_at(n);
        // (both together are below `β^n + m`)
        if sum(r, t, above) {
            sub_from(r, self.m());
        }
    }
}

/// [`pow_mod_mag`] for an `e` above 0 and an odd `m` of `N` limbs, or of any length where `N` is 0.
fn modulo_odd<const N: usize>(b: &[u64], e: &[u64], m: &[u64]) -> Vec<u64> {
    let n = m.len();
    let mut inverse = [1, 0, 0, 0];
    take_to_zero(&mut inverse, m);
    let by = Odd::<N> { m, inverse };
    let mut r = power::<N>(&by, &rest(&[&vec![0; n], b].concat(), m), e);
    let mut t = r.clone();
    t.resize(2 * n, 0);
    by.reduce(&mut r, &mut t);
    // (it's `m` at most)
    if cmp_mag(norm(&r), m) != Less {
        sub_from(&mut r, m);
    }
    r
}

/// How many digits of an exponent of so many are taken at once: with one more, the powers that it needs take more time than it
/// saves (GMP's numbers).
fn width(digits: usize) -> usize {
    let more = [7, 25, 81, 241, 673, 1793, 4609, 11521, 28161];
    1 + more.iter().filter(|&&n| digits > n).count()
}

/// `x ^ e`, for an `e` above 0, in the form that `x` is in. `N` is `x`'s length, or 0.
///
/// From the top of `e` on, a digit 0 is a square; from a digit 1 on up to [`width`] digits are taken at once, to the last 1 among them:
/// as many squares, and one product by that odd power of `x`.
#[inline(always)]
fn power<const N: usize>(by: &impl Modulo, x: &[u64], e: &[u64]) -> Vec<u64> {
    let n = if N > 0 { N } else { x.len() };
    let mut t = vec![0; 2 * n];
    let mut i = bit_length(e);
    let width = width(i);
    // `x`, `x^3`, `x^5` and so on
    let mut odd = vec![0; n << (width - 1)];
    odd[..n].copy_from_slice(x);
    if width > 1 {
        let mut two = x.to_vec();
        square::<N>(by, &mut two, 1, &mut t);
        for k in 1..1 << (width - 1) {
            let (before, next) = odd.split_at_mut(k * n);
            next[..n].copy_from_slice(&before[(k - 1) * n..]);
            times::<N>(by, &mut next[..n], &two, &mut t);
        }
    }
    // (none for `x^0`: the first digits aren't 0)
    let mut r: Option<Vec<u64>> = None;
    while i > 0 {
        let (mut digits, mut taken, mut k) = (0, 1, 0);
        let reach = if bit(e, i - 1) { width.min(i) } else { 1 };
        for j in 1..=reach {
            digits = 2 * digits + usize::from(bit(e, i - j));
            if digits % 2 == 1 {
                (taken, k) = (j, digits);
            }
        }
        i -= taken;
        let factor = &odd[k / 2 * n..][..n];
        match &mut r {
            None => r = Some(factor.to_vec()),
            Some(r) => {
                square::<N>(by, r, taken, &mut t);
                if k > 0 {
                    times::<N>(by, r, factor, &mut t);
                }
            }
        }
    }
    r.unwrap_or_default()
}

/// `r = r^(2^n)`.
fn square<const N: usize>(by: &impl Modulo, r: &mut [u64], n: usize, t: &mut [u64]) {
    let r = if N > 0 { &mut r[..N] } else { r };
    let t = &mut t[..2 * r.len()];
    for _ in 0..n {
        product::<N>(t, r, r);
        by.reduce(r, t);
    }
}

/// `r = r·a`.
fn times<const N: usize>(by: &impl Modulo, r: &mut [u64], a: &[u64], t: &mut [u64]) {
    let r = if N > 0 { &mut r[..N] } else { r };
    let (a, t) = (&a[..r.len()], &mut t[..2 * r.len()]);
    product::<N>(t, r, a);
    by.reduce(r, t);
}

#[inline(always)]
fn product<const N: usize>(t: &mut [u64], a: &[u64], b: &[u64]) {
    match N > 0 {
        true => of_one_length(t, a, b),
        false => product_into(t, a, b),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mag::{shl_mag, sub_mag};
    use crate::random::Random;

    /// `b ^ e % m` as it's defined: a digit of `e` after the other, a product and its rest for each.
    fn by_definition(b: &[u64], e: &[u64], m: &[u64]) -> Vec<u64> {
        let rest = |x: &[u64]| divrem_mag(norm(x), m).1;
        let b = rest(b);
        (0..bit_length(e)).rev().fold(rest(&[1]), |r, i| {
            let r = rest(&mul_mag(&r, &r));
            if bit(e, i) { rest(&mul_mag(&r, &b)) } else { r }
        })
    }

    /// `n` limbs: random, ones, or with long runs of zeros and ones.
    fn some_mag(rng: &mut Random, n: usize) -> Vec<u64> {
        let kind = rng.below(3);
        let limb = |rng: &mut Random| match (kind, rng.below(4)) {
            (0, _) | (2, 0) => rng.bits(),
            (2, 1) => 0,
            _ => u64::MAX,
        };
        (0..n).map(|_| limb(rng)).collect()
    }

    /// The moduli of `n` limbs, one of each kind: any odd one and an even one, one with a long power of two in it, a power of
    /// two and its neighbours.
    fn moduli(rng: &mut Random, n: usize) -> Vec<Vec<u64>> {
        let mut odd = some_mag(rng, n);
        odd[0] |= 1;
        odd[n - 1] |= 1 << rng.below(64);
        let (mut even, mut long) = (odd.clone(), odd.clone());
        even[0] &= !1;
        let zeros = rng.below(64 * n);
        long[..zeros / 64].fill(0);
        long[zeros / 64] &= u64::MAX << (zeros % 64);
        long[n - 1] |= 1 << 63;
        let two = shl_mag(&[1], 64 * n - 1 - rng.below(64));
        let less = sub_mag(&two, &[1]);
        [odd, even, long, add_mag(&two, &[1]), less, two].into()
    }

    /// spec 010 FR2, spec 006 FR19: a power modulo a number is what its definition gives, by each way that there is: for moduli of every
    /// length with a way of its own, at the lengths where another way begins and where products take another one, odd ones and even ones; and
    /// for exponents on both sides of each length from which on one digit more is taken at once.
    #[test]
    fn powers_modulo_are_by_definition() {
        let mut rng = Random::new(0x082e_fa98_ec4e_6c89);
        let mut lengths: Vec<usize> = (1..=17).collect();
        lengths.extend([27, 28, 29, 55, 56, 57, 109, 110, LONG - 1, LONG, LONG + 1]);
        for n in lengths {
            for m in moduli(&mut rng, n) {
                let m = norm(&m);
                if m.is_empty() {
                    continue;
                }
                for digits in [0, 1, 2, 7, 8, 25, 26, 81, 82, 241, 242, 673, 674] {
                    if digits > 26 && n > 17 {
                        break;
                    }
                    let e = shr_mag(&some_mag(&mut rng, 11), 11 * 64 - digits);
                    let length = 1 + rng.below(2 * n);
                    let b = some_mag(&mut rng, length);
                    let (got, right) = (pow_mod_mag(&b, &e, m), by_definition(&b, &e, m));
                    assert!(got == right, "{b:x?} ^ {e:x?} % {m:x?}");
                }
            }
        }
    }

    /// spec 010 FR2: P. de Fermat's theorem for primes that have a way of their own each, whose powers are known: P-256's, P-384's and P-521's of
    /// the elliptic curves, 2^127 - 1 and 2^2203 - 1; and 1, 0 and the modulus itself to any power.
    #[test]
    fn powers_modulo_primes() {
        let two = |k: usize| shl_mag(&[1], k);
        let less = |a: &[u64], b: &[u64]| sub_mag(a, b);
        let p256 = add_mag(
            &less(&two(256), &two(224)),
            &less(&add_mag(&two(192), &two(96)), &[1]),
        );
        let p384 = less(
            &less(&two(384), &two(128)),
            &less(&less(&two(96), &two(32)), &[1]),
        );
        let p384 = less(&p384, &[2]);
        for p in [
            less(&two(127), &[1]),
            p256,
            p384,
            less(&two(521), &[1]),
            less(&two(2203), &[1]),
        ] {
            let e = less(&p, &[1]);
            for b in [vec![2], vec![3], vec![u64::MAX, 7], less(&p, &[2])] {
                assert_eq!(pow_mod_mag(&b, &e, &p), [1], "{b:x?} modulo {p:x?}");
                assert_eq!(pow_mod_mag(&b, &p, &p), b);
            }
            assert_eq!(pow_mod_mag(&[1], &e, &p), [1]);
            assert_eq!(pow_mod_mag(&[], &e, &p), []);
            assert_eq!(pow_mod_mag(&p, &e, &p), []);
            assert_eq!(pow_mod_mag(&p, &[], &p), [1]);
        }
        assert_eq!(pow_mod_mag(&[5], &[], &[1]), []);
    }
}
