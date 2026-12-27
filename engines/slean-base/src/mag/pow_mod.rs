//! Powers modulo a number (`Nat.powMod`). Lean's are GMP's, which divides at the beginning alone and takes several digits of the
//! exponent at once; so does this, by a way for each kind of modulus:
//!
//! - a word: the rest of a product of two words by the word's reciprocal ([`modulo_word`]);
//! - an odd number: P. Montgomery's ("Modular Multiplication Without Trial Division", 1985), which brings a product back to the
//!   modulus' length by products alone, from its lowest limb up ([`Odd`]); from [`BY_HALVES`] limbs on by two products, the lower half of one
//!   and the other modulo `β^w − 1`, `w` being `n` or one more ([`ByHalves`], "Modern Computer Arithmetic", 2.4.2).
//! - a power of two: what's below it of each product, and nothing where the number's own twos are enough ([`modulo_two`]);
//! - another even number: by its odd part and by its power of two, and then the one number that is like both ([`modulo_even`]);
//! - any other number where the exponent is 1, 2 or 3: by divisions ([`Plain`]).
//!
//! Everything works in room on the stack, or taken once for a long modulus; the only number made is the result. `proofs/PowersModulo.lean` proves that
//! each way gives `b ^ e % m`, whatever the numbers are.

use super::div::{from_below, in_room, rem_mag_into};
use super::mul::{add_mul, of_one_length, product_into};
use super::{
    add_mag_into, add_to, bit, bit_length, cmp_mag, count_ones, div_2by1, log2_exact, mul_mag_into,
    norm, reciprocal, rem_limb, shr_mag_into, sub_from, sum,
};
use super::{fft, halves};
use core::cell::RefCell;
use core::cmp::Ordering::Less;

/// From this many limbs of an odd modulus on, a product is brought back by halves.
const BY_HALVES: usize = 96;

/// An exponent of up to this many digits, 1, 2 or 3, takes [`Plain`]: so few products pay for neither Montgomery's form nor an even modulus' odd part.
const FEW_DIGITS: usize = 2;

/// An exponent with up to this many digits 1 is asked which odd powers of the number it takes, before these are found: 65537 takes the first alone. One
/// with more takes nearly all of them, and asking it takes a fifth of the time of a power modulo two limbs.
const FEW_ONES: usize = 6;

/// `b ^ e % m`, for an `m` above 0.
pub fn pow_mod_mag(b: &[u64], e: &[u64], m: &[u64]) -> Vec<u64> {
    let mut r = vec![0; m.len()];
    let k = pow_mod_into(b, e, m, &mut r);
    r.truncate(k);
    r
}

/// `r = b ^ e % m`, for an `m` above 0 and an `r` at least as long as `m`, all 0: the result's length.
pub fn pow_mod_into(b: &[u64], e: &[u64], m: &[u64], r: &mut [u64]) -> usize {
    let m = norm(m);
    let r = &mut r[..m.len()];
    ways(norm(b), norm(e), m, r);
    norm(r).len()
}

/// [`pow_mod_into`] into an `r` as long as `m` and all 0, for numbers without zeros above.
fn ways(b: &[u64], e: &[u64], m: &[u64], r: &mut [u64]) {
    match *m {
        [m] => r[0] = modulo_word(b, e, m),
        _ if e.is_empty() => r[0] = 1,
        _ if log2_exact(m).is_some() => modulo_two(b, e, m, r),
        _ if bit_length(e) <= FEW_DIGITS => modulo_plain(b, e, m, r),
        [low, ..] if low % 2 == 0 => modulo_even(b, e, m, r),
        // (where the compiler knows the length, a power takes down to a half of the time; those of nine limbs are P-521's)
        [_, _] => modulo_odd::<2>(b, e, m, r),
        [_, _, _] => modulo_odd::<3>(b, e, m, r),
        [_, _, _, _] => modulo_odd::<4>(b, e, m, r),
        [_, _, _, _, _] => modulo_odd::<5>(b, e, m, r),
        [_, _, _, _, _, _] => modulo_odd::<6>(b, e, m, r),
        [_, _, _, _, _, _, _] => modulo_odd::<7>(b, e, m, r),
        [_, _, _, _, _, _, _, _] => modulo_odd::<8>(b, e, m, r),
        [_, _, _, _, _, _, _, _, _] => modulo_odd::<9>(b, e, m, r),
        [_, _, _, _, _, _, _, _, _, _] => modulo_odd::<10>(b, e, m, r),
        [_, _, _, _, _, _, _, _, _, _, _] => modulo_odd::<11>(b, e, m, r),
        [_, _, _, _, _, _, _, _, _, _, _, _] => modulo_odd::<12>(b, e, m, r),
        _ => modulo_odd::<0>(b, e, m, r),
    }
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

/// [`ways`] for an `e` above 0 and an even `m` that's no power of two: from the power `y` modulo its odd part and the one modulo its power of two,
/// `y + odd·q` for the `q` that makes it that one there.
fn modulo_even(b: &[u64], e: &[u64], m: &[u64], r: &mut [u64]) {
    let zeros = m.iter().take_while(|&&x| x == 0).count();
    let twos = 64 * zeros + m[zeros].trailing_zeros() as usize;
    let n = twos.div_ceil(64);
    // `odd` and `y`, `q`, and `odd·q`
    in_room(3 * m.len() + 2 * n, |room| {
        let (odd, room) = room.split_at_mut(m.len());
        let k = shr_mag_into(m, twos, odd);
        let (odd, (y, room)) = (&odd[..k], room.split_at_mut(k));
        let (q, p) = room.split_at_mut(n);
        ways(b, e, odd, y);
        modulo_twos(b, e, q);
        sub_from(q, &y[..y.len().min(n)]);
        from_below(q, odd);
        q[n - 1] &= u64::MAX >> (64 * n - twos);
        let k = mul_mag_into(odd, norm(q), p);
        add_mag_into(y, &p[..k], r);
    });
}

/// [`ways`] for an `e` above 0 and an `m` that's a power of two: what's below it of the power modulo the next power of `β`.
fn modulo_two(b: &[u64], e: &[u64], m: &[u64], r: &mut [u64]) {
    let twos = bit_length(m) - 1;
    let n = twos.div_ceil(64);
    modulo_twos(b, e, &mut r[..n]);
    r[n - 1] &= u64::MAX >> (64 * n - twos);
}

/// `r = b ^ e` modulo `β^n`, for the `n` limbs of `r`, which are all 0, and an `e` above 0.
fn modulo_twos(b: &[u64], e: &[u64], r: &mut [u64]) {
    let n = r.len();
    let b = &b[..b.len().min(n)];
    let low = b.first().copied().unwrap_or(0);
    // (`b^e` has `e` times the twos of `b`: none is left below `β^n` from `64·n` on)
    let twos = u64::from(low.trailing_zeros());
    if twos > 0 && (e.len() > 1 || e[0].saturating_mul(twos) >= 64 * n as u64) {
        return;
    }
    match n {
        1 => r[0] = words(low, e),
        _ => in_room(n, |x| {
            x[..b.len()].copy_from_slice(b);
            power::<0>(&Twos, x, e, r);
        }),
    }
}

/// `x ^ e` modulo `β`, a digit of `e` after the other: as [`modulo_word`] modulo `β`, where a product's lower half is what's left.
fn words(x: u64, e: &[u64]) -> u64 {
    let digits = (0..bit_length(e)).rev();
    digits.fold(1, |r, i| {
        let r = r.wrapping_mul(r);
        if bit(e, i) { r.wrapping_mul(x) } else { r }
    })
}

/// [`ways`] for an `e` of at most [`FEW_DIGITS`] digits, by [`Plain`].
fn modulo_plain(b: &[u64], e: &[u64], m: &[u64], r: &mut [u64]) {
    in_room(m.len(), |x| {
        rem_mag_into(b, m, x);
        power::<0>(&Plain(m), x, e, r);
    });
}

/// Numbers modulo one, of so many limbs, in a form in which they can be multiplied.
trait Modulo {
    /// `r`, in this form, from the product `t` of two that are in it. `t` is twice as long as `r`, and nobody needs it after.
    fn reduce(&self, r: &mut [u64], t: &mut [u64]);
}

/// Modulo any number `m` of two limbs or more: a number as itself, below `m`, and a product's remainder by a division.
struct Plain<'a>(&'a [u64]);

impl Modulo for Plain<'_> {
    fn reduce(&self, r: &mut [u64], t: &mut [u64]) {
        r.fill(0);
        rem_mag_into(norm(t), self.0, r);
    }
}

/// Modulo a power of `β`: what is below it.
struct Twos;

impl Modulo for Twos {
    fn reduce(&self, r: &mut [u64], t: &mut [u64]) {
        r.copy_from_slice(&t[..r.len()]);
    }
}

/// Modulo an odd number `m` of `n` limbs, a number `x` as any one of `n` limbs that's `x·β^n` modulo `m`. (`N`: that length, or 0 where
/// the compiler doesn't know it.)
struct Odd<'a, const N: usize> {
    m: &'a [u64],
    /// `-1/m`, modulo `β^4`.
    inverse: [u64; 4],
}

/// Modulo an odd number `m` of [`BY_HALVES`] limbs or more, a number `x` as [`Odd`] has it, each product brought back by halves.
struct ByHalves<'a> {
    m: &'a [u64],
    /// `-1/m`, modulo `β^n`.
    whole: Vec<u64>,
    /// The room that each reduction takes, as [`ByHalves::room`] says.
    room: RefCell<Vec<u64>>,
}

impl ByHalves<'_> {
    /// For the `n` limbs of `m`: `q`, the product modulo `β^w − 1` for [`wide`] `w` with what that takes, and the higher half of `q·m`.
    fn room(n: usize) -> usize {
        let w = wide(n);
        2 * n + w + fft::wrapped_room(w, true)
    }
}

/// The length `w` of the product modulo `β^w − 1` that the reduction by halves takes for `n` limbs: `n` itself where it's even, and one more where it
/// isn't, as such a product halves only an even length. What's above `β^n` of the product comes back below then.
fn wide(n: usize) -> usize {
    n + n % 2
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

impl Modulo for ByHalves<'_> {
    /// [`Odd`]'s reduction by halves: `q = t·(−1/m)` modulo `β^n` by the lower half of that product, and then the higher half of `q·m` from that product
    /// modulo `β^w − 1` ([`wide`]), as the lower half is `β^n` less the lower half of `t`, or 0 where that is 0. `r` is `t`'s higher half and that, and
    /// one more where the lower half of `t` isn't 0.
    fn reduce(&self, r: &mut [u64], t: &mut [u64]) {
        let n = self.m.len();
        let w = wide(n);
        let (r, t) = (&mut r[..n], &t[..2 * n]);
        let (low, high) = t.split_at(n);
        let mut room = self.room.borrow_mut();
        let (q, x) = room.split_at_mut(n);
        let (p, x) = x.split_at_mut(w);
        let (h, room) = x.split_at_mut(n);
        halves::mul_low_into(q, low, &self.whole);
        fft::wrapped(p, q, Some(self.m), room);
        // `p − (β^n − low)` modulo `β^w − 1`, where `β^n` is `β^(n mod w)`: the higher half of `q·m`, whose `w − n` lowest limbs are above the others.
        // (`low` first and `β^n` then: so it never comes out as all ones, which would be 0 too.)
        let above = low.iter().any(|&x| x != 0);
        if above {
            if add_to(p, low) {
                add_to(p, &[1]);
            }
            if sub_from(&mut p[n % w..], &[1]) {
                sub_from(p, &[1]);
            }
        }
        let (below, rest) = p.split_at(n - (w - n));
        h[..w - n].copy_from_slice(&rest[w - n..]);
        h[w - n..].copy_from_slice(below);
        // (both together and the one are below `β^n + m`)
        let mut carry = sum(r, high, h);
        if above {
            carry |= add_to(r, &[1]);
        }
        if carry {
            sub_from(r, self.m);
        }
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
fn modulo_odd<const N: usize>(b: &[u64], e: &[u64], m: &[u64], r: &mut [u64]) {
    let n = m.len();
    if N == 0 && n >= BY_HALVES {
        let mut whole = vec![u64::MAX; n];
        from_below(&mut whole, m);
        let room = RefCell::new(vec![0; ByHalves::room(n)]);
        return montgomery::<N>(&ByHalves { m, whole, room }, b, e, m, r);
    }
    let mut inverse = [u64::MAX; 4];
    from_below(&mut inverse, m);
    montgomery::<N>(&Odd::<N> { m, inverse }, b, e, m, r)
}

/// [`modulo_odd`] in Montgomery's form `by`: `b` into it, its power, and back.
#[inline(always)]
fn montgomery<const N: usize>(by: &impl Modulo, b: &[u64], e: &[u64], m: &[u64], r: &mut [u64]) {
    let n = m.len();
    in_room(4 * n + b.len(), |room| {
        let (x, room) = room.split_at_mut(n);
        let (u, t) = room.split_at_mut(n + b.len());
        // `b·β^n % m`: `b` above `n` limbs 0
        u[n..].copy_from_slice(b);
        rem_mag_into(u, m, x);
        power::<N>(by, x, e, r);
        // `r/β^n`: from `r` above `n` limbs 0
        t[..n].copy_from_slice(r);
        by.reduce(r, t);
    });
    // (it's `m` at most)
    if cmp_mag(norm(r), m) != Less {
        sub_from(r, m);
    }
}

/// How many digits of an exponent of so many are taken at once: with one more, the powers that it needs take more time than it
/// saves (GMP's numbers).
fn width(digits: usize) -> usize {
    let more = [7, 25, 81, 241, 673, 1793, 4609, 11521, 28161];
    1 + more.iter().filter(|&&n| digits > n).count()
}

/// How many digits of `e` below its `i`-th a round of [`power`] takes, and what they are: a digit 0 alone, or from a 1 on up to `width`
/// digits, to the last 1 among them.
#[inline(always)]
fn next(e: &[u64], i: usize, width: usize) -> (usize, usize) {
    let (mut digits, mut taken, mut k) = (0, 1, 0);
    let reach = if bit(e, i - 1) { width.min(i) } else { 1 };
    for j in 1..=reach {
        digits = 2 * digits + usize::from(bit(e, i - j));
        if digits % 2 == 1 {
            (taken, k) = (j, digits);
        }
    }
    (taken, k)
}

/// `r = x ^ e`, for an `e` above 0, in the form that `x` is in. `N` is `x`'s length, or 0.
///
/// From the top of `e` on, a digit 0 is a square; from a digit 1 on up to [`width`] digits are taken at once, to the last 1 among them:
/// as many squares, and one product by that odd power of `x`. Of the odd powers only those up to the largest that a round takes are found where `e` has few
/// digits 1 ([`FEW_ONES`]), and else all that have room in as many digits.
#[inline(always)]
fn power<const N: usize>(by: &impl Modulo, x: &[u64], e: &[u64], r: &mut [u64]) {
    let n = if N > 0 { N } else { x.len() };
    let i = bit_length(e);
    let width = width(i);
    let most = match count_ones(e) <= FEW_ONES {
        true => {
            let (mut most, mut j) = (0, i);
            while j > 0 {
                let (taken, k) = next(e, j, width);
                (most, j) = (most.max(k / 2), j - taken);
            }
            most
        }
        false => (1 << (width - 1)) - 1,
    };
    in_room(n * (most + 4), |room| {
        power_in::<N>(by, x, e, r, room, i, width, most)
    })
}

/// [`power`] in `room`: for a product, `x`, `x^3`, `x^5` and so on to the `most`-th, and `x^2`.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn power_in<const N: usize>(
    by: &impl Modulo,
    x: &[u64],
    e: &[u64],
    r: &mut [u64],
    room: &mut [u64],
    mut i: usize,
    width: usize,
    most: usize,
) {
    let n = if N > 0 { N } else { x.len() };
    let (t, room) = room.split_at_mut(2 * n);
    let (two, odd) = room.split_at_mut(n);
    odd[..n].copy_from_slice(x);
    if most > 0 {
        two.copy_from_slice(x);
        square::<N>(by, two, 1, t);
        for k in 1..=most {
            let (before, next) = odd.split_at_mut(k * n);
            next[..n].copy_from_slice(&before[(k - 1) * n..]);
            times::<N>(by, &mut next[..n], two, t);
        }
    }
    // (none for `x^0`: the first digits aren't 0)
    let mut started = false;
    while i > 0 {
        let (taken, k) = next(e, i, width);
        i -= taken;
        let factor = &odd[k / 2 * n..][..n];
        if !started {
            r[..n].copy_from_slice(factor);
            started = true;
        } else {
            square::<N>(by, r, taken, t);
            if k > 0 {
                times::<N>(by, r, factor, t);
            }
        }
    }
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
    use crate::mag::{add_mag, divrem_mag, mul_mag, shl_mag, shr_mag, sub_mag};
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
    /// spec 010 FR2: a power that's a multiple of an odd modulus is 0, though the number itself isn't one: from Montgomery's form the modulus itself comes
    /// back then, and is taken off.
    #[test]
    fn a_power_that_is_a_multiple_of_an_odd_modulus_is_zero() {
        let three = |k: usize| (0..k).fold(vec![1], |p, _| mul_mag(&p, &[3]));
        for k in [60, 90, 200, 400, 1000, 4000, 8000] {
            let m = three(k);
            for (j, e) in [
                (k - 1, 5),
                (k / 2 + 1, 5),
                (k / 17 + 1, 17),
                (k / 3 + 1, 65537),
            ] {
                assert_eq!(
                    pow_mod_mag(&three(j), &[e], &m),
                    [0; 0],
                    "3^{j} ^ {e} % 3^{k}"
                );
            }
            // (and one digit less of the exponent isn't enough)
            let (b, e) = (three(k / 5), 4);
            assert_eq!(
                pow_mod_mag(&b, &[e], &m),
                by_definition(&b, &[e], &m),
                "{k}"
            );
        }
    }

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

    /// spec 010 FR2: Montgomery's reduction by halves gives what the one from the lowest limb up gives, which takes the same multiple of `m`: for
    /// products whose lower half is 0, where the higher half of `q·m` is 0 and its residue all ones, of all ones, and of any limbs; odd lengths and
    /// even ones, short ones, and some where the product modulo `β^n − 1` is taken by halves too.
    #[test]
    fn reductions_by_halves() {
        let mut rng = Random::new(0x2b99_2ddf_a232_49d6);
        for n in [BY_HALVES, BY_HALVES + 1, 101, 320, 641] {
            for mut m in moduli(&mut rng, n) {
                m.resize(n, 0);
                m[0] |= 1;
                m[n - 1] |= 1;
                let mut inverse = [u64::MAX; 4];
                from_below(&mut inverse, &m);
                let mut whole = vec![u64::MAX; n];
                from_below(&mut whole, &m);
                let room = RefCell::new(vec![0; ByHalves::room(n)]);
                let (halves, rows) = (ByHalves { m: &m, whole, room }, Odd::<0> { m: &m, inverse });
                let high = some_mag(&mut rng, n);
                let beside = [sub_mag(&shl_mag(&[1], 64 * n), &m), vec![0; n].into()];
                let mut ts: Vec<Vec<u64>> = beside
                    .iter()
                    .map(|low| [&low[..], &high[..]].concat())
                    .collect();
                ts.extend([
                    vec![u64::MAX; 2 * n],
                    vec![0; 2 * n],
                    some_mag(&mut rng, 2 * n),
                ]);
                for t in ts {
                    let mut t = t.clone();
                    t.resize(2 * n, 0);
                    let (mut a, mut b) = (vec![0; n], vec![0; n]);
                    halves.reduce(&mut a, &mut t.clone());
                    rows.reduce(&mut b, &mut t.clone());
                    assert!(a == b, "{n} limbs");
                }
            }
        }
    }

    /// spec 010 FR2, spec 006 FR19: a power modulo a number is what its definition gives, by each way that there is: for moduli of every
    /// length with a way of its own, at the lengths where another way begins and where products take another one, odd ones and even ones; and
    /// for exponents on both sides of each length from which on one digit more is taken at once.
    #[test]
    fn powers_modulo_are_by_definition() {
        let mut rng = Random::new(0x082e_fa98_ec4e_6c89);
        let mut lengths: Vec<usize> = (1..=17).collect();
        lengths.extend([
            27,
            28,
            29,
            55,
            56,
            57,
            BY_HALVES - 1,
            BY_HALVES,
            BY_HALVES + 1,
            109,
            110,
            399,
            400,
            641,
        ]);
        for n in lengths {
            for m in moduli(&mut rng, n) {
                let m = norm(&m);
                if m.is_empty() {
                    continue;
                }
                // (and exponents of a few digits 1, whose powers take no odd ones but `b` itself: 65537 among them)
                let sparse = [
                    vec![3],
                    vec![65537],
                    vec![1 << 63],
                    vec![1, 1],
                    vec![1, 0, 1 << 40],
                ];
                for (i, digits) in [0, 1, 2, 3, 4, 7, 8, 25, 26, 81, 82, 241, 242, 673, 674]
                    .into_iter()
                    .enumerate()
                {
                    if digits > 26 && n > 17 {
                        break;
                    }
                    let e = match sparse.get(i) {
                        Some(e) if rng.below(2) == 0 => e.clone(),
                        _ => shr_mag(&some_mag(&mut rng, 11), 11 * 64 - digits),
                    };
                    let length = 1 + rng.below(2 * n);
                    let b = some_mag(&mut rng, length);
                    // (one of three with twos of its own, up to some more than a limb of them, about as many as make the power 0 below `β^n` among them)
                    let twos = match rng.below(6) {
                        0 => rng.below(70),
                        1 => (64 * n).div_ceil(digits.max(1)) + rng.below(3),
                        _ => 0,
                    };
                    let b = shl_mag(&b, twos);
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
