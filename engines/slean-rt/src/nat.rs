//! Big natural numbers: the out-of-line `Nat` entries of Lean's runtime, which `lean.h`'s inline
//! functions call when an argument is a big number or a result overflows. Ported from
//! `src/runtime/object.cpp` and `src/runtime/mpz.cpp` of Lean v4.36.0 (Copyright Microsoft
//! Corporation, Apache 2.0), as slean-rt had them (engines/slean-rt/src/nat.rs), over lean-obj's
//! `Nat` limbs. Results are Lean's for every input, small or big, and so is which result is a
//! new object: `big_mod` of a smaller big number builds a new one, as `mpz_to_nat` does.

use crate::bits::up_by_one;
use crate::string::slice_bytes;
use lean_obj::{Int, LString, Nat, Value};
use lean_types::OptionApi as _;
use lean_types::init::data::string::defs::Slice;
use slean_base::mag::{
    add_mag_into, and_mag_into, apart, bit_length, cmp_mag, div_mag_into, div_room,
    divrem_mag_into, exact_mag_into, gcd_limb, gcd_mag_into, gcd_room, gcd_wide, in_room,
    log2_exact, low_mag_into, mul_mag_into, or_mag_into, pow_mag_into, pow_mod_into, pow_room,
    rem_mag_into, shl_mag_into, shl_room, shr_mag_into, sqrt_mag_into, sub_mag, sub_mag_into,
    sub_to, to_decimal, try_sub_mag_into, wide_mag, xor_mag_into,
};
use slean_base::number::{Integer, Natural};
use slean_rt_core::nat::mpz_len;
use std::borrow::Cow;
use std::cmp::Ordering;

/// The magnitude of a number: a big number's limbs, borrowed, or a boxed number's (none for 0,
/// else one), held inline so that a boxed operand allocates nothing.
pub(crate) enum Mag<'a> {
    Limbs(&'a [u64]),
    Word([u64; 1]),
    Zero,
}

impl Mag<'_> {
    fn of_word(n: u64) -> Mag<'static> {
        match n {
            0 => Mag::Zero,
            n => Mag::Word([n]),
        }
    }
}

impl std::ops::Deref for Mag<'_> {
    type Target = [u64];
    #[inline(always)]
    fn deref(&self) -> &[u64] {
        match self {
            Mag::Limbs(l) => l,
            Mag::Word(n) => n,
            Mag::Zero => &[],
        }
    }
}

/// A number as the functions here ask for it: its limbs, whether it's below zero (spec 010 FR87), and whether it's boxed.
#[derive(Clone, Copy)]
pub(crate) struct Number<'a> {
    pub(crate) limbs: &'a [u64],
    pub(crate) below_zero: bool,
    pub(crate) boxed: bool,
}

impl Number<'_> {
    /// Whether it's a number as Lean makes them: boxed below 2^63, and an object from there on. `unsafe` code can make others (spec 010 FR87): one below
    /// zero, and an object around a small number, which isn't equal to that one.
    #[inline(always)]
    pub(crate) fn is_leans(&self) -> bool {
        self.boxed
            || !self.below_zero
                && (self.limbs.len() > 1 || self.limbs.first().is_some_and(|&x| x >> 63 == 1))
    }
}

/// [`Number`] of `n`; a boxed one's limb is put into `word`.
#[inline(always)]
pub(crate) fn number<'a>(n: &'a Nat, word: &'a mut [u64; 1]) -> Number<'a> {
    match n.parts() {
        Some((below_zero, limbs)) => Number {
            limbs,
            below_zero,
            boxed: false,
        },
        None => Number {
            limbs: in_word(n.low_u64(), word),
            below_zero: false,
            boxed: true,
        },
    }
}

/// The limbs of the number `n`, in `word`.
#[inline(always)]
fn in_word(n: u64, word: &mut [u64; 1]) -> &[u64] {
    word[0] = n;
    &word[..usize::from(n != 0)]
}

/// The magnitude of `n`: its limbs, without leading zeros for a boxed number.
#[inline(always)]
pub(crate) fn mag(n: &Nat) -> Mag<'_> {
    match (n.limbs(), n.to_small()) {
        (Some(l), _) => Mag::Limbs(l),
        (None, n) => Mag::of_word(n.unwrap_or(0) as u64),
    }
}

fn digits(n: u128) -> [u64; 2] {
    [n as u64, (n >> 64) as u64]
}

/// [`wide_mag`] of a number that isn't below zero, a boxed one's without limbs in memory.
#[inline(always)]
fn wide_nat(n: &Nat) -> Option<u128> {
    match n.parts() {
        None => Some(n.low_u64().into()),
        Some((false, m)) => wide_mag(m),
        Some((true, _)) => None,
    }
}

/// The number `n`, [`digits`] of it where it doesn't fit a word.
#[inline(always)]
fn of_wide_nat(n: u128) -> Nat {
    match u64::try_from(n) {
        Ok(n) => Nat::from_u64(n),
        Err(_) => of(&digits(n)),
    }
}

/// What `f` makes of `x` and `y` in 128 bits ([`wide_nat`], [`wide_mag`]), where they have room there and it has an answer; of two that fit in words, what
/// `word` makes of them, which is the same operation.
#[inline(always)]
fn in_wide_nat(
    x: Option<u128>,
    y: Option<u128>,
    word: impl FnOnce(u64, u64) -> Option<u64>,
    f: impl FnOnce(u128, u128) -> Option<u128>,
) -> Option<Nat> {
    let (x, y) = (x?, y?);
    match (x | y) >> 64 {
        0 => word(x as u64, y as u64).map(Nat::from_u64),
        _ => f(x, y).map(of_wide_nat),
    }
}

/// Whether `n` is boxed (a scalar), not a big number object.
fn boxed(n: &Nat) -> bool {
    n.limbs().is_none()
}

/// Whether `n` is a number as Lean makes them ([`Number::is_leans`]).
pub(crate) fn is_leans(n: &Nat) -> bool {
    number(n, &mut [0]).is_leans()
}

fn of(m: &[u64]) -> Nat {
    Nat::from_limbs(m)
}

/// spec 010 FR87: `n` with its sign. (`unsafe` code can cast an `Int` to `Nat`, or `@[extern]` name a function that gives one.)
fn signed(n: &Nat) -> Integer {
    Integer::new(n.is_below_zero(), Natural::from(n))
}

/// spec 010 FR87: what `f` makes of two numbers of which one is below zero, by their signs, as GMP does in Lean's runtime.
/// `None` for two that aren't, which each function below computes by their digits.
#[inline(always)]
fn by_signs(a: &Nat, b: &Nat, f: impl FnOnce(&Integer, &Integer) -> Integer) -> Option<Nat> {
    let below = a.is_below_zero() || b.is_below_zero();
    below.then(|| signs(a, b, f))
}

#[cold]
#[inline(never)]
fn signs(a: &Nat, b: &Nat, f: impl FnOnce(&Integer, &Integer) -> Integer) -> Nat {
    Nat::with_sign(&f(&signed(a), &signed(b)))
}

/// `n` as an object, a small one too, where Lean's runtime doesn't look how large the result is (`mpz_to_nat_core`): a sum
/// with an object is one, and so is a product of two. Compiled code takes a sum for a small number only if what was added up
/// is (spec 015 FR46). (An `Int` from 2^31 on is an object, which `unsafe` code can cast to `Nat`.)
#[inline(always)]
fn object(n: Nat) -> Nat {
    #[cold]
    #[inline(never)]
    fn small(n: Nat) -> Nat {
        Nat::object_of(&signed(&n))
    }
    if boxed(&n) { small(n) } else { n }
}

/// `a` shifted: the number of at most `n` limbs that `write` puts into its room, with the sign of `a`.
#[inline(always)]
fn shifted(a: Number, n: usize, write: impl FnOnce(&mut [u64]) -> usize) -> Nat {
    if a.below_zero {
        return below_zero(n, write);
    }
    Nat::written(n, write)
}

/// The number below zero whose magnitude has at most `n` limbs, which `write` puts into its room.
#[cold]
#[inline(never)]
fn below_zero(n: usize, write: impl FnOnce(&mut [u64]) -> usize) -> Nat {
    let mut m = vec![0; n];
    let n = write(&mut m);
    m.truncate(n);
    Nat::with_sign(&Integer::new(true, Natural::from_limbs(m)))
}

/// `f` of the bits of `a` and `b` in two's complement, endless to the left, as GMP has numbers below zero (`mpz_and` and
/// the like).
fn bitwise(a: &Integer, b: &Integer, f: impl Fn(u64, u64) -> u64) -> Integer {
    let words = |i: &Integer| {
        let limbs = i.magnitude().limbs();
        match i.is_below_zero() {
            // (`!(|i| - 1)`)
            true => sub_mag(limbs, &[1]),
            false => limbs.to_vec(),
        }
    };
    let ((x, y), n) = ((words(a), words(b)), a.magnitude().limbs().len());
    let word = |w: &[u64], below: bool, i: usize| {
        let w = w.get(i).copied().unwrap_or(0);
        if below { !w } else { w }
    };
    let n = n.max(b.magnitude().limbs().len());
    let at = |i| {
        f(
            word(&x, a.is_below_zero(), i),
            word(&y, b.is_below_zero(), i),
        )
    };
    // (past all words each of the two has one bit for ever)
    let below = at(n) != 0;
    let words = (0..n).map(|i| if below { !at(i) } else { at(i) });
    let m = Natural::from_limbs(words.collect());
    match below {
        true => Integer::new(true, m + Natural::from(1u64)),
        false => m.into(),
    }
}

/// Stops the process when a result of at least `bits` bits has more words than a number may have
/// ([`mpz_len`]), before computing it: GMP refuses the room such a result asks for, where computing
/// it first could take days, and more memory than the machine has.
fn check_bits(bits: usize) {
    mpz_len(bits.div_ceil(64));
}

/// `n + 1` for a big `n` (`lean_nat_big_succ`).
pub fn big_succ(a: &Nat) -> Nat {
    big_add(a, &Nat::small(1))
}

/// `a + b` (`lean_nat_big_add`).
pub fn big_add(a: &Nat, b: &Nat) -> Nat {
    let (mut v, mut w) = ([0], [0]);
    let (x, y) = (number(a, &mut v), number(b, &mut w));
    if x.below_zero || y.below_zero {
        return object(signs(a, b, |a, b| a + b));
    }
    let n = x.limbs.len().max(y.limbs.len()) + 1;
    let add = |o: &mut [u64]| add_mag_into(x.limbs, y.limbs, o);
    match x.boxed && y.boxed {
        true => Nat::written(n, add),
        false => Nat::object_written(n, add),
    }
}

/// `a - b`, truncated at 0 (`lean_nat_big_sub`). As Lean, a boxed number is below any big one;
/// big numbers are normalized except ones a crafted .olean holds.
#[inline]
pub fn big_sub(a: &Nat, b: &Nat) -> Nat {
    let Some((below_zero, x)) = a.parts() else {
        return Nat::small(0);
    };
    if !below_zero && x.len() <= 2 {
        // (a longer `b` is the larger one, whatever its limbs are, as in GMP: a crafted .olean may have a highest one of 0)
        if let Some((false, y)) = b.parts()
            && y.len() > x.len()
        {
            return Nat::small(0);
        }
        let p = wide_mag(x);
        if let Some(d) = in_wide_nat(p, wide_nat(b), u64::checked_sub, u128::checked_sub) {
            return d;
        }
        // (`b` is the larger one then)
        if let Some((false, _)) = b.parts() {
            return Nat::small(0);
        }
    } else {
        let mut w = [0];
        let y = number(b, &mut w);
        if !below_zero && !y.below_zero {
            return long_sub(x, y.limbs);
        }
    }
    // (a number below zero, or an object that's less than a boxed `b`: `unsafe` code can make them)
    sub_signed(a, b)
}

/// `x - y`, truncated at 0.
#[inline(never)]
fn long_sub(x: &[u64], y: &[u64]) -> Nat {
    // (that `y` is the larger one its length says mostly, or its highest limb)
    let n = x.len();
    if n < y.len() || n == y.len() && x.last() < y.last() {
        return Nat::small(0);
    }
    let write = |o: &mut [u64]| try_sub_mag_into(x, y, o).unwrap_or(0);
    if n > FEW {
        return Nat::written(n, write);
    }
    // (worked out beside, as it's often shorter: the object is as long as what's left)
    let mut room = [0; FEW];
    let k = write(&mut room[..n]);
    Nat::from_limbs(&room[..k])
}

/// Up to this many limbs, a difference is worked out on the stack.
const FEW: usize = 8;

/// `a - b` for a number below zero, or for an object that's less than a boxed `b`, which `unsafe` code can make.
#[cold]
#[inline(never)]
fn sub_signed(a: &Nat, b: &Nat) -> Nat {
    let (i, j) = (signed(a), signed(b));
    match !boxed(b) && i < j {
        true => Nat::small(0),
        false => Nat::with_sign(&(i - j)),
    }
}

/// `a * b` (`lean_nat_big_mul`).
pub fn big_mul(a: &Nat, b: &Nat) -> Nat {
    let (mut v, mut w) = ([0], [0]);
    let (x, y) = (number(a, &mut v), number(b, &mut w));
    let (p, q) = (x.limbs, y.limbs);
    let boxed = x.boxed || y.boxed;
    if x.below_zero || y.below_zero {
        let product = signs(a, b, |a, b| a * b);
        return if boxed { product } else { object(product) };
    }
    if let (&[p], &[q]) = (p, q) {
        let multiply = |o: &mut [u64]| {
            (o[0], o[1]) = p.carrying_mul(q, 0);
            1 + usize::from(o[1] != 0)
        };
        return match boxed {
            true => Nat::written(2, multiply),
            false => Nat::object_written(2, multiply),
        };
    }
    if p.is_empty() || q.is_empty() {
        // (an object that's 0 has only `unsafe` code)
        let zero = Nat::small(0);
        return if boxed { zero } else { object(zero) };
    }
    let n = p.len() + q.len();
    if n > i32::MAX as usize {
        check_bits(bit_length(p) + bit_length(q) - 1);
    }
    let multiply = |o: &mut [u64]| mul_mag_into(p, q, o);
    match boxed {
        true => Nat::written(n, multiply),
        false => Nat::object_written(n, multiply),
    }
}

/// `a * b` for two `usize`s whose product overflows a boxed number (`lean_nat_overflow_mul`).
pub fn overflow_mul(a: usize, b: usize) -> Nat {
    let p = (a as u128) * (b as u128);
    of(&[p as u64, (p >> 64) as u64])
}

/// `a / b`, 0 for `b = 0` (`lean_nat_big_div`). As Lean, a boxed number is below any big one.
#[inline]
pub fn big_div(a: &Nat, b: &Nat) -> Nat {
    if boxed(a) && !boxed(b) || b.to_small() == Some(0) {
        return Nat::small(0);
    }
    let (p, q) = (wide_nat(a), wide_nat(b));
    if let Some(n) = in_wide_nat(p, q, u64::checked_div, u128::checked_div) {
        return n;
    }
    apart(|| {
        let (mut v, mut w) = ([0], [0]);
        let (x, y) = (number(a, &mut v), number(b, &mut w));
        if x.below_zero || y.below_zero {
            return signs(a, b, |a, b| a.tdiv_tmod(b).0);
        }
        let (x, y) = (x.limbs, y.limbs);
        if x.len() <= y.len() && cmp_mag(x, y) == Ordering::Less {
            return Nat::small(0);
        }
        if let Some(k) = log2_exact(y) {
            let n = x.len().saturating_sub(k / 64);
            return Nat::written(n, |o| shr_mag_into(x, k, o));
        }
        Nat::written(div_room(x, y), |o| div_mag_into(x, y, o))
    })
}

/// `a % b`, `a` for `b = 0` (`lean_nat_big_mod`).
#[inline]
pub fn big_mod(a: &Nat, b: &Nat) -> Nat {
    if boxed(a) || b.to_small() == Some(0) {
        return a.clone();
    }
    let (p, q) = (wide_nat(a), wide_nat(b));
    if let Some(n) = in_wide_nat(p, q, u64::checked_rem, u128::checked_rem) {
        return n;
    }
    apart(|| {
        let (mut v, mut w) = ([0], [0]);
        let (x, y) = (number(a, &mut v), number(b, &mut w));
        // (an object around 0, which `unsafe` code can make)
        if y.limbs.is_empty() {
            return a.clone();
        }
        if x.below_zero || y.below_zero {
            return signs(a, b, |a, b| a.tdiv_tmod(b).1);
        }
        let (x, y) = (x.limbs, y.limbs);
        // (Where `a` is less than `b`, too: a new number, on purpose, not `a` itself, as `mpz_to_nat(a % b)` makes.)
        if x.len() <= y.len() && cmp_mag(x, y) == Ordering::Less {
            return of(x);
        }
        if let Some(k) = log2_exact(y) {
            return Nat::written(x.len().min(y.len()), |o| low_mag_into(x, k, o));
        }
        Nat::written(x.len().min(y.len()), |o| rem_mag_into(x, y, o))
    })
}

/// `a == b` when one of them is big (`lean_nat_big_eq`). (By their signs too: unsafe code can cast an `Int` to `Nat`.)
#[inline]
pub fn big_eq(a: &Nat, b: &Nat) -> bool {
    a.as_obj().ptr_eq(b.as_obj())
        || (a.parts()).is_some_and(|a| b.parts().is_some_and(|b| same(a, b)))
}

/// Whether two numbers have the same signs and limbs. The first limbs are asked alone: they tell most of those apart that differ, without a call of the
/// C library's.
#[inline(always)]
fn same((s, x): (bool, &[u64]), (t, y): (bool, &[u64])) -> bool {
    s == t && x.first() == y.first() && x == y
}

/// `a ≤ b` when one of them is big (`lean_nat_big_le`): a boxed number is below a big one.
#[inline]
pub fn big_le(a: &Nat, b: &Nat) -> bool {
    match (a.parts(), b.parts()) {
        (None, _) => true,
        (_, None) => false,
        (Some((false, x)), Some((false, y))) => cmp_mag(x, y) != Ordering::Greater,
        _ => cmp_signs(a, b) != Ordering::Greater,
    }
}

/// `a < b` when one of them is big (`lean_nat_big_lt`).
#[inline]
pub fn big_lt(a: &Nat, b: &Nat) -> bool {
    match (a.parts(), b.parts()) {
        (None, _) => true,
        (_, None) => false,
        (Some((false, x)), Some((false, y))) => cmp_mag(x, y) == Ordering::Less,
        _ => cmp_signs(a, b) == Ordering::Less,
    }
}

/// The order of two big numbers of which one is below 0.
#[cold]
#[inline(never)]
fn cmp_signs(a: &Nat, b: &Nat) -> Ordering {
    signed(a).cmp(&signed(b))
}

/// `a &&& b` (`lean_nat_big_land`).
pub fn big_land(a: &Nat, b: &Nat) -> Nat {
    let (mut v, mut w) = ([0], [0]);
    let (x, y) = (number(a, &mut v), number(b, &mut w));
    if x.below_zero || y.below_zero {
        return signs(a, b, |a, b| bitwise(a, b, |x, y| x & y));
    }
    Nat::written(x.limbs.len().min(y.limbs.len()), |o| {
        and_mag_into(x.limbs, y.limbs, o)
    })
}

/// `a ||| b` (`lean_nat_big_lor`).
pub fn big_lor(a: &Nat, b: &Nat) -> Nat {
    let (mut v, mut w) = ([0], [0]);
    let (x, y) = (number(a, &mut v), number(b, &mut w));
    if x.below_zero || y.below_zero {
        return signs(a, b, |a, b| bitwise(a, b, |x, y| x | y));
    }
    Nat::written(x.limbs.len().max(y.limbs.len()), |o| {
        or_mag_into(x.limbs, y.limbs, o)
    })
}

/// `a ^^^ b` (`lean_nat_big_xor`).
pub fn big_xor(a: &Nat, b: &Nat) -> Nat {
    let (mut v, mut w) = ([0], [0]);
    let (x, y) = (number(a, &mut v), number(b, &mut w));
    if x.below_zero || y.below_zero {
        return signs(a, b, |a, b| bitwise(a, b, |x, y| x ^ y));
    }
    Nat::written(x.limbs.len().max(y.limbs.len()), |o| {
        xor_mag_into(x.limbs, y.limbs, o)
    })
}

/// `a <<< b` (`lean_nat_shiftl`): an exponent above `u32::MAX` aborts, as in Lean.
pub fn shiftl(a: &Nat, b: &Nat) -> Nat {
    let mut v = [0];
    let x = number(a, &mut v);
    if x.boxed && x.limbs.is_empty() {
        return Nat::small(0);
    }
    match b.to_small() {
        Some(s) if s <= u32::MAX as usize => {
            let m = x.limbs;
            check_bits(bit_length(m) + s);
            shifted(x, shl_room(m, s), |o| shl_mag_into(m, s, o))
        }
        _ => slean_rt_core::object::internal_panic(b"Nat.shiftl exponent is too big"),
    }
}

/// `a >>> b` (`lean_nat_big_shiftr`).
#[inline]
pub fn big_shiftr(a: &Nat, b: &Nat) -> Nat {
    let Some(s) = b.to_small() else {
        return Nat::small(0);
    };
    apart(|| {
        let mut v = [0];
        let x = number(a, &mut v);
        let m = x.limbs;
        if s > u32::MAX as usize {
            if !x.below_zero && bit_length(m).saturating_sub(1) >= s {
                slean_rt_core::object::internal_panic(b"Nat.shiftr exponent is too big");
            }
            return Nat::small(0);
        }
        shifted(x, m.len().saturating_sub(s / 64), |o| shr_mag_into(m, s, o))
    })
}

/// `a ^ b` (`lean_nat_pow`): an exponent above `u32::MAX` aborts unless `a` is 0 or 1.
pub fn pow(a: &Nat, b: &Nat) -> Nat {
    let e = match b.to_small() {
        Some(e) if e <= u32::MAX as usize => e,
        _ => match a.to_small() {
            Some(0) => return Nat::small(0),
            Some(1) => return Nat::small(1),
            _ => slean_rt_core::object::internal_panic(b"Nat.pow exponent is too big"),
        },
    };
    // a boxed base whose power fits 128 bits: by machine arithmetic, no big-number buffers (Lean
    // #16014's fast path); the same number, built the same way, as through `pow_mag`
    if let Some(x) = a.to_small()
        && let Some(p) = u32::try_from(e)
            .ok()
            .and_then(|e| (x as u128).checked_pow(e))
    {
        return match u64::try_from(p) {
            Ok(v) => Nat::from_u64(v),
            Err(_) => of(&[p as u64, (p >> 64) as u64]),
        };
    }
    let m = mag(a);
    if m.is_empty() {
        return Nat::small(if e == 0 { 1 } else { 0 });
    }
    // `m` is at least 2^(bits - 1), so its power at least 2^((bits - 1) · e)
    check_bits((bit_length(&m) - 1).saturating_mul(e).saturating_add(1));
    if e % 2 == 1 && a.is_below_zero() {
        return below_zero(pow_room(&m, e), |o| pow_mag_into(&m, e, o));
    }
    Nat::written(pow_room(&m, e), |o| pow_mag_into(&m, e, o))
}

/// `Nat.powMod b e m` (`lean_nat_powmod`): `b ^ e` for `m = 0`.
pub fn powmod(b: &Nat, e: &Nat, m: &Nat) -> Nat {
    let (mut v, mut w, mut u) = ([0], [0], [0]);
    let [x, y, z] = [(b, &mut v), (e, &mut w), (m, &mut u)].map(|(n, word)| number(n, word));
    // (by 0, or an object around 0, which `unsafe` code can make: the power)
    if z.limbs.is_empty() {
        return pow(b, e);
    }
    // (the limbs alone, each number's magnitude, are taken: the number's own, written where it's wanted)
    let r = Nat::written(z.limbs.len(), |o| {
        pow_mod_into(x.limbs, y.limbs, z.limbs, o)
    });
    match x.below_zero && y.limbs.first().is_some_and(|l| l & 1 == 1) && r.to_small() != Some(0) {
        true => of(&sub_mag(z.limbs, &mag(&r))),
        false => r,
    }
}

/// `Nat.gcd a b` (`lean_nat_gcd`).
pub fn gcd(a: &Nat, b: &Nat) -> Nat {
    match (a.to_small(), b.to_small()) {
        (Some(x), Some(y)) => Nat::small(gcd_limb(x as u64, y as u64) as usize),
        _ => gcd_of_long(a, b),
    }
}

/// [`gcd`] where one of the numbers is an object. (Out of line, so that two small ones have no frame of its size on the stack.)
#[inline(never)]
fn gcd_of_long(a: &Nat, b: &Nat) -> Nat {
    let (mut v, mut w) = ([0], [0]);
    let (x, y) = (number(a, &mut v).limbs, number(b, &mut w).limbs);
    if let Some(g) = gcd_wide(x, y) {
        // (two words at most: no room of its own)
        return Nat::from_limbs(&digits(g));
    }
    Nat::written(gcd_room(x, y), |o| gcd_mag_into(x, y, o))
}

/// `Nat.log2 a` (`lean_nat_log2`).
pub fn log2(a: &Nat) -> Nat {
    match a.to_small() {
        Some(0) => Nat::small(0),
        Some(n) => Nat::small((usize::BITS - 1 - n.leading_zeros()) as usize),
        // (GMP's of a number below zero, which has none)
        None if a.is_below_zero() => Nat::small(0),
        None => Nat::small(bit_length(&mag(a)).saturating_sub(1)),
    }
}

/// The bytes a number takes (`lean_nat_size_in_bytes`): 8 for a boxed one.
pub fn size_in_bytes(a: &Nat) -> usize {
    match a.limbs() {
        Some(l) => l.len() * 8,
        None => 8,
    }
}

// ----- Functions that Lean defines in Lean (spec 010 FR111). Compiled code calls these in the place of Lean's own code where a number is an object, and
// runs that code where one of them has no answer. -----

/// `Nat.testBit m n` (`slean_nat_test_bit`), by the one limb that has the bit. (No number has as many bits as a number that's an object says.)
pub fn test_bit(m: &Nat, n: &Nat) -> bool {
    n.to_small().is_some_and(|n| m.bit(n))
}

/// `Nat.sqrt n` (`slean_nat_sqrt`).
pub fn sqrt(n: &Nat) -> Nat {
    match (n.to_small(), n.limbs()) {
        (Some(n), _) => Nat::small(n.isqrt()),
        (_, Some(limbs)) if is_leans(n) => {
            Nat::written(limbs.len().div_ceil(2), |o| sqrt_mag_into(limbs, o))
        }
        _ => sqrt_in_steps(n),
    }
}

/// `Nat.sqrt n` in Lean's own steps, for an `n` that isn't as Lean makes them: an object, which no comparison finds below a small number.
#[cold]
fn sqrt_in_steps(n: &Nat) -> Nat {
    let (one, two) = (Nat::small(1), Nat::small(2));
    let mut guess = shiftl(&one, &big_add(&big_div(&log2(n), &two), &one));
    loop {
        let next = big_div(&big_add(&guess, &big_div(n, &guess)), &two);
        match next < guess {
            true => guess = next,
            false => return guess,
        }
    }
}

/// `Nat.reprFast n` (`slean_nat_repr`), for an `n` that a word doesn't hold: Lean has another function for those that one does. (None for a number
/// below zero either.)
pub fn repr(n: &Nat) -> Option<LString> {
    match n.limbs() {
        Some(limbs @ [_, _, ..]) if !n.is_below_zero() => Some(LString::new(&to_decimal(limbs))),
        _ => None,
    }
}

/// The digits of `text`, in which a `_` stands behind digits alone and a digit at the end; none of another text.
fn digits_of(text: &[u8]) -> Option<Cow<'_, [u8]>> {
    let (mut last_was_digit, mut parted) = (false, false);
    for c in text {
        match c {
            b'0'..=b'9' => last_was_digit = true,
            b'_' if last_was_digit => (last_was_digit, parted) = (false, true),
            _ => return None,
        }
    }
    let digits = || match parted {
        true => text.iter().copied().filter(|&c| c != b'_').collect(),
        false => Cow::Borrowed(text),
    };
    last_was_digit.then(digits)
}

/// `String.Slice.isNat`, of the slice's bytes.
pub fn is_nat(text: &[u8]) -> bool {
    digits_of(text).is_some()
}

/// `String.Slice.toNat?`, of the slice's bytes.
pub fn str_to_nat(text: &[u8]) -> Option<Nat> {
    Nat::from_decimal(&digits_of(text)?)
}

/// `String.Slice.toNat! s` (`slean_slice_to_nat`): none where that panics.
pub fn slice_to_nat(s: &Slice) -> Option<Nat> {
    str_to_nat(slice_bytes(s))
}

/// `String.Slice.toNat? s` (`slean_slice_to_nat_opt`).
pub fn slice_to_nat_opt(s: &Slice) -> lean_types::Option<Nat> {
    lean_types::Option::from_option(slice_to_nat(s))
}

/// A `usize` too big for a boxed number (`lean_big_usize_to_nat`, `lean_big_uint64_to_nat`). Built
/// from its limb: `Nat::from_u64` would call this entry again for a big number.
pub fn big_u64_to_nat(n: u64) -> Nat {
    Nat::from_limbs(&[n])
}

// ---------------------------------------------------------------------------------------------
// Int

/// `Int.toNat` of a big non-negative integer (`lean_big_int_to_nat`).
pub fn big_int_to_nat(a: &Int) -> Nat {
    of(&signed_mag(a).1)
}

/// A `usize` too big for a boxed `Int` (`lean_big_size_t_to_int`).
pub fn big_size_t_to_int(n: usize) -> Int {
    Int::from(&Natural::from(n).into())
}

/// An `i64` too big for a boxed `Int` (`lean_big_int64_to_int`).
pub fn big_int64_to_int(n: i64) -> Int {
    Int::from(&n.into())
}

/// `a` in 128 bits ([`wide_mag`]), where it's between -2^127 and 2^127, neither of them included.
fn wide(a: &Int) -> Option<i128> {
    let Some((below_zero, m)) = a.parts() else {
        return a.to_small().map(i128::from);
    };
    let n = i128::try_from(wide_mag(m)?).ok()?;
    Some(if below_zero { -n } else { n })
}

fn of_wide(n: i128) -> Int {
    Int::from_parts(n < 0, &digits(n.unsigned_abs()))
}

/// What `f` makes of `a` and `b` in 128 bits ([`wide`]), where they and the result have room there.
#[inline(always)]
fn in_wide(a: &Int, b: &Int, f: impl FnOnce(i128, i128) -> Option<i128>) -> Option<Int> {
    f(wide(a)?, wide(b)?).map(of_wide)
}

/// The sign and the limbs of `a`; a small one's are put into `word`.
#[inline(always)]
fn integer<'a>(a: &'a Int, word: &'a mut [u64; 1]) -> (bool, &'a [u64]) {
    match a.to_small() {
        Some(n) => (n < 0, in_word(n.unsigned_abs(), word)),
        None => a.parts().expect("an integer is boxed or a big one"),
    }
}

/// The sign and the magnitude of `a`.
#[inline(always)]
pub(crate) fn signed_mag(a: &Int) -> (bool, Mag<'_>) {
    match (a.parts(), a.to_small()) {
        (Some((below_zero, m)), _) => (below_zero, Mag::Limbs(m)),
        (None, n) => {
            let n = n.unwrap_or(0);
            (n < 0, Mag::of_word(n.unsigned_abs()))
        }
    }
}

/// `-a` for a big `a` (`lean_int_big_neg`).
pub fn int_big_neg(a: &Int) -> Int {
    let mut v = [0];
    let (below_zero, m) = integer(a, &mut v);
    Int::from_parts(!below_zero, m)
}

/// `a + b`, or `a - b` where `minus` says so, by the magnitudes: their sum where the signs are the same, else the difference with the sign of the
/// larger one.
fn int_sum(a: &Int, b: &Int, minus: bool) -> Int {
    let (mut v, mut w) = ([0], [0]);
    let ((s, x), (t, y)) = (integer(a, &mut v), integer(b, &mut w));
    let t = t != minus;
    if s == t {
        return Int::written(s, x.len().max(y.len()) + 1, |o| add_mag_into(x, y, o));
    }
    match cmp_mag(x, y) {
        Ordering::Less => Int::written(t, y.len(), |o| sub_mag_into(y, x, o)),
        _ => Int::written(s, x.len(), |o| sub_mag_into(x, y, o)),
    }
}

/// `a + b` (`lean_int_big_add`).
pub fn int_big_add(a: &Int, b: &Int) -> Int {
    in_wide(a, b, i128::checked_add).unwrap_or_else(|| int_sum(a, b, false))
}

/// `a - b` (`lean_int_big_sub`).
pub fn int_big_sub(a: &Int, b: &Int) -> Int {
    in_wide(a, b, i128::checked_sub).unwrap_or_else(|| int_sum(a, b, true))
}

/// `a * b` (`lean_int_big_mul`).
pub fn int_big_mul(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_mul) {
        return n;
    }
    let ((s, x), (t, y)) = (signed_mag(a), signed_mag(b));
    check_bits((bit_length(&x) + bit_length(&y)).saturating_sub(1));
    Int::written(s != t, x.len() + y.len(), |o| mul_mag_into(&x, &y, o))
}

/// The integer with that sign whose magnitude is the quotient of two magnitudes, of which the second isn't 0, or one more where `up` says so and it
/// isn't all of the first one.
fn int_quotient(below_zero: bool, x: &[u64], y: &[u64], up: bool) -> Int {
    if cmp_mag(x, y) == Ordering::Less {
        // (no quotient, and the number for its remainder)
        return match up && !x.is_empty() {
            true => Int::from_i64(if below_zero { -1 } else { 1 }),
            false => Int::from_i64(0),
        };
    }
    let n = div_room(x, y);
    if !up {
        return Int::written(below_zero, n, |o| div_mag_into(x, y, o));
    }
    Int::written(below_zero, n + 1, |o| {
        match in_room(y.len(), |r| divrem_mag_into(x, y, &mut o[..n], r)) {
            (n, 0) => n,
            (n, _) => up_by_one(o, n),
        }
    })
}

/// `Int.div a b` (T-division, rounding toward zero), 0 for `b = 0` (`lean_int_big_div`).
pub fn int_big_div(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_div) {
        return n;
    }
    apart(|| {
        let ((s, x), (t, y)) = (signed_mag(a), signed_mag(b));
        if y.is_empty() {
            return Int::from_i64(0);
        }
        int_quotient(s != t, &x, &y, false)
    })
}

/// `Int.mod a b` (T-rounding), `a` itself for `b = 0` (`lean_int_big_mod`).
pub fn int_big_mod(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_rem) {
        return n;
    }
    apart(|| {
        let ((s, x), (_, y)) = (signed_mag(a), signed_mag(b));
        if y.is_empty() {
            return a.clone();
        }
        Int::written(s, x.len().min(y.len()), |o| rem_mag_into(&x, &y, o))
    })
}

/// `a / b` (Euclidean), 0 for `b = 0` (`lean_int_big_ediv`): a number below zero that isn't a multiple has one more, away from zero.
pub fn int_big_ediv(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_div_euclid) {
        return n;
    }
    apart(|| {
        let ((s, x), (t, y)) = (signed_mag(a), signed_mag(b));
        if y.is_empty() {
            return Int::from_i64(0);
        }
        int_quotient(s != t, &x, &y, s)
    })
}

/// `a % b` (Euclidean), `a` itself for `b = 0` (`lean_int_big_emod`): never below zero.
pub fn int_big_emod(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_rem_euclid) {
        return n;
    }
    apart(|| {
        let ((s, x), (_, y)) = (signed_mag(a), signed_mag(b));
        if y.is_empty() {
            return a.clone();
        }
        Int::written(false, y.len(), |o| match rem_mag_into(&x, &y, o) {
            1.. if s => sub_to(&y, o),
            n => n,
        })
    })
}

/// `a == b` when one of them is big (`lean_int_big_eq`): a boxed integer never equals a big one.
#[inline]
pub fn int_big_eq(a: &Int, b: &Int) -> bool {
    a.as_obj().ptr_eq(b.as_obj())
        || (a.parts()).is_some_and(|a| b.parts().is_some_and(|b| same(a, b)))
}

/// The order of `a` and `b`: by their lengths, below 0 for a number that is, and by their limbs where these are the same.
#[inline(always)]
fn int_cmp(a: &Int, b: &Int) -> Ordering {
    let (mut v, mut w) = ([0], [0]);
    let ((s, x), (t, y)) = (integer(a, &mut v), integer(b, &mut w));
    let length = |below_zero: bool, x: &[u64]| match below_zero {
        true => -(x.len() as isize),
        false => x.len() as isize,
    };
    match length(s, x).cmp(&length(t, y)) {
        Ordering::Equal if s => cmp_mag(y, x),
        Ordering::Equal => cmp_mag(x, y),
        order => order,
    }
}

/// `a ≤ b` when one of them is big (`lean_int_big_le`).
#[inline]
pub fn int_big_le(a: &Int, b: &Int) -> bool {
    int_cmp(a, b) != Ordering::Greater
}

/// `a < b` when one of them is big (`lean_int_big_lt`).
#[inline]
pub fn int_big_lt(a: &Int, b: &Int) -> bool {
    int_cmp(a, b) == Ordering::Less
}

/// `0 ≤ a` for a big `a` (`lean_int_big_nonneg`).
pub fn int_big_nonneg(a: &Int) -> bool {
    !a.parts().is_some_and(|(neg, _)| neg)
}

/// The low 64 bits of a big number in two's complement (`mpz_fdiv_r_2exp(.., 64)`), for the
/// `UIntN.ofNat`/`IntN.ofInt` truncations of big values.
fn low64(neg: bool, mag: &[u64]) -> u64 {
    let lo = mag.first().copied().unwrap_or(0);
    if neg { lo.wrapping_neg() } else { lo }
}

/// `UInt64.ofNat a` for a big `a` (`lean_uint64_of_big_nat`; the 8-, 16- and 32-bit forms
/// truncate it): the low 64 bits in two's complement, of the signed value as GMP holds it
/// (Lean's `mpz::smod64`), so an `Int` cast to `Nat` hashes as in Lean.
pub fn uint64_of_big_nat(a: &Nat) -> u64 {
    low64(a.is_below_zero(), &mag(a))
}

/// `USize.ofNat a` for a big `a` (`lean_usize_of_big_nat`).
pub fn usize_of_big_nat(a: &Nat) -> usize {
    mag(a).first().copied().unwrap_or(0) as usize
}

/// `Int64.ofInt a` for a big `a` (`lean_int64_of_big_int`; the 8-, 16- and 32-bit and `ISize`
/// forms truncate it).
pub fn int64_of_big_int(a: &Int) -> i64 {
    let (below_zero, m) = signed_mag(a);
    low64(below_zero, &m) as i64
}

/// `Nat.divExact` on big numbers (`lean_nat_big_div_exact`), for an `a` that is a multiple of `b`: the quotient, as [`big_div`].
pub fn big_div_exact(a: &Nat, b: &Nat) -> Nat {
    if boxed(a) || mag(b).is_empty() {
        return big_div(a, b);
    }
    if let Some(n) = by_signs(a, b, |a, b| a.tdiv_tmod(b).0) {
        return n;
    }
    let (x, y) = (mag(a), mag(b));
    let (p, q) = (wide_mag(&x), wide_mag(&y));
    if let Some(n) = in_wide_nat(p, q, u64::checked_div, u128::checked_div) {
        return n;
    }
    Nat::written(div_room(&x, &y), |o| exact_mag_into(&x, &y, o))
}

/// `Int.divExact` on big integers (`lean_int_big_div_exact`), for an `a` that is a multiple of `b`: the quotient, as [`int_big_div`].
pub fn int_big_div_exact(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_div) {
        return n;
    }
    let ((s, x), (t, y)) = (signed_mag(a), signed_mag(b));
    if y.is_empty() {
        return Int::from_i64(0);
    }
    Int::written(s != t, div_room(&x, &y), |o| exact_mag_into(&x, &y, o))
}

/// A `USize` too big to box, as a `Nat` (`lean_big_usize_to_nat`).
pub fn big_usize_to_nat(n: usize) -> Nat {
    big_u64_to_nat(n as u64)
}

/// [`big_int_to_nat`] with the integer owned, as `lean_big_int_to_nat` takes it.
pub fn big_int_to_nat_owned(a: Int) -> Nat {
    big_int_to_nat(&a)
}

/// `UInt8.ofNat` of a big number (`lean_uint8_of_big_nat`): the number modulo 2⁸.
pub fn uint8_of_big_nat(a: &Nat) -> u8 {
    uint64_of_big_nat(a) as u8
}

/// `UInt16.ofNat` of a big number (`lean_uint16_of_big_nat`): the number modulo 2¹⁶.
pub fn uint16_of_big_nat(a: &Nat) -> u16 {
    uint64_of_big_nat(a) as u16
}

/// `UInt32.ofNat` of a big number (`lean_uint32_of_big_nat`): the number modulo 2³².
pub fn uint32_of_big_nat(a: &Nat) -> u32 {
    uint64_of_big_nat(a) as u32
}

/// `Int8.ofInt` of a big integer (`lean_int8_of_big_int`): two's complement modulo 2⁸.
pub fn int8_of_big_int(a: &Int) -> i8 {
    int64_of_big_int(a) as i8
}

/// `Int16.ofInt` of a big integer (`lean_int16_of_big_int`): two's complement modulo 2¹⁶.
pub fn int16_of_big_int(a: &Int) -> i16 {
    int64_of_big_int(a) as i16
}

/// `Int32.ofInt` of a big integer (`lean_int32_of_big_int`): two's complement modulo 2³².
pub fn int32_of_big_int(a: &Int) -> i32 {
    int64_of_big_int(a) as i32
}

/// `ISize.ofInt` of a big integer (`lean_isize_of_big_int`): two's complement modulo 2⁶⁴.
pub fn isize_of_big_int(a: &Int) -> isize {
    int64_of_big_int(a) as isize
}

// The C entries' signed scalars travel as unsigned ones of the same width, as in Lean's IR (the
// ABI passes and returns them in the same registers).

/// [`int8_of_big_int`]'s bits.
pub fn int8_of_big_int_bits(a: &Int) -> u8 {
    int8_of_big_int(a) as u8
}

/// [`int16_of_big_int`]'s bits.
pub fn int16_of_big_int_bits(a: &Int) -> u16 {
    int16_of_big_int(a) as u16
}

/// [`int32_of_big_int`]'s bits.
pub fn int32_of_big_int_bits(a: &Int) -> u32 {
    int32_of_big_int(a) as u32
}

/// [`int64_of_big_int`]'s bits.
pub fn int64_of_big_int_bits(a: &Int) -> u64 {
    int64_of_big_int(a) as u64
}

/// [`isize_of_big_int`]'s bits.
pub fn isize_of_big_int_bits(a: &Int) -> usize {
    isize_of_big_int(a) as usize
}

/// [`big_int64_to_int`] of an `Int64` passed as its bits.
pub fn big_int64_bits_to_int(n: u64) -> Int {
    big_int64_to_int(n as i64)
}

// ---------------------------------------------------------------------------------------------
// The entries Lean v4.37 adds (spec 036 FR3; exported only for a `lean_4_37` build). Ported from
// `src/runtime/object.cpp` and `src/runtime/mpz.cpp` of Lean v4.37.0-rc2 (Apache 2.0).

// `mixHash` (`lean_uint64_mix_hash`): the workspace's one copy.
use slean_base::hash::mix_hash as mix_hash64;

/// The hash of a number that depends on all of its bits (`lean_nat_big_hash`, mpz.cpp's
/// `hash_digits`): its lowest 64-bit word, each higher word mixed in by `mixHash`, the high zero
/// words left out; so a number below 2^64 hashes to itself (`Literal.natHash`).
pub fn big_hash(a: &Nat) -> u64 {
    let m = mag(a);
    let used = m.iter().rposition(|&w| w != 0).map_or(0, |i| i + 1);
    let mut h = 0;
    for (i, &w) in m[..used].iter().enumerate() {
        h = if i == 0 { w } else { mix_hash64(h, w) };
    }
    h
}

/// The trailing zero bits of a magnitude, 0 for zero (`mpz::trailing_zeros`).
fn mag_trailing_zeros(m: &[u64]) -> usize {
    m.iter()
        .position(|&w| w != 0)
        .map_or(0, |i| i * 64 + m[i].trailing_zeros() as usize)
}

/// `Nat.trailingZeros a` (`lean_nat_trailing_zeros`): 0 for 0.
pub fn trailing_zeros(a: &Nat) -> Nat {
    Nat::small(mag_trailing_zeros(&mag(a)))
}

/// `Int.trailingZeros a` (`lean_int_trailing_zeros`): of its magnitude (a negative number's two's
/// complement has the same), 0 for 0.
pub fn int_trailing_zeros(a: &Int) -> Nat {
    Nat::small(mag_trailing_zeros(Integer::from(a).magnitude().limbs()))
}

/// `Nat.extendedGcd a b` (`lean_nat_extended_gcd`): `extendedGcd.go a 1 0 b 0 1`
/// (Init/Data/Nat/ExtendedGcd.lean), the extended Euclidean algorithm on two rows (a remainder
/// and its coefficients of `a` and `b`), as the `Nat.ExtendedGcdResult` `⟨gcd, coeffA, coeffB⟩`.
/// Where Lean's runtime calls GMP's `mpz_gcdext` instead (both inputs nonzero and different, not
/// both below 2^16), GMP returns the same coefficients: outside those cases the last Euclidean
/// quotient is at least two, so these satisfy the bounds that make GMP's unique (object.cpp).
pub fn extended_gcd(a: &Nat, b: &Nat) -> lean_obj::Obj {
    let number = |n: &Nat| Integer::from(Natural::from(n));
    // (r, s, t) and (r', s', t'), as `go r s t r' s' t'`
    let (mut r, mut s, mut t) = (number(a), Integer::ONE, Integer::ZERO);
    let (mut r2, mut s2, mut t2) = (number(b), Integer::ZERO, Integer::ONE);
    while !r.is_zero() {
        let (q, rem) = r2.tdiv_tmod(&r);
        let s_next = s2 - &q * &s;
        let t_next = t2 - &q * &t;
        (r2, s2, t2) = (std::mem::replace(&mut r, rem), s, t);
        (s, t) = (s_next, t_next);
    }
    lean_obj::Obj::new_ctor(
        0,
        [
            Nat::from(r2.magnitude()).into_obj(),
            Int::from(&s2).into_obj(),
            Int::from(&t2).into_obj(),
        ],
        0,
    )
    .finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::mag::add_mag;
    use slean_base::random::Random;
    use std::fmt::Write as _;

    /// A number around one of the places where something changes: 0, the ends of a small `Int` and of an `i64`, a digit's, `i128`'s, and
    /// far beyond.
    fn number(r: &mut Random) -> Int {
        let near = *r.pick(&[0, 1, 30, 31, 32, 40, 62, 63, 64, 65, 96, 126, 127, 128, 190]);
        let top = &Natural::ONE << near;
        let near = Natural::from(match r.chance(1, 2) {
            true => r.below(3u64),
            false => r.below(1 << 40),
        });
        let n = if r.chance(1, 2) {
            top + near
        } else {
            top - near
        };
        Int::from(&Integer::new(r.chance(1, 2), n))
    }

    /// `n` limbs with none that's 0 above them: random, all ones, a power of two or a number beside one, or long runs of zeros and of ones.
    fn limbs(r: &mut Random, n: usize) -> Vec<u64> {
        let kind = r.below(6);
        let mut v: Vec<u64> = (0..n).map(|_| r.bits()).collect();
        match kind {
            0 => v.fill(u64::MAX),
            1 | 2 => {
                v.fill(if kind == 1 { 0 } else { u64::MAX });
                if let Some(top) = v.last_mut() {
                    *top = (1 << r.below(64)) - u64::from(kind == 2);
                }
                let low = r.below(2u64);
                v.first_mut().into_iter().for_each(|x| *x ^= low);
            }
            3 => {
                let mut run = 0;
                for x in &mut v {
                    if r.chance(1, 4) {
                        run = *r.pick(&[0, u64::MAX, r.clone().bits()]);
                    }
                    *x = run;
                }
            }
            _ => {}
        }
        if let Some(top) = v.last_mut() {
            *top = (*top).max(1);
        }
        v
    }

    /// spec 010 FR2, spec 006 FR19: what the runtime computes of numbers of any length, limb for limb, is what the functions give that
    /// `proofs/big-numbers` proves to be Lean's own: numbers of 0 to 70 limbs and some longer ones, of like and of unlike lengths, equal ones and ones
    /// beside each other, random and awkward ones, and every operation.
    #[test]
    fn numbers_are_the_proved_ones() {
        let mut trace = String::new();
        let text = |m: &[u64]| m.iter().map(|d| format!(" {d}")).collect::<String>();
        let nat = |n: &Nat| text(&mag(n));
        let int = |i: &Int| {
            let (below_zero, m) = signed_mag(i);
            format!("{}{}", if below_zero { "-" } else { "+" }, text(&m))
        };
        let mut tell = |op: &str, a: String, b: String, r: String| {
            writeln!(trace, "{op},{a},{b},{r}").unwrap();
        };
        for case in 0..1500 {
            let r = &mut Random::of_case(3, case);
            let n = match r.below(12) {
                0 => *r.pick(&[95, 96, 97, 200, 513]),
                _ => r.below(71),
            };
            let x = limbs(r, n);
            let y = match r.below(8) {
                0 => x.clone(),
                1 => add_mag(&x, &[1]),
                2 => sub_mag(&add_mag(&x, &[1]), &[2]),
                3 | 4 => limbs(r, n),
                _ => {
                    let m = r.below(71);
                    limbs(r, m)
                }
            };
            let (a, b) = (Nat::from_limbs(&x), Nat::from_limbs(&y));
            let two: [(&str, fn(&Nat, &Nat) -> Nat); 5] = [
                ("add", big_add),
                ("sub", big_sub),
                ("and", big_land),
                ("or", big_lor),
                ("xor", big_xor),
            ];
            // (`lean.h` computes with two small ones itself, and asks only where one is an object.)
            if !(boxed(&a) && boxed(&b)) {
                for (op, f) in two {
                    tell(op, nat(&a), nat(&b), nat(&f(&a, &b)));
                }
            }
            // (one in four of the second numbers a short one)
            let short = Nat::from_limbs(&y[..y.len().min(r.below(12))]);
            let c = if r.chance(1, 4) { &short } else { &b };
            tell("mul", nat(&a), nat(c), nat(&big_mul(&a, c)));
            tell("sqr", nat(&a), nat(&a), nat(&big_mul(&a, &a)));
            // (of the divisors two of five a power of two or the number's own top, the others of one limb, of two or of any length)
            let c = match r.below(5) {
                0 => shiftl(&Nat::small(1), &Nat::small(r.below(64 * n + 70))),
                1 => Nat::from_limbs(&x[r.below(n + 1)..]),
                k @ (2 | 3) => Nat::from_limbs(&limbs(r, k - 1)),
                _ => b.clone(),
            };
            if !boxed(&a) && !mag(&c).is_empty() {
                tell("div", nat(&a), nat(&c), nat(&big_div(&a, &c)));
                tell("mod", nat(&a), nat(&c), nat(&big_mod(&a, &c)));
                let multiple = big_mul(&a, &c);
                let exact = big_div_exact(&multiple, &c);
                tell("exact", nat(&multiple), nat(&c), nat(&exact));
            }
            let limb = Nat::from_limbs(&[(r.bits() >> r.below(64)).max(1)]);
            if !boxed(&a) {
                tell("mod", nat(&a), nat(&limb), nat(&big_mod(&a, &limb)));
            }
            // (the kernel's and `Meta`'s numbers the same way, a power of two among them on either side)
            if !mag(&c).is_empty() {
                let (p, q) = (Natural::from(&a), Natural::from(&c));
                let natural = |n: Natural| nat(&Nat::from(&n));
                tell("div", nat(&a), nat(&c), natural(&p / &q));
                tell("mod", nat(&a), nat(&c), natural(&p % &q));
                tell("mul", nat(&a), nat(&c), natural(&p * &q));
                tell("mul", nat(&c), nat(&a), natural(&q * &p));
                let (d, m) = p.div_rem(&q);
                tell("div", nat(&a), nat(&c), natural(d));
                tell("mod", nat(&a), nat(&c), natural(m));
            }
            let e = r.below(6) * r.below(6);
            if n < 9 {
                tell("pow", nat(&a), e.to_string(), nat(&pow(&a, &Nat::small(e))));
            }
            tell("sqrt", nat(&a), String::new(), nat(&sqrt(&a)));
            // (one of three with twos that the other hasn't)
            let twos = |r: &mut Random, n: &Nat| shiftl(n, &Nat::small(r.below(3) * r.below(200)));
            let (g, h) = (twos(r, &a), twos(r, &b));
            tell("gcd", nat(&g), nat(&h), nat(&gcd(&g, &h)));
            let order = |o: Ordering| (o as i8 + 1).to_string();
            tell("cmp", nat(&a), nat(&b), order(cmp_mag(&mag(&a), &mag(&b))));
            for _ in 0..2 {
                let k = match r.below(3) {
                    0 => 64 * r.below(n + 2),
                    _ => r.below(64 * n + 70),
                };
                let count = Nat::small(k);
                tell("shl", nat(&a), k.to_string(), nat(&shiftl(&a, &count)));
                if !boxed(&a) {
                    tell("shr", nat(&a), k.to_string(), nat(&big_shiftr(&a, &count)));
                }
                tell(
                    "bit",
                    nat(&a),
                    k.to_string(),
                    u8::from(test_bit(&a, &count)).to_string(),
                );
            }
            let far = Nat::from_limbs(&[0, 1 << 63]);
            tell(
                "bit",
                nat(&a),
                far.to_string(),
                u8::from(test_bit(&a, &far)).to_string(),
            );
            let (i, j) = (
                Int::from_parts(r.chance(1, 2), &x),
                Int::from_parts(r.chance(1, 2), &y),
            );
            tell("int add", int(&i), int(&j), int(&int_big_add(&i, &j)));
            tell("int sub", int(&i), int(&j), int(&int_big_sub(&i, &j)));
            if !mag(&c).is_empty() {
                let d = Int::from_parts(r.chance(1, 2), &mag(&c));
                tell("int tdiv", int(&i), int(&d), int(&int_big_div(&i, &d)));
                tell("int tmod", int(&i), int(&d), int(&int_big_mod(&i, &d)));
                tell("int ediv", int(&i), int(&d), int(&int_big_ediv(&i, &d)));
                tell("int emod", int(&i), int(&d), int(&int_big_emod(&i, &d)));
                let multiple = int_big_mul(&i, &d);
                let exact = int_big_div_exact(&multiple, &d);
                tell("int exact", int(&multiple), int(&d), int(&exact));
            }
            tell("int neg", int(&i), int(&j), int(&int_big_neg(&i)));
            // (another one, `i` itself, `-i`, the one below and the one above it, and a small one)
            let one = Int::from_i64(1);
            let small = Int::from_i64(r.bits() as i32 as i64);
            let near = [&j, &i.clone(), &int_big_neg(&i), &small].map(Int::clone);
            for j in near
                .into_iter()
                .chain([int_big_sub(&i, &one), int_big_add(&i, &one)])
            {
                for (i, j) in [(&i, &j), (&j, &i)] {
                    tell("int cmp", int(i), int(j), order(int_cmp(i, j)));
                }
            }
        }
        let stock = |n: Option<Nat>| n.map_or("none".into(), |n| n.to_string());
        for case in 0..400 {
            let r = &mut Random::of_case(4, case);
            let n = if r.chance(1, 8) {
                30 + r.below(90)
            } else {
                r.below(6)
            };
            let a = Nat::from_limbs(&limbs(r, n));
            let printed = repr(&a).map_or(String::new(), |s| s.as_str().to_owned());
            tell("repr", nat(&a), String::new(), printed);
            // a number's digits, zeros in front of them, `_` between them or where it mustn't be, and other bytes
            let mut text: Vec<u8> = "0".repeat(r.below(3)).into_bytes();
            text.extend(a.to_string().bytes());
            for _ in 0..r.below(4) {
                let at = r.below(text.len() + 1);
                text.insert(at, *r.pick(b"___0-x /:"));
            }
            text.truncate(text.len() - r.below(2));
            let text = String::from_utf8(text).expect("ASCII");
            tell(
                "toNat?",
                text.clone(),
                String::new(),
                stock(str_to_nat(text.as_bytes())),
            );
        }
        for text in [
            "", "_", "0", "1_", "_1", "1__2", "1_2", "00", "１", "1\u{663}",
        ] {
            tell(
                "toNat?",
                text.into(),
                String::new(),
                stock(str_to_nat(text.as_bytes())),
            );
        }
        let (theorems, said) = slean_test_env::tied("big-numbers", &trace);
        assert!(theorems.len() >= 80, "{theorems:?}");
        println!("{said}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
    }

    /// As `proofs/wide-ints/Tie.lean` reads it.
    fn told(n: &Int) -> String {
        match n.parts() {
            None => format!("s {}", n.to_small().expect("a small one") as u64),
            Some((below_zero, digits)) => {
                let sign = if below_zero { "-" } else { "+" };
                digits.iter().fold(sign.into(), |s, d| format!("{s} {d}"))
            }
        }
    }

    /// spec 010 FR2: a number whose highest limb is 0, which only a crafted module file can hold, goes by its length in a difference and in a comparison: as
    /// GMP's `mpz_sub` and `mpz_cmp` do, which compare the sizes first, and so official Lean gives 0 here (asked with such a file).
    #[test]
    fn a_number_with_a_highest_limb_of_zero_goes_by_its_length() {
        let crafted = |low: u64, n: usize| {
            Nat::written(n + 1, |limbs| {
                limbs[0] = low;
                n
            })
        };
        for (a, n) in [(vec![3 << 62], 2), (vec![3 << 62], 5), (vec![0, 7], 3)] {
            let (a, b) = (Nat::from_limbs(&a), crafted(0x1122_3344_5566_7788, n));
            assert_eq!(b.limbs().map(<[u64]>::len), Some(n));
            assert_eq!(big_sub(&a, &b), Nat::small(0));
            assert!(big_lt(&a, &b) && !big_le(&b, &a));
        }
    }

    /// spec 010 FR87: an object around 0 (which `unsafe` code can make: a sum with an object is one) divides as 0 does. (GMP, and with it stock Lean's
    /// runtime, ends the process there.)
    #[test]
    fn an_object_around_zero_divides_as_zero() {
        let zero = Nat::object_of(&Integer::ZERO);
        assert!(!boxed(&zero));
        for limbs in [1, 2, 3, 9, 40] {
            for (below_zero, low) in [(false, 5), (true, 5), (false, 0)] {
                let mut m = vec![7; limbs];
                (m[0], m[limbs - 1]) = (low, 1 << 63);
                let n = Integer::new(below_zero, Natural::from_limbs(m));
                let a = Nat::object_of(&n);
                assert_eq!(signed(&big_div(&a, &zero)), Integer::ZERO, "{n}");
                assert_eq!(signed(&big_mod(&a, &zero)), n);
            }
        }
        // (a power modulo it is the power, as modulo 0)
        for (n, e, power) in [(3, 4, 81), (0, 5, 0), (7, 0, 1)] {
            assert_eq!(
                powmod(&Nat::small(n), &Nat::small(e), &zero),
                Nat::small(power)
            );
        }
        for n in [0, 9] {
            assert_eq!(big_div(&Nat::small(n), &zero), Nat::small(0));
            assert_eq!(big_mod(&Nat::small(n), &zero), Nat::small(n));
        }
    }

    /// spec 010 FR2: what's computed of two `Int`s or `Nat`s in 128 bits is what the functions give that `proofs/wide-ints/WideInts.lean`
    /// proves to be Lean's own, for numbers on both sides of each place where one of them has no room; and the digits give the same.
    #[test]
    fn numbers_in_128_bits_are_the_proved_ones() {
        type Way = fn(i128, i128) -> Option<i128>;
        type Digits = fn(&Integer, &Integer) -> Integer;
        let ways: [(&str, Way, fn(&Int, &Int) -> Int, Digits); 7] = [
            ("add", i128::checked_add, int_big_add, |a, b| a + b),
            ("sub", i128::checked_sub, int_big_sub, |a, b| a - b),
            ("mul", i128::checked_mul, int_big_mul, |a, b| a * b),
            ("div", i128::checked_div, int_big_div, |a, b| {
                a.tdiv_tmod(b).0
            }),
            ("mod", i128::checked_rem, int_big_mod, |a, b| {
                a.tdiv_tmod(b).1
            }),
            ("ediv", i128::checked_div_euclid, int_big_ediv, |a, b| {
                a.ediv_emod(b).0
            }),
            ("emod", i128::checked_rem_euclid, int_big_emod, |a, b| {
                a.ediv_emod(b).1
            }),
        ];
        let mut trace = String::new();
        type Word = fn(u64, u64) -> Option<u64>;
        type NatWay = fn(u128, u128) -> Option<u128>;
        type NatDigits = fn(&Natural, &Natural) -> Natural;
        let nat_ways: [(&str, Word, NatWay, fn(&Nat, &Nat) -> Nat, NatDigits); 3] = [
            (
                "natdiv",
                u64::checked_div,
                u128::checked_div,
                big_div,
                |a, b| a.div_rem(b).0,
            ),
            (
                "natmod",
                u64::checked_rem,
                u128::checked_rem,
                big_mod,
                |a, b| a.div_rem(b).1,
            ),
            (
                "natsub",
                u64::checked_sub,
                u128::checked_sub,
                big_sub,
                |a, b| {
                    if a < b { Natural::ZERO } else { a - b }
                },
            ),
        ];
        let mut room = [[0; 2]; 10];
        for case in 0..2500 {
            let r = &mut Random::of_case(2, case);
            let (a, b) = (number(r), number(r));
            let (x, y) = (Integer::from(&a), Integer::from(&b));
            for (i, (name, way, whole, digits)) in ways.into_iter().enumerate() {
                let said = in_wide(&a, &b, way).map(|n| Integer::from(&n));
                room[i][usize::from(said.is_some())] += 1;
                let said = said.map_or("-".into(), |n| n.to_string());
                writeln!(trace, "{name},{},{},{said}", told(&a), told(&b)).unwrap();
                assert_eq!(
                    Integer::from(&whole(&a, &b)),
                    digits(&x, &y),
                    "{x} {name} {y}"
                );
            }
            let (m, n) = (Nat::from(x.magnitude()), Nat::from(y.magnitude()));
            for (i, (name, word, way, whole, digits)) in nat_ways.into_iter().enumerate() {
                let said = in_wide_nat(wide_nat(&m), wide_nat(&n), word, way);
                room[7 + i][usize::from(said.is_some())] += 1;
                let said = said.map_or("-".into(), |n| Natural::from(&n).to_string());
                let [p, q] = [&x, &y].map(|x| told(&Int::from(&x.magnitude().clone().into())));
                writeln!(trace, "{name},{p},{q},{said}").unwrap();
                let digits = digits(x.magnitude(), y.magnitude());
                // (`lean.h` computes with two small ones itself, and asks only where one is an object.)
                if !(boxed(&m) && boxed(&n)) {
                    assert_eq!(Natural::from(&whole(&m, &n)), digits, "{x} {name} {y}");
                }
            }
            assert_eq!(int_big_le(&a, &b), x <= y, "{x} ≤ {y}");
            assert_eq!(int_big_lt(&a, &b), x < y, "{x} < {y}");
        }
        let (theorems, said) = slean_test_env::tied("wide-ints", &trace);
        assert_eq!(theorems.len(), 7, "{theorems:?}");
        println!("{said}without room, with it: {room:?}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        assert!(room.iter().flatten().all(|&n| n > 200), "{room:?}");
    }
}
