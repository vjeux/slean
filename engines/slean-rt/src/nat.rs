//! Big natural numbers: the out-of-line `Nat` entries of Lean's runtime, which `lean.h`'s inline
//! functions call when an argument is a big number or a result overflows. Ported from
//! `src/runtime/object.cpp` and `src/runtime/mpz.cpp` of Lean v4.37.0 (Copyright Microsoft
//! Corporation, Apache 2.0), as slean-rt had them (engines/slean-rt/src/nat.rs), over lean-obj's
//! `Nat` limbs. Results are Lean's for every input, small or big, and so is which result is a
//! new object: `big_mod` of a smaller big number builds a new one, as `mpz_to_nat` does.

use lean_obj::{Int, Nat, Value};
use slean_base::mag::{
    add_mag_into, and_mag, bit_length, cmp_mag, divrem_mag, gcd_mag, gcd_words, mul_mag_into,
    or_mag, pow_mag, shl_mag, shr_mag, sub_mag, sub_mag_into, xor_mag,
};
use slean_base::number::{Integer, Natural};
use slean_rt_core::nat::mpz_len;
use std::cmp::Ordering;

/// The magnitude of a number: a big number's limbs, borrowed, or a boxed number's (none for 0,
/// else one), held inline so that a boxed operand allocates nothing.
enum Mag<'a> {
    Limbs(&'a [u64]),
    Small([u64; 1], usize),
}

impl std::ops::Deref for Mag<'_> {
    type Target = [u64];
    fn deref(&self) -> &[u64] {
        match self {
            Mag::Limbs(l) => l,
            Mag::Small(v, n) => &v[..*n],
        }
    }
}

/// The magnitude of `n`: its limbs, without leading zeros for a boxed number.
fn mag(n: &Nat) -> Mag<'_> {
    match n.limbs() {
        Some(l) => Mag::Limbs(l),
        None => match n.to_small() {
            Some(0) | None => Mag::Small([0], 0),
            Some(v) => Mag::Small([v as u64], 1),
        },
    }
}

/// Builds a result of at most `n` limbs that `f` writes into a buffer (returning its length):
/// on the stack when it is small, so a small big-number result allocates only its object (Lean's
/// #16098: no intermediate copy of the number).
fn build(n: usize, f: impl FnOnce(&mut [u64]) -> usize) -> Nat {
    const STACK: usize = 32;
    if n <= STACK {
        let mut buf = [0u64; STACK];
        let k = f(&mut buf[..n]);
        of(&buf[..k])
    } else {
        let mut v = vec![0u64; n];
        let k = f(&mut v);
        of(&v[..k])
    }
}

/// The number with these digits in 128 bits, where there are at most two of them. A `Nat` is an object from 2^63 on and an `Int` from 2^31
/// on (a count of nanoseconds, a sum of money), and nearly all of these are that small: what's computed of them needs no digits in memory
/// of their own. The same comes out as by their digits (spec 010 FR2, `proofs/wide-ints`).
fn wide_mag(m: &[u64]) -> Option<u128> {
    Some(match *m {
        [] => 0,
        [n] => n.into(),
        [low, high] => u128::from(high) << 64 | u128::from(low),
        _ => return None,
    })
}

fn digits(n: u128) -> [u64; 2] {
    [n as u64, (n >> 64) as u64]
}

/// What `f` makes of `x` and `y` in 128 bits ([`wide_mag`]), where they and the result have room there.
fn in_wide_mag(x: &[u64], y: &[u64], f: impl FnOnce(u128, u128) -> Option<u128>) -> Option<Nat> {
    f(wide_mag(x)?, wide_mag(y)?).map(|n| of(&digits(n)))
}

/// Whether `n` is boxed (a scalar), not a big number object.
fn boxed(n: &Nat) -> bool {
    n.limbs().is_none()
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
fn by_signs(a: &Nat, b: &Nat, f: impl FnOnce(&Integer, &Integer) -> Integer) -> Option<Nat> {
    let below = a.is_below_zero() || b.is_below_zero();
    below.then(|| Nat::with_sign(&f(&signed(a), &signed(b))))
}

/// `n` as an object, a small one too, where Lean's runtime doesn't look how large the result is (`mpz_to_nat_core`): a sum
/// with an object is one, and so is a product of two. Compiled code takes a sum for a small number only if what was added up
/// is (spec 015 FR46). (An `Int` from 2^31 on is an object, which `unsafe` code can cast to `Nat`.)
fn object(n: Nat) -> Nat {
    if boxed(&n) {
        return Nat::object_of(&signed(&n));
    }
    n
}

/// The number with the magnitude `m` and the sign of `a`, or none if `odd` is false (an even power's).
fn as_signed(a: &Nat, m: Vec<u64>, odd: bool) -> Nat {
    if odd && a.is_below_zero() {
        return Nat::with_sign(&Integer::new(true, Natural::from_limbs(m)));
    }
    of(&m)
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
    if a.is_below_zero() {
        return big_add(a, &Nat::small(1));
    }
    let x = mag(a);
    object(build(x.len() + 1, |o| add_mag_into(&x, &[1], o)))
}

/// `a + b` (`lean_nat_big_add`).
pub fn big_add(a: &Nat, b: &Nat) -> Nat {
    let (x, y) = (mag(a), mag(b));
    let sum = by_signs(a, b, |a, b| a + b)
        .unwrap_or_else(|| build(x.len().max(y.len()) + 1, |o| add_mag_into(&x, &y, o)));
    match boxed(a) && boxed(b) {
        true => sum,
        false => object(sum),
    }
}

/// `a - b`, truncated at 0 (`lean_nat_big_sub`). As Lean, a boxed number is below any big one;
/// big numbers are normalized except ones a crafted .olean holds.
pub fn big_sub(a: &Nat, b: &Nat) -> Nat {
    if boxed(a) {
        return Nat::small(0);
    }
    let (x, y) = (mag(a), mag(b));
    if !a.is_below_zero() && !b.is_below_zero() {
        if cmp_mag(&x, &y) != Ordering::Less {
            return build(x.len(), |o| sub_mag_into(&x, &y, o));
        }
        if !boxed(b) {
            return Nat::small(0);
        }
    }
    let (i, j) = (signed(a), signed(b));
    match !boxed(b) && i < j {
        true => Nat::small(0),
        false => Nat::with_sign(&(i - j)),
    }
}

/// `a * b` (`lean_nat_big_mul`).
pub fn big_mul(a: &Nat, b: &Nat) -> Nat {
    let (x, y) = (mag(a), mag(b));
    let product = || {
        if x.is_empty() || y.is_empty() {
            return Nat::small(0);
        }
        check_bits(bit_length(&x) + bit_length(&y) - 1);
        by_signs(a, b, |a, b| a * b)
            .unwrap_or_else(|| build(x.len() + y.len(), |o| mul_mag_into(&x, &y, o)))
    };
    match boxed(a) || boxed(b) {
        true => product(),
        false => object(product()),
    }
}

/// `a * b` for two `usize`s whose product overflows a boxed number (`lean_nat_overflow_mul`).
pub fn overflow_mul(a: usize, b: usize) -> Nat {
    let p = (a as u128) * (b as u128);
    of(&[p as u64, (p >> 64) as u64])
}

/// `a / b`, 0 for `b = 0` (`lean_nat_big_div`). As Lean, a boxed number is below any big one.
pub fn big_div(a: &Nat, b: &Nat) -> Nat {
    if boxed(a) && !boxed(b) || mag(b).is_empty() {
        return Nat::small(0);
    }
    if let Some(n) = by_signs(a, b, |a, b| a.tdiv_tmod(b).0) {
        return n;
    }
    let (x, y) = (mag(a), mag(b));
    if let Some(n) = in_wide_mag(&x, &y, u128::checked_div) {
        return n;
    }
    if cmp_mag(&x, &y) == Ordering::Less {
        return Nat::small(0);
    }
    of(&divrem_mag(&x, &y).0)
}

/// `a % b`, `a` for `b = 0` (`lean_nat_big_mod`).
pub fn big_mod(a: &Nat, b: &Nat) -> Nat {
    if boxed(a) || mag(b).is_empty() {
        return a.clone();
    }
    if let Some(n) = by_signs(a, b, |a, b| a.tdiv_tmod(b).1) {
        return n;
    }
    let (x, y) = (mag(a), mag(b));
    // (Where `a` is less than `b`, too: a new number, on purpose, not `a` itself, as `mpz_to_nat(a % b)` makes.)
    if let Some(n) = in_wide_mag(&x, &y, u128::checked_rem) {
        return n;
    }
    if cmp_mag(&x, &y) == Ordering::Less {
        return of(&x);
    }
    of(&divrem_mag(&x, &y).1)
}

/// `a == b` when one of them is big (`lean_nat_big_eq`). (By their signs too: unsafe code can cast an `Int` to `Nat`.)
pub fn big_eq(a: &Nat, b: &Nat) -> bool {
    match (a.limbs(), b.limbs()) {
        (Some(x), Some(y)) => x == y && a.is_below_zero() == b.is_below_zero(),
        _ => false,
    }
}

/// `a ≤ b` when one of them is big (`lean_nat_big_le`): a boxed number is below a big one.
pub fn big_le(a: &Nat, b: &Nat) -> bool {
    match (a.limbs(), b.limbs()) {
        (None, _) => true,
        (_, None) => false,
        (Some(_), Some(_)) => cmp_big(a, b) != Ordering::Greater,
    }
}

/// `a < b` when one of them is big (`lean_nat_big_lt`).
pub fn big_lt(a: &Nat, b: &Nat) -> bool {
    match (a.limbs(), b.limbs()) {
        (None, _) => true,
        (_, None) => false,
        (Some(_), Some(_)) => cmp_big(a, b) == Ordering::Less,
    }
}

/// The order of two big numbers, a number below 0 among them.
fn cmp_big(a: &Nat, b: &Nat) -> Ordering {
    match (a.is_below_zero(), b.is_below_zero()) {
        (false, false) => cmp_mag(&mag(a), &mag(b)),
        (true, true) => cmp_mag(&mag(b), &mag(a)),
        (below, _) => match below {
            true => Ordering::Less,
            false => Ordering::Greater,
        },
    }
}

/// `a &&& b` (`lean_nat_big_land`).
pub fn big_land(a: &Nat, b: &Nat) -> Nat {
    by_signs(a, b, |a, b| bitwise(a, b, |x, y| x & y))
        .unwrap_or_else(|| of(&and_mag(&mag(a), &mag(b))))
}

/// `a ||| b` (`lean_nat_big_lor`).
pub fn big_lor(a: &Nat, b: &Nat) -> Nat {
    by_signs(a, b, |a, b| bitwise(a, b, |x, y| x | y))
        .unwrap_or_else(|| of(&or_mag(&mag(a), &mag(b))))
}

/// `a ^^^ b` (`lean_nat_big_xor`).
pub fn big_xor(a: &Nat, b: &Nat) -> Nat {
    by_signs(a, b, |a, b| bitwise(a, b, |x, y| x ^ y))
        .unwrap_or_else(|| of(&xor_mag(&mag(a), &mag(b))))
}

/// `a <<< b` (`lean_nat_shiftl`): an exponent above `u32::MAX` aborts, as in Lean.
pub fn shiftl(a: &Nat, b: &Nat) -> Nat {
    if a.to_small() == Some(0) {
        return Nat::small(0);
    }
    match b.to_small() {
        Some(s) if s <= u32::MAX as usize => {
            let m = mag(a);
            check_bits(bit_length(&m) + s);
            as_signed(a, shl_mag(&m, s), true)
        }
        _ => slean_rt_core::object::internal_panic(b"Nat.shiftl exponent is too big"),
    }
}

/// `a >>> b` (`lean_nat_big_shiftr`).
pub fn big_shiftr(a: &Nat, b: &Nat) -> Nat {
    let Some(s) = b.to_small() else {
        return Nat::small(0);
    };
    let m = mag(a);
    if s > u32::MAX as usize {
        if !a.is_below_zero() && bit_length(&m).saturating_sub(1) >= s {
            slean_rt_core::object::internal_panic(b"Nat.shiftr exponent is too big");
        }
        return Nat::small(0);
    }
    as_signed(a, shr_mag(&m, s), true)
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
    as_signed(a, pow_mag(&m, e), e % 2 == 1)
}

/// `Nat.powMod b e m` (`lean_nat_powmod`): `b ^ e` for `m = 0`.
pub fn powmod(b: &Nat, e: &Nat, m: &Nat) -> Nat {
    if m.to_small() == Some(0) {
        return pow(b, e);
    }
    let below = b.is_below_zero();
    let [b, e, m] = [b, e, m].map(Natural::from);
    let r = b.pow_mod(&e, &m);
    match below && e.bit(0) && !r.is_zero() {
        true => Nat::from(&Natural::from_limbs(sub_mag(m.limbs(), r.limbs()))),
        false => Nat::from(&r),
    }
}

/// `Nat.gcd a b` (`lean_nat_gcd`).
pub fn gcd(a: &Nat, b: &Nat) -> Nat {
    if let (Some(x), Some(y)) = (a.to_small(), b.to_small()) {
        return Nat::small(gcd_words(x as u128, y as u128) as usize);
    }
    of(&gcd_mag(&mag(a), &mag(b)))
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

/// A `usize` too big for a boxed number (`lean_big_usize_to_nat`, `lean_big_uint64_to_nat`). Built
/// from its limb: `Nat::from_u64` would call this entry again for a big number.
pub fn big_u64_to_nat(n: u64) -> Nat {
    Nat::from_limbs(&[n])
}

// ---------------------------------------------------------------------------------------------
// Int

/// `Int.toNat` of a big non-negative integer (`lean_big_int_to_nat`).
pub fn big_int_to_nat(a: &Int) -> Nat {
    of(Integer::from(a).magnitude().limbs())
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
fn in_wide(a: &Int, b: &Int, f: impl FnOnce(i128, i128) -> Option<i128>) -> Option<Int> {
    f(wide(a)?, wide(b)?).map(of_wide)
}

/// `-a` for a big `a` (`lean_int_big_neg`).
pub fn int_big_neg(a: &Int) -> Int {
    let n = wide(a).and_then(i128::checked_neg);
    n.map_or_else(|| Int::from(&-Integer::from(a)), of_wide)
}

/// `a + b` (`lean_int_big_add`).
pub fn int_big_add(a: &Int, b: &Int) -> Int {
    in_wide(a, b, i128::checked_add)
        .unwrap_or_else(|| Int::from(&(Integer::from(a) + Integer::from(b))))
}

/// `a - b` (`lean_int_big_sub`).
pub fn int_big_sub(a: &Int, b: &Int) -> Int {
    in_wide(a, b, i128::checked_sub)
        .unwrap_or_else(|| Int::from(&(Integer::from(a) - Integer::from(b))))
}

/// `a * b` (`lean_int_big_mul`).
pub fn int_big_mul(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_mul) {
        return n;
    }
    let (x, y) = (Integer::from(a), Integer::from(b));
    check_bits((x.magnitude().bits() + y.magnitude().bits()).saturating_sub(1));
    Int::from(&(x * y))
}

/// `Int.div a b` (T-division, rounding toward zero), 0 for `b = 0` (`lean_int_big_div`).
pub fn int_big_div(a: &Int, b: &Int) -> Int {
    in_wide(a, b, i128::checked_div)
        .unwrap_or_else(|| Int::from(&Integer::from(a).tdiv_tmod(&Integer::from(b)).0))
}

/// `Int.mod a b` (T-rounding), `a` itself for `b = 0` (`lean_int_big_mod`).
pub fn int_big_mod(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_rem) {
        return n;
    }
    let d = Integer::from(b);
    if d.is_zero() {
        return a.clone();
    }
    Int::from(&Integer::from(a).tdiv_tmod(&d).1)
}

/// `a / b` (Euclidean), 0 for `b = 0` (`lean_int_big_ediv`).
pub fn int_big_ediv(a: &Int, b: &Int) -> Int {
    in_wide(a, b, i128::checked_div_euclid)
        .unwrap_or_else(|| Int::from(&Integer::from(a).ediv_emod(&Integer::from(b)).0))
}

/// `a % b` (Euclidean), `a` itself for `b = 0` (`lean_int_big_emod`).
pub fn int_big_emod(a: &Int, b: &Int) -> Int {
    if let Some(n) = in_wide(a, b, i128::checked_rem_euclid) {
        return n;
    }
    let d = Integer::from(b);
    if d.is_zero() {
        return a.clone();
    }
    Int::from(&Integer::from(a).ediv_emod(&d).1)
}

/// `a == b` when one of them is big (`lean_int_big_eq`): a boxed integer never equals a big one.
pub fn int_big_eq(a: &Int, b: &Int) -> bool {
    a.parts().is_some() && b.parts().is_some() && Integer::from(a) == Integer::from(b)
}

/// `a ≤ b` when one of them is big (`lean_int_big_le`).
pub fn int_big_le(a: &Int, b: &Int) -> bool {
    if let (Some(a), Some(b)) = (wide(a), wide(b)) {
        return a <= b;
    }
    Integer::from(a) <= Integer::from(b)
}

/// `a < b` when one of them is big (`lean_int_big_lt`).
pub fn int_big_lt(a: &Int, b: &Int) -> bool {
    if let (Some(a), Some(b)) = (wide(a), wide(b)) {
        return a < b;
    }
    Integer::from(a) < Integer::from(b)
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
    let b = Integer::from(a);
    low64(b.is_below_zero(), b.magnitude().limbs()) as i64
}

/// `Nat.divExact` on big numbers (`lean_nat_big_div_exact`): the quotient, as [`big_div`].
pub fn big_div_exact(a: &Nat, b: &Nat) -> Nat {
    big_div(a, b)
}

/// `Int.divExact` on big integers (`lean_int_big_div_exact`): the quotient, as [`int_big_div`].
pub fn int_big_div_exact(a: &Int, b: &Int) -> Int {
    int_big_div(a, b)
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

    /// spec 010 FR2: what's computed of two `Int`s or `Nat`s in 128 bits is what the functions give that `proofs/wide-ints/WideInts.lean`
    /// proves to be Lean's own, for numbers on both sides of each place where one of them has no room; and the digits give the same.
    #[test]
    fn numbers_in_128_bits_are_the_proved_ones() {
        type Way = fn(i128, i128) -> Option<i128>;
        type Digits = fn(&Integer, &Integer) -> Integer;
        let ways: [(&str, Way, fn(&Int, &Int) -> Int, Digits); 8] = [
            (
                "neg",
                |a, _| a.checked_neg(),
                |a, _| int_big_neg(a),
                |a, _| -a,
            ),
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
        type NatWay = fn(u128, u128) -> Option<u128>;
        let nat_ways: [(&str, NatWay, fn(&Nat, &Nat) -> Nat); 2] = [
            ("natdiv", u128::checked_div, big_div),
            ("natmod", u128::checked_rem, big_mod),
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
            for (i, (name, way, whole)) in nat_ways.into_iter().enumerate() {
                let said = in_wide_mag(&mag(&m), &mag(&n), way);
                room[8 + i][usize::from(said.is_some())] += 1;
                let said = said.map_or("-".into(), |n| Natural::from(&n).to_string());
                let [p, q] = [&x, &y].map(|x| told(&Int::from(&x.magnitude().clone().into())));
                writeln!(trace, "{name},{p},{q},{said}").unwrap();
                let (quotient, rest) = x.magnitude().div_rem(y.magnitude());
                let digits = if i == 0 { quotient } else { rest };
                // (`lean.h` computes with two small ones itself, and asks only where one is an object.)
                if !(boxed(&m) && boxed(&n)) {
                    assert_eq!(Natural::from(&whole(&m, &n)), digits, "{x} {name} {y}");
                }
            }
            let both = wide(&a).zip(wide(&b));
            for (name, is, whole, digits) in [
                ("le", both.map(|(a, b)| a <= b), int_big_le(&a, &b), x <= y),
                ("lt", both.map(|(a, b)| a < b), int_big_lt(&a, &b), x < y),
            ] {
                let said = is.map_or("-".into(), |is| is.to_string());
                writeln!(trace, "{name},{},{},{said}", told(&a), told(&b)).unwrap();
                assert_eq!(whole, digits, "{x} {name} {y}");
            }
        }
        let (theorems, said) = slean_test_env::tied("wide-ints", &trace);
        assert!(
            theorems.len() == 3
                && theorems
                    .iter()
                    .all(|t| t.ends_with(slean_test_env::STANDARD_AXIOMS)),
            "{theorems:?}"
        );
        println!("{said}without room, with it: {room:?}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        assert!(room.iter().flatten().all(|&n| n > 200), "{room:?}");
    }
}
