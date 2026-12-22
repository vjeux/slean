//! Big natural numbers: the out-of-line `Nat` entries of Lean's runtime, which `lean.h`'s inline
//! functions call when an argument is a big number or a result overflows. Ported from
//! `src/runtime/object.cpp` and `src/runtime/mpz.cpp` of Lean v4.36.0 (Copyright Microsoft
//! Corporation, Apache 2.0), as slean-rt had them (engines/slean-rt/src/nat.rs), over lean-obj's
//! `Nat` limbs. Results are Lean's for every input, small or big, and so is which result is a
//! new object: `big_mod` of a smaller big number builds a new one, as `mpz_to_nat` does.

use lean_obj::{Int, Nat, Value};
use slean_rt_core::nat::{
    Big, bit_length, cmp_mag, divrem_mag, gcd_mag, mpz_len, mul_mag, pow_mag, shl_mag, shr_mag,
};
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

/// Whether `n` is boxed (a scalar), not a big number object.
fn boxed(n: &Nat) -> bool {
    n.limbs().is_none()
}

fn of(m: &[u64]) -> Nat {
    Nat::from_limbs(m)
}

/// Stops the process when a result of at least `bits` bits has more words than a number may have
/// ([`mpz_len`]), before computing it: GMP refuses the room such a result asks for, where computing
/// it first could take days, and more memory than the machine has.
fn check_bits(bits: usize) {
    mpz_len(bits.div_ceil(64));
}

fn bitop(a: &[u64], b: &[u64], op: fn(u64, u64) -> u64) -> Vec<u64> {
    (0..a.len().max(b.len()))
        .map(|i| {
            op(
                a.get(i).copied().unwrap_or(0),
                b.get(i).copied().unwrap_or(0),
            )
        })
        .collect()
}

/// `n + 1` for a big `n` (`lean_nat_big_succ`).
pub fn big_succ(a: &Nat) -> Nat {
    let x = mag(a);
    build(x.len() + 1, |o| {
        slean_rt_core::nat::add_mag_into(&x, &[1], o)
    })
}

/// `a + b` (`lean_nat_big_add`).
pub fn big_add(a: &Nat, b: &Nat) -> Nat {
    let (x, y) = (mag(a), mag(b));
    build(x.len().max(y.len()) + 1, |o| {
        slean_rt_core::nat::add_mag_into(&x, &y, o)
    })
}

/// `a - b`, truncated at 0 (`lean_nat_big_sub`). As Lean, a boxed number is below any big one;
/// big numbers are normalized except ones a crafted .olean holds.
pub fn big_sub(a: &Nat, b: &Nat) -> Nat {
    if boxed(a) {
        return Nat::small(0);
    }
    let (x, y) = (mag(a), mag(b));
    if cmp_mag(&x, &y) == Ordering::Less {
        Nat::small(0)
    } else {
        build(x.len(), |o| slean_rt_core::nat::sub_mag_into(&x, &y, o))
    }
}

/// `a * b` (`lean_nat_big_mul`).
pub fn big_mul(a: &Nat, b: &Nat) -> Nat {
    let (x, y) = (mag(a), mag(b));
    if x.is_empty() || y.is_empty() {
        return Nat::small(0);
    }
    check_bits(bit_length(&x) + bit_length(&y) - 1);
    build(x.len() + y.len(), |o| {
        slean_rt_core::nat::mul_mag_into(&x, &y, o)
    })
}

/// `a * b` for two `usize`s whose product overflows a boxed number (`lean_nat_overflow_mul`).
pub fn overflow_mul(a: usize, b: usize) -> Nat {
    let p = (a as u128) * (b as u128);
    of(&[p as u64, (p >> 64) as u64])
}

/// `a / b`, 0 for `b = 0` (`lean_nat_big_div`).
pub fn big_div(a: &Nat, b: &Nat) -> Nat {
    if b.to_small() == Some(0) {
        return Nat::small(0);
    }
    let (x, y) = (mag(a), mag(b));
    if cmp_mag(&x, &y) == Ordering::Less {
        return Nat::small(0);
    }
    of(&divrem_mag(&x, &y).0)
}

/// `a % b`, `a` for `b = 0` (`lean_nat_big_mod`).
pub fn big_mod(a: &Nat, b: &Nat) -> Nat {
    if boxed(a) || b.to_small() == Some(0) {
        return a.clone();
    }
    let (x, y) = (mag(a), mag(b));
    if cmp_mag(&x, &y) == Ordering::Less {
        // a new number, not `a` itself, as `mpz_to_nat(a % b)` makes
        return of(&x);
    }
    of(&divrem_mag(&x, &y).1)
}

/// `a == b` when one of them is big (`lean_nat_big_eq`).
pub fn big_eq(a: &Nat, b: &Nat) -> bool {
    match (a.limbs(), b.limbs()) {
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

/// `a ≤ b` when one of them is big (`lean_nat_big_le`): a boxed number is below a big one.
pub fn big_le(a: &Nat, b: &Nat) -> bool {
    match (a.limbs(), b.limbs()) {
        (None, _) => true,
        (_, None) => false,
        (Some(x), Some(y)) => cmp_mag(x, y) != Ordering::Greater,
    }
}

/// `a < b` when one of them is big (`lean_nat_big_lt`).
pub fn big_lt(a: &Nat, b: &Nat) -> bool {
    match (a.limbs(), b.limbs()) {
        (None, _) => true,
        (_, None) => false,
        (Some(x), Some(y)) => cmp_mag(x, y) == Ordering::Less,
    }
}

/// `a &&& b` (`lean_nat_big_land`).
pub fn big_land(a: &Nat, b: &Nat) -> Nat {
    of(&bitop(&mag(a), &mag(b), |x, y| x & y))
}

/// `a ||| b` (`lean_nat_big_lor`).
pub fn big_lor(a: &Nat, b: &Nat) -> Nat {
    of(&bitop(&mag(a), &mag(b), |x, y| x | y))
}

/// `a ^^^ b` (`lean_nat_big_xor`).
pub fn big_xor(a: &Nat, b: &Nat) -> Nat {
    of(&bitop(&mag(a), &mag(b), |x, y| x ^ y))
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
            of(&shl_mag(&m, s))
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
        if bit_length(&m).saturating_sub(1) >= s {
            slean_rt_core::object::internal_panic(b"Nat.shiftr exponent is too big");
        }
        return Nat::small(0);
    }
    of(&shr_mag(&m, s))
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
    of(&pow_mag(&m, e))
}

/// `Nat.powMod b e m` (`lean_nat_powmod`): `b ^ e` for `m = 0`.
pub fn powmod(b: &Nat, e: &Nat, m: &Nat) -> Nat {
    if m.to_small() == Some(0) {
        return pow(b, e);
    }
    let m = mag(m);
    let mut base = divrem_mag(&mag(b), &m).1;
    let e = mag(e);
    let mut result = divrem_mag(&[1], &m).1;
    for i in 0..bit_length(&e) {
        if (e[i / 64] >> (i % 64)) & 1 == 1 {
            result = divrem_mag(&mul_mag(&result, &base), &m).1;
        }
        base = divrem_mag(&mul_mag(&base, &base), &m).1;
    }
    of(&result)
}

/// `Nat.gcd a b` (`lean_nat_gcd`).
pub fn gcd(a: &Nat, b: &Nat) -> Nat {
    if let (Some(mut x), Some(mut y)) = (a.to_small(), b.to_small()) {
        while y != 0 {
            (x, y) = (y, x % y);
        }
        return Nat::small(x);
    }
    of(&gcd_mag(&mag(a), &mag(b)))
}

/// `Nat.log2 a` (`lean_nat_log2`).
pub fn log2(a: &Nat) -> Nat {
    match a.to_small() {
        Some(0) => Nat::small(0),
        Some(n) => Nat::small((usize::BITS - 1 - n.leading_zeros()) as usize),
        None => Nat::small(bit_length(&mag(a)) - 1),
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

/// `i` as a sign and magnitude.
fn int_big(i: &Int) -> Big {
    match i.parts() {
        Some((neg, m)) => {
            let mut mag = m.to_vec();
            while mag.last() == Some(&0) {
                mag.pop();
            }
            Big {
                neg: neg && !mag.is_empty(),
                mag,
            }
        }
        None => Big::from_i64(i.to_small().expect("an Int without parts is boxed")),
    }
}

fn of_int(b: &Big) -> Int {
    Int::from_parts(b.neg, &b.mag)
}

/// `Int.toNat` of a big non-negative integer (`lean_big_int_to_nat`).
pub fn big_int_to_nat(a: &Int) -> Nat {
    of(&int_big(a).mag)
}

/// A `usize` too big for a boxed `Int` (`lean_big_size_t_to_int`).
pub fn big_size_t_to_int(n: usize) -> Int {
    of_int(&Big::from_u64(n as u64))
}

/// An `i64` too big for a boxed `Int` (`lean_big_int64_to_int`).
pub fn big_int64_to_int(n: i64) -> Int {
    of_int(&Big::from_i64(n))
}

/// `-a` for a big `a` (`lean_int_big_neg`).
pub fn int_big_neg(a: &Int) -> Int {
    of_int(&int_big(a).neg())
}

/// `a + b` (`lean_int_big_add`).
pub fn int_big_add(a: &Int, b: &Int) -> Int {
    of_int(&int_big(a).add(&int_big(b)))
}

/// `a - b` (`lean_int_big_sub`).
pub fn int_big_sub(a: &Int, b: &Int) -> Int {
    of_int(&int_big(a).sub(&int_big(b)))
}

/// `a * b` (`lean_int_big_mul`).
pub fn int_big_mul(a: &Int, b: &Int) -> Int {
    let (x, y) = (int_big(a), int_big(b));
    check_bits((bit_length(&x.mag) + bit_length(&y.mag)).saturating_sub(1));
    of_int(&x.mul(&y))
}

/// `Int.div a b` (T-division, rounding toward zero), 0 for `b = 0` (`lean_int_big_div`).
pub fn int_big_div(a: &Int, b: &Int) -> Int {
    let d = int_big(b);
    if d.is_zero() {
        return b.clone();
    }
    of_int(&int_big(a).tdiv_qr(&d).0)
}

/// `Int.mod a b` (T-rounding), `a` itself for `b = 0` (`lean_int_big_mod`).
pub fn int_big_mod(a: &Int, b: &Int) -> Int {
    let d = int_big(b);
    if d.is_zero() {
        return a.clone();
    }
    of_int(&int_big(a).tdiv_qr(&d).1)
}

/// `a / b` (Euclidean), 0 for `b = 0` (`lean_int_big_ediv`).
pub fn int_big_ediv(a: &Int, b: &Int) -> Int {
    let d = int_big(b);
    if d.is_zero() {
        return b.clone();
    }
    let (mut q, r) = int_big(a).tdiv_qr(&d);
    if r.neg {
        q = if !d.neg {
            q.sub(&Big::from_u64(1))
        } else {
            q.add(&Big::from_u64(1))
        };
    }
    of_int(&q)
}

/// `a % b` (Euclidean), `a` itself for `b = 0` (`lean_int_big_emod`).
pub fn int_big_emod(a: &Int, b: &Int) -> Int {
    let d = int_big(b);
    if d.is_zero() {
        return a.clone();
    }
    let (_, mut r) = int_big(a).tdiv_qr(&d);
    if r.neg {
        r = if !d.neg { r.add(&d) } else { r.sub(&d) };
    }
    of_int(&r)
}

/// `a == b` when one of them is big (`lean_int_big_eq`): a boxed integer never equals a big one.
pub fn int_big_eq(a: &Int, b: &Int) -> bool {
    a.parts().is_some() && b.parts().is_some() && int_big(a).cmp(&int_big(b)) == Ordering::Equal
}

/// `a ≤ b` when one of them is big (`lean_int_big_le`).
pub fn int_big_le(a: &Int, b: &Int) -> bool {
    int_big(a).cmp(&int_big(b)) != Ordering::Greater
}

/// `a < b` when one of them is big (`lean_int_big_lt`).
pub fn int_big_lt(a: &Int, b: &Int) -> bool {
    int_big(a).cmp(&int_big(b)) == Ordering::Less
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

/// Whether a big number's object is negative. A `Nat` is never negative, except an `Int` cast to
/// `Nat` (`unsafeCast`), whose object keeps its sign, as the `Int` stored in an .olean does.
fn mpz_neg(a: &Nat) -> bool {
    Int::from_obj(a.clone().into_obj())
        .parts()
        .is_some_and(|(neg, _)| neg)
}

/// `UInt64.ofNat a` for a big `a` (`lean_uint64_of_big_nat`; the 8-, 16- and 32-bit forms
/// truncate it): the low 64 bits in two's complement, of the signed value as GMP holds it
/// (Lean's `mpz::smod64`), so an `Int` cast to `Nat` hashes as in Lean.
pub fn uint64_of_big_nat(a: &Nat) -> u64 {
    low64(mpz_neg(a), &mag(a))
}

/// `USize.ofNat a` for a big `a` (`lean_usize_of_big_nat`).
pub fn usize_of_big_nat(a: &Nat) -> usize {
    mag(a).first().copied().unwrap_or(0) as usize
}

/// `Int64.ofInt a` for a big `a` (`lean_int64_of_big_int`; the 8-, 16- and 32-bit and `ISize`
/// forms truncate it).
pub fn int64_of_big_int(a: &Int) -> i64 {
    let b = int_big(a);
    low64(b.neg, &b.mag) as i64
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
    Nat::small(mag_trailing_zeros(&int_big(a).mag))
}

/// `Nat.extendedGcd a b` (`lean_nat_extended_gcd`): `extendedGcd.go a 1 0 b 0 1`
/// (Init/Data/Nat/ExtendedGcd.lean), the extended Euclidean algorithm on two rows (a remainder
/// and its coefficients of `a` and `b`), as the `Nat.ExtendedGcdResult` `⟨gcd, coeffA, coeffB⟩`.
/// Where Lean's runtime calls GMP's `mpz_gcdext` instead (both inputs nonzero and different, not
/// both below 2^16), GMP returns the same coefficients: outside those cases the last Euclidean
/// quotient is at least two, so these satisfy the bounds that make GMP's unique (object.cpp).
pub fn extended_gcd(a: &Nat, b: &Nat) -> lean_obj::Obj {
    let row = |m: &[u64]| Big {
        neg: false,
        mag: m.to_vec(),
    };
    // (r, s, t) and (r', s', t'), as `go r s t r' s' t'`
    let (mut r, mut s, mut t) = (row(&mag(a)), Big::from_u64(1), Big::from_u64(0));
    let (mut r2, mut s2, mut t2) = (row(&mag(b)), Big::from_u64(0), Big::from_u64(1));
    while !r.is_zero() {
        let (q, rem) = r2.tdiv_qr(&r);
        let s_next = s2.sub(&q.mul(&s));
        let t_next = t2.sub(&q.mul(&t));
        (r2, s2, t2) = (std::mem::replace(&mut r, rem), s, t);
        (s, t) = (s_next, t_next);
    }
    lean_obj::Obj::new_ctor(
        0,
        [
            of(&r2.mag).into_obj(),
            of_int(&s2).into_obj(),
            of_int(&t2).into_obj(),
        ],
        0,
    )
    .finish()
}
