//! Big natural numbers: the out-of-line `Nat` entries of Lean's runtime, which `lean.h`'s inline
//! functions call when an argument is a big number or a result overflows. Ported from
//! `src/runtime/object.cpp` and `src/runtime/mpz.cpp` of Lean v4.36.0 (Copyright Microsoft
//! Corporation, Apache 2.0), as slean-rt had them (crates/slean-rt/src/nat.rs), over lean-obj's
//! `Nat` limbs. Results are Lean's for every input, small or big, and so is which result is a
//! new object: `big_mod` of a smaller big number builds a new one, as `mpz_to_nat` does.

use lean_obj::Nat;
use slean_rt::nat::{bit_length, cmp_mag, divrem_mag, gcd_mag, mul_mag, pow_mag, shl_mag, shr_mag};
use std::borrow::Cow;
use std::cmp::Ordering;

/// The magnitude of `n`: its limbs, without leading zeros for a boxed number.
fn mag(n: &Nat) -> Cow<'_, [u64]> {
    match n.limbs() {
        Some(l) => Cow::Borrowed(l),
        None => match n.to_small() {
            Some(0) | None => Cow::Owned(Vec::new()),
            Some(v) => Cow::Owned(vec![v as u64]),
        },
    }
}

/// Whether `n` is boxed (a scalar), not a big number object.
fn boxed(n: &Nat) -> bool {
    n.limbs().is_none()
}

fn of(m: &[u64]) -> Nat {
    Nat::from_limbs(m)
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
    of(&slean_rt::nat::add_mag(&mag(a), &[1]))
}

/// `a + b` (`lean_nat_big_add`).
pub fn big_add(a: &Nat, b: &Nat) -> Nat {
    of(&slean_rt::nat::add_mag(&mag(a), &mag(b)))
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
        of(&slean_rt::nat::sub_mag(&x, &y))
    }
}

/// `a * b` (`lean_nat_big_mul`).
pub fn big_mul(a: &Nat, b: &Nat) -> Nat {
    let (x, y) = (mag(a), mag(b));
    if x.is_empty() || y.is_empty() {
        return Nat::small(0);
    }
    of(&mul_mag(&x, &y))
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
        Some(s) if s <= u32::MAX as usize => of(&shl_mag(&mag(a), s)),
        _ => slean_rt::object::internal_panic(b"Nat.shiftl exponent is too big"),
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
            slean_rt::object::internal_panic(b"Nat.shiftr exponent is too big");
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
            _ => slean_rt::object::internal_panic(b"Nat.pow exponent is too big"),
        },
    };
    let m = mag(a);
    if m.is_empty() {
        return Nat::small(if e == 0 { 1 } else { 0 });
    }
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

/// A `usize` too big for a boxed number (`lean_big_usize_to_nat`, `lean_big_uint64_to_nat`).
pub fn big_u64_to_nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
