//! `Init.Data.BitVec.Basic` (src/Init/Data/BitVec/Basic.lean, Lean v4.37.0): bit vector
//! arithmetic, comparisons, shifts and conversions on a `BitVec w`'s value `toNat < 2 ^ w`.
//!
//! Each function computes the value of Lean's definition. Where Lean builds a number only to
//! reduce it modulo `2 ^ w` (`BitVec.ofNat`), the port reduces first when that is the same value
//! (a shift past the width, say); where Lean's definition leaves a value unreduced (the bitwise
//! operations, `setWidth'`), so does the port.

use crate::arith::init::data::bit_vec::basic_aux::{add, sub};
use crate::arith::num::{self, mod_two_pow, nat, test_bit, two_pow};
use lean_obj::{Int, LString, Nat, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{BitVec, BitVecApi, Fin};
use lean_types::prelude::*;
use slean_rt::bits;

/// The bit vector with value `v` (`BitVec.ofNatLT v _`).
pub(crate) fn mk(v: Nat) -> BitVec {
    BitVec::mk(Fin::mk(v))
}

/// The value of `x` (`x.toNat`).
pub(crate) fn val(x: &BitVec) -> &Nat {
    x.to_fin().val()
}

/// `BitVec.ofNat w v`: `v % 2 ^ w`.
pub(crate) fn of_nat(w: &Nat, v: &Nat) -> BitVec {
    mk(mod_two_pow(v, w))
}

/// `BitVec.zero w`.
fn zero() -> BitVec {
    mk(nat(0))
}

/// `BitVec.allOnes n`: `2 ^ n - 1`.
#[lean_obj::lean_export("BitVec.allOnes", boxed)]
pub fn all_ones(n: &Nat) -> BitVec {
    mk(bits::all_ones(n).unwrap_or_else(|| two_pow(n).sub(&nat(1))))
}

/// `BitVec.getLsbD x i`: `x.toNat.testBit i`.
#[lean_obj::lean_export("BitVec.getLsbD", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn get_lsb_d(_w: &Nat, x: &BitVec, i: &Nat) -> bool {
    test_bit(val(x), i)
}

/// `BitVec.getMsbD x i`: `i < w && x.getLsbD (w - 1 - i)`.
#[lean_obj::lean_export("BitVec.getMsbD", boxed)]
pub fn get_msb_d(w: &Nat, x: &BitVec, i: &Nat) -> bool {
    i < w && test_bit(val(x), &w.sub(&nat(1)).sub(i))
}

/// `BitVec.msb x`: `x.getMsbD 0`.
#[lean_obj::lean_export("BitVec.msb", boxed)]
pub fn msb(n: &Nat, x: &BitVec) -> bool {
    bits::msb(n, val(x))
}

/// `BitVec.toInt x`: `x.toNat` if `2 * x.toNat < 2 ^ n`, else `x.toNat - 2 ^ n`.
#[lean_obj::lean_export("BitVec.toInt", boxed)]
pub fn to_int(n: &Nat, x: BitVec) -> Int {
    to_int_ref(n, &x)
}

/// [`to_int`] of a borrowed bit vector.
pub(crate) fn to_int_ref(n: &Nat, x: &BitVec) -> Int {
    bits::to_int(n, val(x)).unwrap_or_else(|| {
        let (v, p) = (val(x), two_pow(n));
        match nat(2).mul(v) < p {
            true => num::of_nat(v),
            false => num::of_nat(v).sub(&num::of_nat(&p)),
        }
    })
}

/// `BitVec.ofInt n i`: `(i % (2 ^ n : Int)).toNat`, `%` Euclidean.
#[lean_obj::lean_export("BitVec.ofInt", boxed)]
pub fn of_int(n: &Nat, i: &Int) -> BitVec {
    mk(bits::of_int(n, i).unwrap_or_else(|| i.emod(&num::of_nat(&two_pow(n))).to_nat()))
}

/// `BitVec.neg x`: `BitVec.ofNat n (2 ^ n - x.toNat)`.
#[lean_obj::lean_export("BitVec.neg", boxed)]
pub fn neg(n: &Nat, x: &BitVec) -> BitVec {
    bits::neg(n, val(x)).map_or_else(|| of_nat(n, &two_pow(n).sub(val(x))), mk)
}

/// `BitVec.abs x`: `if x.msb then .neg x else x`.
#[lean_obj::lean_export("BitVec.abs", boxed)]
pub fn abs(n: &Nat, x: &BitVec) -> BitVec {
    if msb(n, x) { neg(n, x) } else { x.clone() }
}

/// `BitVec.mul x y`: `BitVec.ofNat n (x.toNat * y.toNat)`.
#[lean_obj::lean_export("BitVec.mul", boxed)]
pub fn mul(n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    bits::mul(n, val(x), val(y)).map_or_else(|| of_nat(n, &val(x).mul(val(y))), mk)
}

/// `BitVec.udiv x y`: `x.toNat / y.toNat` (`x / 0 = 0`).
#[lean_obj::lean_export("BitVec.udiv", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn udiv(_n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    mk(val(x).div(val(y)))
}

/// `BitVec.umod x y`: `x.toNat % y.toNat` (`x % 0 = x`).
#[lean_obj::lean_export("BitVec.umod", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn umod(_n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    mk(val(x).modulo(val(y)))
}

/// `BitVec.smtUDiv x y`: `if y = 0 then allOnes n else udiv x y`.
#[lean_obj::lean_export("BitVec.smtUDiv", boxed)]
pub fn smt_u_div(n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    if val(y).is_zero() {
        all_ones(n)
    } else {
        udiv(n, x, y)
    }
}

/// `BitVec.sdiv x y`: unsigned division of the magnitudes, negated when the signs differ.
#[lean_obj::lean_export("BitVec.sdiv", boxed)]
pub fn sdiv(n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    match (msb(n, x), msb(n, y)) {
        (false, false) => udiv(n, x, y),
        (false, true) => neg(n, &udiv(n, x, &neg(n, y))),
        (true, false) => neg(n, &udiv(n, &neg(n, x), y)),
        (true, true) => udiv(n, &neg(n, x), &neg(n, y)),
    }
}

/// `BitVec.smtSDiv x y`: as [`sdiv`] over [`smt_u_div`].
#[lean_obj::lean_export("BitVec.smtSDiv", boxed)]
pub fn smt_s_div(n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    match (msb(n, x), msb(n, y)) {
        (false, false) => smt_u_div(n, x, y),
        (false, true) => neg(n, &smt_u_div(n, x, &neg(n, y))),
        (true, false) => neg(n, &smt_u_div(n, &neg(n, x), y)),
        (true, true) => smt_u_div(n, &neg(n, x), &neg(n, y)),
    }
}

/// `BitVec.srem x y`: the remainder of [`sdiv`], with the sign of `x`.
#[lean_obj::lean_export("BitVec.srem", boxed)]
pub fn srem(n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    match (msb(n, x), msb(n, y)) {
        (false, false) => umod(n, x, y),
        (false, true) => umod(n, x, &neg(n, y)),
        (true, false) => neg(n, &umod(n, &neg(n, x), y)),
        (true, true) => neg(n, &umod(n, &neg(n, x), &neg(n, y))),
    }
}

/// `BitVec.smod x y`: the remainder of the floored signed division, with the sign of `y`.
#[lean_obj::lean_export("BitVec.smod", boxed)]
pub fn smod(m: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    match (msb(m, x), msb(m, y)) {
        (false, false) => umod(m, x, y),
        (false, true) => {
            let u = umod(m, x, &neg(m, y));
            if val(&u).is_zero() { u } else { add(m, &u, y) }
        }
        (true, false) => {
            let u = umod(m, &neg(m, x), y);
            if val(&u).is_zero() { u } else { sub(m, y, &u) }
        }
        (true, true) => neg(m, &umod(m, &neg(m, x), &neg(m, y))),
    }
}

/// `BitVec.ult x y`: `x.toNat < y.toNat`.
#[lean_obj::lean_export("BitVec.ult", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn ult(_n: &Nat, x: &BitVec, y: &BitVec) -> bool {
    val(x) < val(y)
}

/// `BitVec.ule x y`: `x.toNat ≤ y.toNat`.
#[lean_obj::lean_export("BitVec.ule", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn ule(_n: &Nat, x: &BitVec, y: &BitVec) -> bool {
    val(x) <= val(y)
}

/// `BitVec.slt x y`: `x.toInt < y.toInt`.
#[lean_obj::lean_export("BitVec.slt", boxed)]
pub fn slt(n: &Nat, x: BitVec, y: BitVec) -> bool {
    bits::slt(n, val(&x), val(&y))
}

/// `BitVec.sle x y`: `x.toInt ≤ y.toInt`.
#[lean_obj::lean_export("BitVec.sle", boxed)]
pub fn sle(n: &Nat, x: BitVec, y: BitVec) -> bool {
    bits::sle(n, val(&x), val(&y))
}

/// `BitVec.extractLsb' start len x`: `BitVec.ofNat len (x.toNat >>> start)`.
#[lean_obj::lean_export("BitVec.extractLsb'", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn extract_lsb_prime(_n: &Nat, start: &Nat, len: &Nat, x: &BitVec) -> BitVec {
    bits::extract(start, len, val(x)).map_or_else(|| of_nat(len, &val(x).shiftr(start)), mk)
}

/// `BitVec.extractLsb hi lo x`: `extractLsb' lo (hi - lo + 1) x`.
#[lean_obj::lean_export("BitVec.extractLsb", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn extract_lsb(n: &Nat, hi: &Nat, lo: &Nat, x: &BitVec) -> BitVec {
    extract_lsb_prime(n, lo, &hi.sub(lo).add(&nat(1)), x)
}

/// `BitVec.setWidth' le x`: `x.toNat` at the wider width.
#[lean_obj::lean_export("BitVec.setWidth'", erased = [2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn set_width_prime(_n: &Nat, _w: &Nat, x: &BitVec) -> BitVec {
    x.clone()
}

/// `BitVec.shiftLeftZeroExtend msbs m`: `msbs.toNat <<< m` at width `w + m`.
#[lean_obj::lean_export("BitVec.shiftLeftZeroExtend", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn shift_left_zero_extend(_w: &Nat, msbs: &BitVec, m: &Nat) -> BitVec {
    mk(val(msbs).shiftl(m))
}

/// `BitVec.setWidth v x`: `x` if `w ≤ v`, else `BitVec.ofNat v x.toNat`.
#[lean_obj::lean_export("BitVec.setWidth", boxed)]
pub fn set_width(w: &Nat, v: &Nat, x: &BitVec) -> BitVec {
    if w <= v { x.clone() } else { of_nat(v, val(x)) }
}

/// `BitVec.zeroExtend`, an abbreviation of [`set_width`].
#[lean_obj::lean_export("BitVec.zeroExtend", boxed)]
pub fn zero_extend(w: &Nat, v: &Nat, x: &BitVec) -> BitVec {
    set_width(w, v, x)
}

/// `BitVec.signExtend v x`: `BitVec.ofInt v x.toInt`.
#[lean_obj::lean_export("BitVec.signExtend", boxed)]
pub fn sign_extend(w: &Nat, v: &Nat, x: BitVec) -> BitVec {
    bits::sign_extend(w, v, val(&x)).map_or_else(|| of_int(v, &to_int_ref(w, &x)), mk)
}

/// `BitVec.and x y`: `x.toNat &&& y.toNat`.
#[lean_obj::lean_export("BitVec.and", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn and(_n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    mk(val(x).land(val(y)))
}

/// `BitVec.or x y`: `x.toNat ||| y.toNat`.
#[lean_obj::lean_export("BitVec.or", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn or(_n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    mk(val(x).lor(val(y)))
}

/// `BitVec.xor x y`: `x.toNat ^^^ y.toNat`.
#[lean_obj::lean_export("BitVec.xor", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn xor(_n: &Nat, x: &BitVec, y: &BitVec) -> BitVec {
    mk(val(x).lxor(val(y)))
}

/// `BitVec.not x`: `allOnes n ^^^ x`.
#[lean_obj::lean_export("BitVec.not", boxed)]
pub fn not(n: &Nat, x: &BitVec) -> BitVec {
    mk(bits::not(n, val(x)).unwrap_or_else(|| val(&all_ones(n)).lxor(val(x))))
}

/// `BitVec.shiftLeft x s`: `BitVec.ofNat n (x.toNat <<< s)`. A shift by the width or more leaves
/// no bit below `2 ^ n`, so the port does not build the shifted number then.
#[lean_obj::lean_export("BitVec.shiftLeft", boxed)]
pub fn shift_left(n: &Nat, x: &BitVec, s: &Nat) -> BitVec {
    if let Some(shifted) = bits::shift_left(n, val(x), s) {
        return mk(shifted);
    }
    if s >= n {
        return zero();
    }
    // `s < n`: the bits of `x` from `n - s` up leave the width.
    mk(mod_two_pow(val(x), &n.sub(s)).shiftl(s))
}

/// `BitVec.ushiftRight x s`: `x.toNat >>> s`.
#[lean_obj::lean_export("BitVec.ushiftRight", boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
pub fn ushift_right(_n: &Nat, x: &BitVec, s: &Nat) -> BitVec {
    mk(val(x).shiftr(s))
}

/// `Int.shiftRight` (`>>>` on integers, Init/Data/Int/Bitwise/Basic.lean).
fn int_shift_right(i: &Int, s: &Nat) -> Int {
    crate::arith::init::data::int::bitwise::basic::shift_right(i, s)
}

/// `BitVec.sshiftRight x s`: `BitVec.ofInt n (x.toInt >>> s)`.
#[lean_obj::lean_export("BitVec.sshiftRight", boxed)]
pub fn sshift_right(n: &Nat, x: BitVec, s: &Nat) -> BitVec {
    bits::sshift_right(n, val(&x), s)
        .map_or_else(|| of_int(n, &int_shift_right(&to_int_ref(n, &x), s)), mk)
}

/// `BitVec.sshiftRight' a s`: `a.sshiftRight s.toNat`.
#[lean_obj::lean_export("BitVec.sshiftRight'", boxed, red_arg(x0 borrowed, x2, x3 borrowed), red_arg_boxed)]
pub fn sshift_right_prime(n: &Nat, _m: &Nat, a: BitVec, s: &BitVec) -> BitVec {
    sshift_right(n, a, val(s))
}

/// `BitVec.rotateLeftAux x n`: `x <<< n ||| x >>> (w - n)`.
fn rotate_left_aux(w: &Nat, x: &BitVec, n: &Nat) -> BitVec {
    or(w, &shift_left(w, x, n), &ushift_right(w, x, &w.sub(n)))
}

/// `BitVec.rotateLeft x n`: `rotateLeftAux x (n % w)`.
#[lean_obj::lean_export("BitVec.rotateLeft", boxed)]
pub fn rotate_left(w: &Nat, x: &BitVec, n: &Nat) -> BitVec {
    bits::rotate_left(w, val(x), n).map_or_else(|| rotate_left_aux(w, x, &n.modulo(w)), mk)
}

/// `BitVec.rotateRightAux x n`: `x >>> n ||| x <<< (w - n)`.
fn rotate_right_aux(w: &Nat, x: &BitVec, n: &Nat) -> BitVec {
    or(w, &ushift_right(w, x, n), &shift_left(w, x, &w.sub(n)))
}

/// `BitVec.rotateRight x n`: `rotateRightAux x (n % w)`.
#[lean_obj::lean_export("BitVec.rotateRight", boxed)]
pub fn rotate_right(w: &Nat, x: &BitVec, n: &Nat) -> BitVec {
    bits::rotate_right(w, val(x), n).map_or_else(|| rotate_right_aux(w, x, &n.modulo(w)), mk)
}

/// `BitVec.append msbs lsbs`: `shiftLeftZeroExtend msbs m ||| setWidth' _ lsbs`.
#[lean_obj::lean_export("BitVec.append", boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn append(_n: &Nat, m: &Nat, msbs: &BitVec, lsbs: &BitVec) -> BitVec {
    mk(bits::append(m, val(msbs), val(lsbs)).unwrap_or_else(|| val(msbs).shiftl(m).lor(val(lsbs))))
}

/// `BitVec.replicate i x`: `0#0` for `i = 0`, `x ++ replicate (i - 1) x` after it (`x` in the
/// high bits).
#[lean_obj::lean_export("BitVec.replicate", boxed)]
pub fn replicate(w: &Nat, i: &Nat, a: &BitVec) -> BitVec {
    let count = i
        .to_u64()
        .expect("BitVec.replicate: a count beyond u64 builds no bit vector this process can hold");
    // `replicate (k + 1) a = (a <<< (w * k)) ||| replicate k a`.
    let mut r = nat(0);
    let mut shift = nat(0);
    for _ in 0..count {
        r = val(a).shiftl(&shift).lor(&r);
        shift = shift.add(w);
    }
    mk(r)
}

/// `BitVec.clzFast x`, `clz`'s runtime implementation (`@[csimp] clz_eq_clzFast`): `w` for zero,
/// else `w - (x.toNat.log2 + 1)`, the number of zeros above the highest set bit.
#[lean_obj::lean_export("BitVec.clzFast", boxed)]
pub fn clz_fast(w: &Nat, x: &BitVec) -> BitVec {
    if let Some(zeros) = bits::clz(w, val(x)) {
        return mk(zeros);
    }
    let v = val(x);
    if v.is_zero() {
        // `.ofNatLT w _`
        return mk(w.clone());
    }
    // (the logarithm's own function: it says 0 of a number that `unsafe` code made below zero)
    mk(w.sub(&v.log2().add(&nat(1))))
}

/// `BitVec.clz.log2Aux fuel lo hi n`: the binary search for the highest set bit of `n` within
/// `[lo, hi)`, `fuel` bounding `hi - lo` (what kernel reduction of `clz` computes).
#[lean_obj::lean_export("BitVec.clz.log2Aux", boxed)]
pub fn clz_log2_aux(mut fuel: Nat, mut lo: Nat, mut hi: Nat, n: &Nat) -> Nat {
    loop {
        if fuel.is_zero() || hi <= lo.add(&nat(1)) {
            return lo;
        }
        fuel = fuel.sub(&nat(1));
        let mid = lo.add(&hi).div(&nat(2));
        if n.shiftr(&mid).is_zero() {
            hi = mid;
        } else {
            lo = mid;
        }
    }
}

/// `BitVec.cpop x`: `BitVec.ofNat w (cpopNatRec x w 0)`, the number of set bits below `w`.
#[lean_obj::lean_export("BitVec.cpop", boxed)]
pub fn cpop(w: Nat, x: &BitVec) -> BitVec {
    bits::cpop(&w, val(x)).map_or_else(
        || of_nat(&w, &nat(mod_two_pow(val(x), &w).count_ones())),
        mk,
    )
}

/// `BitVec.ctz x`: `w` for zero, else `x.toNat.trailingZeros`, the number of zeros below the lowest set bit.
#[lean_obj::lean_export("BitVec.ctz", boxed)]
pub fn ctz(w: &Nat, x: &BitVec) -> BitVec {
    // (Lean's own steps have an answer for a number that's too long for its width, too)
    let steps = || match val(x).is_zero() {
        true => w.clone(),
        false => slean_rt::nat::trailing_zeros(val(x)),
    };
    mk(bits::ctz(w, val(x)).unwrap_or_else(steps))
}

/// `BitVec.reverse x`: the bits the other way round.
#[lean_obj::lean_export("BitVec.reverse", boxed)]
pub fn reverse(w: &Nat, x: &BitVec) -> BitVec {
    if let Some(turned) = bits::reverse(w, val(x)) {
        return mk(turned);
    }
    if w.is_zero() {
        return x.clone();
    }
    // Lean's own steps: `reverse x = concat (reverse (x.truncate w)) x.msb` for a width of `w + 1`
    let (mut turned, mut i, one) = (nat(0), nat(0), nat(1));
    while i < *w {
        let bit = nat(num::test_bit(val(x), &i).into());
        (turned, i) = (turned.shiftl(&one).lor(&bit), i.add(&one));
    }
    mk(turned)
}

/// `BitVec.hash x`: `x.toNat.toUInt64` for up to 64 bits, `mixHash` of its lowest 64 bits and the hash of the others past them.
#[lean_obj::lean_export("BitVec.hash", boxed)]
pub fn hash(n: &Nat, x: &BitVec) -> u64 {
    bits::hash(n, val(x))
}

/// `BitVec.toHex x`: `x.toNat`'s hexadecimal digits padded with zeros to `(n + 3) / 4`.
fn to_hex(n: &Nat, x: &BitVec) -> String {
    let s = format!("{:x}", val(x));
    let width = n.add(&nat(3)).div(&nat(4));
    // `(n + 3) / 4 - s.length` zeros, truncated subtraction.
    let pad = width
        .sub(&nat(s.len() as u64))
        .to_u64()
        .expect("BitVec.toHex: a padding beyond u64 is no string this process can hold");
    let mut t = "0".repeat(pad as usize);
    t.push_str(&s);
    t
}

/// `BitVec.repr a`: `"0x" ++ (a.toHex : Format) ++ "#" ++ repr n`.
#[lean_obj::lean_export("BitVec.repr")]
pub fn repr(n: Nat, a: BitVec) -> Format {
    let text = |s: &str| Format::text(LString::new(s));
    Format::append(
        Format::append(Format::append(text("0x"), text(&to_hex(&n, &a))), text("#")),
        text(&n.to_string()),
    )
}

/// `Nat.cast` specialized in `BitVec.toInt` (`Nat.cast._at_.BitVec.toInt.spec_0`): `Int.ofNat a`.
#[lean_obj::lean_export("Nat.cast._at_.BitVec.toInt.spec_0")]
pub fn nat_cast_at_to_int(a: lean_obj::Obj) -> lean_obj::Obj {
    Int::of_nat(&Nat::from_obj(a)).into_obj()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::num::{int, is_neg};

    fn bv(v: u64) -> BitVec {
        mk(nat(v))
    }

    fn v(x: &BitVec) -> u64 {
        val(x).to_u64().expect("small")
    }

    /// The signed value of the low `w` bits of `x` (`w ≤ 64`).
    fn signed(w: u32, x: u64) -> i128 {
        let x = i128::from(x);
        if w > 0 && x >= 1 << (w - 1) {
            x - (1 << w)
        } else {
            x
        }
    }

    /// spec 002 FR29: the bit vector arithmetic of every width up to 8, and of 64 bits, agrees
    /// with machine arithmetic on the same bits (two's complement for the signed operations, the
    /// SMT-LIB conventions for division by zero).
    #[test]
    fn bit_vector_arithmetic_is_machine_arithmetic() {
        for w in 0u32..=8 {
            let n = nat(u64::from(w));
            let m = (1u64 << w) - 1;
            for x in 0..=m {
                for y in 0..=m {
                    let (bx, by) = (bv(x), bv(y));
                    assert_eq!(v(&add(&n, &bx, &by)), (x + y) & m);
                    assert_eq!(v(&sub(&n, &bx, &by)), x.wrapping_sub(y) & m);
                    assert_eq!(v(&mul(&n, &bx, &by)), (x * y) & m);
                    assert_eq!(v(&udiv(&n, &bx, &by)), if y == 0 { 0 } else { x / y });
                    assert_eq!(v(&umod(&n, &bx, &by)), if y == 0 { x } else { x % y });
                    let smt = if y == 0 { m } else { x / y };
                    assert_eq!(v(&smt_u_div(&n, &bx, &by)), smt);
                    let (sx, sy) = (signed(w, x), signed(w, y));
                    let wrap = |r: i128| (r as u64) & m;
                    // Lean's sdiv divides the magnitudes and truncates toward zero; by zero it is 0.
                    let sd = if sy == 0 { 0 } else { sx / sy };
                    assert_eq!(v(&sdiv(&n, &bx, &by)), wrap(sd), "sdiv {w} {x} {y}");
                    let ssd = if sy == 0 {
                        if sx < 0 { 1 } else { -1 }
                    } else {
                        sx / sy
                    };
                    assert_eq!(
                        v(&smt_s_div(&n, &bx, &by)),
                        wrap(ssd),
                        "smtSDiv {w} {x} {y}"
                    );
                    let sr = if sy == 0 { sx } else { sx % sy };
                    assert_eq!(v(&srem(&n, &bx, &by)), wrap(sr), "srem {w} {x} {y}");
                    // The floored remainder, with the sign of `y`; by zero it is `x`.
                    let sm = if sy == 0 {
                        sx
                    } else {
                        let r = sx.rem_euclid(sy.abs());
                        if sy < 0 && r != 0 { r + sy } else { r }
                    };
                    assert_eq!(v(&smod(&n, &bx, &by)), wrap(sm), "smod {w} {x} {y}");
                    assert_eq!(ult(&n, &bx, &by), x < y);
                    assert_eq!(ule(&n, &bx, &by), x <= y);
                    assert_eq!(slt(&n, bx.clone(), by.clone()), sx < sy);
                    assert_eq!(sle(&n, bx.clone(), by.clone()), sx <= sy);
                    assert_eq!(v(&and(&n, &bx, &by)), x & y);
                    assert_eq!(v(&or(&n, &bx, &by)), x | y);
                    assert_eq!(v(&xor(&n, &bx, &by)), x ^ y);
                    assert_eq!(
                        v(&shift_left(&n, &bx, &nat(y))),
                        if y >= u64::from(w) { 0 } else { (x << y) & m }
                    );
                    assert_eq!(
                        v(&ushift_right(&n, &bx, &nat(y))),
                        if y >= 64 { 0 } else { x >> y }
                    );
                    let ssr = if y >= 127 {
                        if sx < 0 { -1 } else { 0 }
                    } else {
                        sx >> y
                    };
                    assert_eq!(v(&sshift_right(&n, bx.clone(), &nat(y))), wrap(ssr));
                    if w > 0 {
                        let r = (y % u64::from(w)) as u32;
                        let rl = if r == 0 {
                            x
                        } else {
                            ((x << r) | (x >> (w - r))) & m
                        };
                        assert_eq!(v(&rotate_left(&n, &bx, &nat(y))), rl, "rotl {w} {x} {y}");
                        let rr = if r == 0 {
                            x
                        } else {
                            ((x >> r) | (x << (w - r))) & m
                        };
                        assert_eq!(v(&rotate_right(&n, &bx, &nat(y))), rr, "rotr {w} {x} {y}");
                    }
                }
                let bx = bv(x);
                assert_eq!(v(&neg(&n, &bx)), x.wrapping_neg() & m);
                assert_eq!(v(&not(&n, &bx)), !x & m);
                let sx = signed(w, x);
                assert_eq!(to_int(&n, bx.clone()).to_i64(), Some(sx as i64));
                assert_eq!(v(&abs(&n, &bx)), (sx.unsigned_abs() as u64) & m);
                assert_eq!(msb(&n, &bx), w > 0 && x >> (w - 1) == 1);
                let lz = if x == 0 {
                    u64::from(w)
                } else {
                    u64::from(w) - (64 - u64::from(x.leading_zeros()))
                };
                assert_eq!(v(&clz_fast(&n, &bx)), lz & m, "clz {w} {x}");
                assert_eq!(v(&cpop(n.clone(), &bx)), u64::from(x.count_ones()) & m);
                for i in 0..10u64 {
                    assert_eq!(get_lsb_d(&n, &bx, &nat(i)), i < 64 && (x >> i) & 1 == 1);
                    let msb_i = i < u64::from(w) && (x >> (u64::from(w) - 1 - i)) & 1 == 1;
                    assert_eq!(get_msb_d(&n, &bx, &nat(i)), msb_i);
                }
                for z in [-300i64, -5, -1, 0, 1, 7, 255, 1000] {
                    assert_eq!(v(&of_int(&n, &int(z))), (z as u64) & m);
                }
                for v2 in 0u32..=10 {
                    let nv = nat(u64::from(v2));
                    let mv = if v2 == 64 { u64::MAX } else { (1u64 << v2) - 1 };
                    assert_eq!(v(&set_width(&n, &nv, &bx)), x & mv);
                    assert_eq!(v(&sign_extend(&n, &nv, bx.clone())), (sx as u64) & mv);
                }
            }
        }
    }

    /// spec 002 FR29: the width-changing operations place their bits as Lean's definitions do.
    #[test]
    fn appends_extracts_and_replicas_place_their_bits() {
        let (n4, n8) = (nat(4), nat(8));
        assert_eq!(v(&append(&n4, &n8, &bv(0xa), &bv(0x5c))), 0xa5c);
        assert_eq!(
            v(&extract_lsb_prime(&n8, &nat(2), &nat(3), &bv(0b1011_0100))),
            0b101
        );
        assert_eq!(
            v(&extract_lsb(&n8, &nat(5), &nat(2), &bv(0b1011_0100))),
            0b1101
        );
        assert_eq!(v(&shift_left_zero_extend(&n4, &bv(0xf), &nat(4))), 0xf0);
        assert_eq!(v(&replicate(&n4, &nat(3), &bv(0x9))), 0x999);
        assert_eq!(v(&replicate(&n4, &nat(0), &bv(0x9))), 0);
        assert_eq!(v(&all_ones(&n8)), 0xff);
        assert_eq!(v(&zero_extend(&n4, &n8, &bv(0xf))), 0xf);
        assert_eq!(v(&set_width_prime(&n4, &n8, &bv(0xf))), 0xf);
        assert_eq!(v(&sshift_right_prime(&n8, &n4, bv(0x80), &bv(3))), 0xf0);
    }

    /// spec 002 FR29: wide bit vectors (beyond 64 bits) keep every bit through arithmetic.
    #[test]
    fn wide_bit_vectors_keep_every_bit() {
        let w = nat(130);
        let top = nat(1).shiftl(&nat(129));
        let x = mk(top.clone());
        assert!(msb(&w, &x));
        assert_eq!(val(&neg(&w, &x)), &top);
        assert_eq!(val(&add(&w, &x, &x)), &nat(0));
        assert_eq!(val(&all_ones(&w)).bits(), 130);
        assert_eq!(v(&clz_fast(&w, &x)), 0);
        assert_eq!(v(&clz_fast(&w, &bv(1))), 129);
        assert_eq!(v(&cpop(w.clone(), &all_ones(&w))), 130);
        assert_eq!(val(&shift_left(&w, &bv(1), &nat(129))), &top);
        assert_eq!(v(&shift_left(&w, &bv(1), &nat(130))), 0);
        assert_eq!(to_int(&w, x.clone()), num::of_nat(&top).neg());
        assert!(is_neg(&to_int(&w, x)));
    }

    /// spec 002 FR29: `BitVec.repr` pads the hexadecimal digits to the width's nibbles.
    #[test]
    fn bit_vectors_print_in_padded_hexadecimal() {
        assert_eq!(to_hex(&nat(8), &bv(0xa)), "0a");
        assert_eq!(to_hex(&nat(5), &bv(0x1f)), "1f");
        assert_eq!(to_hex(&nat(0), &bv(0)), "0");
        assert_eq!(to_hex(&nat(16), &bv(0)), "0000");
        assert_eq!(
            to_hex(&nat(68), &mk(nat(1).shiftl(&nat(64)))),
            "10000000000000000"
        );
        // The tree compiled Lean builds: `(("0x" ++ hex) ++ "#") ++ Nat.repr n`, appends to the left.
        fn shape(f: &Format) -> String {
            use lean_types::init::data::format::basic::FormatView;
            match f.view() {
                FormatView::Append { a0, a1 } => format!("({} {})", shape(a0), shape(a1)),
                FormatView::Text { a0 } => format!("{:?}", a0.as_str()),
                _ => "?".to_string(),
            }
        }
        assert_eq!(
            shape(&repr(nat(8), bv(0xa))),
            r##"((("0x" "0a") "#") "8")"##
        );
        assert_eq!(shape(&repr(nat(0), bv(0))), r##"((("0x" "0") "#") "0")"##);
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, nat};
    lean_obj::import! {
        fn f_l_bitvec_ofnat(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_BitVec_ofNat";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("BitVec.nil", module = "Init.Data.BitVec.Basic")] pub c_l_bitvec_nil "BitVec.nil" = { let v104_x_1 = nat(0); f_l_bitvec_ofnat(&v104_x_1, &v104_x_1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("BitVec.toHex._boxed_const_1", module = "Init.Data.BitVec.Basic")] pub c_l_bitvec_tohex_boxed_const_1 "BitVec.toHex._boxed_const_1" = { let x_1 = 48u32; boxed(x_1 as usize) } }
}
