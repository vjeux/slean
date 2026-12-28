//! `Init.Data.Rat.Basic` (src/Init/Data/Rat/Basic.lean, Lean v4.36.0): rational numbers in reduced
//! form (`num` and `den` coprime, `den > 0`), with Lean's normalizing arithmetic.
//!
//! A reduced fraction is unique, so each result is the one Lean's definition builds; the port
//! follows Lean's steps (the gcd shortcuts of `Rat.add`, `Rat.sub` and `Rat.mul`) all the same. The engine
//! has such a number in its own form ([`slean_base::rational`]).

use crate::arith::num::{int, int_pow, is_neg, is_zero, nat, of_nat, sign};
use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::data::rat::basic::Rat;
use lean_types::prelude::*;
use slean_base::number::{Integer, Natural};
use slean_base::rational::Rational;
use std::cmp::Ordering;

/// `{ num, den }`, already reduced.
fn mk(num: Int, den: Nat) -> Rat {
    Rat::mk(num, den)
}

/// `r` in the engine's form.
pub fn rational(r: &Rat) -> Rational {
    Rational::of_parts(Integer::from(r.num()), Natural::from(r.den()))
}

/// `r` as Lean has it.
pub fn lean_rat(r: &Rational) -> Rat {
    mk(Int::from(r.numerator()), Nat::from(r.denominator()))
}

/// `Rat.maybeNormalize num den g`: `{ num, den }` if `g = 1`, else both divided by `g`.
fn maybe_normalize(num: Int, den: Nat, g: &Nat) -> Rat {
    if *g == nat(1) {
        mk(num, den)
    } else {
        mk(num.ediv(&of_nat(g)), den.div(g))
    }
}

/// `Rat.normalize num den`: divided by `num.natAbs.gcd den`.
fn normalize(num: Int, den: Nat) -> Rat {
    let g = num.nat_abs().gcd(&den);
    maybe_normalize(num, den, &g)
}

/// `mkRat num den`: `0` if `den = 0`, else `Rat.normalize num den`.
#[lean_obj::lean_export("mkRat")]
pub fn mk_rat(num: Int, den: Nat) -> Rat {
    if den.is_zero() {
        mk(int(0), nat(1))
    } else {
        normalize(num, den)
    }
}

/// `Rat.ofScientific m s e`: `Rat.normalize m (10 ^ e)` for `s`, else the natural number `m * 10 ^ e`
/// (`{ num := m * 10 ^ e, den := 1 }`).
#[lean_obj::lean_export("Rat.ofScientific", boxed)]
pub fn of_scientific(m: Nat, s: bool, e: &Nat) -> Rat {
    let p = nat(10).pow(e);
    if s {
        normalize(of_nat(&m), p)
    } else {
        of_int(of_nat(&m.mul(&p)))
    }
}

/// `Rat.ofInt num`: `{ num, den := 1 }`.
#[lean_obj::lean_export("Rat.ofInt")]
pub fn of_int(num: Int) -> Rat {
    mk(num, nat(1))
}

/// `Rat.instNatCast`'s `natCast n` (`Rat.instNatCast._lam_0`, untyped as compiled lambdas are):
/// `Rat.ofInt n`.
#[lean_obj::lean_export("Rat.instNatCast._lam_0")]
pub fn inst_nat_cast_lam(n: Obj) -> Obj {
    of_int(of_nat(&Nat::from_obj(n))).into_obj()
}

/// `Rat.blt a b`: `a < b`, deciding by signs before cross-multiplying.
fn blt(a: &Rat, b: &Rat) -> bool {
    let (an, bn) = (a.num(), b.num());
    if is_neg(an) && !is_neg(bn) {
        true
    } else if is_zero(an) {
        sign(bn) == Ordering::Greater
    } else if sign(an) == Ordering::Greater && sign(bn) != Ordering::Greater {
        false
    } else {
        an.mul(&of_nat(b.den())) < bn.mul(&of_nat(a.den()))
    }
}

/// `Decidable (a < b)`: `a.blt b`.
#[lean_obj::lean_export("Rat.instDecidableLt", boxed)]
pub fn inst_decidable_lt(a: Rat, b: Rat) -> bool {
    blt(&a, &b)
}

/// `Decidable (a ≤ b)`: `b.blt a = false`.
#[lean_obj::lean_export("Rat.instDecidableLe", boxed)]
pub fn inst_decidable_le(a: Rat, b: Rat) -> bool {
    !blt(&b, &a)
}

/// `instDecidableEqRat`'s `decEq` (derived): the numerators, then the denominators.
pub fn dec_eq(x: &Rat, y: &Rat) -> bool {
    x.num() == y.num() && x.den() == y.den()
}

/// `Rat.mul a b`: the cross gcds cancelled before multiplying.
#[lean_obj::lean_export("Rat.mul", boxed)]
pub fn mul(a: &Rat, b: Rat) -> Rat {
    let g1 = a.num().nat_abs().gcd(b.den());
    let g2 = b.num().nat_abs().gcd(a.den());
    let num = a.num().ediv(&of_nat(&g1)).mul(&b.num().ediv(&of_nat(&g2)));
    let den = a.den().div(&g2).mul(&b.den().div(&g1));
    mk(num, den)
}

/// `Rat.inv a`: `{ num := -den, den := |num| }` for a negative `a`, `{ num := den, den := num }` for
/// a positive one, `a` for `0`.
#[lean_obj::lean_export("Rat.inv")]
pub fn inv(a: Rat) -> Rat {
    match sign(a.num()) {
        Ordering::Less => mk(of_nat(a.den()).neg(), a.num().nat_abs()),
        Ordering::Greater => mk(of_nat(a.den()), a.num().nat_abs()),
        Ordering::Equal => a,
    }
}

/// `Rat.pow q n`: `{ num := q.num ^ n, den := q.den ^ n }`.
#[lean_obj::lean_export("Rat.pow", boxed)]
pub fn pow(q: Rat, n: &Nat) -> Rat {
    mk(int_pow(q.num(), n), q.den().pow(n))
}

/// `Rat.zpow q i`: `q ^ i` for `i ≥ 0`, `(q ^ (n + 1))⁻¹` for `i = -[n+1]`.
#[lean_obj::lean_export("Rat.zpow", boxed)]
pub fn zpow(q: Rat, i: &Int) -> Rat {
    if is_neg(i) {
        inv(pow(q, &i.nat_abs()))
    } else {
        pow(q, &i.to_nat())
    }
}

/// `Rat.div a b`: `a * b.inv`.
#[lean_obj::lean_export("Rat.div", boxed)]
pub fn div(a: &Rat, b: Rat) -> Rat {
    mul(a, inv(b))
}

/// `Rat.add` and `Rat.sub`: `g := a.den.gcd b.den`; if `g = 1` the cross sum over `a.den * b.den`,
/// else over `(a.den / g) * b.den`, normalized by `num.natAbs.gcd g`.
fn add_sub(a: &Rat, b: &Rat, op: fn(&Int, &Int) -> Int) -> Rat {
    let g = a.den().gcd(b.den());
    if g == nat(1) {
        let num = op(
            &a.num().mul(&of_nat(b.den())),
            &b.num().mul(&of_nat(a.den())),
        );
        return mk(num, a.den().mul(b.den()));
    }
    let ad = a.den().div(&g);
    let den = ad.mul(b.den());
    let num = op(
        &a.num().mul(&of_nat(&b.den().div(&g))),
        &b.num().mul(&of_nat(&ad)),
    );
    let g1 = num.nat_abs().gcd(&g);
    maybe_normalize(num, den, &g1)
}

/// `Rat.add a b`.
#[lean_obj::lean_export("Rat.add")]
pub fn add(a: Rat, b: Rat) -> Rat {
    add_sub(&a, &b, Int::add)
}

/// `Rat.sub a b`.
#[lean_obj::lean_export("Rat.sub")]
pub fn sub(a: Rat, b: Rat) -> Rat {
    add_sub(&a, &b, Int::sub)
}

/// `Rat.neg a`: `{ a with num := -a.num }`.
#[lean_obj::lean_export("Rat.neg")]
pub fn neg(a: Rat) -> Rat {
    mk(a.num().neg(), a.den().clone())
}

/// `Rat.floor a`: `a.num` if `a.den = 1`, else `a.num / a.den` (`/` Euclidean).
#[lean_obj::lean_export("Rat.floor")]
pub fn floor(a: Rat) -> Int {
    if *a.den() == nat(1) {
        a.num().clone()
    } else {
        a.num().ediv(&of_nat(a.den()))
    }
}

/// `Rat.ceil a`: `a.num` if `a.den = 1`, else `a.num / a.den + 1`.
#[lean_obj::lean_export("Rat.ceil")]
pub fn ceil(a: Rat) -> Int {
    if *a.den() == nat(1) {
        a.num().clone()
    } else {
        a.num().ediv(&of_nat(a.den())).add(&int(1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR29: `Rat.ofScientific m s e` is `m / 10 ^ e` reduced for `s`, else `m * 10 ^ e`.
    #[test]
    fn scientific_literals_are_reduced_fractions() {
        assert_eq!(parts(&of_scientific(nat(123), true, &nat(2))), (123, 100));
        assert_eq!(parts(&of_scientific(nat(5), true, &nat(1))), (1, 2));
        assert_eq!(parts(&of_scientific(nat(2500), true, &nat(3))), (5, 2));
        assert_eq!(parts(&of_scientific(nat(0), true, &nat(4))), (0, 1));
        assert_eq!(parts(&of_scientific(nat(7), false, &nat(3))), (7000, 1));
        assert_eq!(parts(&of_scientific(nat(7), false, &nat(0))), (7, 1));
    }

    fn q(n: i64, d: u64) -> Rat {
        mk_rat(int(n), nat(d))
    }

    fn parts(r: &Rat) -> (i64, u64) {
        (
            r.num().to_i64().expect("small"),
            r.den().to_u64().expect("small"),
        )
    }

    fn gcd(a: i128, b: i128) -> i128 {
        if b == 0 { a.abs() } else { gcd(b, a % b) }
    }

    /// The reduced form of `n / d` (`d ≠ 0`).
    fn reduced(n: i128, d: i128) -> (i64, u64) {
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd(n, d).max(1);
        ((n / g) as i64, (d / g) as u64)
    }

    /// spec 002 FR29: rational arithmetic gives the reduced fraction of the exact result, and the
    /// comparisons, floor and ceiling agree with exact arithmetic.
    #[test]
    fn rational_arithmetic_is_exact_and_reduced() {
        let mut vals = Vec::new();
        for n in -6i64..=6 {
            for d in 1u64..=6 {
                vals.push(q(n, d));
            }
        }
        for a in &vals {
            let (an, ad) = parts(a);
            let (an, ad) = (i128::from(an), i128::from(ad));
            assert_eq!(gcd(an, ad), 1, "{an}/{ad} is reduced");
            for b in &vals {
                let (bn, bd) = parts(b);
                let (bn, bd) = (i128::from(bn), i128::from(bd));
                assert_eq!(
                    parts(&add(a.clone(), b.clone())),
                    reduced(an * bd + bn * ad, ad * bd)
                );
                assert_eq!(
                    parts(&sub(a.clone(), b.clone())),
                    reduced(an * bd - bn * ad, ad * bd)
                );
                assert_eq!(parts(&mul(a, b.clone())), reduced(an * bn, ad * bd));
                let quotient = if bn == 0 {
                    (0, 1)
                } else {
                    reduced(an * bd, ad * bn)
                };
                assert_eq!(parts(&div(a, b.clone())), quotient);
                let lt = an * bd < bn * ad;
                assert_eq!(inst_decidable_lt(a.clone(), b.clone()), lt);
                assert_eq!(inst_decidable_le(a.clone(), b.clone()), an * bd <= bn * ad);
                assert_eq!(dec_eq(a, b), an * bd == bn * ad);
            }
            assert_eq!(parts(&neg(a.clone())), reduced(-an, ad));
            let inverse = if an == 0 { (0, 1) } else { reduced(ad, an) };
            assert_eq!(parts(&inv(a.clone())), inverse);
            assert_eq!(floor(a.clone()).to_i64(), Some(an.div_euclid(ad) as i64));
            let c = if ad == 1 { an } else { an.div_euclid(ad) + 1 };
            assert_eq!(ceil(a.clone()).to_i64(), Some(c as i64));
            for e in 0u32..=4 {
                let p = reduced(an.pow(e), ad.pow(e));
                assert_eq!(parts(&pow(a.clone(), &nat(u64::from(e)))), p);
                assert_eq!(parts(&zpow(a.clone(), &int(i64::from(e)))), p);
                if e > 0 {
                    let ip = if an == 0 {
                        (0, 1)
                    } else {
                        reduced(ad.pow(e), an.pow(e))
                    };
                    assert_eq!(parts(&zpow(a.clone(), &int(-i64::from(e)))), ip);
                }
            }
        }
        assert_eq!(parts(&mk_rat(int(5), nat(0))), (0, 1));
        assert_eq!(parts(&mk_rat(int(-12), nat(8))), (-3, 2));
        assert_eq!(parts(&of_int(int(-7))), (-7, 1));
        let cast = Rat::from_obj(inst_nat_cast_lam(nat(9).into_obj()));
        assert_eq!(parts(&cast), (9, 1));
    }
}

// ---- Instance lambdas (Init/Data/Rat/Basic.lean), ported for a pure-Rust link (spec 002 FR28;
// frontend, at the coordinator's request). ----

/// `Rat.instMax`'s `max` (`_lam_0`): `if x ≤ y then y else x`.
#[lean_obj::lean_export("Rat.instMax._lam_0")]
pub fn rat_inst_max_lam(x: Obj, y: Obj) -> Obj {
    if inst_decidable_le(Rat::cast_ref(&x).clone(), Rat::cast_ref(&y).clone()) {
        y
    } else {
        x
    }
}

/// `Rat.instMin`'s `min` (`_lam_0`): `if x ≤ y then x else y`.
#[lean_obj::lean_export("Rat.instMin._lam_0")]
pub fn rat_inst_min_lam(x: Obj, y: Obj) -> Obj {
    if inst_decidable_le(Rat::cast_ref(&x).clone(), Rat::cast_ref(&y).clone()) {
        x
    } else {
        y
    }
}

/// `instToStringRat`'s `toString a` (`_lam_0`): `num`, or `num/den` when `den ≠ 1`.
#[lean_obj::lean_export("instToStringRat._lam_0")]
pub fn inst_to_string_rat_lam(a: Obj) -> Obj {
    let a = Rat::cast_ref(&a);
    let num = crate::arith::init::data::int::repr::repr(a.num());
    let s = if *a.den() == Nat::small(1) {
        num.as_str().to_string()
    } else {
        format!("{}/{}", num.as_str(), a.den())
    };
    lean_obj::LString::new(&s).into_obj()
}

/// `instReprRat`'s `reprPrec a _` (`_lam_0`): `repr num`, or `(num : Rat)/den` when `den ≠ 1`.
#[lean_obj::lean_export("instReprRat._lam_0", boxed)]
pub fn inst_repr_rat_lam(a: Obj, _prec: &Obj) -> Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    let a = Rat::cast_ref(&a);
    if *a.den() == Nat::small(1) {
        return crate::arith::init::data::int::repr::int_repr_prec(a.num(), &Nat::small(0));
    }
    let num = crate::arith::init::data::int::repr::repr(a.num());
    let s = format!("({} : Rat)/{}", num.as_str(), a.den());
    Format::text(lean_obj::LString::new(&s)).into_obj()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        fn f_lean_nat_to_int(a0: lean_obj::Obj) -> lean_obj::Obj = "lean_nat_to_int";
        pap fn p_l_instreprrat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprRat___lam__0___boxed" / 2;
        pap fn p_l_insttostringrat_lam_0_0() -> lean_obj::closure::Closure = "l_instToStringRat___lam__0" / 1;
        pap fn p_l_rat_add_0() -> lean_obj::closure::Closure = "l_Rat_add" / 2;
        pap fn p_l_rat_div_boxed_0() -> lean_obj::closure::Closure = "l_Rat_div___boxed" / 2;
        pap fn p_l_rat_instmax_lam_0_0() -> lean_obj::closure::Closure = "l_Rat_instMax___lam__0" / 2;
        pap fn p_l_rat_instmin_lam_0_0() -> lean_obj::closure::Closure = "l_Rat_instMin___lam__0" / 2;
        pap fn p_l_rat_instnatcast_lam_0_0() -> lean_obj::closure::Closure = "l_Rat_instNatCast___lam__0" / 1;
        pap fn p_l_rat_inv_0() -> lean_obj::closure::Closure = "l_Rat_inv" / 1;
        pap fn p_l_rat_mul_boxed_0() -> lean_obj::closure::Closure = "l_Rat_mul___boxed" / 2;
        pap fn p_l_rat_neg_0() -> lean_obj::closure::Closure = "l_Rat_neg" / 1;
        pap fn p_l_rat_ofint_0() -> lean_obj::closure::Closure = "l_Rat_ofInt" / 1;
        pap fn p_l_rat_ofscientific_boxed_0() -> lean_obj::closure::Closure = "l_Rat_ofScientific___boxed" / 3;
        pap fn p_l_rat_pow_boxed_0() -> lean_obj::closure::Closure = "l_Rat_pow___boxed" / 2;
        pap fn p_l_rat_sub_0() -> lean_obj::closure::Closure = "l_Rat_sub" / 2;
        pap fn p_l_rat_zpow_boxed_0() -> lean_obj::closure::Closure = "l_Rat_zpow___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedRat", module = "Init.Data.Rat.Basic")] pub c_l_instinhabitedrat "instInhabitedRat" = {
        let v397_x_1 = nat(1);
        let v377_x_1 = nat(0);
        let v397_x_2 = f_lean_nat_to_int(v377_x_1.clone());
        ctor(0, [v397_x_2.clone(), v397_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprRat", module = "Init.Data.Rat.Basic")] pub c_l_instreprrat "instReprRat" = { obj(p_l_instreprrat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instToStringRat", module = "Init.Data.Rat.Basic")] pub c_l_insttostringrat "instToStringRat" = { obj(p_l_insttostringrat_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.den_nz._autoParam", module = "Init.Data.Rat.Basic")] pub c_l_rat_den_nz_autoparam "Rat.den_nz._autoParam" = { c_l_rat_den_nz_autoparam_closed_26() } }
    lean_obj::lean_const! { pub(crate) c_l_rat_den_nz_autoparam_closed_0 "Rat.den_nz._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_rat_den_nz_autoparam_closed_1 "Rat.den_nz._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_rat_den_nz_autoparam_closed_10 "Rat.den_nz._autoParam._closed_10" = { s("decide") } }
    lean_obj::lean_const! { pub(crate) c_l_rat_den_nz_autoparam_closed_2 "Rat.den_nz._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_rat_den_nz_autoparam_closed_26 "Rat.den_nz._autoParam._closed_26" = {
        let v5523_x_1 = c_l_rat_den_nz_autoparam_closed_5();
        let v5523_x_2 = c_l_rat_den_nz_autoparam_closed_9();
        let v5523_x_3 = boxed(2);
        let v5524_x_1 = ctor(1, [v5523_x_3.clone(), v5523_x_2.clone(), v5523_x_1.clone()], 0).finish();
        let v5524_x_2 = c_l_rat_den_nz_autoparam_closed_5();
        let v5525_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5524_x_2.clone()).push(v5524_x_1.clone()));
        let v5522_x_1 = s("optConfig");
        let v5522_x_2 = c_l_rat_den_nz_autoparam_closed_2();
        let v5522_x_3 = c_l_rat_den_nz_autoparam_closed_1();
        let v5522_x_4 = c_l_rat_den_nz_autoparam_closed_0();
        let v5525_x_2 = f_l_lean_name_mkstr4(v5522_x_4.clone(), v5522_x_3.clone(), v5522_x_2.clone(), v5522_x_1.clone());
        let v5525_x_3 = boxed(2);
        let v5526_x_1 = ctor(1, [v5525_x_3.clone(), v5525_x_2.clone(), v5525_x_1.clone()], 0).finish();
        let v5519_x_1 = c_l_rat_den_nz_autoparam_closed_10();
        let v5520_x_1 = f_l_lean_mkatom(v5519_x_1.clone());
        let v5520_x_2 = c_l_rat_den_nz_autoparam_closed_5();
        let v5526_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5520_x_2.clone()).push(v5520_x_1.clone()));
        let v5527_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5526_x_2.clone()).push(v5526_x_1.clone()));
        let v5518_x_1 = c_l_rat_den_nz_autoparam_closed_10();
        let v5518_x_2 = c_l_rat_den_nz_autoparam_closed_2();
        let v5518_x_3 = c_l_rat_den_nz_autoparam_closed_1();
        let v5518_x_4 = c_l_rat_den_nz_autoparam_closed_0();
        let v5527_x_2 = f_l_lean_name_mkstr4(v5518_x_4.clone(), v5518_x_3.clone(), v5518_x_2.clone(), v5518_x_1.clone());
        let v5527_x_3 = boxed(2);
        let v5528_x_1 = ctor(1, [v5527_x_3.clone(), v5527_x_2.clone(), v5527_x_1.clone()], 0).finish();
        let v5528_x_2 = c_l_rat_den_nz_autoparam_closed_5();
        let v5529_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5528_x_2.clone()).push(v5528_x_1.clone()));
        let v5529_x_2 = c_l_rat_den_nz_autoparam_closed_9();
        let v5529_x_3 = boxed(2);
        let v5530_x_1 = ctor(1, [v5529_x_3.clone(), v5529_x_2.clone(), v5529_x_1.clone()], 0).finish();
        let v5530_x_2 = c_l_rat_den_nz_autoparam_closed_5();
        let v5531_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5530_x_2.clone()).push(v5530_x_1.clone()));
        let v5536_x_1 = s("tacticSeq1Indented");
        let v5536_x_2 = c_l_rat_den_nz_autoparam_closed_2();
        let v5536_x_3 = c_l_rat_den_nz_autoparam_closed_1();
        let v5536_x_4 = c_l_rat_den_nz_autoparam_closed_0();
        let v5531_x_2 = f_l_lean_name_mkstr4(v5536_x_4.clone(), v5536_x_3.clone(), v5536_x_2.clone(), v5536_x_1.clone());
        let v5531_x_3 = boxed(2);
        let v5532_x_1 = ctor(1, [v5531_x_3.clone(), v5531_x_2.clone(), v5531_x_1.clone()], 0).finish();
        let v5532_x_2 = c_l_rat_den_nz_autoparam_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v5532_x_2.clone()).push(v5532_x_1.clone()));
        let v5534_x_1 = s("tacticSeq");
        let v5534_x_2 = c_l_rat_den_nz_autoparam_closed_2();
        let v5534_x_3 = c_l_rat_den_nz_autoparam_closed_1();
        let v5534_x_4 = c_l_rat_den_nz_autoparam_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v5534_x_4.clone(), v5534_x_3.clone(), v5534_x_2.clone(), v5534_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_rat_den_nz_autoparam_closed_5 "Rat.den_nz._autoParam._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_rat_den_nz_autoparam_closed_9 "Rat.den_nz._autoParam._closed_9" = { let x_1 = s("null"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instAdd", module = "Init.Data.Rat.Basic")] pub c_l_rat_instadd "Rat.instAdd" = { obj(p_l_rat_add_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instDiv", module = "Init.Data.Rat.Basic")] pub c_l_rat_instdiv "Rat.instDiv" = { obj(p_l_rat_div_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instIntCast", module = "Init.Data.Rat.Basic")] pub c_l_rat_instintcast "Rat.instIntCast" = { obj(p_l_rat_ofint_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instInv", module = "Init.Data.Rat.Basic")] pub c_l_rat_instinv "Rat.instInv" = { obj(p_l_rat_inv_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instLE", module = "Init.Data.Rat.Basic")] pub c_l_rat_instle "Rat.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instLT", module = "Init.Data.Rat.Basic")] pub c_l_rat_instlt "Rat.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instMax", module = "Init.Data.Rat.Basic")] pub c_l_rat_instmax "Rat.instMax" = { obj(p_l_rat_instmax_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instMin", module = "Init.Data.Rat.Basic")] pub c_l_rat_instmin "Rat.instMin" = { obj(p_l_rat_instmin_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instMul", module = "Init.Data.Rat.Basic")] pub c_l_rat_instmul "Rat.instMul" = { obj(p_l_rat_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instNatCast", module = "Init.Data.Rat.Basic")] pub c_l_rat_instnatcast "Rat.instNatCast" = { obj(p_l_rat_instnatcast_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instNeg", module = "Init.Data.Rat.Basic")] pub c_l_rat_instneg "Rat.instNeg" = { obj(p_l_rat_neg_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instOfScientific", module = "Init.Data.Rat.Basic")] pub c_l_rat_instofscientific "Rat.instOfScientific" = { obj(p_l_rat_ofscientific_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instPowInt", module = "Init.Data.Rat.Basic")] pub c_l_rat_instpowint "Rat.instPowInt" = { obj(p_l_rat_zpow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instPowNat", module = "Init.Data.Rat.Basic")] pub c_l_rat_instpownat "Rat.instPowNat" = { obj(p_l_rat_pow_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.instSub", module = "Init.Data.Rat.Basic")] pub c_l_rat_instsub "Rat.instSub" = { obj(p_l_rat_sub_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.normalize._auto_1", module = "Init.Data.Rat.Basic")] pub c_l_rat_normalize_auto_1 "Rat.normalize._auto_1" = { c_l_rat_den_nz_autoparam_closed_26() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Rat.reduced._autoParam", module = "Init.Data.Rat.Basic")] pub c_l_rat_reduced_autoparam "Rat.reduced._autoParam" = { c_l_rat_den_nz_autoparam_closed_26() } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
