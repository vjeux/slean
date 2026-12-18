//! Init/Data/Dyadic/Basic.lean (Lean 4, Apache 2.0) (spec 002 FR28): dyadic rationals, `zero` or
//! `ofOdd n k` (`n * 2^(-k)` with `n` odd), and their arithmetic as Lean defines it.

use lean_obj::{Int, Nat, Obj, Value};
use lean_types::init::data::dyadic::basic::Dyadic;
use lean_types::init::data::rat::basic::Rat;
use lean_types::prelude::*;

/// `n * 2^d`.
fn shl(n: &Int, d: &Nat) -> Int {
    n.mul(&Int::of_nat(&Nat::small(1).shiftl(d)))
}

/// `Int.trailingZeros i`: the number of trailing zero bits of `i` (0 for 0).
fn trailing_zeros(i: &Int) -> Nat {
    let zero = Int::from_i64(0);
    let two = Int::from_i64(2);
    if *i == zero {
        return Nat::small(0);
    }
    let (mut i, mut acc) = (i.clone(), 0usize);
    while i.emod(&two) == zero {
        i = i.ediv(&two);
        acc += 1;
    }
    Nat::small(acc)
}

/// `.ofOdd n k`.
fn of_odd(n: Int, k: Int) -> Dyadic {
    Dyadic::of_odd(n, k)
}

/// A dyadic's `(n, k)`, `None` for `zero`.
fn parts(x: &Dyadic) -> Option<(Int, Int)> {
    match x.view() {
        DyadicView::Zero => None,
        DyadicView::OfOdd { n, k } => Some((n.clone(), k.clone())),
    }
}

/// `Dyadic.ofIntWithPrec i prec`: `i * 2^(-prec)`, `i`'s trailing zeros moved into the precision.
#[lean_obj::lean_export("Dyadic.ofIntWithPrec", boxed)]
pub fn dyadic_of_int_with_prec(i: &Int, prec: &Int) -> Dyadic {
    if *i == Int::from_i64(0) {
        return Dyadic::zero();
    }
    let tz = trailing_zeros(i);
    let n = i.ediv(&Int::of_nat(&Nat::small(1).shiftl(&tz)));
    of_odd(n, prec.sub(&Int::of_nat(&tz)))
}

/// `Dyadic.ofInt i`: `ofIntWithPrec i 0` (`i` borrowed, as v4.37's compiler infers).
#[lean_obj::lean_export("Dyadic.ofInt", boxed)]
pub fn dyadic_of_int(i: &Int) -> Dyadic {
    dyadic_of_int_with_prec(i, &Int::from_i64(0))
}

/// `Dyadic.toRat x` (`@[coe]`, Init/Data/Dyadic/Basic.lean:130): `0` for `zero`; `ofOdd n k` is the
/// reduced fraction `n / 2^k` when `k ≥ 0` (`n` is odd), else the integer `n * 2^(-k)`.
#[lean_obj::lean_export("Dyadic.toRat")]
pub fn dyadic_to_rat(x: Dyadic) -> Rat {
    match parts(&x) {
        None => Rat::mk(Int::from_i64(0), Nat::small(1)),
        Some((n, k)) if crate::arith::num::is_neg(&k) => {
            Rat::mk(shl(&n, &k.nat_abs()), Nat::small(1))
        }
        Some((n, k)) => Rat::mk(n, Nat::small(1).shiftl(&k.nat_abs())),
    }
}

/// `Dyadic.add x y`: at equal precisions `ofIntWithPrec (n₁ + n₂) k₁`, else the numerator of the
/// coarser one shifted to the finer precision.
#[lean_obj::lean_export("Dyadic.add")]
pub fn dyadic_add(x: Dyadic, y: Dyadic) -> Dyadic {
    let (Some((n1, k1)), Some((n2, k2))) = (parts(&x), parts(&y)) else {
        return if parts(&x).is_none() { y } else { x };
    };
    let d = k1.sub(&k2);
    let zero = Int::from_i64(0);
    if d == zero {
        dyadic_of_int_with_prec(&n1.add(&n2), &k1)
    } else if d > zero {
        of_odd(n1.add(&shl(&n2, &d.to_nat())), k1)
    } else {
        of_odd(shl(&n1, &d.neg().to_nat()).add(&n2), k2)
    }
}

/// `Dyadic.mul x y`: `ofOdd (n₁ * n₂) (k₁ + k₂)`.
#[lean_obj::lean_export("Dyadic.mul", boxed)]
pub fn dyadic_mul(x: &Dyadic, y: Dyadic) -> Dyadic {
    match (parts(x), parts(&y)) {
        (Some((n1, k1)), Some((n2, k2))) => of_odd(n1.mul(&n2), k1.add(&k2)),
        _ => Dyadic::zero(),
    }
}

/// `Dyadic.pow x i`: `zero ^ i` is `1` for `i = 0` and `0` otherwise; `ofOdd (n ^ i) (k * i)`.
#[lean_obj::lean_export("Dyadic.pow")]
pub fn dyadic_pow(x: Dyadic, i: Nat) -> Dyadic {
    match parts(&x) {
        None => {
            if i == Nat::small(0) {
                dyadic_of_int(&Int::from_i64(1))
            } else {
                Dyadic::zero()
            }
        }
        Some((n, k)) => {
            let e = i.to_u64().expect("a dyadic exponent fits in 64 bits");
            let (mut acc, mut base, mut e2) = (Int::from_i64(1), n, e);
            while e2 > 0 {
                if e2 & 1 == 1 {
                    acc = acc.mul(&base);
                }
                base = base.mul(&base);
                e2 >>= 1;
            }
            of_odd(acc, k.mul(&Int::of_nat(&i)))
        }
    }
}

/// `Dyadic.neg x`: `ofOdd (-n) k`.
#[lean_obj::lean_export("Dyadic.neg")]
pub fn dyadic_neg(x: Dyadic) -> Dyadic {
    match parts(&x) {
        None => x,
        Some((n, k)) => of_odd(n.neg(), k),
    }
}

/// `Dyadic.sub x y`: `x + (- y)`.
#[lean_obj::lean_export("Dyadic.sub")]
pub fn dyadic_sub(x: Dyadic, y: Dyadic) -> Dyadic {
    dyadic_add(x, dyadic_neg(y))
}

/// `Dyadic.shiftLeft x i`: `ofOdd n (k - i)`.
#[lean_obj::lean_export("Dyadic.shiftLeft", boxed)]
pub fn dyadic_shift_left(x: Dyadic, i: &Int) -> Dyadic {
    match parts(&x) {
        None => x,
        Some((n, k)) => of_odd(n, k.sub(i)),
    }
}

/// `Dyadic.shiftRight x i`: `ofOdd n (k + i)`.
#[lean_obj::lean_export("Dyadic.shiftRight", boxed)]
pub fn dyadic_shift_right(x: Dyadic, i: &Int) -> Dyadic {
    match parts(&x) {
        None => x,
        Some((n, k)) => of_odd(n, k.add(i)),
    }
}

/// `instance : NatCast Dyadic := ⟨fun x => ofInt x⟩` (`_lam_0`).
#[lean_obj::lean_export("Dyadic.instNatCast._lam_0")]
pub fn dyadic_nat_cast_lam(x: Obj) -> Obj {
    dyadic_of_int(&Int::of_nat(&Nat::from_obj(x))).into_obj()
}

/// `instance : HShiftLeft Dyadic Nat Dyadic := ⟨fun x y => x <<< (y : Int)⟩` (`_lam_0`).
#[lean_obj::lean_export("Dyadic.instHShiftLeftNat._lam_0")]
pub fn dyadic_shift_left_nat_lam(x: Obj, y: Obj) -> Obj {
    dyadic_shift_left(Dyadic::from_obj(x), &Int::of_nat(&Nat::from_obj(y))).into_obj()
}

/// `instance : HShiftRight Dyadic Nat Dyadic := ⟨fun x y => x >>> (y : Int)⟩` (`_lam_0`).
#[lean_obj::lean_export("Dyadic.instHShiftRightNat._lam_0")]
pub fn dyadic_shift_right_nat_lam(x: Obj, y: Obj) -> Obj {
    dyadic_shift_right(Dyadic::from_obj(x), &Int::of_nat(&Nat::from_obj(y))).into_obj()
}

use lean_types::init::data::dyadic::basic::DyadicView;

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, obj};
    lean_obj::import! {
        pap fn p_l_dyadic_add_0() -> lean_obj::closure::Closure = "l_Dyadic_add" / 2;
        pap fn p_l_dyadic_insthshiftleftnat_lam_0_0() -> lean_obj::closure::Closure = "l_Dyadic_instHShiftLeftNat___lam__0" / 2;
        pap fn p_l_dyadic_insthshiftrightnat_lam_0_0() -> lean_obj::closure::Closure = "l_Dyadic_instHShiftRightNat___lam__0" / 2;
        pap fn p_l_dyadic_instnatcast_lam_0_0() -> lean_obj::closure::Closure = "l_Dyadic_instNatCast___lam__0" / 1;
        pap fn p_l_dyadic_mul_boxed_0() -> lean_obj::closure::Closure = "l_Dyadic_mul___boxed" / 2;
        pap fn p_l_dyadic_neg_0() -> lean_obj::closure::Closure = "l_Dyadic_neg" / 1;
        pap fn p_l_dyadic_ofint_0() -> lean_obj::closure::Closure = "l_Dyadic_ofInt___boxed" / 1;
        pap fn p_l_dyadic_pow_0() -> lean_obj::closure::Closure = "l_Dyadic_pow" / 2;
        pap fn p_l_dyadic_shiftleft_boxed_0() -> lean_obj::closure::Closure = "l_Dyadic_shiftLeft___boxed" / 2;
        pap fn p_l_dyadic_shiftright_boxed_0() -> lean_obj::closure::Closure = "l_Dyadic_shiftRight___boxed" / 2;
        pap fn p_l_dyadic_sub_0() -> lean_obj::closure::Closure = "l_Dyadic_sub" / 2;
        pap fn p_l_dyadic_torat_0() -> lean_obj::closure::Closure = "l_Dyadic_toRat" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instAdd", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instadd "Dyadic.instAdd" = { obj(p_l_dyadic_add_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instCoeRat", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instcoerat "Dyadic.instCoeRat" = { obj(p_l_dyadic_torat_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instHShiftLeftInt", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_insthshiftleftint "Dyadic.instHShiftLeftInt" = { obj(p_l_dyadic_shiftleft_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instHShiftLeftNat", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_insthshiftleftnat "Dyadic.instHShiftLeftNat" = { obj(p_l_dyadic_insthshiftleftnat_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instHShiftRightInt", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_insthshiftrightint "Dyadic.instHShiftRightInt" = { obj(p_l_dyadic_shiftright_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instHShiftRightNat", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_insthshiftrightnat "Dyadic.instHShiftRightNat" = { obj(p_l_dyadic_insthshiftrightnat_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instIntCast", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instintcast "Dyadic.instIntCast" = { obj(p_l_dyadic_ofint_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instLE", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instle "Dyadic.instLE" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instLT", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instlt "Dyadic.instLT" = { boxed(0) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instMul", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instmul "Dyadic.instMul" = { obj(p_l_dyadic_mul_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instNatCast", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instnatcast "Dyadic.instNatCast" = { obj(p_l_dyadic_instnatcast_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instNeg", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instneg "Dyadic.instNeg" = { obj(p_l_dyadic_neg_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instPowNat", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instpownat "Dyadic.instPowNat" = { obj(p_l_dyadic_pow_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Dyadic.instSub", module = "Init.Data.Dyadic.Basic")] pub c_l_dyadic_instsub "Dyadic.instSub" = { obj(p_l_dyadic_sub_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
