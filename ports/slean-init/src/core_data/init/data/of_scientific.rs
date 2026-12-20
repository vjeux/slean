//! Init/Data/OfScientific.lean (Lean 4, Apache 2.0) (spec 002 FR29): `Float.ofScientific`,
//! `Float32.ofScientific`, and `Float.ofNat`/`Float32.ofNat` (`@[export lean_float_of_nat]`,
//! `@[export lean_float32_of_nat]`).
//!
//! Lean computes `m * 10^±e` exactly when `m` and `10^e` are exactly representable (one IEEE
//! multiplication or division) and through its float model otherwise
//! (`Float.Model.UnpackedFloat.ofScientific`: the exact product or quotient, rounded once to
//! nearest, ties to even, after two range checks). Either way the result is the float nearest to
//! the exact decimal value, ties to even, which is also what Rust's decimal parser returns
//! (correctly rounded, IEEE 754 `roundTiesToEven`).

use lean_obj::Nat;

/// `Nat.log2 m` (`m > 0`).
fn log2(m: &Nat) -> u64 {
    match m.limbs() {
        Some(l) => (l.len() as u64 - 1) * 64 + u64::from(63 - l[l.len() - 1].leading_zeros()),
        None => u64::from(63 - m.to_u64().expect("a small number").leading_zeros()),
    }
}

/// The float nearest to `m * 10^(if s then -e else e)` (ties to even) in a format with
/// `exponent_bits` exponent bits: `+0` for `m = 0`, then `UnpackedFloat.ofScientific`'s range
/// checks (`e > 2^exponentBits` overflows to `+∞`, `e < -(2^exponentBits + m.log2)` underflows to
/// `+0`), then the decimal parsed.
fn of_scientific<T: std::str::FromStr>(
    m: &Nat,
    s: bool,
    e: &Nat,
    exponent_bits: u32,
    inf: T,
    zero: T,
) -> T {
    if m.is_zero() {
        return zero;
    }
    let bound = 1u128 << exponent_bits;
    let e = match e.to_u64() {
        Some(e) if !s && u128::from(e) <= bound => e,
        Some(e) if s && u128::from(e) <= bound + u128::from(log2(m)) => e,
        _ if s => return zero,
        _ => return inf,
    };
    let sign = if s { "-" } else { "" };
    format!("{m}e{sign}{e}")
        .parse()
        .ok()
        .expect("a decimal number")
}

/// `Float.ofScientific m s e`: the double nearest to `m * 10^(if s then -e else e)`.
#[lean_obj::lean_export("Float.ofScientific", boxed)]
pub fn float_of_scientific(m: Nat, s: bool, e: Nat) -> f64 {
    of_scientific(&m, s, &e, 11, f64::INFINITY, 0.0)
}

/// `Float32.ofScientific m s e`: the single nearest to `m * 10^(if s then -e else e)`.
#[lean_obj::lean_export("Float32.ofScientific", boxed)]
pub fn float32_of_scientific(m: Nat, s: bool, e: Nat) -> f32 {
    of_scientific(&m, s, &e, 8, f32::INFINITY, 0.0)
}

/// `Float.ofNat n` (`lean_float_of_nat`): `OfScientific.ofScientific n false 0`.
#[lean_obj::lean_export("Float.ofNat", symbol = "lean_float_of_nat", boxed)]
pub fn float_of_nat(n: &Nat) -> f64 {
    float_of_scientific(n.clone(), false, Nat::small(0))
}

/// `Float32.ofNat n` (`lean_float32_of_nat`): `OfScientific.ofScientific n false 0`.
#[lean_obj::lean_export("Float32.ofNat", symbol = "lean_float32_of_nat", boxed)]
pub fn float32_of_nat(n: &Nat) -> f32 {
    float32_of_scientific(n.clone(), false, Nat::small(0))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{nat, obj};
    lean_obj::import! {
        fn f_lean_float32_of_bits(a0: u32) -> f32 = "lean_float32_of_bits";
        fn f_lean_float_of_bits(a0: u64) -> f64 = "lean_float_of_bits";
        pap fn p_l_float32_ofscientific_boxed_0() -> lean_obj::closure::Closure = "l_Float32_ofScientific___boxed" / 3;
        pap fn p_l_float_ofscientific_boxed_0() -> lean_obj::closure::Closure = "l_Float_ofScientific___boxed" / 3;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften "Float32.exactlyRepresentablePowersOfTen" = {
        let _x_1 = nat(11);
        let v202_x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v202_x_3 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_11();
        let v202_x_4 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_2.clone()).push(v202_x_3.clone()));
        let v202_x_5 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_10();
        let v202_x_6 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_4.clone()).push(v202_x_5.clone()));
        let v202_x_7 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_9();
        let v202_x_8 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_6.clone()).push(v202_x_7.clone()));
        let v202_x_9 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_8();
        let v202_x_10 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_8.clone()).push(v202_x_9.clone()));
        let v202_x_11 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_7();
        let v202_x_12 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_10.clone()).push(v202_x_11.clone()));
        let v202_x_13 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_6();
        let v202_x_14 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_12.clone()).push(v202_x_13.clone()));
        let v202_x_15 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_5();
        let v202_x_16 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_14.clone()).push(v202_x_15.clone()));
        let v202_x_17 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_4();
        let v202_x_18 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_16.clone()).push(v202_x_17.clone()));
        let v202_x_19 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_3();
        let v202_x_20 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_18.clone()).push(v202_x_19.clone()));
        let v202_x_21 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_2();
        let v202_x_22 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_20.clone()).push(v202_x_21.clone()));
        let v202_x_23 = c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_1();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v202_x_22.clone()).push(v202_x_23.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_1", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_1 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_1" = {
        let v201_x_1 = 1343554297u32;
        let x_1 = f_lean_float32_of_bits(v201_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_10", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_10 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_10" = {
        let v200_x_1 = 1092616192u32;
        let x_1 = f_lean_float32_of_bits(v200_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_11", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_11 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_11" = {
        let v199_x_1 = 1065353216u32;
        let x_1 = f_lean_float32_of_bits(v199_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_2", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_2 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_2" = {
        let v210_x_1 = 1315859240u32;
        let x_1 = f_lean_float32_of_bits(v210_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_3", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_3 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_3" = {
        let v209_x_1 = 1287568416u32;
        let x_1 = f_lean_float32_of_bits(v209_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_4", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_4 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_4" = {
        let v208_x_1 = 1259902592u32;
        let x_1 = f_lean_float32_of_bits(v208_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_5", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_5 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_5" = {
        let v207_x_1 = 1232348160u32;
        let x_1 = f_lean_float32_of_bits(v207_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_6", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_6 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_6" = {
        let v206_x_1 = 1203982336u32;
        let x_1 = f_lean_float32_of_bits(v206_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_7", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_7 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_7" = {
        let v205_x_1 = 1176256512u32;
        let x_1 = f_lean_float32_of_bits(v205_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_8", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_8 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_8" = {
        let v204_x_1 = 1148846080u32;
        let x_1 = f_lean_float32_of_bits(v204_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_9", module = "Init.Data.OfScientific")] pub c_l_float32_exactlyrepresentablepowersoften_closed_11_boxed_const_9 "Float32.exactlyRepresentablePowersOfTen._closed_11._boxed_const_9" = {
        let v203_x_1 = 1120403456u32;
        let x_1 = f_lean_float32_of_bits(v203_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften "Float.exactlyRepresentablePowersOfTen" = {
        let _x_1 = nat(23);
        let v239_x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v239_x_3 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_23();
        let v239_x_4 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_2.clone()).push(v239_x_3.clone()));
        let v239_x_5 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_22();
        let v239_x_6 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_4.clone()).push(v239_x_5.clone()));
        let v239_x_7 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_21();
        let v239_x_8 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_6.clone()).push(v239_x_7.clone()));
        let v239_x_9 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_20();
        let v239_x_10 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_8.clone()).push(v239_x_9.clone()));
        let v239_x_11 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_19();
        let v239_x_12 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_10.clone()).push(v239_x_11.clone()));
        let v239_x_13 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_18();
        let v239_x_14 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_12.clone()).push(v239_x_13.clone()));
        let v239_x_15 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_17();
        let v239_x_16 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_14.clone()).push(v239_x_15.clone()));
        let v239_x_17 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_16();
        let v239_x_18 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_16.clone()).push(v239_x_17.clone()));
        let v239_x_19 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_15();
        let v239_x_20 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_18.clone()).push(v239_x_19.clone()));
        let v239_x_21 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_14();
        let v239_x_22 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_20.clone()).push(v239_x_21.clone()));
        let v239_x_23 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_13();
        let v239_x_24 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_22.clone()).push(v239_x_23.clone()));
        let v239_x_25 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_12();
        let v239_x_26 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_24.clone()).push(v239_x_25.clone()));
        let v239_x_27 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_11();
        let v239_x_28 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_26.clone()).push(v239_x_27.clone()));
        let v239_x_29 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_10();
        let v239_x_30 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_28.clone()).push(v239_x_29.clone()));
        let v239_x_31 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_9();
        let v239_x_32 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_30.clone()).push(v239_x_31.clone()));
        let v239_x_33 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_8();
        let v239_x_34 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_32.clone()).push(v239_x_33.clone()));
        let v239_x_35 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_7();
        let v239_x_36 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_34.clone()).push(v239_x_35.clone()));
        let v239_x_37 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_6();
        let v239_x_38 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_36.clone()).push(v239_x_37.clone()));
        let v239_x_39 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_5();
        let v239_x_40 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_38.clone()).push(v239_x_39.clone()));
        let v239_x_41 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_4();
        let v239_x_42 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_40.clone()).push(v239_x_41.clone()));
        let v239_x_43 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_3();
        let v239_x_44 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_42.clone()).push(v239_x_43.clone()));
        let v239_x_45 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_2();
        let v239_x_46 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_44.clone()).push(v239_x_45.clone()));
        let v239_x_47 = c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_1();
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v239_x_46.clone()).push(v239_x_47.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_1", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_1 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_1" = {
        let v238_x_1 = 4936209963552724370u64;
        let x_1 = f_lean_float_of_bits(v238_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_10", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_10 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_10" = {
        let v228_x_1 = 4801453603149578240u64;
        let x_1 = f_lean_float_of_bits(v228_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_11", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_11 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_11" = {
        let v227_x_1 = 4786511204640096256u64;
        let x_1 = f_lean_float_of_bits(v227_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_12", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_12 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_12" = {
        let v226_x_1 = 4771362005757984768u64;
        let x_1 = f_lean_float_of_bits(v226_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_13", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_13 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_13" = {
        let v225_x_1 = 4756540486875873280u64;
        let x_1 = f_lean_float_of_bits(v225_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_14", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_14 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_14" = {
        let v246_x_1 = 4741671816366391296u64;
        let x_1 = f_lean_float_of_bits(v246_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_15", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_15 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_15" = {
        let v245_x_1 = 4726483295884279808u64;
        let x_1 = f_lean_float_of_bits(v245_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_16", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_16 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_16" = {
        let v244_x_1 = 4711630319722168320u64;
        let x_1 = f_lean_float_of_bits(v244_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_17", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_17 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_17" = {
        let v243_x_1 = 4696837146684686336u64;
        let x_1 = f_lean_float_of_bits(v243_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_18", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_18 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_18" = {
        let v242_x_1 = 4681608360884174848u64;
        let x_1 = f_lean_float_of_bits(v242_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_19", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_19 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_19" = {
        let v241_x_1 = 4666723172467343360u64;
        let x_1 = f_lean_float_of_bits(v241_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_2", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_2 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_2" = {
        let v237_x_1 = 4921056587992461136u64;
        let x_1 = f_lean_float_of_bits(v237_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_20", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_20 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_20" = {
        let v240_x_1 = 4652007308841189376u64;
        let x_1 = f_lean_float_of_bits(v240_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_21", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_21 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_21" = {
        let v235_x_1 = 4636737291354636288u64;
        let x_1 = f_lean_float_of_bits(v235_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_22", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_22 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_22" = {
        let v224_x_1 = 4621819117588971520u64;
        let x_1 = f_lean_float_of_bits(v224_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_23", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_23 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_23" = {
        let v223_x_1 = 4607182418800017408u64;
        let x_1 = f_lean_float_of_bits(v223_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_3", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_3 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_3" = {
        let v236_x_1 = 4906019910204099648u64;
        let x_1 = f_lean_float_of_bits(v236_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_4", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_4 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_4" = {
        let v234_x_1 = 4891288408196988160u64;
        let x_1 = f_lean_float_of_bits(v234_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_5", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_5 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_5" = {
        let v233_x_1 = 4876203697187506176u64;
        let x_1 = f_lean_float_of_bits(v233_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_6", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_6 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_6" = {
        let v232_x_1 = 4861130398305394688u64;
        let x_1 = f_lean_float_of_bits(v232_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_7", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_7 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_7" = {
        let v231_x_1 = 4846369599423283200u64;
        let x_1 = f_lean_float_of_bits(v231_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_8", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_8 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_8" = {
        let v230_x_1 = 4831355200913801216u64;
        let x_1 = f_lean_float_of_bits(v230_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_9", module = "Init.Data.OfScientific")] pub c_l_float_exactlyrepresentablepowersoften_closed_23_boxed_const_9 "Float.exactlyRepresentablePowersOfTen._closed_23._boxed_const_9" = {
        let v229_x_1 = 4816244402031689728u64;
        let x_1 = f_lean_float_of_bits(v229_x_1);
        lean_obj::ffi::IntoBoxed::into_boxed(x_1)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOfScientificFloat", module = "Init.Data.OfScientific")] pub c_l_instofscientificfloat "instOfScientificFloat" = { obj(p_l_float_ofscientific_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instOfScientificFloat32", module = "Init.Data.OfScientific")] pub c_l_instofscientificfloat32 "instOfScientificFloat32" = { obj(p_l_float32_ofscientific_boxed_0()) } }
}
