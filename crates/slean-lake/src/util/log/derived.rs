//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
lean_types::lean_elim! {
    /// `Lake.OutStream.stderr.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.OutStream.stderr.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_out_stream_stderr_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    2 => (0), _ => k
}
lean_types::lean_elim! {
    /// `Lake.OutStream.stdout.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.OutStream.stdout.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_out_stream_stdout_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    2 => (0), _ => k
}
lean_types::lean_elim! {
    /// `Lake.OutStream.stream.elim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.OutStream.stream.elim", erased = [0, 2], red_arg(x1, x3), types(x1 = "lean_obj::Obj", x3 = "lean_obj::Obj"))] pub fn lake_out_stream_stream_elim<A2, A4>(x_2: A2, x_4: A4);
    case x_2 owned, k x_4 owned;
    2 => (0), _ => k
}
lean_types::lean_elim! {
    /// `Lake.OutStream.ctorElim`: an eliminator (its IR's `case`).
    #[lean_obj::lean_export("Lake.OutStream.ctorElim", erased = [0, 3], boxed, red_arg(x2, x4), types(x1 = "&lean_obj::Nat", x2 = "lean_obj::Obj", x4 = "lean_obj::Obj"))] pub fn lake_out_stream_ctor_elim<A2, A3, A5>(_x_2: &A2, x_3: A3, x_5: A5);
    case x_3 owned, k x_5 owned;
    2 => (0), _ => k
}
/// `Lake.LogLevel.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.LogLevel.ofNat", boxed, types(x0 = "&lean_obj::Nat"))]
pub fn lake_log_level_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(2); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: u8 = 3u8; x_6 } 1 => { let x_7: u8 = 2u8; x_7 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_8: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_9: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8)));
        match x_9 as usize { 0 => { let x_10: u8 = 1u8; x_10 } 1 => { let x_11: u8 = 0u8; x_11 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `Lake.Verbosity.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.Verbosity.ofNat", boxed, types(x0 = "&lean_obj::Nat"))]
pub fn lake_verbosity_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: u8 = 2u8; x_6 } 1 => { let x_7: u8 = 1u8; x_7 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_8: u8 = 0u8; x_8 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lake.Log.instDecidableEqPos`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.Log.instDecidableEqPos",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj")
)]
pub fn lake_log_inst_decidable_eq_pos<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    (x_3) != 0
}
}
