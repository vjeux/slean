//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instDecidableEqHash`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instDecidableEqHash", boxed, types(x0 = "u64", x1 = "u64"))]
pub fn lake_inst_decidable_eq_hash<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1, x_2: A2) -> bool {
    let x_1: u64 = lean_types::BoxedScalar::to_bits(x_1) as u64;
    let x_2: u64 = lean_types::BoxedScalar::to_bits(x_2) as u64;
    let x_3: u8 = u8::from(x_1 == x_2);
    (x_3) != 0
}
/// `Lake.instDecidableEqHash.decEq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instDecidableEqHash.decEq", boxed, types(x0 = "u64", x1 = "u64"))]
pub fn lake_inst_decidable_eq_hash_dec_eq<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u64 = lean_types::BoxedScalar::to_bits(x_1) as u64;
    let x_2: u64 = lean_types::BoxedScalar::to_bits(x_2) as u64;
    let x_3: u8 = u8::from(x_1 == x_2);
    (x_3) != 0
}
/// `Lake.instReprBuildTrace.repr._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instReprBuildTrace.repr._redArg", types(x0 = "lean_obj::Obj"))]
pub fn lake_inst_repr_build_trace_repr_red_arg<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_4: u64 = { let c = x_1.ctor().expect("a constructor"); c.u64(8 * (3 - c.num_objs()) + 0) };
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_6: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__5.get().clone();
    let x_7: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__3.get().clone();
    let x_8: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__4.get().clone();
    let x_9: lean_obj::Obj = call_l_string_quote(x_2.clone());
    let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_9.clone()], 0).finish();
    let x_11: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_8.clone(), x_10.clone()], 0).finish();
    let x_12: u8 = 0u8;
    let mut x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_11.clone()], 1).finish();
    x_13.make_mut().expect("a new constructor").set_u8(0, x_12);
    let x_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_7.clone(), x_13.clone()], 0).finish();
    let x_15: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__2.get().clone();
    let x_16: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_14.clone(), x_15.clone()], 0).finish();
    let x_17: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_18: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_16.clone(), x_17.clone()], 0).finish();
    let x_19: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__6.get().clone();
    let x_20: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_18.clone(), x_19.clone()], 0).finish();
    let x_21: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_20.clone(), x_6.clone()], 0).finish();
    let x_22: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__7.get().clone();
    let x_23: lean_obj::Obj = call_l_array_repr_at_00lake_instreprbuildtrace_repr_spec_0(x_3.clone());
    let x_24: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_22.clone(), x_23.clone()], 0).finish();
    let mut x_25: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_24.clone()], 1).finish();
    x_25.make_mut().expect("a new constructor").set_u8(0, x_12);
    let x_26: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_21.clone(), x_25.clone()], 0).finish();
    let x_27: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_26.clone(), x_15.clone()], 0).finish();
    let x_28: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_27.clone(), x_17.clone()], 0).finish();
    let x_29: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__9.get().clone();
    let x_30: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_28.clone(), x_29.clone()], 0).finish();
    let x_31: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_30.clone(), x_6.clone()], 0).finish();
    let x_32: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__10.get().clone();
    let x_33: lean_obj::Obj = { let (i1_1,): (u64,) = (x_4,);
        let i1_2: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(i1_1));
        let i1_5: lean_obj::Obj = call_l_nat_reprfast(i1_4.clone()); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [i1_5.clone()], 0).finish(); let i1_7: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_6.clone()],
        0).finish(); let i1_8: u8 = 0u8; let mut i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_7.clone()],
        1).finish(); i1_9.make_mut().expect("a new constructor").set_u8(0, i1_8);
        let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_9.clone()], 0).finish();
        let i1_11: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__10.get().clone();
        let i1_12: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__11.get().clone();
        let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_10.clone()], 0).finish();
        let i1_14: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__12.get().clone();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_13.clone(), i1_14.clone()], 0).finish();
        let i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_11.clone(), i1_15.clone()], 0).finish();
        let mut i1_17: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_16.clone()], 1).finish(); i1_17.make_mut().expect(
        "a new constructor").set_u8(0, i1_8); i1_17 };
    let x_34: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_32.clone(), x_33.clone()], 0).finish();
    let mut x_35: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_34.clone()], 1).finish();
    x_35.make_mut().expect("a new constructor").set_u8(0, x_12);
    let x_36: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_31.clone(), x_35.clone()], 0).finish();
    let x_37: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_36.clone(), x_15.clone()], 0).finish();
    let x_38: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_37.clone(), x_17.clone()], 0).finish();
    let x_39: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__12.get().clone();
    let x_40: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_38.clone(), x_39.clone()], 0).finish();
    let x_41: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_40.clone(), x_6.clone()], 0).finish();
    let x_42: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__13.get().clone();
    let x_43: lean_obj::Obj = call_l_io_fs_instreprsystemtime_repr_redarg(&x_5);
    let x_44: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_42.clone(), x_43.clone()], 0).finish();
    let mut x_45: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_44.clone()], 1).finish();
    x_45.make_mut().expect("a new constructor").set_u8(0, x_12);
    let x_46: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_41.clone(), x_45.clone()], 0).finish();
    let x_47: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__10.get().clone();
    let x_48: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__11.get().clone();
    let x_49: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_48.clone(), x_46.clone()], 0).finish();
    let x_50: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__12.get().clone();
    let x_51: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_49.clone(), x_50.clone()], 0).finish();
    let x_52: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_47.clone(), x_51.clone()], 0).finish();
    let mut x_53: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_52.clone()], 1).finish();
    x_53.make_mut().expect("a new constructor").set_u8(0, x_12);
    x_53
}
/// `Lake.instReprHash`, from its IR.
#[lean_obj::lean_export("Lake.instReprHash", module = "Lake.Build.Trace")]
pub fn lake_inst_repr_hash() -> lean_obj::Obj {
    K_L_LAKE_INSTREPRHASH.get().clone()
}
/// `Lake.instReprHash.repr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instReprHash.repr",
    boxed,
    red_arg(x0),
    red_arg_boxed,
    types(x0 = "u64", x1 = "&lean_obj::Nat")
)]
pub fn lake_inst_repr_hash_repr<A1: lean_types::BoxedScalar, A2: lean_obj::Value>(x_1: A1, _x_2: &A2) -> lean_obj::Obj {
    let x_1: u64 = lean_types::BoxedScalar::to_bits(x_1) as u64;
    let x_3: lean_obj::Obj = { let (i1_1,): (u64,) = (x_1,);
        let i1_2: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__6.get().clone();
        let i1_3: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__7.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(i1_1));
        let i1_5: lean_obj::Obj = call_l_nat_reprfast(i1_4.clone()); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [i1_5.clone()], 0).finish(); let i1_7: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_3.clone(), i1_6.clone()],
        0).finish(); let i1_8: u8 = 0u8; let mut i1_9: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_7.clone()],
        1).finish(); i1_9.make_mut().expect("a new constructor").set_u8(0, i1_8);
        let i1_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_2.clone(), i1_9.clone()], 0).finish();
        let i1_11: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__10.get().clone();
        let i1_12: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__11.get().clone();
        let i1_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_12.clone(), i1_10.clone()], 0).finish();
        let i1_14: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__12.get().clone();
        let i1_15: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_13.clone(), i1_14.clone()], 0).finish();
        let i1_16: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [i1_11.clone(), i1_15.clone()], 0).finish();
        let mut i1_17: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [i1_16.clone()], 1).finish(); i1_17.make_mut().expect(
        "a new constructor").set_u8(0, i1_8); i1_17 };
    x_3
}
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0",
    types(x0 = "lean_obj::Obj")
)]
pub fn array_repr_at_lake_inst_repr_build_trace_repr_spec_0<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).len() as u64));
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)));
    match x_4 as usize { 0 => { let x_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).iter().cloned().collect()));
        let x_6: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__3.get().clone();
        let x_7: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_5.clone(), x_6.clone(),);
         match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => { let i1_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
        i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        match i1_4.unbox().unwrap_or_else(|| usize::from(i1_4.tag().expect(
        "an object"))) { 0 => { let i1_5: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_6: lean_obj::Obj = call_l_lake_instreprbuildtrace_repr_redarg(i1_5.clone());
        i1_6 } _ => { let i1_7: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = call_l_lake_instreprbuildtrace_repr_redarg(i1_7.clone());
        let i1_9: lean_obj::Obj = { let (i2_1, i2_2, i2_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (
        i1_2.clone(), i1_8.clone(), i1_4.clone(),);  match i2_3.unbox().unwrap_or_else(|| usize::from(i2_3.tag().expect(
        "an object"))) { 0 => {  i2_2 } 1 => { let i2_4: lean_obj::Obj = i2_3.ctor().expect("a constructor").field(
        0).clone(); let i2_5: lean_obj::Obj = i2_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i2_6: lean_obj::Obj,
        i2_7: u8| { let jp_2 = |i2_8: lean_obj::Obj| { let i2_9: lean_obj::Obj = call_l_lake_instreprbuildtrace_repr_redarg(
        i2_4.clone()); let i2_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_8.clone(), i2_9.clone()], 0).finish();
        let i2_11: lean_obj::Obj = { let (i3_1, i3_2, i3_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (
        i2_1.clone(), i2_10.clone(), i2_5.clone(),);  match i3_3.unbox().unwrap_or_else(|| usize::from(i3_3.tag().expect(
        "an object"))) { 0 => {  i3_2 } 1 => { let i3_4: lean_obj::Obj = i3_3.ctor().expect("a constructor").field(
        0).clone(); let i3_5: lean_obj::Obj = i3_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i3_6: lean_obj::Obj,
        i3_7: u8| { let jp_2 = |i3_8: lean_obj::Obj| { let i3_9: lean_obj::Obj = call_l_lake_instreprbuildtrace_repr_redarg(
        i3_4.clone()); let i3_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i3_8.clone(), i3_9.clone()], 0).finish();
        let i3_11: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lake_instreprbuildtrace_repr_spec_0_spec_0_spec_1_spec_2(
        i3_1.clone(), i3_10.clone(), i3_5.clone()); i3_11 }; match i3_7 as usize { 0 => { i3_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); i3_6.make_mut().expect("a constructor").set(1, i3_1.clone());
        i3_6.make_mut().expect("a constructor").set(0, i3_2.clone()); jp_2(
        i3_6.clone()) } 1 => { let i3_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i3_2.clone(), i3_1.clone()],
        0).finish(); jp_2(i3_12.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i3_13: u8 = u8::from(!i3_3.is_exclusive()); match i3_13 as usize { 0 => {  jp_1(i3_3.clone(),
        i3_13) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i3_13) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } }; i2_11 };
        match i2_7 as usize { 0 => { i2_6.make_mut().expect("a constructor").set_tag(5, 2, 0); i2_6.make_mut().expect(
        "a constructor").set(1, i2_1.clone()); i2_6.make_mut().expect("a constructor").set(0, i2_2.clone()); jp_2(
        i2_6.clone()) } 1 => { let i2_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_2.clone(), i2_1.clone()],
        0).finish(); jp_2(i2_12.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i2_13: u8 = u8::from(!i2_3.is_exclusive()); match i2_13 as usize { 0 => {  jp_1(i2_3.clone(),
        i2_13) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i2_13) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        i1_9 } } } _ => unreachable!("a constructor the case lists") } };
        let x_8: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__6.get().clone();
        let x_9: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__7.get().clone();
        let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_9.clone(), x_7.clone()], 0).finish();
        let x_11: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__8.get().clone();
        let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_10.clone(), x_11.clone()], 0).finish();
        let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_8.clone(), x_12.clone()], 0).finish();
        let x_14: lean_obj::Obj = call_l_std_format_fill(x_13.clone());
        x_14 } 1 => { let x_15: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__10.get().clone();
        x_15 } _ => unreachable!("a constructor the case lists") }
}
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0.spec_0.spec_1.spec_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0.spec_0.spec_1.spec_2",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_array_repr_at_lake_inst_repr_build_trace_repr_spec_0_spec_0_spec_1_spec_2<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = call_l_lake_instreprbuildtrace_repr_redarg(
        x_4.clone()); let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_9.clone()], 0).finish();
        let x_11: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lake_instreprbuildtrace_repr_spec_0_spec_0_spec_1_spec_2(
        x_1.clone(), x_10.clone(), x_5.clone()); x_11 }; match x_7 as usize { 0 => { x_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); x_6.make_mut().expect("a constructor").set(1, x_1.clone());
        x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_13: u8 = u8::from(
        !x_3.is_exclusive()); match x_13 as usize { 0 => {  jp_1(x_3.clone(), x_13) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_13) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_repr_at_00lake_instreprbuildtrace_repr_spec_0(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Array_repr___at___00Lake_instReprBuildTrace_repr_spec__0";
    fn call_l_io_fs_instreprsystemtime_repr_redarg(
        a0: &lean_obj::Obj) -> lean_obj::Obj = "l_IO_FS_instReprSystemTime_repr___redArg";
    fn call_l_lake_instreprbuildtrace_repr_redarg(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instReprBuildTrace_repr___redArg";
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lake_instreprbuildtrace_repr_spec_0_spec_0_spec_1_spec_2(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprBuildTrace_repr_spec__0_spec__0_spec__1_spec__2";
    fn call_l_nat_reprfast(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Nat_reprFast";
    fn call_l_std_format_fill(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Format_fill";
    fn call_l_string_quote(a0: lean_obj::Obj) -> lean_obj::Obj = "l_String_quote";
    pap fn pap_l_lake_instreprhash_repr_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instReprHash_repr___boxed" / 2;
}
lean_types::lean_items! {
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("#["));
    x_1
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_1`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_10`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__9.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_2`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_3`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_4`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("]"));
    x_1
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_5`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_6`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_7`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_8`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lake.instReprBuildTrace.repr.spec_0._closed_9`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRBUILDTRACE_REPR_SPEC__0___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("#[]"));
    x_1
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("caption"));
    x_1
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(8);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("mtime"));
    x_1
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__11.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_13`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__13: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(9);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(11);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("inputs"));
    x_1
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(10);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("hash"));
    x_1
});
/// `Lake.instReprBuildTrace.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRBUILDTRACE_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprHash`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH___CLOSED__0.get().clone();
    x_1
});
/// `Lake.instReprHash.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `Lake.instReprHash.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("val"));
    x_1
});
/// `Lake.instReprHash.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__9.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprHash.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprHash.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprHash.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprHash.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprHash.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `Lake.instReprHash.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprHash.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprHash.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(7);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprHash.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `Lake.instReprHash.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRHASH_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Lake.instReprHash._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRHASH___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lake_instreprhash_repr_boxed_0());
    x_1
});
}
