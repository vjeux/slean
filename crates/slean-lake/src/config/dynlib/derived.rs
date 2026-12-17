//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instReprDynlib.repr._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instReprDynlib.repr._redArg", types(x0 = "lean_obj::Obj"))]
pub fn lake_inst_repr_dynlib_repr_red_arg<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_4: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (4 - c.num_objs()) + 0) };
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_6: lean_obj::Obj = x_1.ctor().expect("a constructor").field(3).clone();
    let x_7: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__5.get().clone();
    let x_8: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__6.get().clone();
    let x_9: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__7.get().clone();
    let x_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_11: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__9.get().clone();
    let x_12: lean_obj::Obj = call_l_string_quote(x_2.clone());
    let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_12.clone()], 0).finish();
    let x_14: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_11.clone(), x_13.clone()], 0).finish();
    let x_15: lean_obj::Obj = call_l_repr_addappparen(x_14.clone(), &x_10);
    let x_16: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_9.clone(), x_15.clone()], 0).finish();
    let x_17: u8 = 0u8;
    let mut x_18: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_16.clone()], 1).finish();
    x_18.make_mut().expect("a new constructor").set_u8(0, x_17);
    let x_19: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_18.clone()], 0).finish();
    let x_20: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__2.get().clone();
    let x_21: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_19.clone(), x_20.clone()], 0).finish();
    let x_22: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_23: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_21.clone(), x_22.clone()], 0).finish();
    let x_24: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__11.get().clone();
    let x_25: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_23.clone(), x_24.clone()], 0).finish();
    let x_26: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_25.clone(), x_7.clone()], 0).finish();
    let x_27: lean_obj::Obj = call_l_string_quote(x_3.clone());
    let x_28: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_27.clone()], 0).finish();
    let x_29: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_9.clone(), x_28.clone()], 0).finish();
    let mut x_30: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_29.clone()], 1).finish();
    x_30.make_mut().expect("a new constructor").set_u8(0, x_17);
    let x_31: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_26.clone(), x_30.clone()], 0).finish();
    let x_32: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_31.clone(), x_20.clone()], 0).finish();
    let x_33: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_32.clone(), x_22.clone()], 0).finish();
    let x_34: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__13.get().clone();
    let x_35: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_33.clone(), x_34.clone()], 0).finish();
    let x_36: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_35.clone(), x_7.clone()], 0).finish();
    let x_37: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__14.get().clone();
    let x_38: lean_obj::Obj = { let (i1_1,): (u8,) = (x_4,);
         match i1_1 as usize { 0 => { let i1_2: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__1.get().clone();
        i1_2 } 1 => { let i1_3: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__3.get().clone();
        i1_3 } _ => unreachable!("a constructor the case lists") } };
    let x_39: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_37.clone(), x_38.clone()], 0).finish();
    let mut x_40: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_39.clone()], 1).finish();
    x_40.make_mut().expect("a new constructor").set_u8(0, x_17);
    let x_41: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_36.clone(), x_40.clone()], 0).finish();
    let x_42: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_41.clone(), x_20.clone()], 0).finish();
    let x_43: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_42.clone(), x_22.clone()], 0).finish();
    let x_44: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__16.get().clone();
    let x_45: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_43.clone(), x_44.clone()], 0).finish();
    let x_46: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_45.clone(), x_7.clone()], 0).finish();
    let x_47: lean_obj::Obj = call_l_array_repr_at_00lake_instreprdynlib_repr_spec_0(x_5.clone());
    let x_48: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_9.clone(), x_47.clone()], 0).finish();
    let mut x_49: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_48.clone()], 1).finish();
    x_49.make_mut().expect("a new constructor").set_u8(0, x_17);
    let x_50: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_46.clone(), x_49.clone()], 0).finish();
    let x_51: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_50.clone(), x_20.clone()], 0).finish();
    let x_52: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_51.clone(), x_22.clone()], 0).finish();
    let x_53: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__18.get().clone();
    let x_54: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_52.clone(), x_53.clone()], 0).finish();
    let x_55: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_54.clone(), x_7.clone()], 0).finish();
    let x_56: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__19.get().clone();
    let x_57: lean_obj::Obj = call_l_array_repr_at_00lake_instreprdynlib_repr_spec_0(x_6.clone());
    let x_58: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_56.clone(), x_57.clone()], 0).finish();
    let mut x_59: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_58.clone()], 1).finish();
    x_59.make_mut().expect("a new constructor").set_u8(0, x_17);
    let x_60: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_55.clone(), x_59.clone()], 0).finish();
    let x_61: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__22.get().clone();
    let x_62: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__23.get().clone();
    let x_63: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_62.clone(), x_60.clone()], 0).finish();
    let x_64: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__24.get().clone();
    let x_65: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_63.clone(), x_64.clone()], 0).finish();
    let x_66: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_61.clone(), x_65.clone()], 0).finish();
    let mut x_67: lean_obj::Obj = lean_obj::Obj::new_ctor(6, [x_66.clone()], 1).finish();
    x_67.make_mut().expect("a new constructor").set_u8(0, x_17);
    x_67
}
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.repr._at_.Lake.instReprDynlib.repr.spec_0",
    types(x0 = "lean_obj::Obj")
)]
pub fn array_repr_at_lake_inst_repr_dynlib_repr_spec_0<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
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
        let x_6: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__3.get().clone();
        let x_7: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_5.clone(), x_6.clone(),);
         match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => { let i1_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
        i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        match i1_4.unbox().unwrap_or_else(|| usize::from(i1_4.tag().expect(
        "an object"))) { 0 => { let i1_5: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_6: lean_obj::Obj = call_l_lake_instreprdynlib_repr_redarg(i1_5.clone());
        i1_6 } _ => { let i1_7: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = call_l_lake_instreprdynlib_repr_redarg(i1_7.clone()); let i1_9: lean_obj::Obj = { let (
        i2_1, i2_2, i2_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (i1_2.clone(), i1_8.clone(), i1_4.clone(),);
         match i2_3.unbox().unwrap_or_else(|| usize::from(i2_3.tag().expect(
        "an object"))) { 0 => {  i2_2 } 1 => { let i2_4: lean_obj::Obj = i2_3.ctor().expect("a constructor").field(
        0).clone(); let i2_5: lean_obj::Obj = i2_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i2_6: lean_obj::Obj,
        i2_7: u8| { let jp_2 = |i2_8: lean_obj::Obj| { let i2_9: lean_obj::Obj = call_l_lake_instreprdynlib_repr_redarg(
        i2_4.clone()); let i2_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i2_8.clone(), i2_9.clone()], 0).finish();
        let i2_11: lean_obj::Obj = { let (i3_1, i3_2, i3_3,): (lean_obj::Obj, lean_obj::Obj, lean_obj::Obj,) = (
        i2_1.clone(), i2_10.clone(), i2_5.clone(),);  match i3_3.unbox().unwrap_or_else(|| usize::from(i3_3.tag().expect(
        "an object"))) { 0 => {  i3_2 } 1 => { let i3_4: lean_obj::Obj = i3_3.ctor().expect("a constructor").field(
        0).clone(); let i3_5: lean_obj::Obj = i3_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut i3_6: lean_obj::Obj,
        i3_7: u8| { let jp_2 = |i3_8: lean_obj::Obj| { let i3_9: lean_obj::Obj = call_l_lake_instreprdynlib_repr_redarg(
        i3_4.clone()); let i3_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i3_8.clone(), i3_9.clone()], 0).finish();
        let i3_11: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lake_instreprdynlib_repr_spec_0_spec_0_spec_2_spec_3(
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
        let x_8: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__6.get().clone();
        let x_9: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__7.get().clone();
        let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_9.clone(), x_7.clone()], 0).finish();
        let x_11: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__8.get().clone();
        let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_10.clone(), x_11.clone()], 0).finish();
        let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_8.clone(), x_12.clone()], 0).finish();
        let x_14: lean_obj::Obj = call_l_std_format_fill(x_13.clone());
        x_14 } 1 => { let x_15: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__10.get().clone();
        x_15 } _ => unreachable!("a constructor the case lists") }
}
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lake.instReprDynlib.repr.spec_0.spec_0.spec_2.spec_3`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lake.instReprDynlib.repr.spec_0.spec_0.spec_2.spec_3",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_array_repr_at_lake_inst_repr_dynlib_repr_spec_0_spec_0_spec_2_spec_3<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = call_l_lake_instreprdynlib_repr_redarg(
        x_4.clone()); let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_9.clone()], 0).finish();
        let x_11: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lake_instreprdynlib_repr_spec_0_spec_0_spec_2_spec_3(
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
    fn call_l_array_repr_at_00lake_instreprdynlib_repr_spec_0(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Array_repr___at___00Lake_instReprDynlib_repr_spec__0";
    fn call_l_lake_instreprdynlib_repr_redarg(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instReprDynlib_repr___redArg";
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lake_instreprdynlib_repr_spec_0_spec_0_spec_2_spec_3(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lake_instReprDynlib_repr_spec__0_spec__0_spec__2_spec__3";
    fn call_l_repr_addappparen(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Repr_addAppParen";
    fn call_l_std_format_fill(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Format_fill";
    fn call_l_string_quote(a0: lean_obj::Obj) -> lean_obj::Obj = "l_String_quote";
}
lean_types::lean_items! {
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("#["));
    x_1
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_1`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_10`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__9.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_2`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_3`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_4`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("]"));
    x_1
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_5`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_6`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_7`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_8`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lake.instReprDynlib.repr.spec_0._closed_9`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LAKE_INSTREPRDYNLIB_REPR_SPEC__0___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("#[]"));
    x_1
});
/// `Bool.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("false"));
    x_1
});
/// `Bool.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Bool.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("true"));
    x_1
});
/// `Bool.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_BOOL_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_BOOL_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("{ "));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("path"));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_10`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("name"));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_11`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__11: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__10.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_12`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__12: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("plugin"));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_13`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__13: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__12.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_14`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__14: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(10);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_15`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__15: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("deps"));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_16`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__16: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__15.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_17`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__17: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("runtimeOnlyDeps"));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_18`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__18: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__17.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_19`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__19: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(19);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_20`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__20: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" }"));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_21`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__21: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_22`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__22: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__21.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_23`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__23: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_24`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__24: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__20.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprDynlib.repr._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(" := "));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__4.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__5.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instReprDynlib.repr._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(8);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lake.instReprDynlib.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("FilePath.mk "));
    x_1
});
/// `Lake.instReprDynlib.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTREPRDYNLIB_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
}
