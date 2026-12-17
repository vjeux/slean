//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Server.Test.Runner.Client.instFromJsonStrictOrLazy`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.instFromJsonStrictOrLazy", erased = [0, 1], red_arg(x2, x3), types(x2 = "lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Obj>", x3 = "lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Obj>"))]
pub fn lean_server_test_runner_client_inst_from_json_strict_or_lazy<A3: lean_obj::Value, A4: lean_obj::Value>(x_3: A3,
        x_4: A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_server_test_runner_client_instfromjsonstrictorlazy_fromjson_4(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), x_3.clone(), x_4.clone()));
    x_5
}
/// `Lean.Server.Test.Runner.Client.instToJsonStrictOrLazy`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.Test.Runner.Client.instToJsonStrictOrLazy", erased = [0, 1], red_arg(x2, x3), types(x2 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>", x3 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn lean_server_test_runner_client_inst_to_json_strict_or_lazy<A3: lean_obj::Value, A4: lean_obj::Value>(x_3: A3,
        x_4: A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_server_test_runner_client_insttojsonstrictorlazy_tojson_4(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), x_3.clone(), x_4.clone()));
    x_5
}
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse`, from its IR.
#[lean_obj::lean_export(
    "Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse",
    module = "Lean.Server.Test.Runner"
)]
pub fn lean_server_test_runner_inst_from_json_get_widgets_response() -> lean_obj::Obj {
    K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE.get().clone()
}
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson",
    types(x0 = "lean_types::lean::data::json::basic::Json")
)]
pub fn lean_server_test_runner_inst_from_json_get_widgets_response_from_json<A1: lean_obj::Value>(
        x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_1.clone(), x_2.clone(),);
        let i1_3: lean_obj::Obj = call_l_lean_json_getobjvald(i1_1.clone(), &i1_2); let i1_4: lean_obj::Obj = { let (
        i2_1,): (lean_obj::Obj,) = (i1_3.clone(),);  match i2_1.unbox().unwrap_or_else(|| usize::from(i2_1.tag().expect(
        "an object"))) { 4 => { let i2_2: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(0).clone();
        let i2_3: usize = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_2)).len(); let i2_4: usize = 0usize;
        let i2_5: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_server_test_runner_instfromjsongetwidgetsresponse_fromjson_spec_0_spec_0_spec_2(
        i2_3, i2_4, i2_2.clone());
        i2_5 } _ => { let i2_6: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONHYP_FROMJSON_SPEC__1_SPEC__2___CLOSED__0.get().clone();
        let i2_7: lean_obj::Obj = lean_obj::Obj::boxed(80); let i2_8: lean_obj::Obj = call_l_lean_json_pretty(
        i2_1.clone(), &i2_7); let i2_9: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_6)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_8)).as_str()].concat()));
        let i2_10: lean_obj::Obj = K_L_LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONHYP_FROMJSON_SPEC__1_SPEC__2___CLOSED__1.get().clone();
        let i2_11: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_9)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_10)).as_str()].concat())); let i2_12: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i2_11.clone()], 0).finish();
        i2_12 } } }; i1_4 };
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |mut x_5: lean_obj::Obj,
        x_6: u8| { let x_7: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__9.get().clone();
        let x_8: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)).as_str()].concat())); let jp_2 = |x_9: lean_obj::Obj| {  x_9 };
        match x_6 as usize { 0 => { x_5.make_mut().expect("a constructor").set(0, x_8.clone()); jp_2(
        x_5.clone()) } 1 => { let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_8.clone()], 0).finish(); jp_2(
        x_10.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_11: u8 = u8::from(
        !x_3.is_exclusive()); match x_11 as usize { 0 => {  jp_1(x_3.clone(), x_11) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_11) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_12: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let jp_3 = |x_13: lean_obj::Obj, x_14: u8| { let jp_4 = |x_15: lean_obj::Obj| {  x_15 };
        match x_14 as usize { 0 => {  jp_4(x_13.clone()) } 1 => { let x_16: lean_obj::Obj = lean_obj::Obj::new_ctor(1,
        [x_12.clone()], 0).finish(); jp_4(x_16.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_17: u8 = u8::from(!x_3.is_exclusive()); match x_17 as usize { 0 => {  jp_3(x_3.clone(),
        x_17) } 1 => {  jp_3(lean_obj::Obj::boxed(0), x_17) } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson.spec_0.spec_0.spec_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson.spec_0.spec_0.spec_2",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_from_json_at_lean_json_get_obj_val_as_at_lean_server_test_runner_inst_from_json_get_widgets_response_from_json_spec_0_spec_0_spec_2<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: u8 = u8::from(x_2 < x_1);
    match x_4 as usize { 0 => { let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_3.clone()], 0).finish();
        x_5 } 1 => { let x_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_7: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONWIDGETINSTANCE_FROMJSON___CLOSED__0.get().clone();
        let x_8: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_6.clone(), x_7.clone(),);
        let i1_3: lean_obj::Obj = call_l_lean_json_getobjvald(i1_1.clone(), &i1_2);
        let i1_4: lean_obj::Obj = call_l_lean_name_fromjson_x3f(i1_3.clone()); i1_4 }; match x_8.unbox().unwrap_or_else(
        || usize::from(x_8.tag().expect("an object"))) { 0 => { let x_9: lean_obj::Obj = x_8.ctor().expect(
        "a constructor").field(0).clone(); let jp_1 = |x_10: lean_obj::Obj,
        x_11: u8| { let jp_2 = |x_12: lean_obj::Obj| {  x_12 }; match x_11 as usize { 0 => {  jp_2(
        x_10.clone()) } 1 => { let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_9.clone()], 0).finish(); jp_2(
        x_13.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_14: u8 = u8::from(
        !x_8.is_exclusive()); match x_14 as usize { 0 => {  jp_1(x_8.clone(), x_14) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_14) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_15: lean_obj::Obj = x_8.ctor().expect("a constructor").field(
        0).clone();
        let x_16: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONWIDGETINSTANCE_FROMJSON___CLOSED__9.get().clone();
        let x_17: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_6.clone(), x_16.clone(),);
        let i1_3: lean_obj::Obj = call_l_lean_json_getobjvald(i1_1.clone(), &i1_2);
        let i1_4: lean_obj::Obj = call_l_lean_uint64_fromjson_x3f(i1_3.clone()); i1_4 };
        match x_17.unbox().unwrap_or_else(|| usize::from(x_17.tag().expect(
        "an object"))) { 0 => { let x_18: lean_obj::Obj = x_17.ctor().expect("a constructor").field(0).clone();
        let jp_3 = |x_19: lean_obj::Obj, x_20: u8| { let jp_4 = |x_21: lean_obj::Obj| {  x_21 };
        match x_20 as usize { 0 => {  jp_4(x_19.clone()) } 1 => { let x_22: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [x_18.clone()], 0).finish(); jp_4(x_22.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_23: u8 = u8::from(!x_17.is_exclusive()); match x_23 as usize { 0 => {  jp_3(x_17.clone(),
        x_23) } 1 => {  jp_3(lean_obj::Obj::boxed(0), x_23) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_24: lean_obj::Obj = x_17.ctor().expect("a constructor").field(
        0).clone();
        let x_25: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONWIDGETINSTANCE_FROMJSON___CLOSED__14.get().clone();
        let x_26: lean_obj::Obj = call_l_lean_json_getobjval_x3f(x_6.clone(), &x_25); match x_26.unbox().unwrap_or_else(
        || usize::from(x_26.tag().expect("an object"))) { 0 => { let x_27: lean_obj::Obj = x_26.ctor().expect(
        "a constructor").field(0).clone(); let jp_5 = |x_28: lean_obj::Obj,
        x_29: u8| { let jp_6 = |x_30: lean_obj::Obj| {  x_30 }; match x_29 as usize { 0 => {  jp_6(
        x_28.clone()) } 1 => { let x_31: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_27.clone()], 0).finish(); jp_6(
        x_31.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_32: u8 = u8::from(
        !x_26.is_exclusive()); match x_32 as usize { 0 => {  jp_5(x_26.clone(), x_32) } 1 => {  jp_5(lean_obj::Obj::boxed(
        0), x_32) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_33: lean_obj::Obj = x_26.ctor().expect("a constructor").field(
        0).clone();
        let x_34: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONINTERACTIVETERMGOAL_FROMJSON___CLOSED__10.get().clone();
        let x_35: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_6.clone(), x_34.clone(),);
        let i1_3: lean_obj::Obj = call_l_lean_json_getobjvald(i1_1.clone(), &i1_2); let i1_4: lean_obj::Obj = { let (
        i2_1,): (lean_obj::Obj,) = (i1_3.clone(),);  match i2_1.unbox().unwrap_or_else(|| usize::from(i2_1.tag().expect(
        "an object"))) { 0 => { let i2_2: lean_obj::Obj = K_L_LEAN_OPTION_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON_SPEC__0_SPEC__0_SPEC__1_SPEC__2___CLOSED__0.get().clone();
        i2_2 } _ => { let i2_3: lean_obj::Obj = call_l_lean_lsp_instfromjsonrange_fromjson(i2_1.clone());
        match i2_3.unbox().unwrap_or_else(|| usize::from(i2_3.tag().expect(
        "an object"))) { 0 => { let i2_4: lean_obj::Obj = i2_3.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |i2_5: lean_obj::Obj, i2_6: u8| { let jp_2 = |i2_7: lean_obj::Obj| {  i2_7 };
        match i2_6 as usize { 0 => {  jp_2(i2_5.clone()) } 1 => { let i2_8: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [i2_4.clone()], 0).finish(); jp_2(i2_8.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i2_9: u8 = u8::from(!i2_3.is_exclusive()); match i2_9 as usize { 0 => {  jp_1(i2_3.clone(),
        i2_9) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i2_9) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i2_10: lean_obj::Obj = i2_3.ctor().expect("a constructor").field(
        0).clone(); let jp_3 = |mut i2_11: lean_obj::Obj, i2_12: u8| { let i2_13: lean_obj::Obj = lean_obj::Obj::new_ctor(
        1, [i2_10.clone()], 0).finish(); let jp_4 = |i2_14: lean_obj::Obj| {  i2_14 };
        match i2_12 as usize { 0 => { i2_11.make_mut().expect("a constructor").set(0, i2_13.clone()); jp_4(
        i2_11.clone()) } 1 => { let i2_15: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [i2_13.clone()], 0).finish(); jp_4(
        i2_15.clone()) } _ => unreachable!("a constructor the case lists") } }; let i2_16: u8 = u8::from(
        !i2_3.is_exclusive()); match i2_16 as usize { 0 => {  jp_3(i2_3.clone(), i2_16) } 1 => {  jp_3(
        lean_obj::Obj::boxed(0), i2_16) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } } }; i1_4 }; match x_35.unbox().unwrap_or_else(|| usize::from(
        x_35.tag().expect("an object"))) { 0 => { let x_36: lean_obj::Obj = x_35.ctor().expect("a constructor").field(
        0).clone(); let jp_7 = |x_37: lean_obj::Obj, x_38: u8| { let jp_8 = |x_39: lean_obj::Obj| {  x_39 };
        match x_38 as usize { 0 => {  jp_8(x_37.clone()) } 1 => { let x_40: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [x_36.clone()], 0).finish(); jp_8(x_40.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_41: u8 = u8::from(!x_35.is_exclusive()); match x_41 as usize { 0 => {  jp_7(x_35.clone(),
        x_41) } 1 => {  jp_7(lean_obj::Obj::boxed(0), x_41) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_42: lean_obj::Obj = x_35.ctor().expect("a constructor").field(
        0).clone(); let x_43: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_44: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_43))); lean_obj::Value::into_obj(arr) };
        let x_45: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_server_test_runner_instfromjsongetwidgetsresponse_fromjson_spec_0_spec_0_spec_2_lam_0_1(
        x_33.clone())); let mut x_46: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_15.clone(), x_45.clone()],
        8).finish(); let x_47: u64 = <lean_types::Boxed<u64> as lean_types::BoxedApi<u64>>::get(
        <lean_types::Boxed<u64> as lean_obj::Value>::cast_ref(&x_24.clone())); x_46.make_mut().expect(
        "a new constructor").set_u64(0, x_47); let x_48: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_49: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_46.clone(), x_42.clone(), x_48.clone()], 0).finish();
        let x_50: usize = 1usize; let x_51: usize = x_2.wrapping_add(x_50);
        let x_52: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_44))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_49))); lean_obj::Value::into_obj(arr) };
        let x_53: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_server_test_runner_instfromjsongetwidgetsresponse_fromjson_spec_0_spec_0_spec_2(
        x_1, x_51, x_52.clone()); x_53 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson.spec_0.spec_0.spec_2._lam_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson.spec_0.spec_0.spec_2._lam_0",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_from_json_at_lean_json_get_obj_val_as_at_lean_server_test_runner_inst_from_json_get_widgets_response_from_json_spec_0_spec_0_spec_2_lam_0<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: A1, x_2: A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_2.clone()], 0).finish();
    x_3
}
}
lean_obj::import! {
    fn call_l_lean_json_getobjval_x3f(a0: lean_obj::Obj,
        a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_getObjVal_x3f";
    fn call_l_lean_json_getobjvald(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_getObjValD";
    fn call_l_lean_json_pretty(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_pretty";
    fn call_l_lean_lsp_instfromjsonrange_fromjson(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Lsp_instFromJsonRange_fromJson";
    fn call_l_lean_name_fromjson_x3f(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_fromJson_x3f";
    fn call_l_lean_name_hasmacroscopes(a0: &lean_obj::Obj) -> u8 = "l_Lean_Name_hasMacroScopes";
    fn call_l_lean_name_isinaccessibleusername(a0: lean_obj::Obj) -> u8 = "l_Lean_Name_isInaccessibleUserName";
    fn call_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
    fn call_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
    fn call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        a0: &lean_obj::Obj, a1: u8,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0_spec__0";
    fn call_l_lean_uint64_fromjson_x3f(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_UInt64_fromJson_x3f";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_server_test_runner_instfromjsongetwidgetsresponse_fromjson_spec_0_spec_0_spec_2(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_Test_Runner_instFromJsonGetWidgetsResponse_fromJson_spec__0_spec__0_spec__2";
    fn call_l_private_init_data_tostring_name_0_lean_name_tostringwithtoken_maybepseudosyntax(
        a0: &lean_obj::Obj) -> u8 = "l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithToken_maybePseudoSyntax";
    pap fn pap_l_lean_server_test_runner_client_instfromjsonstrictorlazy_fromjson_4(a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Server_Test_Runner_Client_instFromJsonStrictOrLazy_fromJson" / 5;
    pap fn pap_l_lean_server_test_runner_client_insttojsonstrictorlazy_tojson_4(a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Server_Test_Runner_Client_instToJsonStrictOrLazy_toJson" / 5;
    pap fn pap_l_lean_server_test_runner_instfromjsongetwidgetsresponse_fromjson_0() -> lean_obj::closure::Closure = "l_Lean_Server_Test_Runner_instFromJsonGetWidgetsResponse_fromJson" / 1;
    pap fn pap_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_server_test_runner_instfromjsongetwidgetsresponse_fromjson_spec_0_spec_0_spec_2_lam_0_1(
        a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Server_Test_Runner_instFromJsonGetWidgetsResponse_fromJson_spec__0_spec__0_spec__2___lam__0" / 2;
}
lean_types::lean_items! {
/// `Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Server.Test.Runner.Client.instFromJsonHyp.fromJson.spec_1.spec_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONHYP_FROMJSON_SPEC__1_SPEC__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("expected JSON array, got '"));
    x_1
});
/// `Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Server.Test.Runner.Client.instFromJsonHyp.fromJson.spec_1.spec_2._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONHYP_FROMJSON_SPEC__1_SPEC__2___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("'"));
    x_1
});
/// `Lean.Name.toStringWithToken._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_NAME_TOSTRINGWITHTOKEN___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("."));
    x_1
});
/// `Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson.spec_0.spec_0.spec_1.spec_2._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_OPTION_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON_SPEC__0_SPEC__0_SPEC__1_SPEC__2___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Server.Test.Runner.Client.instFromJsonInteractiveTermGoal.fromJson._closed_10`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONINTERACTIVETERMGOAL_FROMJSON___CLOSED__10: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("range"));
    x_1
});
/// `Lean.Server.Test.Runner.Client.instFromJsonSubexprInfo.fromJson._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONSUBEXPRINFO_FROMJSON___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Lean"));
    x_1
});
/// `Lean.Server.Test.Runner.Client.instFromJsonSubexprInfo.fromJson._closed_14`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONSUBEXPRINFO_FROMJSON___CLOSED__14: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(": "));
    x_1
});
/// `Lean.Server.Test.Runner.Client.instFromJsonSubexprInfo.fromJson._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONSUBEXPRINFO_FROMJSON___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("."));
    x_1
});
/// `Lean.Server.Test.Runner.Client.instFromJsonWidgetInstance.fromJson._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONWIDGETINSTANCE_FROMJSON___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("id"));
    x_1
});
/// `Lean.Server.Test.Runner.Client.instFromJsonWidgetInstance.fromJson._closed_14`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONWIDGETINSTANCE_FROMJSON___CLOSED__14: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("props"));
    x_1
});
/// `Lean.Server.Test.Runner.Client.instFromJsonWidgetInstance.fromJson._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONWIDGETINSTANCE_FROMJSON___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("javascriptHash"));
    x_1
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("widgets"));
    x_1
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("Widget"));
    x_1
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("GetWidgetsResponse"));
    x_1
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__1.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONSUBEXPRINFO_FROMJSON___CLOSED__1.get().clone();
    let x_4: lean_obj::Obj = call_l_lean_name_mkstr3(x_3.clone(), x_2.clone(), x_1.clone());
    x_4
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_4`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 1u8;
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, u8,) = (x_2.clone(), x_1,);
        let i1_3: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHTOKEN___CLOSED__0.get().clone();
        match i1_2 as usize { 0 => { let i1_4: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_2, i1_1.clone()); i1_4 } 1 => { let i1_5: u8 = call_l_lean_name_isinaccessibleusername(i1_1.clone());
        match i1_5 as usize { 0 => { let i1_6: u8 = call_l_lean_name_hasmacroscopes(&i1_1);
        match i1_6 as usize { 0 => { let i1_7: u8 = call_l_private_init_data_tostring_name_0_lean_name_tostringwithtoken_maybepseudosyntax(
        &i1_1);
        match i1_7 as usize { 0 => { let i1_8: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_2, i1_1.clone());
        i1_8 } 1 => { let i1_9: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_6, i1_1.clone()); i1_9 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_10: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_5, i1_1.clone()); i1_10 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_11: u8 = 0u8;
        let i1_12: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_11, i1_1.clone()); i1_12 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } };
    x_3
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_5`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONSUBEXPRINFO_FROMJSON___CLOSED__9.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__4.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str()].concat()));
    x_3
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_6`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = call_l_lean_name_mkstr1(x_1.clone());
    x_2
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_7`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 1u8;
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__6.get().clone();
    let x_3: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, u8,) = (x_2.clone(), x_1,);
        let i1_3: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHTOKEN___CLOSED__0.get().clone();
        match i1_2 as usize { 0 => { let i1_4: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_2, i1_1.clone()); i1_4 } 1 => { let i1_5: u8 = call_l_lean_name_isinaccessibleusername(i1_1.clone());
        match i1_5 as usize { 0 => { let i1_6: u8 = call_l_lean_name_hasmacroscopes(&i1_1);
        match i1_6 as usize { 0 => { let i1_7: u8 = call_l_private_init_data_tostring_name_0_lean_name_tostringwithtoken_maybepseudosyntax(
        &i1_1);
        match i1_7 as usize { 0 => { let i1_8: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_2, i1_1.clone());
        i1_8 } 1 => { let i1_9: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_6, i1_1.clone()); i1_9 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_10: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_5, i1_1.clone()); i1_10 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_11: u8 = 0u8;
        let i1_12: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithtoken_at_00lean_name_tostring_spec_0_spec_0(
        &i1_3, i1_11, i1_1.clone()); i1_12 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } };
    x_3
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__7.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__5.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str()].concat()));
    x_3
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse.fromJson._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_CLIENT_INSTFROMJSONSUBEXPRINFO_FROMJSON___CLOSED__14.get().clone();
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE_FROMJSON___CLOSED__8.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str()].concat()));
    x_3
});
/// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_TEST_RUNNER_INSTFROMJSONGETWIDGETSRESPONSE___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_server_test_runner_instfromjsongetwidgetsresponse_fromjson_0());
    x_1
});
}
