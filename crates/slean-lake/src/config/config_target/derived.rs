//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instInhabitedLeanExeConfig`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedLeanExeConfig",
    types(x0 = "lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_lean_exe_config<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = call_l_lake_instinhabitedleanexeconfig_default(x_1.clone());
    x_2
}
/// `Lake.instInhabitedLeanExeConfig.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedLeanExeConfig.default",
    types(x0 = "lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_lean_exe_config_default<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = G_L_LAKE_INSTINHABITEDLEANCONFIG_DEFAULT.get().clone();
    let x_4: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT___CLOSED__2.get().clone();
    let x_6: u8 = 0u8;
    let x_7: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, u8, lean_obj::Obj,) = (x_5.clone(), x_6,
        x_1.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_4: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHSEP___AT___00LEAN_NAME_TOSTRINGWITHSEP___AT___00LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT_SPEC__0_SPEC__0___CLOSED__0.get().clone();
        i1_4 } 1 => { let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(0).clone();
        let i1_6: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone(); let i1_7: u8 = 0u8;
        match i1_5.unbox().unwrap_or_else(|| usize::from(i1_5.tag().expect(
        "an object"))) { 0 => { let i1_8: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(
        i1_2, i1_6.clone(), i1_7);
        i1_8 } _ => { let i1_9: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0(
        &i1_1, i1_2, i1_5.clone()); let i1_10: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat()));
        let i1_11: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(i1_2,
        i1_6.clone(), i1_7); let i1_12: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_10)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_11)).as_str()].concat())); i1_12 } } } 2 => { let i1_13: lean_obj::Obj = i1_3.ctor().expect(
        "a constructor").field(0).clone(); match i1_13.unbox().unwrap_or_else(|| usize::from(i1_13.tag().expect(
        "an object"))) { 0 => { let i1_14: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_15: lean_obj::Obj = call_l_nat_reprfast(i1_14.clone());
        i1_15 } _ => { let i1_16: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_17: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        &i1_1, i1_2, i1_13.clone()); let i1_18: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_17)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat())); let i1_19: lean_obj::Obj = call_l_nat_reprfast(i1_16.clone());
        let i1_20: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_18)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_19)).as_str()].concat())); i1_20 } } } _ => unreachable!("a constructor the case lists") } };
    let x_8: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT___CLOSED__3.get().clone();
    let mut x_9: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_4.clone(), x_1.clone(), x_7.clone(),
        x_8.clone(), x_8.clone(), x_2.clone()], 1).finish();
    x_9.make_mut().expect("a new constructor").set_u8(0, x_6);
    x_9
}
/// `Lake.instInhabitedLeanExeConfig.default._lam_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedLeanExeConfig.default._lam_0", boxed, types(x0 = "u8"))]
pub fn lake_inst_inhabited_lean_exe_config_default_lam_0<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let jp_1 = |x_2: lean_obj::Obj| { let _x_3: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let x_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        x_4.clone()).push(x_2.clone())); x_5 };
    match x_1 as usize { 0 => { let x_6: lean_obj::Obj = G_L_LAKE_MODULE_OFACET.get().clone(); jp_1(
        x_6.clone()) } 1 => { let x_7: lean_obj::Obj = G_L_LAKE_MODULE_OEXPORTFACET.get().clone(); jp_1(
        x_7.clone()) } _ => unreachable!("a constructor the case lists") }
}
/// `Lean.Name.toStringWithSep._at_.Lake.instInhabitedLeanExeConfig.default.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Name.toStringWithSep._at_.Lake.instInhabitedLeanExeConfig.default.spec_0",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "u8", x2 = "lean_obj::Obj")
)]
pub fn lean_name_to_string_with_sep_at_lake_inst_inhabited_lean_exe_config_default_spec_0<A1: lean_obj::Value,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: &A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => { let x_4: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHSEP___AT___00LEAN_NAME_TOSTRINGWITHSEP___AT___00LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT_SPEC__0_SPEC__0___CLOSED__0.get().clone();
        x_4 } 1 => { let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(0).clone();
        let x_6: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone(); let x_7: u8 = 0u8;
        match x_5.unbox().unwrap_or_else(|| usize::from(x_5.tag().expect(
        "an object"))) { 0 => { let x_8: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(
        x_2, x_6.clone(), x_7); x_8 } _ => { let x_9: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, u8,
        lean_obj::Obj,) = (x_1.clone(), x_2, x_5.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(
        i1_3.tag().expect(
        "an object"))) { 0 => { let i1_4: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHSEP___AT___00LEAN_NAME_TOSTRINGWITHSEP___AT___00LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT_SPEC__0_SPEC__0___CLOSED__0.get().clone();
        i1_4 } 1 => { let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(0).clone();
        let i1_6: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone(); let i1_7: u8 = 0u8;
        match i1_5.unbox().unwrap_or_else(|| usize::from(i1_5.tag().expect(
        "an object"))) { 0 => { let i1_8: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(
        i1_2, i1_6.clone(), i1_7);
        i1_8 } _ => { let i1_9: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0(
        &i1_1, i1_2, i1_5.clone()); let i1_10: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat()));
        let i1_11: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(i1_2,
        i1_6.clone(), i1_7); let i1_12: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_10)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_11)).as_str()].concat())); i1_12 } } } 2 => { let i1_13: lean_obj::Obj = i1_3.ctor().expect(
        "a constructor").field(0).clone(); match i1_13.unbox().unwrap_or_else(|| usize::from(i1_13.tag().expect(
        "an object"))) { 0 => { let i1_14: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_15: lean_obj::Obj = call_l_nat_reprfast(i1_14.clone());
        i1_15 } _ => { let i1_16: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_17: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        &i1_1, i1_2, i1_13.clone()); let i1_18: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_17)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat())); let i1_19: lean_obj::Obj = call_l_nat_reprfast(i1_16.clone());
        let i1_20: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_18)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_19)).as_str()].concat())); i1_20 } } } _ => unreachable!("a constructor the case lists") } };
        let x_10: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_9)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str()].concat()));
        let x_11: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(x_2,
        x_6.clone(), x_7); let x_12: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_10)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_11)).as_str()].concat())); x_12 } } } 2 => { let x_13: lean_obj::Obj = x_3.ctor().expect(
        "a constructor").field(0).clone(); match x_13.unbox().unwrap_or_else(|| usize::from(x_13.tag().expect(
        "an object"))) { 0 => { let x_14: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let x_15: lean_obj::Obj = call_l_nat_reprfast(x_14.clone());
        x_15 } _ => { let x_16: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let x_17: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, u8, lean_obj::Obj,) = (x_1.clone(), x_2,
        x_13.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_4: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHSEP___AT___00LEAN_NAME_TOSTRINGWITHSEP___AT___00LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT_SPEC__0_SPEC__0___CLOSED__0.get().clone();
        i1_4 } 1 => { let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(0).clone();
        match i1_5.unbox().unwrap_or_else(|| usize::from(i1_5.tag().expect(
        "an object"))) { 0 => { let i1_6: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_7: u8 = 0u8;
        let i1_8: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(i1_2,
        i1_6.clone(), i1_7); i1_8 } _ => { let i1_9: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_10: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        &i1_1, i1_2, i1_5.clone()); let i1_11: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_10)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat())); let i1_12: u8 = 0u8;
        let i1_13: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(i1_2,
        i1_9.clone(), i1_12); let i1_14: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_11)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_13)).as_str()].concat())); i1_14 } } } 2 => { let i1_15: lean_obj::Obj = i1_3.ctor().expect(
        "a constructor").field(0).clone(); match i1_15.unbox().unwrap_or_else(|| usize::from(i1_15.tag().expect(
        "an object"))) { 0 => { let i1_16: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_17: lean_obj::Obj = call_l_nat_reprfast(i1_16.clone());
        i1_17 } _ => { let i1_18: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_19: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        &i1_1, i1_2, i1_15.clone()); let i1_20: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_19)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat())); let i1_21: lean_obj::Obj = call_l_nat_reprfast(i1_18.clone());
        let i1_22: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_20)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_21)).as_str()].concat())); i1_22 } } } _ => unreachable!("a constructor the case lists") } };
        let x_18: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_17)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str()].concat())); let x_19: lean_obj::Obj = call_l_nat_reprfast(x_16.clone());
        let x_20: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_18)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_19)).as_str()].concat())); x_20 } } } _ => unreachable!("a constructor the case lists") }
}
/// `Lean.Name.toStringWithSep._at_.Lean.Name.toStringWithSep._at_.Lake.instInhabitedLeanExeConfig.default.spec_0.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Name.toStringWithSep._at_.Lean.Name.toStringWithSep._at_.Lake.instInhabitedLeanExeConfig.default.spec_0.spec_0",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "u8", x2 = "lean_obj::Obj")
)]
pub fn lean_name_to_string_with_sep_at_lean_name_to_string_with_sep_at_lake_inst_inhabited_lean_exe_config_default_spec_0_spec_0<A1: lean_obj::Value,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: &A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => { let x_4: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHSEP___AT___00LEAN_NAME_TOSTRINGWITHSEP___AT___00LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT_SPEC__0_SPEC__0___CLOSED__0.get().clone();
        x_4 } 1 => { let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(0).clone();
        match x_5.unbox().unwrap_or_else(|| usize::from(x_5.tag().expect(
        "an object"))) { 0 => { let x_6: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let x_7: u8 = 0u8;
        let x_8: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(x_2,
        x_6.clone(), x_7); x_8 } _ => { let x_9: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let x_10: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, u8, lean_obj::Obj,) = (x_1.clone(), x_2,
        x_5.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_4: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHSEP___AT___00LEAN_NAME_TOSTRINGWITHSEP___AT___00LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT_SPEC__0_SPEC__0___CLOSED__0.get().clone();
        i1_4 } 1 => { let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(0).clone();
        match i1_5.unbox().unwrap_or_else(|| usize::from(i1_5.tag().expect(
        "an object"))) { 0 => { let i1_6: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_7: u8 = 0u8;
        let i1_8: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(i1_2,
        i1_6.clone(), i1_7); i1_8 } _ => { let i1_9: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_10: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        &i1_1, i1_2, i1_5.clone()); let i1_11: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_10)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat())); let i1_12: u8 = 0u8;
        let i1_13: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(i1_2,
        i1_9.clone(), i1_12); let i1_14: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_11)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_13)).as_str()].concat())); i1_14 } } } 2 => { let i1_15: lean_obj::Obj = i1_3.ctor().expect(
        "a constructor").field(0).clone(); match i1_15.unbox().unwrap_or_else(|| usize::from(i1_15.tag().expect(
        "an object"))) { 0 => { let i1_16: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_17: lean_obj::Obj = call_l_nat_reprfast(i1_16.clone());
        i1_17 } _ => { let i1_18: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_19: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        &i1_1, i1_2, i1_15.clone()); let i1_20: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_19)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat())); let i1_21: lean_obj::Obj = call_l_nat_reprfast(i1_18.clone());
        let i1_22: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_20)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_21)).as_str()].concat())); i1_22 } } } _ => unreachable!("a constructor the case lists") } };
        let x_11: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_10)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str()].concat())); let x_12: u8 = 0u8;
        let x_13: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(x_2,
        x_9.clone(), x_12); let x_14: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_11)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_13)).as_str()].concat())); x_14 } } } 2 => { let x_15: lean_obj::Obj = x_3.ctor().expect(
        "a constructor").field(0).clone(); match x_15.unbox().unwrap_or_else(|| usize::from(x_15.tag().expect(
        "an object"))) { 0 => { let x_16: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let x_17: lean_obj::Obj = call_l_nat_reprfast(x_16.clone());
        x_17 } _ => { let x_18: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let x_19: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (lean_obj::Obj, u8, lean_obj::Obj,) = (x_1.clone(), x_2,
        x_15.clone(),);  match i1_3.unbox().unwrap_or_else(|| usize::from(i1_3.tag().expect(
        "an object"))) { 0 => { let i1_4: lean_obj::Obj = K_L_LEAN_NAME_TOSTRINGWITHSEP___AT___00LEAN_NAME_TOSTRINGWITHSEP___AT___00LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT_SPEC__0_SPEC__0___CLOSED__0.get().clone();
        i1_4 } 1 => { let i1_5: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(0).clone();
        match i1_5.unbox().unwrap_or_else(|| usize::from(i1_5.tag().expect(
        "an object"))) { 0 => { let i1_6: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_7: u8 = 0u8;
        let i1_8: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(i1_2,
        i1_6.clone(), i1_7); i1_8 } _ => { let i1_9: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_10: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        &i1_1, i1_2, i1_5.clone()); let i1_11: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_10)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat())); let i1_12: u8 = 0u8;
        let i1_13: lean_obj::Obj = call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(i1_2,
        i1_9.clone(), i1_12); let i1_14: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_11)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_13)).as_str()].concat())); i1_14 } } } 2 => { let i1_15: lean_obj::Obj = i1_3.ctor().expect(
        "a constructor").field(0).clone(); match i1_15.unbox().unwrap_or_else(|| usize::from(i1_15.tag().expect(
        "an object"))) { 0 => { let i1_16: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_17: lean_obj::Obj = call_l_nat_reprfast(i1_16.clone());
        i1_17 } _ => { let i1_18: lean_obj::Obj = i1_3.ctor().expect("a constructor").field(1).clone();
        let i1_19: lean_obj::Obj = call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        &i1_1, i1_2, i1_15.clone()); let i1_20: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_19)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)).as_str()].concat())); let i1_21: lean_obj::Obj = call_l_nat_reprfast(i1_18.clone());
        let i1_22: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_20)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_21)).as_str()].concat())); i1_22 } } } _ => unreachable!("a constructor the case lists") } };
        let x_20: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_19)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str()].concat())); let x_21: lean_obj::Obj = call_l_nat_reprfast(x_18.clone());
        let x_22: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(
        &[<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_20)).as_str(),
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_21)).as_str()].concat())); x_22 } } } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_lake_instinhabitedleanexeconfig_default(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instInhabitedLeanExeConfig_default";
    fn call_l_lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0(a0: &lean_obj::Obj, a1: u8,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_toStringWithSep___at___00Lake_instInhabitedLeanExeConfig_default_spec__0";
    fn call_l_lean_name_tostringwithsep_at_00lean_name_tostringwithsep_at_00lake_instinhabitedleanexeconfig_default_spec_0_spec_0(
        a0: &lean_obj::Obj, a1: u8,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_toStringWithSep___at___00Lean_Name_toStringWithSep___at___00Lake_instInhabitedLeanExeConfig_default_spec__0_spec__0";
    fn call_l_nat_reprfast(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Nat_reprFast";
    fn call_l_private_init_data_tostring_name_0_lean_name_tostringwithsep_maybeescape(a0: u8, a1: lean_obj::Obj,
        a2: u8) -> lean_obj::Obj = "l___private_Init_Data_ToString_Name_0__Lean_Name_toStringWithSep_maybeEscape";
    pap fn pap_l_lake_instinhabitedleanexeconfig_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedLeanExeConfig_default___lam__0___boxed" / 1;
}
lean_obj::global! {
    /// The constant `l_Lake_instInhabitedLeanConfig_default`.
    pub static G_L_LAKE_INSTINHABITEDLEANCONFIG_DEFAULT: lean_obj::Obj = "l_Lake_instInhabitedLeanConfig_default";
    /// The constant `l_Lake_Module_oExportFacet`.
    pub static G_L_LAKE_MODULE_OEXPORTFACET: lean_obj::Obj = "l_Lake_Module_oExportFacet";
    /// The constant `l_Lake_Module_oFacet`.
    pub static G_L_LAKE_MODULE_OFACET: lean_obj::Obj = "l_Lake_Module_oFacet";
}
lean_types::lean_items! {
/// `Lake.instInhabitedLeanExeConfig.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lake_instinhabitedleanexeconfig_default_lam_0_boxed_0());
    x_1
});
/// `Lake.instInhabitedLeanExeConfig.default._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("."));
    x_1
});
/// `Lake.instInhabitedLeanExeConfig.default._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("-"));
    x_1
});
/// `Lake.instInhabitedLeanExeConfig.default._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Name.toStringWithSep._at_.Lean.Name.toStringWithSep._at_.Lake.instInhabitedLeanExeConfig.default.spec_0.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_NAME_TOSTRINGWITHSEP___AT___00LEAN_NAME_TOSTRINGWITHSEP___AT___00LAKE_INSTINHABITEDLEANEXECONFIG_DEFAULT_SPEC__0_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("[anonymous]"));
    x_1
});
}
