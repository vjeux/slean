//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instInhabitedLeanLibConfig`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedLeanLibConfig",
    types(x0 = "lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_lean_lib_config<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = call_l_lake_instinhabitedleanlibconfig_default(x_1.clone());
    x_2
}
/// `Lake.instInhabitedLeanLibConfig.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedLeanLibConfig.default",
    types(x0 = "lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_lean_lib_config_default<A1: lean_obj::Value>(x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = G_L_LAKE_INSTINHABITEDLEANCONFIG_DEFAULT.get().clone();
    let x_4: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__1.get().clone();
    let _x_5: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    let x_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        x_6.clone()).push(x_1.clone()));
    let x_8: usize = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).len();
    let x_9: usize = 0usize;
    let x_10: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (usize, usize, lean_obj::Obj,) = (x_8, x_9, x_7.clone(),);
        let i1_4: u8 = u8::from(i1_2 < i1_1);
        match i1_4 as usize { 0 => {  i1_3 } 1 => { let i1_5: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3)).get(i1_2).expect("an index in bounds").clone();
        let i1_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_7: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6))); lean_obj::Value::into_obj(arr) };
        let i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_5.clone()], 0).finish(); let i1_9: usize = 1usize;
        let i1_10: usize = i1_2.wrapping_add(i1_9);
        let i1_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_8))); lean_obj::Value::into_obj(arr) };
        let i1_12: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lake_instinhabitedleanlibconfig_default_spec_0(
        i1_1, i1_10, i1_11.clone()); i1_12 } _ => unreachable!("a constructor the case lists") } };
    let x_11: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__2.get().clone();
    let x_12: u8 = 0u8;
    let x_13: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__3.get().clone();
    let x_14: lean_obj::Obj = K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__4.get().clone();
    let mut x_15: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_4.clone(), x_7.clone(), x_10.clone(),
        x_11.clone(), x_13.clone(), x_13.clone(), x_14.clone(), x_2.clone()], 4).finish();
    x_15.make_mut().expect("a new constructor").set_u8(0, x_12);
    x_15.make_mut().expect("a new constructor").set_u8(1, x_12);
    x_15.make_mut().expect("a new constructor").set_u8(2, x_12);
    x_15.make_mut().expect("a new constructor").set_u8(3, x_12);
    x_15
}
/// `Lake.instInhabitedLeanLibConfig.default._lam_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedLeanLibConfig.default._lam_0", boxed, types(x0 = "u8"))]
pub fn lake_inst_inhabited_lean_lib_config_default_lam_0<A1: lean_types::BoxedScalar>(x_1: A1) -> lean_obj::Obj {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let jp_1 = |x_2: lean_obj::Obj| { let _x_3: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let x_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        x_4.clone()).push(x_2.clone())); x_5 };
    match x_1 as usize { 0 => { let x_6: lean_obj::Obj = G_L_LAKE_MODULE_OFACET.get().clone(); jp_1(
        x_6.clone()) } 1 => { let x_7: lean_obj::Obj = G_L_LAKE_MODULE_OEXPORTFACET.get().clone(); jp_1(
        x_7.clone()) } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lake.instInhabitedLeanLibConfig.default.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lake.instInhabitedLeanLibConfig.default.spec_0",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lake_inst_inhabited_lean_lib_config_default_spec_0<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: u8 = u8::from(x_2 < x_1);
    match x_4 as usize { 0 => {  x_3 } 1 => { let x_5: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_7: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))); lean_obj::Value::into_obj(arr) };
        let x_8: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_5.clone()], 0).finish(); let x_9: usize = 1usize;
        let x_10: usize = x_2.wrapping_add(x_9);
        let x_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8))); lean_obj::Value::into_obj(arr) };
        let x_12: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (usize, usize, lean_obj::Obj,) = (x_1, x_10, x_11.clone(),);
        let i1_4: u8 = u8::from(i1_2 < i1_1);
        match i1_4 as usize { 0 => {  i1_3 } 1 => { let i1_5: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3)).get(i1_2).expect("an index in bounds").clone();
        let i1_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_7: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6))); lean_obj::Value::into_obj(arr) };
        let i1_8: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_5.clone()], 0).finish(); let i1_9: usize = 1usize;
        let i1_10: usize = i1_2.wrapping_add(i1_9);
        let i1_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_8))); lean_obj::Value::into_obj(arr) };
        let i1_12: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lake_instinhabitedleanlibconfig_default_spec_0(
        i1_1, i1_10, i1_11.clone()); i1_12 } _ => unreachable!("a constructor the case lists") } };
        x_12 } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_lake_instinhabitedleanlibconfig_default(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instInhabitedLeanLibConfig_default";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lake_instinhabitedleanlibconfig_default_spec_0(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_instInhabitedLeanLibConfig_default_spec__0";
    pap fn pap_l_lake_instinhabitedleanlibconfig_default_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedLeanLibConfig_default___lam__0___boxed" / 1;
}
lean_obj::global! {
    /// The constant `l_Lake_instInhabitedLeanConfig_default`.
    pub static G_L_LAKE_INSTINHABITEDLEANCONFIG_DEFAULT: lean_obj::Obj = "l_Lake_instInhabitedLeanConfig_default";
    /// The constant `l_Lake_LeanLib_leanArtsFacet`.
    pub static G_L_LAKE_LEANLIB_LEANARTSFACET: lean_obj::Obj = "l_Lake_LeanLib_leanArtsFacet";
    /// The constant `l_Lake_Module_oExportFacet`.
    pub static G_L_LAKE_MODULE_OEXPORTFACET: lean_obj::Obj = "l_Lake_Module_oExportFacet";
    /// The constant `l_Lake_Module_oFacet`.
    pub static G_L_LAKE_MODULE_OFACET: lean_obj::Obj = "l_Lake_Module_oFacet";
}
lean_types::lean_items! {
/// `Lake.instInhabitedLeanLibConfig.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lake_instinhabitedleanlibconfig_default_lam_0_boxed_0());
    x_1
});
/// `Lake.instInhabitedLeanLibConfig.default._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("."));
    x_1
});
/// `Lake.instInhabitedLeanLibConfig.default._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
/// `Lake.instInhabitedLeanLibConfig.default._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lake.instInhabitedLeanLibConfig.default._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDLEANLIBCONFIG_DEFAULT___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = G_L_LAKE_LEANLIB_LEANARTSFACET.get().clone();
    let _x_2: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        x_3.clone()).push(x_1.clone()));
    x_4
});
}
