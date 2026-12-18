//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instInhabitedPackageConfig`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedPackageConfig",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_types::init::prelude::Name", x1 = "&lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_package_config<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___CLOSED__0.get().clone();
    x_3
}
/// `Lake.instInhabitedPackageConfig.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedPackageConfig.default",
    boxed,
    types(x0 = "&lean_types::init::prelude::Name", x1 = "&lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_package_config_default<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___CLOSED__0.get().clone();
    x_3
}
/// `Lake.instInhabitedPackageConfig.default._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedPackageConfig.default._redArg", world, boxed)]
pub fn lake_inst_inhabited_package_config_default_red_arg() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__8.get().clone();
    x_2
}
}
lean_obj::global! {
    /// The constant `l_Lake_defaultBinDir`.
    pub static G_L_LAKE_DEFAULTBINDIR: lean_obj::Obj = "l_Lake_defaultBinDir";
    /// The constant `l_Lake_defaultBuildDir`.
    pub static G_L_LAKE_DEFAULTBUILDDIR: lean_obj::Obj = "l_Lake_defaultBuildDir";
    /// The constant `l_Lake_defaultIrDir`.
    pub static G_L_LAKE_DEFAULTIRDIR: lean_obj::Obj = "l_Lake_defaultIrDir";
    /// The constant `l_Lake_defaultLeanLibDir`.
    pub static G_L_LAKE_DEFAULTLEANLIBDIR: lean_obj::Obj = "l_Lake_defaultLeanLibDir";
    /// The constant `l_Lake_defaultNativeLibDir`.
    pub static G_L_LAKE_DEFAULTNATIVELIBDIR: lean_obj::Obj = "l_Lake_defaultNativeLibDir";
    /// The constant `l_Lake_defaultPackagesDir`.
    pub static G_L_LAKE_DEFAULTPACKAGESDIR: lean_obj::Obj = "l_Lake_defaultPackagesDir";
    /// The constant `l_Lake_defaultVersionTags`.
    pub static G_L_LAKE_DEFAULTVERSIONTAGS: lean_obj::Obj = "l_Lake_defaultVersionTags";
    /// The constant `l_Lake_instInhabitedLeanConfig_default`.
    pub static G_L_LAKE_INSTINHABITEDLEANCONFIG_DEFAULT: lean_obj::Obj = "l_Lake_instInhabitedLeanConfig_default";
}
lean_types::lean_items! {
/// `Lake.instInhabitedPackageConfig.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__8.get().clone();
        i1_2 };
    x_1
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("."));
    x_1
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_4`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__3.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_5`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("LICENSE"));
    x_1
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_6`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__5.get().clone();
    let _x_2: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        x_3.clone()).push(x_1.clone()));
    x_4
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_7`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("README.md"));
    x_1
});
/// `Lake.instInhabitedPackageConfig.default._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 1u8;
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__7.get().clone();
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__6.get().clone();
    let x_4: lean_obj::Obj = G_L_LAKE_DEFAULTVERSIONTAGS.get().clone();
    let x_5: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__4.get().clone();
    let x_6: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_8: lean_obj::Obj = G_L_LAKE_DEFAULTIRDIR.get().clone();
    let x_9: lean_obj::Obj = G_L_LAKE_DEFAULTBINDIR.get().clone();
    let x_10: lean_obj::Obj = G_L_LAKE_DEFAULTNATIVELIBDIR.get().clone();
    let x_11: lean_obj::Obj = G_L_LAKE_DEFAULTLEANLIBDIR.get().clone();
    let x_12: lean_obj::Obj = G_L_LAKE_DEFAULTBUILDDIR.get().clone();
    let x_13: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_14: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPACKAGECONFIG_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_15: u8 = 0u8;
    let x_16: lean_obj::Obj = G_L_LAKE_INSTINHABITEDLEANCONFIG_DEFAULT.get().clone();
    let x_17: lean_obj::Obj = G_L_LAKE_DEFAULTPACKAGESDIR.get().clone();
    let mut x_18: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_17.clone(), x_16.clone(), x_14.clone(), x_14.clone(),
        x_13.clone(), x_12.clone(), x_11.clone(), x_10.clone(), x_9.clone(), x_8.clone(), x_7.clone(), x_7.clone(),
        x_7.clone(), x_6.clone(), x_14.clone(), x_6.clone(), x_14.clone(), x_5.clone(), x_4.clone(), x_6.clone(),
        x_14.clone(), x_6.clone(), x_6.clone(), x_3.clone(), x_2.clone(), x_7.clone(), x_7.clone(), x_7.clone(),
        x_14.clone()], 7).finish();
    x_18.make_mut().expect("a new constructor").set_u8(0, x_15);
    x_18.make_mut().expect("a new constructor").set_u8(1, x_15);
    x_18.make_mut().expect("a new constructor").set_u8(2, x_15);
    x_18.make_mut().expect("a new constructor").set_u8(3, x_1);
    x_18.make_mut().expect("a new constructor").set_u8(4, x_15);
    x_18.make_mut().expect("a new constructor").set_u8(5, x_15);
    x_18.make_mut().expect("a new constructor").set_u8(6, x_15);
    x_18
});
}
