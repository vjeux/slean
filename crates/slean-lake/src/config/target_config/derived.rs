//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instInhabitedTargetConfig`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedTargetConfig",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_types::init::prelude::Name", x1 = "&lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_target_config<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___CLOSED__0.get().clone();
    x_3
}
/// `Lake.instInhabitedTargetConfig.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedTargetConfig.default",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_types::init::prelude::Name", x1 = "&lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_target_config_default<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: &A1,
        _x_2: &A2) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___CLOSED__0.get().clone();
    x_3
}
/// `Lake.instInhabitedTargetConfig.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedTargetConfig.default._redArg._lam_0", world, boxed)]
pub fn lake_inst_inhabited_target_config_default_red_arg_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj, _x_4: &lean_obj::Obj, _x_5: &lean_obj::Obj, _x_6: &lean_obj::Obj,
        x_7: lean_obj::Obj) -> lean_obj::Obj {
    let x_9: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__3.get().clone();
    let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_9.clone(), x_7.clone()], 0).finish();
    x_10
}
/// `Lake.instInhabitedTargetConfig.default._redArg._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedTargetConfig.default._redArg._lam_1", boxed)]
pub fn lake_inst_inhabited_target_config_default_red_arg_lam_1(_x_1: u8, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__2.get().clone();
    x_3
}
}
lean_obj::import! {
    pap fn pap_l_lake_instinhabitedtargetconfig_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedTargetConfig_default___redArg___lam__0___boxed" / 8;
    pap fn pap_l_lake_instinhabitedtargetconfig_default_redarg_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedTargetConfig_default___redArg___lam__1___boxed" / 2;
}
lean_obj::global! {
    /// The constant `l_Lake_instInhabitedJobState_default`.
    pub static G_L_LAKE_INSTINHABITEDJOBSTATE_DEFAULT: lean_obj::Obj = "l_Lake_instInhabitedJobState_default";
}
lean_types::lean_items! {
/// `Lake.instInhabitedTargetConfig.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___CLOSED__2.get().clone();
        i1_2 };
    x_1
});
/// `Lake.instInhabitedTargetConfig.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lake_instinhabitedtargetconfig_default_redarg_lam_0_boxed_0());
    x_1
});
/// `Lake.instInhabitedTargetConfig.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lake_instinhabitedtargetconfig_default_redarg_lam_1_boxed_0());
    x_1
});
/// `Lake.instInhabitedTargetConfig.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instInhabitedTargetConfig.default._redArg._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = G_L_LAKE_INSTINHABITEDJOBSTATE_DEFAULT.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Lake.instInhabitedTargetConfig.default._redArg._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LTask::<lean_obj::Obj>::pure(x_1.clone()));
    x_2
});
/// `Lake.instInhabitedTargetConfig.default._redArg._lam_0._closed_2`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
/// `Lake.instInhabitedTargetConfig.default._redArg._lam_0._closed_3`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: u8 = 0u8;
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: lean_obj::Obj = K_L_LAKE_INSTINHABITEDTARGETCONFIG_DEFAULT___REDARG___LAM__0___CLOSED__1.get().clone();
    let mut x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_4.clone(), x_3.clone(), x_2.clone()], 1).finish();
    x_5.make_mut().expect("a new constructor").set_u8(0, x_1);
    x_5
});
}
