//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instInhabitedPostUpdateHook`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedPostUpdateHook",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_post_update_hook<A1: lean_obj::Value>(_x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPOSTUPDATEHOOK_DEFAULT___REDARG___CLOSED__0.get().clone();
    x_2
}
/// `Lake.instInhabitedPostUpdateHook.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lake.instInhabitedPostUpdateHook.default",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_types::init::prelude::Name")
)]
pub fn lake_inst_inhabited_post_update_hook_default<A1: lean_obj::Value>(_x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LAKE_INSTINHABITEDPOSTUPDATEHOOK_DEFAULT___REDARG___CLOSED__0.get().clone();
    x_2
}
/// `Lake.instInhabitedPostUpdateHook.default._redArg._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedPostUpdateHook.default._redArg._lam_0", world, boxed)]
pub fn lake_inst_inhabited_post_update_hook_default_red_arg_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj,
        x_3: lean_obj::Obj) -> lean_obj::Obj {
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_5.clone(), x_3.clone()], 0).finish();
    x_6
}
}
lean_obj::import! {
    pap fn pap_l_lake_instinhabitedpostupdatehook_default_redarg_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instInhabitedPostUpdateHook_default___redArg___lam__0___boxed" / 4;
}
lean_types::lean_items! {
/// `Lake.instInhabitedPostUpdateHook.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDPOSTUPDATEHOOK_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lake_instinhabitedpostupdatehook_default_redarg_lam_0_boxed_0());
    x_1
});
}
