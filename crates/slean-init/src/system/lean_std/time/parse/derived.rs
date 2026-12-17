//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Std.Time.instInhabitedGenericFormat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Std.Time.instInhabitedGenericFormat",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_types::lean_std::time::format::basic::Awareness")
)]
pub fn std_time_inst_inhabited_generic_format<A1: lean_obj::Value>(_x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_STD_TIME_INSTINHABITEDGENERICFORMAT_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Std.Time.instInhabitedGenericFormat.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Std.Time.instInhabitedGenericFormat.default",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_types::lean_std::time::format::basic::Awareness")
)]
pub fn std_time_inst_inhabited_generic_format_default<A1: lean_obj::Value>(_x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_STD_TIME_INSTINHABITEDGENERICFORMAT_DEFAULT___CLOSED__0.get().clone();
    x_2
}
}
lean_obj::global! {
    /// The constant `l_Std_Time_instInhabitedFormatConfig_default`.
    pub static G_L_STD_TIME_INSTINHABITEDFORMATCONFIG_DEFAULT: lean_obj::Obj = "l_Std_Time_instInhabitedFormatConfig_default";
}
lean_types::lean_items! {
/// `Std.Time.instInhabitedGenericFormat.default._closed_0`, a closed term the lambdas read, built once.
static K_L_STD_TIME_INSTINHABITEDGENERICFORMAT_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_STD_TIME_INSTINHABITEDGENERICFORMAT_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Std.Time.instInhabitedGenericFormat.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_STD_TIME_INSTINHABITEDGENERICFORMAT_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = G_L_STD_TIME_INSTINHABITEDFORMATCONFIG_DEFAULT.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
}
