//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.Toml.instInhabitedRBDict`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.Toml.instInhabitedRBDict", erased = [0, 1], boxed, red_arg(void), red_arg_boxed, types(x2 = "&lean_obj::Obj"))]
pub fn lake_toml_inst_inhabited_rbdict<A3: lean_obj::Value>(_x_3: &A3) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LAKE_TOML_INSTINHABITEDRBDICT_DEFAULT___CLOSED__0.get().clone();
    x_4
}
/// `Lake.Toml.instInhabitedRBDict.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lake.Toml.instInhabitedRBDict.default", erased = [0, 1], boxed, red_arg(void), red_arg_boxed, types(x2 = "&lean_obj::Obj"))]
pub fn lake_toml_inst_inhabited_rbdict_default<A3: lean_obj::Value>(_x_3: &A3) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LAKE_TOML_INSTINHABITEDRBDICT_DEFAULT___CLOSED__0.get().clone();
    x_4
}
}
lean_types::lean_items! {
/// `Lake.Toml.instInhabitedRBDict.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_TOML_INSTINHABITEDRBDICT_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LAKE_TOML_INSTINHABITEDRBDICT_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lake.Toml.instInhabitedRBDict.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_TOML_INSTINHABITEDRBDICT_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lake.Toml.instInhabitedRBDict.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_TOML_INSTINHABITEDRBDICT_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LAKE_TOML_INSTINHABITEDRBDICT_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
}
