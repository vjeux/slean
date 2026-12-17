//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};
#[allow(unused_imports)]
use slean_lean::data::derive_rt::{Rt, except};

lean_types::lean_items! {
/// `Lake.instInhabitedScript.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lake.instInhabitedScript.default._lam_0", world, boxed)]
pub fn lake_inst_inhabited_script_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LAKE_INSTINHABITEDSCRIPT_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
}
lean_types::lean_items! {
/// `Lake.instInhabitedScript.default._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDSCRIPT_DEFAULT___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lake.instInhabitedScript.default._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LAKE_INSTINHABITEDSCRIPT_DEFAULT___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LAKE_INSTINHABITEDSCRIPT_DEFAULT___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
}
