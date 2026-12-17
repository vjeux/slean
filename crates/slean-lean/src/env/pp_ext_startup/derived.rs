//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.instInhabitedPPFns.default._lam_3`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPPFns.default._lam_3", world, boxed)]
pub fn lean_inst_inhabited_ppfns_default_lam_3(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPPFNS_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedPPFns.default._lam_1`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPPFns.default._lam_1", world, boxed)]
pub fn lean_inst_inhabited_ppfns_default_lam_1(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPPFNS_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedPPFns.default._lam_4`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPPFns.default._lam_4", world, boxed)]
pub fn lean_inst_inhabited_ppfns_default_lam_4(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPPFNS_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedPPFns.default._lam_2`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPPFns.default._lam_2", world, boxed)]
pub fn lean_inst_inhabited_ppfns_default_lam_2(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPPFNS_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
/// `Lean.instInhabitedPPFns.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedPPFns.default._lam_0", world, boxed)]
pub fn lean_inst_inhabited_ppfns_default_lam_0(_x_1: &lean_obj::Obj, _x_2: &lean_obj::Obj) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPPFNS_DEFAULT___LAM__0___CLOSED__1.get().clone();
    let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_4.clone()], 0).finish();
    x_5
}
}
lean_types::lean_items! {
/// `Lean.instInhabitedPPFns.default._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPPFNS_DEFAULT___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("(`Inhabited.default` for `IO.Error`)"));
    x_1
});
/// `Lean.instInhabitedPPFns.default._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTINHABITEDPPFNS_DEFAULT___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTINHABITEDPPFNS_DEFAULT___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(18, [x_1.clone()], 0).finish();
    x_2
});
}
