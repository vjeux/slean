//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Server.instInhabitedServerRequestResponse`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.instInhabitedServerRequestResponse", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_server_inst_inhabited_server_request_response() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_INSTINHABITEDSERVERREQUESTRESPONSE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Server.instInhabitedServerRequestResponse.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.instInhabitedServerRequestResponse.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_server_inst_inhabited_server_request_response_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_SERVER_INSTINHABITEDSERVERREQUESTRESPONSE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
}
lean_types::lean_items! {
/// `Lean.Server.instInhabitedRequestError.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_INSTINHABITEDREQUESTERROR_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
/// `Lean.Server.instInhabitedServerRequestResponse.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_INSTINHABITEDSERVERREQUESTRESPONSE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_SERVER_INSTINHABITEDSERVERREQUESTRESPONSE_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Server.instInhabitedServerRequestResponse.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_INSTINHABITEDSERVERREQUESTRESPONSE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_SERVER_INSTINHABITEDREQUESTERROR_DEFAULT___CLOSED__0.get().clone();
    let x_2: u8 = 0u8;
    let mut x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_1.clone()], 1).finish();
    x_3.make_mut().expect("a new constructor").set_u8(0, x_2);
    x_3
});
}
