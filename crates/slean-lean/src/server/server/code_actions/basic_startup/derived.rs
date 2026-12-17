//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Server.instInhabitedCodeActionProvider`, from its IR.
#[lean_obj::lean_export(
    "Lean.Server.instInhabitedCodeActionProvider",
    module = "Lean.Server.CodeActions.Basic"
)]
pub fn lean_server_inst_inhabited_code_action_provider() -> lean_obj::Obj {
    K_L_LEAN_SERVER_INSTINHABITEDCODEACTIONPROVIDER.get().clone()
}
/// `Lean.Server.instInhabitedCodeActionProvider._lam_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Server.instInhabitedCodeActionProvider._lam_0",
    world,
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "&lean_obj::Obj")
)]
pub fn lean_server_inst_inhabited_code_action_provider_lam_0<A1: lean_obj::Value, A2: lean_obj::Value,
        A3: lean_obj::Value>(_x_1: &A1, _x_2: &A2, _x_3: &A3) -> lean_obj::Obj {
    let x_5: lean_obj::Obj = G_L_LEAN_SERVER_INSTINHABITEDREQUESTERROR_DEFAULT.get().clone();
    let x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_5.clone()], 0).finish();
    x_6
}
}
lean_obj::import! {
    pap fn pap_l_lean_server_instinhabitedcodeactionprovider_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Server_instInhabitedCodeActionProvider___lam__0___boxed" / 4;
}
lean_obj::global! {
    /// The constant `l_Lean_Server_instInhabitedRequestError_default`.
    pub static G_L_LEAN_SERVER_INSTINHABITEDREQUESTERROR_DEFAULT: lean_obj::Obj = "l_Lean_Server_instInhabitedRequestError_default";
}
lean_types::lean_items! {
/// `Lean.Server.instInhabitedCodeActionProvider`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_INSTINHABITEDCODEACTIONPROVIDER: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_SERVER_INSTINHABITEDCODEACTIONPROVIDER___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Server.instInhabitedCodeActionProvider._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_SERVER_INSTINHABITEDCODEACTIONPROVIDER___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_server_instinhabitedcodeactionprovider_lam_0_boxed_0());
    x_1
});
}
