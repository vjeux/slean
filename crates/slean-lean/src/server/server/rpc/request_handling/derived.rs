//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Server.instInhabitedRpcProcedure.default._lam_0`: a derived default's closure (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.instInhabitedRpcProcedure.default._lam_0", world, boxed)]
pub fn lean_server_inst_inhabited_rpc_procedure_default_lam_0(_x_1: u64, _x_2: &lean_obj::Obj,
        _x_3: &lean_obj::Obj) -> lean_obj::Obj {
    let x_5: lean_obj::Obj = G_L_LEAN_SERVER_INSTINHABITEDREQUESTERROR_DEFAULT.get().clone();
    let x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_5.clone()], 0).finish();
    x_6
}
}
lean_obj::global! {
    /// The constant `l_Lean_Server_instInhabitedRequestError_default`.
    pub static G_L_LEAN_SERVER_INSTINHABITEDREQUESTERROR_DEFAULT: lean_obj::Obj = "l_Lean_Server_instInhabitedRequestError_default";
}
