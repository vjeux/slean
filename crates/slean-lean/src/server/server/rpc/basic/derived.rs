//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016 FR70): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Lsp.instInhabitedRpcRef.default`: a scalar constant.
#[lean_obj::lean_export("Lean.Lsp.instInhabitedRpcRef.default", module = "Lean.Server.Rpc.Basic")]
pub fn lean_lsp_inst_inhabited_rpc_ref_default() -> usize {
    0usize
}
/// `Lean.Lsp.instInhabitedRpcRef`: its default (a one-field class is its field), a scalar constant.
#[lean_obj::lean_export("Lean.Lsp.instInhabitedRpcRef", module = "Lean.Server.Rpc.Basic")]
pub fn lean_lsp_inst_inhabited_rpc_ref() -> usize {
    lean_lsp_inst_inhabited_rpc_ref_default()
}
/// `Lean.Lsp.instBEqRpcRef.beq`.
#[lean_obj::lean_export("Lean.Lsp.instBEqRpcRef.beq", boxed)]
pub fn lean_lsp_inst_beq_rpc_ref_beq(a: usize, b: usize) -> bool {
    BEq::beq(&a, &b)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instBEqRpcRef.beq`.
    pap fn lean_lsp_inst_beq_rpc_ref_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instBEqRpcRef_beq___boxed" / 2;
}
/// `Lean.Lsp.instBEqRpcRef`: the closure over its one method.
#[lean_obj::lean_export("Lean.Lsp.instBEqRpcRef", module = "Lean.Server.Rpc.Basic")]
pub fn lean_lsp_inst_beq_rpc_ref() -> lean_types::init::prelude::BEq<lean_types::Boxed<usize>> {
    <lean_types::init::prelude::BEq<lean_types::Boxed<usize>> as lean_types::init::prelude::BEqApi<lean_types::Boxed<usize>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_beq_rpc_ref_closure()))
}
/// `Lean.Lsp.instHashableRpcRef.hash`: its one field's hash mixed into 0.
#[lean_obj::lean_export("Lean.Lsp.instHashableRpcRef.hash", boxed)]
pub fn lean_lsp_inst_hashable_rpc_ref_hash(x: usize) -> u64 {
    lean_types::derive::mix_hash(0, Hashable::hash(&x))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instHashableRpcRef.hash`.
    pap fn lean_lsp_inst_hashable_rpc_ref_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instHashableRpcRef_hash___boxed" / 1;
}
/// `Lean.Lsp.instHashableRpcRef`: the closure over its one method.
#[lean_obj::lean_export("Lean.Lsp.instHashableRpcRef", module = "Lean.Server.Rpc.Basic")]
pub fn lean_lsp_inst_hashable_rpc_ref() -> lean_types::init::prelude::Hashable<lean_types::Boxed<usize>> {
    <lean_types::init::prelude::Hashable<lean_types::Boxed<usize>> as lean_types::init::prelude::HashableApi<lean_types::Boxed<usize>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_hashable_rpc_ref_closure()))
}
/// `Lean.Server.instInhabitedWithRpcRef`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.instInhabitedWithRpcRef", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_server_inst_inhabited_with_rpc_ref<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = call_l_lean_server_instinhabitedwithrpcref_default_redarg(x_2.clone());
    x_3
}
/// `Lean.Server.instInhabitedWithRpcRef.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Server.instInhabitedWithRpcRef.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_server_inst_inhabited_with_rpc_ref_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = call_l_lean_server_instinhabitedwithrpcref_default_redarg(x_2.clone());
    x_3
}
}
lean_obj::import! {
    fn call_l_lean_server_instinhabitedwithrpcref_default_redarg(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Server_instInhabitedWithRpcRef_default___redArg";
}
