//! The compiled code of this module's derived instances that no derive writes (spec 002
//! FR17, spec 016): Lean's IR, as Rust, of their lambdas, specializations and defaults,
//! with the closed terms and imports it reads.

#[allow(unused_imports)]
use crate::data::derive_rt::{Rt, except};
#[allow(unused_imports)]
use lean_types::derive::{BEq, DecEq, FromJson, Hashable, Inhabited, LeanOrd, Repr, ToJson};

lean_types::lean_items! {
/// `Lean.Cadical.Internal.Status.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Cadical.Internal.Status.ofNat", boxed, ret_repr = u8, types(x0 = "&lean_obj::Nat"))]
pub fn lean_cadical_internal_status_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: u8 = 2u8; x_6 } 1 => { let x_7: u8 = 1u8; x_7 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_8: u8 = 0u8; x_8 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.Cadical.Internal.instDecidableEqStatus`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Cadical.Internal.instDecidableEqStatus", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::cadical::internal::Status", x1 = "lean_types::lean::cadical::internal::Status"))]
pub fn lean_cadical_internal_inst_decidable_eq_status<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(x_2 as usize);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
    (x_7) != 0
}
}

lean_types::lean_items! {
/// `Lean.IR.instInhabitedAlt.default_1`.
#[lean_obj::lean_export("Lean.IR.instInhabitedAlt.default_1", module = "Lean.Compiler.IR.Basic")]
pub fn lean_ir_inst_inhabited_alt_default_1() -> lean_types::lean::compiler::ir::basic::Alt {
    <lean_types::lean::compiler::ir::basic::Alt as Inhabited>::default_value()
}
/// `Lean.IR.instInhabitedAlt`: its default (a one-field class is its field).
#[lean_obj::lean_export("Lean.IR.instInhabitedAlt", module = "Lean.Compiler.IR.Basic")]
pub fn lean_ir_inst_inhabited_alt() -> lean_types::init::prelude::Inhabited<lean_types::lean::compiler::ir::basic::Alt> {
    <lean_types::init::prelude::Inhabited<lean_types::lean::compiler::ir::basic::Alt> as lean_types::init::prelude::InhabitedApi<lean_types::lean::compiler::ir::basic::Alt>>::mk(
        <lean_types::lean::compiler::ir::basic::Alt as Inhabited>::default_value())
}
/// `Lean.IR.instInhabitedFnBody.default_1`.
#[lean_obj::lean_export("Lean.IR.instInhabitedFnBody.default_1", module = "Lean.Compiler.IR.Basic")]
pub fn lean_ir_inst_inhabited_fn_body_default_1() -> lean_types::lean::compiler::ir::basic::FnBody {
    <lean_types::lean::compiler::ir::basic::FnBody as Inhabited>::default_value()
}
/// `Lean.IR.instInhabitedFnBody`: its default (a one-field class is its field).
#[lean_obj::lean_export("Lean.IR.instInhabitedFnBody", module = "Lean.Compiler.IR.Basic")]
pub fn lean_ir_inst_inhabited_fn_body() -> lean_types::init::prelude::Inhabited<lean_types::lean::compiler::ir::basic::FnBody> {
    <lean_types::init::prelude::Inhabited<lean_types::lean::compiler::ir::basic::FnBody> as lean_types::init::prelude::InhabitedApi<lean_types::lean::compiler::ir::basic::FnBody>>::mk(
        <lean_types::lean::compiler::ir::basic::FnBody as Inhabited>::default_value())
}
}

lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instBEqAuxDeclCacheKey`, from its IR.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instBEqAuxDeclCacheKey",
    module = "Lean.Compiler.LCNF.AuxDeclCache"
)]
pub fn lean_compiler_lcnf_inst_beq_aux_decl_cache_key() -> lean_obj::Obj {
    K_L_LEAN_COMPILER_LCNF_INSTBEQAUXDECLCACHEKEY.get().clone()
}
/// `Lean.Compiler.LCNF.instBEqAuxDeclCacheKey.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instBEqAuxDeclCacheKey.beq",
    boxed,
    types(x0 = "&lean_types::lean::compiler::lcnf::aux_decl_cache::AuxDeclCacheKey", x1 = "&lean_types::lean::compiler::lcnf::aux_decl_cache::AuxDeclCacheKey")
)]
pub fn lean_compiler_lcnf_inst_beq_aux_decl_cache_key_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (1 - c.num_objs()) + 0) };
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_5: u8 = { let c = x_2.ctor().expect("a constructor"); c.u8(8 * (1 - c.num_objs()) + 0) };
    let x_6: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::boxed(x_3 as usize);
    let x_8: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_9: lean_obj::Obj = lean_obj::Obj::boxed(x_5 as usize);
    let x_10: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_9); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_11: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_8)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_10)));
    (match x_11 as usize { 0 => {  x_11 } 1 => { let x_12: u8 = call_l_lean_compiler_lcnf_instbeqdecl_beq(x_3, &x_4,
        &x_6); x_12 } _ => unreachable!("a constructor the case lists") }) != 0
}
/// `Lean.Compiler.LCNF.instHashableAuxDeclCacheKey`, from its IR.
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instHashableAuxDeclCacheKey",
    module = "Lean.Compiler.LCNF.AuxDeclCache"
)]
pub fn lean_compiler_lcnf_inst_hashable_aux_decl_cache_key() -> lean_obj::Obj {
    K_L_LEAN_COMPILER_LCNF_INSTHASHABLEAUXDECLCACHEKEY.get().clone()
}
/// `Lean.Compiler.LCNF.instHashableAuxDeclCacheKey.hash`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.instHashableAuxDeclCacheKey.hash",
    boxed,
    types(x0 = "&lean_types::lean::compiler::lcnf::aux_decl_cache::AuxDeclCacheKey")
)]
pub fn lean_compiler_lcnf_inst_hashable_aux_decl_cache_key_hash<A1: lean_obj::Value>(x_1: &A1) -> u64 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (1 - c.num_objs()) + 0) };
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_4: u64 = 0u64;
    let x_5: u64 = call_l_lean_compiler_lcnf_insthashablepurity_hash(x_2);
    let x_6: u64 = lean_types::hash_eq::mix_hash(x_4, x_5);
    let x_7: u64 = call_l_lean_compiler_lcnf_insthashabledecl_hash(x_2, &x_3);
    let x_8: u64 = lean_types::hash_eq::mix_hash(x_6, x_7);
    x_8
}
}
lean_obj::import! {
    fn call_l_lean_compiler_lcnf_instbeqdecl_beq(a0: u8, a1: &lean_obj::Obj,
        a2: &lean_obj::Obj) -> u8 = "l_Lean_Compiler_LCNF_instBEqDecl_beq";
    fn call_l_lean_compiler_lcnf_insthashabledecl_hash(a0: u8,
        a1: &lean_obj::Obj) -> u64 = "l_Lean_Compiler_LCNF_instHashableDecl_hash";
    fn call_l_lean_compiler_lcnf_insthashablepurity_hash(a0: u8) -> u64 = "l_Lean_Compiler_LCNF_instHashablePurity_hash";
    pap fn pap_l_lean_compiler_lcnf_instbeqauxdeclcachekey_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instBEqAuxDeclCacheKey_beq___boxed" / 2;
    pap fn pap_l_lean_compiler_lcnf_insthashableauxdeclcachekey_hash_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_instHashableAuxDeclCacheKey_hash___boxed" / 1;
}
lean_types::lean_items! {
/// `Lean.Compiler.LCNF.instBEqAuxDeclCacheKey`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTBEQAUXDECLCACHEKEY: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTBEQAUXDECLCACHEKEY___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Compiler.LCNF.instBEqAuxDeclCacheKey._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTBEQAUXDECLCACHEKEY___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_compiler_lcnf_instbeqauxdeclcachekey_beq_boxed_0());
    x_1
});
/// `Lean.Compiler.LCNF.instHashableAuxDeclCacheKey`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTHASHABLEAUXDECLCACHEKEY: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_COMPILER_LCNF_INSTHASHABLEAUXDECLCACHEKEY___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Compiler.LCNF.instHashableAuxDeclCacheKey._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_COMPILER_LCNF_INSTHASHABLEAUXDECLCACHEKEY___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(
        pap_l_lean_compiler_lcnf_insthashableauxdeclcachekey_hash_boxed_0());
    x_1
});
}

lean_types::lean_items! {
/// `Lean.instDecidableEqDeclarationLocation`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.instDecidableEqDeclarationLocation",
    boxed,
    types(x0 = "&lean_types::lean::data::declaration_range::DeclarationLocation", x1 = "&lean_types::lean::data::declaration_range::DeclarationLocation")
)]
pub fn lean_inst_decidable_eq_declaration_location<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lean_instdecidableeqdeclarationlocation_deceq(x_1, x_2);
    (x_3) != 0
}
/// `Lean.instDecidableEqDeclarationRange`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.instDecidableEqDeclarationRange",
    boxed,
    types(x0 = "&lean_types::lean::data::declaration_range::DeclarationRange", x1 = "&lean_types::lean::data::declaration_range::DeclarationRange")
)]
pub fn lean_inst_decidable_eq_declaration_range<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lean_instdecidableeqdeclarationrange_deceq(x_1, x_2);
    (x_3) != 0
}
}
lean_obj::import! {
    fn call_l_lean_instdecidableeqdeclarationlocation_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_instDecidableEqDeclarationLocation_decEq";
    fn call_l_lean_instdecidableeqdeclarationrange_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_instDecidableEqDeclarationRange_decEq";
}

lean_types::lean_items! {
/// `Lean.JsonRpc.instInhabitedNotification`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instInhabitedNotification", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_inhabited_notification<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT___CLOSED__0.get().clone();
        let i1_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_1.clone()], 0).finish(); i1_3 };
    x_3
}
/// `Lean.JsonRpc.instInhabitedNotification.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instInhabitedNotification.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_inhabited_notification_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT___CLOSED__0.get().clone();
        let i1_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_1.clone()], 0).finish(); i1_3 };
    x_3
}
/// `Lean.JsonRpc.instInhabitedRequest`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instInhabitedRequest", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_inhabited_request<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = G_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_1.clone()], 0).finish();
        i1_4 };
    x_3
}
/// `Lean.JsonRpc.instInhabitedRequest.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instInhabitedRequest.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_inhabited_request_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = G_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_3.clone(), i1_1.clone()], 0).finish();
        i1_4 };
    x_3
}
/// `Lean.JsonRpc.instInhabitedResponse`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instInhabitedResponse", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_inhabited_response<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = G_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT.get().clone();
        let i1_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_1.clone()], 0).finish(); i1_3 };
    x_3
}
/// `Lean.JsonRpc.instInhabitedResponse.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instInhabitedResponse.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_inhabited_response_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = G_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT.get().clone();
        let i1_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [i1_2.clone(), i1_1.clone()], 0).finish(); i1_3 };
    x_3
}
/// `Lean.JsonRpc.instInhabitedResponseError`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instInhabitedResponseError", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_json_rpc_inst_inhabited_response_error() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTINHABITEDRESPONSEERROR_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.JsonRpc.instInhabitedResponseError.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instInhabitedResponseError.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_json_rpc_inst_inhabited_response_error_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTINHABITEDRESPONSEERROR_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.JsonRpc.instBEqNotification`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instBEqNotification", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_beq_notification<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_jsonrpc_instbeqnotification_beq_boxed_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.JsonRpc.instBEqRequest`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instBEqRequest", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_beq_request<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_jsonrpc_instbeqrequest_beq_boxed_2(lean_obj::Obj::boxed(
        0), x_2.clone()));
    x_3
}
/// `Lean.JsonRpc.instBEqResponse`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instBEqResponse", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_beq_response<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_jsonrpc_instbeqresponse_beq_boxed_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.JsonRpc.instBEqResponseError`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instBEqResponseError", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_json_rpc_inst_beq_response_error<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_jsonrpc_instbeqresponseerror_beq_boxed_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.JsonRpc.instOrdRequestID`, from its IR.
#[lean_obj::lean_export("Lean.JsonRpc.instOrdRequestID", module = "Lean.Data.JsonRpc")]
pub fn lean_json_rpc_inst_ord_request_id() -> lean_obj::Obj {
    K_L_LEAN_JSONRPC_INSTORDREQUESTID.get().clone()
}
/// `Lean.JsonRpc.instOrdRequestID.ord`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.JsonRpc.instOrdRequestID.ord", boxed, ret_repr = u8, types(x0 = "lean_types::lean::data::json_rpc::RequestID", x1 = "lean_types::lean::data::json_rpc::RequestID"))]
pub fn lean_json_rpc_inst_ord_request_id_ord<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: A1, x_2: A2) -> u8 {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_4: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_5: u8 = match <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)).as_str().cmp(<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)).as_str()) { std::cmp::Ordering::Less => 0u8, std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2 }; x_5 } _ => { let x_6: u8 = 0u8;
        x_6 } } } 1 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 0 => { let x_7: u8 = 2u8; x_7 } 1 => { let x_8: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); let x_9: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
        let x_10: u8 = call_l_lean_jsonnumber_lt(x_8.clone(), x_9.clone());
        match x_10 as usize { 0 => { let x_11: u8 = call_l_lean_jsonnumber_lt(x_9.clone(), x_8.clone());
        match x_11 as usize { 0 => { let x_12: u8 = 1u8; x_12 } 1 => { let x_13: u8 = 2u8; x_13 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_14: u8 = 0u8; x_14 } _ => unreachable!(
        "a constructor the case lists") } } _ => { let x_15: u8 = 0u8;
        x_15 } } } 2 => {  match x_2.unbox().unwrap_or_else(|| usize::from(x_2.tag().expect(
        "an object"))) { 2 => { let x_16: u8 = 1u8; x_16 } _ => { let x_17: u8 = 2u8; x_17 } } } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_lean_jsonnumber_lt(a0: lean_obj::Obj, a1: lean_obj::Obj) -> u8 = "l_Lean_JsonNumber_lt";
    pap fn pap_l_lean_jsonrpc_instbeqnotification_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instBEqNotification_beq___boxed" / 4;
    pap fn pap_l_lean_jsonrpc_instbeqrequest_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instBEqRequest_beq___boxed" / 4;
    pap fn pap_l_lean_jsonrpc_instbeqresponse_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instBEqResponse_beq___boxed" / 4;
    pap fn pap_l_lean_jsonrpc_instbeqresponseerror_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instBEqResponseError_beq___boxed" / 4;
    pap fn pap_l_lean_jsonrpc_instordrequestid_ord_boxed_0() -> lean_obj::closure::Closure = "l_Lean_JsonRpc_instOrdRequestID_ord___boxed" / 2;
}
lean_obj::global! {
    /// The constant `l_Lean_JsonRpc_instInhabitedRequestID_default`.
    pub static G_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT: lean_obj::Obj = "l_Lean_JsonRpc_instInhabitedRequestID_default";
}
lean_types::lean_items! {
/// `Lean.JsonRpc.instInhabitedRequestID.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
/// `Lean.JsonRpc.instInhabitedResponseError.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_JSONRPC_INSTINHABITEDRESPONSEERROR_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTINHABITEDRESPONSEERROR_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.JsonRpc.instInhabitedResponseError.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_JSONRPC_INSTINHABITEDRESPONSEERROR_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT___CLOSED__0.get().clone();
    let x_3: u8 = 0u8;
    let x_4: lean_obj::Obj = G_L_LEAN_JSONRPC_INSTINHABITEDREQUESTID_DEFAULT.get().clone();
    let mut x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_4.clone(), x_2.clone(), x_1.clone()], 1).finish();
    x_5.make_mut().expect("a new constructor").set_u8(0, x_3);
    x_5
});
/// `Lean.JsonRpc.instOrdRequestID`, a closed term the lambdas read, built once.
static K_L_LEAN_JSONRPC_INSTORDREQUESTID: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_JSONRPC_INSTORDREQUESTID___CLOSED__0.get().clone();
    x_1
});
/// `Lean.JsonRpc.instOrdRequestID._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_JSONRPC_INSTORDREQUESTID___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_jsonrpc_instordrequestid_ord_boxed_0());
    x_1
});
}

lean_types::lean_items! {
/// `Lean.instInhabitedLOption`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedLOption", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_loption() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.instInhabitedLOption.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instInhabitedLOption.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_inst_inhabited_loption_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.instBEqLOption`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.instBEqLOption", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_inst_beq_loption<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_instbeqloption_beq_boxed_2(lean_obj::Obj::boxed(0),
        x_2.clone()));
    x_3
}
}
lean_obj::import! {
    pap fn pap_l_lean_instbeqloption_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_instBEqLOption_beq___boxed" / 4;
}

lean_types::lean_items! {
/// `Lean.Lsp.instFromJsonWorkDoneProgressOptions.fromJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonWorkDoneProgressOptions.fromJson")]
pub fn lean_lsp_inst_from_json_work_done_progress_options_from_json(
        x: lean_types::lean::data::json::basic::Json) -> lean_types::init::prelude::Except<lean_obj::LString,
        lean_types::Boxed<bool>> {
    except(lean_types::derive::field_error(lean_types::derive::get_obj_val_as::<Rt, bool>(&x, "workDoneProgress"),
        "Lean.Lsp.WorkDoneProgressOptions", "workDoneProgress").map(
        <lean_types::Boxed<bool> as lean_types::BoxedApi<bool>>::new))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instFromJsonWorkDoneProgressOptions.fromJson`.
    pap fn lean_lsp_inst_from_json_work_done_progress_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonWorkDoneProgressOptions_fromJson" / 1;
}
/// `Lean.Lsp.instFromJsonWorkDoneProgressOptions`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonWorkDoneProgressOptions",
    module = "Lean.Data.Lsp.Basic"
)]
pub fn lean_lsp_inst_from_json_work_done_progress_options() -> lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::FromJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_from_json_work_done_progress_options_closure()))
}
/// `Lean.Lsp.instToJsonWorkDoneProgressOptions.toJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instToJsonWorkDoneProgressOptions.toJson", boxed)]
pub fn lean_lsp_inst_to_json_work_done_progress_options_to_json(x: bool) -> lean_types::lean::data::json::basic::Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(lean_obj::LString::new("workDoneProgress"), ToJson::to_json::<Rt>(
        &x))])
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instToJsonWorkDoneProgressOptions.toJson`.
    pap fn lean_lsp_inst_to_json_work_done_progress_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonWorkDoneProgressOptions_toJson___boxed" / 1;
}
/// `Lean.Lsp.instToJsonWorkDoneProgressOptions`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonWorkDoneProgressOptions",
    module = "Lean.Data.Lsp.Basic"
)]
pub fn lean_lsp_inst_to_json_work_done_progress_options() -> lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::ToJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_to_json_work_done_progress_options_closure()))
}
/// `Lean.Lsp.MarkupKind.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.MarkupKind.ofNat", boxed, ret_repr = u8, types(x0 = "&lean_obj::Nat"))]
pub fn lean_lsp_markup_kind_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: u8 = 1u8; x_4 } 1 => { let x_5: u8 = 0u8; x_5 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.Lsp.instDecidableEqMarkupContent`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Lsp.instDecidableEqMarkupContent",
    boxed,
    types(x0 = "&lean_types::lean::data::lsp::basic::MarkupContent", x1 = "&lean_types::lean::data::lsp::basic::MarkupContent")
)]
pub fn lean_lsp_inst_decidable_eq_markup_content<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = call_l_lean_lsp_instdecidableeqmarkupcontent_deceq(x_1, x_2);
    (x_3) != 0
}
/// `Lean.Lsp.instDecidableEqMarkupContent.decEq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Lsp.instDecidableEqMarkupContent.decEq",
    boxed,
    types(x0 = "&lean_types::lean::data::lsp::basic::MarkupContent", x1 = "&lean_types::lean::data::lsp::basic::MarkupContent")
)]
pub fn lean_lsp_inst_decidable_eq_markup_content_dec_eq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: u8 = { let c = x_1.ctor().expect("a constructor"); c.u8(8 * (1 - c.num_objs()) + 0) };
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_5: u8 = { let c = x_2.ctor().expect("a constructor"); c.u8(8 * (1 - c.num_objs()) + 0) };
    let x_6: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_7: lean_obj::Obj = lean_obj::Obj::boxed(x_3 as usize);
    let x_8: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_9: lean_obj::Obj = lean_obj::Obj::boxed(x_5 as usize);
    let x_10: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_9); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_11: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_8)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_10)));
    (match x_11 as usize { 0 => {  x_11 } 1 => { let x_12: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)).as_str()); x_12 } _ => unreachable!(
        "a constructor the case lists") }) != 0
}
/// `Lean.Lsp.instDecidableEqMarkupKind`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instDecidableEqMarkupKind", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::data::lsp::basic::MarkupKind", x1 = "lean_types::lean::data::lsp::basic::MarkupKind"))]
pub fn lean_lsp_inst_decidable_eq_markup_kind<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(x_2 as usize);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
    (x_7) != 0
}
/// `Lean.Lsp.instToJsonProgressParams`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instToJsonProgressParams", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn lean_lsp_inst_to_json_progress_params<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_lsp_insttojsonprogressparams_tojson_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
}
lean_obj::import! {
    fn call_l_lean_lsp_instdecidableeqmarkupcontent_deceq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Lsp_instDecidableEqMarkupContent_decEq";
    pap fn pap_l_lean_lsp_insttojsonprogressparams_tojson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonProgressParams_toJson" / 3;
}

lean_types::lean_items! {
/// `Lean.Lsp.instFromJsonShowDocumentClientCapabilities.fromJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonShowDocumentClientCapabilities.fromJson")]
pub fn lean_lsp_inst_from_json_show_document_client_capabilities_from_json(
        x: lean_types::lean::data::json::basic::Json) -> lean_types::init::prelude::Except<lean_obj::LString,
        lean_types::Boxed<bool>> {
    except(lean_types::derive::field_error(lean_types::derive::get_obj_val_as::<Rt, bool>(&x, "support"),
        "Lean.Lsp.ShowDocumentClientCapabilities", "support").map(
        <lean_types::Boxed<bool> as lean_types::BoxedApi<bool>>::new))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instFromJsonShowDocumentClientCapabilities.fromJson`.
    pap fn lean_lsp_inst_from_json_show_document_client_capabilities_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonShowDocumentClientCapabilities_fromJson" / 1;
}
/// `Lean.Lsp.instFromJsonShowDocumentClientCapabilities`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonShowDocumentClientCapabilities",
    module = "Lean.Data.Lsp.Capabilities"
)]
pub fn lean_lsp_inst_from_json_show_document_client_capabilities() -> lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::FromJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_from_json_show_document_client_capabilities_closure()))
}
/// `Lean.Lsp.instToJsonShowDocumentClientCapabilities.toJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instToJsonShowDocumentClientCapabilities.toJson", boxed)]
pub fn lean_lsp_inst_to_json_show_document_client_capabilities_to_json(
        x: bool) -> lean_types::lean::data::json::basic::Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(lean_obj::LString::new("support"), ToJson::to_json::<Rt>(&x))])
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instToJsonShowDocumentClientCapabilities.toJson`.
    pap fn lean_lsp_inst_to_json_show_document_client_capabilities_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonShowDocumentClientCapabilities_toJson___boxed" / 1;
}
/// `Lean.Lsp.instToJsonShowDocumentClientCapabilities`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonShowDocumentClientCapabilities",
    module = "Lean.Data.Lsp.Capabilities"
)]
pub fn lean_lsp_inst_to_json_show_document_client_capabilities() -> lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::ToJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_to_json_show_document_client_capabilities_closure()))
}
}

lean_types::lean_items! {
/// `Lean.Lsp.instInhabitedDiagnosticWith`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instInhabitedDiagnosticWith", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_lsp_inst_inhabited_diagnostic_with<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = G_L_LEAN_LSP_INSTINHABITEDRANGE_DEFAULT.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_LSP_INSTINHABITEDDIAGNOSTICWITH_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [i1_2.clone(), i1_3.clone(), i1_4.clone(), i1_4.clone(), i1_4.clone(), i1_4.clone(), i1_1.clone(), i1_4.clone(),
        i1_4.clone(), i1_4.clone(), i1_4.clone()], 0).finish(); i1_5 };
    x_3
}
/// `Lean.Lsp.instInhabitedDiagnosticWith.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instInhabitedDiagnosticWith.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_lsp_inst_inhabited_diagnostic_with_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),);
        let i1_2: lean_obj::Obj = G_L_LEAN_LSP_INSTINHABITEDRANGE_DEFAULT.get().clone();
        let i1_3: lean_obj::Obj = K_L_LEAN_LSP_INSTINHABITEDDIAGNOSTICWITH_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [i1_2.clone(), i1_3.clone(), i1_4.clone(), i1_4.clone(), i1_4.clone(), i1_4.clone(), i1_1.clone(), i1_4.clone(),
        i1_4.clone(), i1_4.clone(), i1_4.clone()], 0).finish(); i1_5 };
    x_3
}
/// `Lean.Lsp.instBEqDiagnosticWith`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instBEqDiagnosticWith", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_lsp_inst_beq_diagnostic_with<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_lsp_instbeqdiagnosticwith_beq_boxed_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.Lsp.instFromJsonDiagnosticWith`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDiagnosticWith", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Obj>"))]
pub fn lean_lsp_inst_from_json_diagnostic_with<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_lsp_instfromjsondiagnosticwith_fromjson_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.Lsp.instToJsonDiagnosticWith`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instToJsonDiagnosticWith", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn lean_lsp_inst_to_json_diagnostic_with<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_lsp_insttojsondiagnosticwith_tojson_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.toJson._at_.Lean.Json.opt._at_.Lean.Lsp.instToJsonDiagnosticWith.toJson._at_.Lean.Array.toJson._at_.Lean.Lsp.instToJsonPublishDiagnosticsParams.toJson.spec_2.spec_2.spec_7.spec_8.spec_11`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.toJson._at_.Lean.Json.opt._at_.Lean.Lsp.instToJsonDiagnosticWith.toJson._at_.Lean.Array.toJson._at_.Lean.Lsp.instToJsonPublishDiagnosticsParams.toJson.spec_2.spec_2.spec_7.spec_8.spec_11",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_to_json_at_lean_json_opt_at_lean_lsp_inst_to_json_diagnostic_with_to_json_at_lean_array_to_json_at_lean_lsp_inst_to_json_publish_diagnostics_params_to_json_spec_2_spec_2_spec_7_spec_8_spec_11<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: u8 = u8::from(x_2 < x_1);
    match x_4 as usize { 0 => {  x_3 } 1 => { let x_5: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_7: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))); lean_obj::Value::into_obj(arr) };
        let jp_1 = |x_8: lean_obj::Obj| { let x_9: usize = 1usize; let x_10: usize = x_2.wrapping_add(x_9);
        let x_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8))); lean_obj::Value::into_obj(arr) };
        let x_12: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_tojson_at_00lean_json_opt_at_00lean_lsp_insttojsondiagnosticwith_tojson_at_00lean_array_tojson_at_00lean_lsp_insttojsonpublishdiagnosticsparams_tojson_spec_2_spec_2_spec_7_spec_8_spec_11(
        x_1, x_10, x_11.clone()); x_12 }; let x_13: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&x_5.clone()));
        match x_13 as usize { 0 => { let x_14: lean_obj::Obj = K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__1.get().clone();
        jp_1(
        x_14.clone()) } 1 => { let x_15: lean_obj::Obj = K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__3.get().clone();
        jp_1(x_15.clone()) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.toJson._at_.Lean.Json.opt._at_.Lean.Lsp.instToJsonDiagnosticWith.toJson._at_.Lean.Array.toJson._at_.Lean.Lsp.instToJsonPublishDiagnosticsParams.toJson.spec_2.spec_2.spec_8.spec_10.spec_14`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.toJson._at_.Lean.Json.opt._at_.Lean.Lsp.instToJsonDiagnosticWith.toJson._at_.Lean.Array.toJson._at_.Lean.Lsp.instToJsonPublishDiagnosticsParams.toJson.spec_2.spec_2.spec_8.spec_10.spec_14",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_to_json_at_lean_json_opt_at_lean_lsp_inst_to_json_diagnostic_with_to_json_at_lean_array_to_json_at_lean_lsp_inst_to_json_publish_diagnostics_params_to_json_spec_2_spec_2_spec_8_spec_10_spec_14<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: u8 = u8::from(x_2 < x_1);
    match x_4 as usize { 0 => {  x_3 } 1 => { let x_5: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_7: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))); lean_obj::Value::into_obj(arr) };
        let jp_1 = |x_8: lean_obj::Obj| { let x_9: usize = 1usize; let x_10: usize = x_2.wrapping_add(x_9);
        let x_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8))); lean_obj::Value::into_obj(arr) };
        let x_12: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_tojson_at_00lean_json_opt_at_00lean_lsp_insttojsondiagnosticwith_tojson_at_00lean_array_tojson_at_00lean_lsp_insttojsonpublishdiagnosticsparams_tojson_spec_2_spec_2_spec_8_spec_10_spec_14(
        x_1, x_10, x_11.clone()); x_12 }; let x_13: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&x_5.clone()));
        match x_13 as usize { 0 => { let x_14: lean_obj::Obj = K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__1.get().clone();
        jp_1(
        x_14.clone()) } 1 => { let x_15: lean_obj::Obj = K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__3.get().clone();
        jp_1(x_15.clone()) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.toJson._at_.Lean.Json.opt._at_.Lean.Lsp.instToJsonDiagnosticWith.toJson._at_.Lean.Array.toJson._at_.Lean.Lsp.instToJsonPublishDiagnosticsParams.toJson.spec_2.spec_2.spec_9.spec_12.spec_17`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.toJson._at_.Lean.Json.opt._at_.Lean.Lsp.instToJsonDiagnosticWith.toJson._at_.Lean.Array.toJson._at_.Lean.Lsp.instToJsonPublishDiagnosticsParams.toJson.spec_2.spec_2.spec_9.spec_12.spec_17",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_to_json_at_lean_json_opt_at_lean_lsp_inst_to_json_diagnostic_with_to_json_at_lean_array_to_json_at_lean_lsp_inst_to_json_publish_diagnostics_params_to_json_spec_2_spec_2_spec_9_spec_12_spec_17<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: u8 = u8::from(x_2 < x_1);
    match x_4 as usize { 0 => {  x_3 } 1 => { let x_5: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_7: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))); lean_obj::Value::into_obj(arr) };
        let x_8: lean_obj::Obj = call_l_lean_lsp_insttojsondiagnosticrelatedinformation_tojson(x_5.clone());
        let x_9: usize = 1usize; let x_10: usize = x_2.wrapping_add(x_9);
        let x_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8))); lean_obj::Value::into_obj(arr) };
        let x_12: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_tojson_at_00lean_json_opt_at_00lean_lsp_insttojsondiagnosticwith_tojson_at_00lean_array_tojson_at_00lean_lsp_insttojsonpublishdiagnosticsparams_tojson_spec_2_spec_2_spec_9_spec_12_spec_17(
        x_1, x_10, x_11.clone()); x_12 } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_.Lean.Lsp.instToJsonDiagnosticRelatedInformation.toJson.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_.Lean.Lsp.instToJsonDiagnosticRelatedInformation.toJson.spec_0",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn _private_init_data_list_impl_0_list_flat_map_tr_go_at_lean_lsp_inst_to_json_diagnostic_related_information_to_json_spec_0<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: A1, x_2: A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).iter().cloned().collect())); x_3 } 1 => { let x_4: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_6: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_2.clone(), x_4.clone(),);
         match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => {  i1_1 } 1 => { let i1_3: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(
        0).clone(); let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(1).clone();
        let i1_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i1_1.clone()).push(i1_3.clone()));
        let i1_6: lean_obj::Obj = { let (i2_1, i2_2,): (lean_obj::Obj, lean_obj::Obj,) = (i1_5.clone(), i1_4.clone(),);
         match i2_2.unbox().unwrap_or_else(|| usize::from(i2_2.tag().expect(
        "an object"))) { 0 => {  i2_1 } 1 => { let i2_3: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(
        0).clone(); let i2_4: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i2_1.clone()).push(i2_3.clone()));
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_5.clone(), i2_4.clone());
        i2_6 } _ => unreachable!("a constructor the case lists") } }; i1_6 } _ => unreachable!(
        "a constructor the case lists") } }; let x_7: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_5.clone(), x_6.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => { let i1_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_2)).iter().cloned().collect())); i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_5: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        let i1_6: lean_obj::Obj = { let (i2_1, i2_2,): (lean_obj::Obj, lean_obj::Obj,) = (i1_2.clone(), i1_4.clone(),);
         match i2_2.unbox().unwrap_or_else(|| usize::from(i2_2.tag().expect(
        "an object"))) { 0 => {  i2_1 } 1 => { let i2_3: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(
        0).clone(); let i2_4: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i2_1.clone()).push(i2_3.clone()));
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_5.clone(), i2_4.clone());
        i2_6 } _ => unreachable!("a constructor the case lists") } }; let i1_7: lean_obj::Obj = { let (i2_1, i2_2,): (
        lean_obj::Obj, lean_obj::Obj,) = (i1_5.clone(), i1_6.clone(),);  match i2_1.unbox().unwrap_or_else(|| usize::from(
        i2_1.tag().expect("an object"))) { 0 => { let i2_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_2)).iter().cloned().collect())); i2_3 } 1 => { let i2_4: lean_obj::Obj = i2_1.ctor().expect(
        "a constructor").field(0).clone(); let i2_5: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(1).clone();
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_2.clone(), i2_4.clone());
        let i2_7: lean_obj::Obj = call_l_private_init_data_list_impl_0_list_flatmaptr_go_at_00lean_lsp_insttojsondiagnosticrelatedinformation_tojson_spec_0(
        i2_5.clone(), i2_6.clone()); i2_7 } _ => unreachable!("a constructor the case lists") } };
        i1_7 } _ => unreachable!("a constructor the case lists") } }; x_7 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Array.isEqvAux._at_.instBEqOption.beq._at_.Lean.Lsp.instBEqDiagnosticWith.beq._at_.Lean.Lsp.instBEqPublishDiagnosticsParams.beq.spec_2.spec_6.spec_7._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.instBEqOption.beq._at_.Lean.Lsp.instBEqDiagnosticWith.beq._at_.Lean.Lsp.instBEqPublishDiagnosticsParams.beq.spec_2.spec_6.spec_7._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_inst_beq_option_beq_at_lean_lsp_inst_beq_diagnostic_with_beq_at_lean_lsp_inst_beq_publish_diagnostics_params_beq_spec_2_spec_6_spec_7_red_arg<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: &A1, x_2: &A2, x_3: A3) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
    match x_5 as usize { 1 => {  x_5 } 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))));
        let x_8: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).get(i as usize)).expect("an index in bounds").clone();
        let x_9: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).get(i as usize)).expect("an index in bounds").clone();
        let x_10: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&x_8.clone()));
        let x_11: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&x_9.clone()));
        let x_12: u8 = call_l_lean_lsp_instbeqdiagnostictag_beq(x_10, x_11);
        match x_12 as usize { 0 => {  x_12 } 1 => { let x_13: u8 = call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqdiagnosticwith_beq_at_00lean_lsp_instbeqpublishdiagnosticsparams_beq_spec_2_spec_6_spec_7_redarg(
        x_1, x_2, x_7.clone()); x_13 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Array.isEqvAux._at_.instBEqOption.beq._at_.Lean.Lsp.instBEqDiagnosticWith.beq._at_.Lean.Lsp.instBEqPublishDiagnosticsParams.beq.spec_2.spec_7.spec_9._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.instBEqOption.beq._at_.Lean.Lsp.instBEqDiagnosticWith.beq._at_.Lean.Lsp.instBEqPublishDiagnosticsParams.beq.spec_2.spec_7.spec_9._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_inst_beq_option_beq_at_lean_lsp_inst_beq_diagnostic_with_beq_at_lean_lsp_inst_beq_publish_diagnostics_params_beq_spec_2_spec_7_spec_9_red_arg<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: &A1, x_2: &A2, x_3: A3) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
    match x_5 as usize { 1 => {  x_5 } 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))));
        let x_8: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).get(i as usize)).expect("an index in bounds").clone();
        let x_9: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).get(i as usize)).expect("an index in bounds").clone();
        let x_10: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&x_8.clone()));
        let x_11: u8 = <lean_types::Boxed<u8> as lean_types::BoxedApi<u8>>::get(
        <lean_types::Boxed<u8> as lean_obj::Value>::cast_ref(&x_9.clone()));
        let x_12: u8 = call_l_lean_lsp_instbeqleandiagnostictag_beq(x_10, x_11);
        match x_12 as usize { 0 => {  x_12 } 1 => { let x_13: u8 = call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqdiagnosticwith_beq_at_00lean_lsp_instbeqpublishdiagnosticsparams_beq_spec_2_spec_7_spec_9_redarg(
        x_1, x_2, x_7.clone()); x_13 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Array.isEqvAux._at_.instBEqOption.beq._at_.Lean.Lsp.instBEqDiagnosticWith.beq._at_.Lean.Lsp.instBEqPublishDiagnosticsParams.beq.spec_2.spec_8.spec_11._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.instBEqOption.beq._at_.Lean.Lsp.instBEqDiagnosticWith.beq._at_.Lean.Lsp.instBEqPublishDiagnosticsParams.beq.spec_2.spec_8.spec_11._redArg",
    boxed,
    types(x0 = "&lean_obj::Obj", x1 = "&lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_inst_beq_option_beq_at_lean_lsp_inst_beq_diagnostic_with_beq_at_lean_lsp_inst_beq_publish_diagnostics_params_beq_spec_2_spec_8_spec_11_red_arg<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: &A1, x_2: &A2, x_3: A3) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_5: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
    match x_5 as usize { 1 => {  x_5 } 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_7: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))));
        let x_8: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).get(i as usize)).expect("an index in bounds").clone();
        let x_9: lean_obj::Obj = <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7)).to_u64().and_then(
        |i| <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).get(i as usize)).expect("an index in bounds").clone();
        let x_10: u8 = call_l_lean_lsp_instbeqdiagnosticrelatedinformation_beq(&x_8, &x_9);
        match x_10 as usize { 0 => {  x_10 } 1 => { let x_11: u8 = call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqdiagnosticwith_beq_at_00lean_lsp_instbeqpublishdiagnosticsparams_beq_spec_2_spec_8_spec_11_redarg(
        x_1, x_2, x_7.clone()); x_11 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonDiagnosticWith.fromJson._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonPublishDiagnosticsParams.fromJson.spec_2.spec_4.spec_5.spec_11.spec_16.spec_18.spec_23`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonDiagnosticWith.fromJson._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonPublishDiagnosticsParams.fromJson.spec_2.spec_4.spec_5.spec_11.spec_16.spec_18.spec_23",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_from_json_at_lean_option_from_json_at_lean_json_get_obj_val_as_at_lean_lsp_inst_from_json_diagnostic_with_from_json_at_lean_array_from_json_at_lean_json_get_obj_val_as_at_lean_lsp_inst_from_json_publish_diagnostics_params_from_json_spec_2_spec_4_spec_5_spec_11_spec_16_spec_18_spec_23<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let jp_1 = || { let x_4: lean_obj::Obj = K_L___PRIVATE_INIT_DATA_ARRAY_BASIC_0__ARRAY_MAPMUNSAFE_MAP___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_OPTION_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONDIAGNOSTICWITH_FROMJSON___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONPUBLISHDIAGNOSTICSPARAMS_FROMJSON_SPEC__2_SPEC__4_SPEC__5_SPEC__11_SPEC__16_SPEC__18_SPEC__23___CLOSED__0.get().clone();
        x_4 };
    let x_5: u8 = u8::from(x_2 < x_1);
    match x_5 as usize { 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_3.clone()], 0).finish();
        x_6 } 1 => { let x_7: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_8: lean_obj::Obj = call_l_lean_json_getnat_x3f(x_7.clone()); match x_8.unbox().unwrap_or_else(
        || usize::from(x_8.tag().expect("an object"))) { 1 => { let x_9: lean_obj::Obj = x_8.ctor().expect(
        "a constructor").field(0).clone(); let x_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_10))); lean_obj::Value::into_obj(arr) };
        let jp_2 = |x_12: u8| { let x_13: usize = 1usize; let x_14: usize = x_2.wrapping_add(x_13);
        let x_15: lean_obj::Obj = lean_obj::Obj::boxed(x_12 as usize);
        let x_16: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_11))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_15))); lean_obj::Value::into_obj(arr) };
        let x_17: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (usize, usize, lean_obj::Obj,) = (x_1, x_14, x_16.clone(),);
        let jp_1 = || { let i1_4: lean_obj::Obj = K_L___PRIVATE_INIT_DATA_ARRAY_BASIC_0__ARRAY_MAPMUNSAFE_MAP___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_OPTION_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONDIAGNOSTICWITH_FROMJSON___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONPUBLISHDIAGNOSTICSPARAMS_FROMJSON_SPEC__2_SPEC__4_SPEC__5_SPEC__11_SPEC__16_SPEC__18_SPEC__23___CLOSED__0.get().clone();
        i1_4 }; let i1_5: u8 = u8::from(i1_2 < i1_1);
        match i1_5 as usize { 0 => { let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [i1_3.clone()], 0).finish();
        i1_6 } 1 => { let i1_7: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3)).get(i1_2).expect("an index in bounds").clone();
        let i1_8: lean_obj::Obj = call_l_lean_json_getnat_x3f(i1_7.clone()); match i1_8.unbox().unwrap_or_else(
        || usize::from(i1_8.tag().expect("an object"))) { 1 => { let i1_9: lean_obj::Obj = i1_8.ctor().expect(
        "a constructor").field(0).clone(); let i1_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_10))); lean_obj::Value::into_obj(arr) };
        let jp_2 = |i1_12: u8| { let i1_13: usize = 1usize; let i1_14: usize = i1_2.wrapping_add(i1_13);
        let i1_15: lean_obj::Obj = lean_obj::Obj::boxed(i1_12 as usize);
        let i1_16: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_11))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_15))); lean_obj::Value::into_obj(arr) };
        let i1_17: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_option_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsondiagnosticwith_fromjson_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsonpublishdiagnosticsparams_fromjson_spec_2_spec_4_spec_5_spec_11_spec_16_spec_18_spec_23(
        i1_1, i1_14, i1_16.clone()); i1_17 }; let i1_18: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i1_19: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_18)));
        match i1_19 as usize { 0 => { let i1_20: lean_obj::Obj = lean_obj::Obj::boxed(2); let i1_21: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_20)));
        match i1_21 as usize { 0 => {  jp_1() } 1 => { let i1_22: u8 = 1u8; jp_2(i1_22) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_23: u8 = 0u8; jp_2(i1_23) } _ => unreachable!(
        "a constructor the case lists") } } _ => {  jp_1() } } } _ => unreachable!("a constructor the case lists") } };
        x_17 }; let x_18: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_19: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_18)));
        match x_19 as usize { 0 => { let x_20: lean_obj::Obj = lean_obj::Obj::boxed(2); let x_21: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_20)));
        match x_21 as usize { 0 => {  jp_1() } 1 => { let x_22: u8 = 1u8; jp_2(x_22) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_23: u8 = 0u8; jp_2(x_23) } _ => unreachable!(
        "a constructor the case lists") } } _ => {  jp_1() } } } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonDiagnosticWith.fromJson._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonPublishDiagnosticsParams.fromJson.spec_2.spec_4.spec_5.spec_12.spec_18.spec_21.spec_26`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonDiagnosticWith.fromJson._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonPublishDiagnosticsParams.fromJson.spec_2.spec_4.spec_5.spec_12.spec_18.spec_21.spec_26",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_from_json_at_lean_option_from_json_at_lean_json_get_obj_val_as_at_lean_lsp_inst_from_json_diagnostic_with_from_json_at_lean_array_from_json_at_lean_json_get_obj_val_as_at_lean_lsp_inst_from_json_publish_diagnostics_params_from_json_spec_2_spec_4_spec_5_spec_12_spec_18_spec_21_spec_26<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let jp_1 = || { let x_4: lean_obj::Obj = K_L___PRIVATE_INIT_DATA_ARRAY_BASIC_0__ARRAY_MAPMUNSAFE_MAP___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_OPTION_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONDIAGNOSTICWITH_FROMJSON___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONPUBLISHDIAGNOSTICSPARAMS_FROMJSON_SPEC__2_SPEC__4_SPEC__5_SPEC__12_SPEC__18_SPEC__21_SPEC__26___CLOSED__0.get().clone();
        x_4 };
    let x_5: u8 = u8::from(x_2 < x_1);
    match x_5 as usize { 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_3.clone()], 0).finish();
        x_6 } 1 => { let x_7: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_8: lean_obj::Obj = call_l_lean_json_getnat_x3f(x_7.clone()); match x_8.unbox().unwrap_or_else(
        || usize::from(x_8.tag().expect("an object"))) { 1 => { let x_9: lean_obj::Obj = x_8.ctor().expect(
        "a constructor").field(0).clone(); let x_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_10))); lean_obj::Value::into_obj(arr) };
        let jp_2 = |x_12: u8| { let x_13: usize = 1usize; let x_14: usize = x_2.wrapping_add(x_13);
        let x_15: lean_obj::Obj = lean_obj::Obj::boxed(x_12 as usize);
        let x_16: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_11))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_15))); lean_obj::Value::into_obj(arr) };
        let x_17: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (usize, usize, lean_obj::Obj,) = (x_1, x_14, x_16.clone(),);
        let jp_1 = || { let i1_4: lean_obj::Obj = K_L___PRIVATE_INIT_DATA_ARRAY_BASIC_0__ARRAY_MAPMUNSAFE_MAP___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_OPTION_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONDIAGNOSTICWITH_FROMJSON___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONPUBLISHDIAGNOSTICSPARAMS_FROMJSON_SPEC__2_SPEC__4_SPEC__5_SPEC__12_SPEC__18_SPEC__21_SPEC__26___CLOSED__0.get().clone();
        i1_4 }; let i1_5: u8 = u8::from(i1_2 < i1_1);
        match i1_5 as usize { 0 => { let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [i1_3.clone()], 0).finish();
        i1_6 } 1 => { let i1_7: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3)).get(i1_2).expect("an index in bounds").clone();
        let i1_8: lean_obj::Obj = call_l_lean_json_getnat_x3f(i1_7.clone()); match i1_8.unbox().unwrap_or_else(
        || usize::from(i1_8.tag().expect("an object"))) { 1 => { let i1_9: lean_obj::Obj = i1_8.ctor().expect(
        "a constructor").field(0).clone(); let i1_10: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_10))); lean_obj::Value::into_obj(arr) };
        let jp_2 = |i1_12: u8| { let i1_13: usize = 1usize; let i1_14: usize = i1_2.wrapping_add(i1_13);
        let i1_15: lean_obj::Obj = lean_obj::Obj::boxed(i1_12 as usize);
        let i1_16: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_11))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_15))); lean_obj::Value::into_obj(arr) };
        let i1_17: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_option_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsondiagnosticwith_fromjson_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsonpublishdiagnosticsparams_fromjson_spec_2_spec_4_spec_5_spec_12_spec_18_spec_21_spec_26(
        i1_1, i1_14, i1_16.clone()); i1_17 }; let i1_18: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i1_19: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_18)));
        match i1_19 as usize { 0 => { let i1_20: lean_obj::Obj = lean_obj::Obj::boxed(2); let i1_21: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_20)));
        match i1_21 as usize { 0 => {  jp_1() } 1 => { let i1_22: u8 = 1u8; jp_2(i1_22) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_23: u8 = 0u8; jp_2(i1_23) } _ => unreachable!(
        "a constructor the case lists") } } _ => {  jp_1() } } } _ => unreachable!("a constructor the case lists") } };
        x_17 }; let x_18: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_19: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_18)));
        match x_19 as usize { 0 => { let x_20: lean_obj::Obj = lean_obj::Obj::boxed(2); let x_21: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_9)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_20)));
        match x_21 as usize { 0 => {  jp_1() } 1 => { let x_22: u8 = 1u8; jp_2(x_22) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_23: u8 = 0u8; jp_2(x_23) } _ => unreachable!(
        "a constructor the case lists") } } _ => {  jp_1() } } } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonDiagnosticWith.fromJson._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonPublishDiagnosticsParams.fromJson.spec_2.spec_4.spec_5.spec_13.spec_20.spec_24.spec_29`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonDiagnosticWith.fromJson._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonPublishDiagnosticsParams.fromJson.spec_2.spec_4.spec_5.spec_13.spec_20.spec_24.spec_29",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_from_json_at_lean_option_from_json_at_lean_json_get_obj_val_as_at_lean_lsp_inst_from_json_diagnostic_with_from_json_at_lean_array_from_json_at_lean_json_get_obj_val_as_at_lean_lsp_inst_from_json_publish_diagnostics_params_from_json_spec_2_spec_4_spec_5_spec_13_spec_20_spec_24_spec_29<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: u8 = u8::from(x_2 < x_1);
    match x_4 as usize { 0 => { let x_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_3.clone()], 0).finish();
        x_5 } 1 => { let x_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_7: lean_obj::Obj = call_l_lean_lsp_instfromjsondiagnosticrelatedinformation_fromjson(x_6.clone());
        match x_7.unbox().unwrap_or_else(|| usize::from(x_7.tag().expect(
        "an object"))) { 0 => { let x_8: lean_obj::Obj = x_7.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |x_9: lean_obj::Obj, x_10: u8| { let jp_2 = |x_11: lean_obj::Obj| {  x_11 };
        match x_10 as usize { 0 => {  jp_2(x_9.clone()) } 1 => { let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [x_8.clone()], 0).finish(); jp_2(x_12.clone()) } _ => unreachable!("a constructor the case lists") } };
        let x_13: u8 = u8::from(!x_7.is_exclusive()); match x_13 as usize { 0 => {  jp_1(x_7.clone(),
        x_13) } 1 => {  jp_1(lean_obj::Obj::boxed(0), x_13) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_14: lean_obj::Obj = x_7.ctor().expect("a constructor").field(
        0).clone(); let x_15: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_16: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_15))); lean_obj::Value::into_obj(arr) };
        let x_17: usize = 1usize; let x_18: usize = x_2.wrapping_add(x_17);
        let x_19: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_16))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_14))); lean_obj::Value::into_obj(arr) };
        let x_20: lean_obj::Obj = { let (i1_1, i1_2, i1_3,): (usize, usize, lean_obj::Obj,) = (x_1, x_18, x_19.clone(),);
        let i1_4: u8 = u8::from(i1_2 < i1_1);
        match i1_4 as usize { 0 => { let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [i1_3.clone()], 0).finish();
        i1_5 } 1 => { let i1_6: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3)).get(i1_2).expect("an index in bounds").clone();
        let i1_7: lean_obj::Obj = call_l_lean_lsp_instfromjsondiagnosticrelatedinformation_fromjson(i1_6.clone());
        match i1_7.unbox().unwrap_or_else(|| usize::from(i1_7.tag().expect(
        "an object"))) { 0 => { let i1_8: lean_obj::Obj = i1_7.ctor().expect("a constructor").field(0).clone();
        let jp_1 = |i1_9: lean_obj::Obj, i1_10: u8| { let jp_2 = |i1_11: lean_obj::Obj| {  i1_11 };
        match i1_10 as usize { 0 => {  jp_2(i1_9.clone()) } 1 => { let i1_12: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [i1_8.clone()], 0).finish(); jp_2(i1_12.clone()) } _ => unreachable!("a constructor the case lists") } };
        let i1_13: u8 = u8::from(!i1_7.is_exclusive()); match i1_13 as usize { 0 => {  jp_1(i1_7.clone(),
        i1_13) } 1 => {  jp_1(lean_obj::Obj::boxed(0), i1_13) } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let i1_14: lean_obj::Obj = i1_7.ctor().expect("a constructor").field(
        0).clone(); let i1_15: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_16: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_3))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_15))); lean_obj::Value::into_obj(arr) };
        let i1_17: usize = 1usize; let i1_18: usize = i1_2.wrapping_add(i1_17);
        let i1_19: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_16))); arr.make_mut().set(i1_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_14))); lean_obj::Value::into_obj(arr) };
        let i1_20: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_option_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsondiagnosticwith_fromjson_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsonpublishdiagnosticsparams_fromjson_spec_2_spec_4_spec_5_spec_13_spec_20_spec_24_spec_29(
        i1_1, i1_18, i1_19.clone()); i1_20 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; x_20 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqdiagnosticwith_beq_at_00lean_lsp_instbeqpublishdiagnosticsparams_beq_spec_2_spec_6_spec_7_redarg(
        a0: &lean_obj::Obj, a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00instBEqOption_beq___at___00Lean_Lsp_instBEqDiagnosticWith_beq___at___00Lean_Lsp_instBEqPublishDiagnosticsParams_beq_spec__2_spec__6_spec__7___redArg";
    fn call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqdiagnosticwith_beq_at_00lean_lsp_instbeqpublishdiagnosticsparams_beq_spec_2_spec_7_spec_9_redarg(
        a0: &lean_obj::Obj, a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00instBEqOption_beq___at___00Lean_Lsp_instBEqDiagnosticWith_beq___at___00Lean_Lsp_instBEqPublishDiagnosticsParams_beq_spec__2_spec__7_spec__9___redArg";
    fn call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqdiagnosticwith_beq_at_00lean_lsp_instbeqpublishdiagnosticsparams_beq_spec_2_spec_8_spec_11_redarg(
        a0: &lean_obj::Obj, a1: &lean_obj::Obj,
        a2: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00instBEqOption_beq___at___00Lean_Lsp_instBEqDiagnosticWith_beq___at___00Lean_Lsp_instBEqPublishDiagnosticsParams_beq_spec__2_spec__8_spec__11___redArg";
    fn call_l_lean_json_getnat_x3f(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Json_getNat_x3f";
    fn call_l_lean_jsonnumber_fromnat(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_JsonNumber_fromNat";
    fn call_l_lean_lsp_instbeqdiagnosticrelatedinformation_beq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Lsp_instBEqDiagnosticRelatedInformation_beq";
    fn call_l_lean_lsp_instbeqdiagnostictag_beq(a0: u8, a1: u8) -> u8 = "l_Lean_Lsp_instBEqDiagnosticTag_beq";
    fn call_l_lean_lsp_instbeqleandiagnostictag_beq(a0: u8, a1: u8) -> u8 = "l_Lean_Lsp_instBEqLeanDiagnosticTag_beq";
    fn call_l_lean_lsp_instfromjsondiagnosticrelatedinformation_fromjson(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Lsp_instFromJsonDiagnosticRelatedInformation_fromJson";
    fn call_l_lean_lsp_insttojsondiagnosticrelatedinformation_tojson(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Lsp_instToJsonDiagnosticRelatedInformation_toJson";
    fn call_l_list_foldl_at_00array_appendlist_spec_0_redarg(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00Array_appendList_spec__0___redArg";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_option_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsondiagnosticwith_fromjson_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsonpublishdiagnosticsparams_fromjson_spec_2_spec_4_spec_5_spec_11_spec_16_spec_18_spec_23(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonDiagnosticWith_fromJson___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonPublishDiagnosticsParams_fromJson_spec__2_spec__4_spec__5_spec__11_spec__16_spec__18_spec__23";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_option_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsondiagnosticwith_fromjson_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsonpublishdiagnosticsparams_fromjson_spec_2_spec_4_spec_5_spec_12_spec_18_spec_21_spec_26(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonDiagnosticWith_fromJson___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonPublishDiagnosticsParams_fromJson_spec__2_spec__4_spec__5_spec__12_spec__18_spec__21_spec__26";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_fromjson_x3f_at_00lean_option_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsondiagnosticwith_fromjson_at_00lean_array_fromjson_x3f_at_00lean_json_getobjvalas_x3f_at_00lean_lsp_instfromjsonpublishdiagnosticsparams_fromjson_spec_2_spec_4_spec_5_spec_13_spec_20_spec_24_spec_29(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonDiagnosticWith_fromJson___at___00Lean_Array_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Lsp_instFromJsonPublishDiagnosticsParams_fromJson_spec__2_spec__4_spec__5_spec__13_spec__20_spec__24_spec__29";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_tojson_at_00lean_json_opt_at_00lean_lsp_insttojsondiagnosticwith_tojson_at_00lean_array_tojson_at_00lean_lsp_insttojsonpublishdiagnosticsparams_tojson_spec_2_spec_2_spec_7_spec_8_spec_11(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Json_opt___at___00Lean_Lsp_instToJsonDiagnosticWith_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonPublishDiagnosticsParams_toJson_spec__2_spec__2_spec__7_spec__8_spec__11";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_tojson_at_00lean_json_opt_at_00lean_lsp_insttojsondiagnosticwith_tojson_at_00lean_array_tojson_at_00lean_lsp_insttojsonpublishdiagnosticsparams_tojson_spec_2_spec_2_spec_8_spec_10_spec_14(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Json_opt___at___00Lean_Lsp_instToJsonDiagnosticWith_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonPublishDiagnosticsParams_toJson_spec__2_spec__2_spec__8_spec__10_spec__14";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_tojson_at_00lean_json_opt_at_00lean_lsp_insttojsondiagnosticwith_tojson_at_00lean_array_tojson_at_00lean_lsp_insttojsonpublishdiagnosticsparams_tojson_spec_2_spec_2_spec_9_spec_12_spec_17(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Json_opt___at___00Lean_Lsp_instToJsonDiagnosticWith_toJson___at___00Lean_Array_toJson___at___00Lean_Lsp_instToJsonPublishDiagnosticsParams_toJson_spec__2_spec__2_spec__9_spec__12_spec__17";
    fn call_l_private_init_data_list_impl_0_list_flatmaptr_go_at_00lean_lsp_insttojsondiagnosticrelatedinformation_tojson_spec_0(
        a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonDiagnosticRelatedInformation_toJson_spec__0";
    pap fn pap_l_lean_lsp_instbeqdiagnosticwith_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Lsp_instBEqDiagnosticWith_beq___boxed" / 4;
    pap fn pap_l_lean_lsp_instfromjsondiagnosticwith_fromjson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonDiagnosticWith_fromJson" / 3;
    pap fn pap_l_lean_lsp_insttojsondiagnosticwith_tojson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDiagnosticWith_toJson" / 3;
}
lean_obj::global! {
    /// The constant `l_Lean_Lsp_instInhabitedRange_default`.
    pub static G_L_LEAN_LSP_INSTINHABITEDRANGE_DEFAULT: lean_obj::Obj = "l_Lean_Lsp_instInhabitedRange_default";
}
lean_types::lean_items! {
/// `Lean.Lsp.instFromJsonDiagnosticTag._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTFROMJSONDIAGNOSTICTAG___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("unknown DiagnosticTag"));
    x_1
});
/// `Lean.Lsp.instFromJsonLeanDiagnosticTag._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTFROMJSONLEANDIAGNOSTICTAG___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("unknown LeanDiagnosticTag"));
    x_1
});
/// `Lean.Lsp.instInhabitedDiagnosticWith.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTINHABITEDDIAGNOSTICWITH_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = G_L_LEAN_LSP_INSTINHABITEDRANGE_DEFAULT.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(1, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Lsp.instToJsonDiagnosticSeverity._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = call_l_lean_jsonnumber_fromnat(x_1.clone());
    x_2
});
/// `Lean.Lsp.instToJsonDiagnosticSeverity._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(2, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Lsp.instToJsonDiagnosticSeverity._lam_0._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(2);
    let x_2: lean_obj::Obj = call_l_lean_jsonnumber_fromnat(x_1.clone());
    x_2
});
/// `Lean.Lsp.instToJsonDiagnosticSeverity._lam_0._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_LSP_INSTTOJSONDIAGNOSTICSEVERITY___LAM__0___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(2, [x_1.clone()], 0).finish();
    x_2
});
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonDiagnosticWith.fromJson._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonPublishDiagnosticsParams.fromJson.spec_2.spec_4.spec_5.spec_11.spec_16.spec_18.spec_23._closed_0`, a closed term the lambdas read, built once.
static K_L___PRIVATE_INIT_DATA_ARRAY_BASIC_0__ARRAY_MAPMUNSAFE_MAP___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_OPTION_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONDIAGNOSTICWITH_FROMJSON___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONPUBLISHDIAGNOSTICSPARAMS_FROMJSON_SPEC__2_SPEC__4_SPEC__5_SPEC__11_SPEC__16_SPEC__18_SPEC__23___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_LSP_INSTFROMJSONDIAGNOSTICTAG___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.fromJson?._at_.Lean.Option.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonDiagnosticWith.fromJson._at_.Lean.Array.fromJson?._at_.Lean.Json.getObjValAs?._at_.Lean.Lsp.instFromJsonPublishDiagnosticsParams.fromJson.spec_2.spec_4.spec_5.spec_12.spec_18.spec_21.spec_26._closed_0`, a closed term the lambdas read, built once.
static K_L___PRIVATE_INIT_DATA_ARRAY_BASIC_0__ARRAY_MAPMUNSAFE_MAP___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_OPTION_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONDIAGNOSTICWITH_FROMJSON___AT___00LEAN_ARRAY_FROMJSON_X3F___AT___00LEAN_JSON_GETOBJVALAS_X3F___AT___00LEAN_LSP_INSTFROMJSONPUBLISHDIAGNOSTICSPARAMS_FROMJSON_SPEC__2_SPEC__4_SPEC__5_SPEC__12_SPEC__18_SPEC__21_SPEC__26___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_LSP_INSTFROMJSONLEANDIAGNOSTICTAG___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
}

lean_types::lean_items! {
/// `Lean.Lsp.instFromJsonRpcConnected.fromJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonRpcConnected.fromJson")]
pub fn lean_lsp_inst_from_json_rpc_connected_from_json(
        x: lean_types::lean::data::json::basic::Json) -> lean_types::init::prelude::Except<lean_obj::LString,
        lean_types::Boxed<u64>> {
    except(lean_types::derive::field_error(lean_types::derive::get_obj_val_as::<Rt, u64>(&x, "sessionId"),
        "Lean.Lsp.RpcConnected", "sessionId").map(<lean_types::Boxed<u64> as lean_types::BoxedApi<u64>>::new))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instFromJsonRpcConnected.fromJson`.
    pap fn lean_lsp_inst_from_json_rpc_connected_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonRpcConnected_fromJson" / 1;
}
/// `Lean.Lsp.instFromJsonRpcConnected`: the closure over its one method.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonRpcConnected", module = "Lean.Data.Lsp.Extra")]
pub fn lean_lsp_inst_from_json_rpc_connected() -> lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<u64>> {
    <lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<u64>> as lean_types::lean::data::json::from_to_json::basic::FromJsonApi<lean_types::Boxed<u64>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_from_json_rpc_connected_closure()))
}
/// `Lean.Lsp.instToJsonRpcConnected.toJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instToJsonRpcConnected.toJson", boxed)]
pub fn lean_lsp_inst_to_json_rpc_connected_to_json(x: u64) -> lean_types::lean::data::json::basic::Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(lean_obj::LString::new("sessionId"), ToJson::to_json::<Rt>(&x))])
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instToJsonRpcConnected.toJson`.
    pap fn lean_lsp_inst_to_json_rpc_connected_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonRpcConnected_toJson___boxed" / 1;
}
/// `Lean.Lsp.instToJsonRpcConnected`: the closure over its one method.
#[lean_obj::lean_export("Lean.Lsp.instToJsonRpcConnected", module = "Lean.Data.Lsp.Extra")]
pub fn lean_lsp_inst_to_json_rpc_connected() -> lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<u64>> {
    <lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<u64>> as lean_types::lean::data::json::from_to_json::basic::ToJsonApi<lean_types::Boxed<u64>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_to_json_rpc_connected_closure()))
}
/// `_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_.Lean.Lsp.instToJsonLeanDidOpenTextDocumentParams.toJson.spec_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_.Lean.Lsp.instToJsonLeanDidOpenTextDocumentParams.toJson.spec_1",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn _private_init_data_list_impl_0_list_flat_map_tr_go_at_lean_lsp_inst_to_json_lean_did_open_text_document_params_to_json_spec_1<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: A1, x_2: A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).iter().cloned().collect())); x_3 } 1 => { let x_4: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_6: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_2.clone(), x_4.clone(),);
         match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => {  i1_1 } 1 => { let i1_3: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(
        0).clone(); let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(1).clone();
        let i1_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i1_1.clone()).push(i1_3.clone()));
        let i1_6: lean_obj::Obj = { let (i2_1, i2_2,): (lean_obj::Obj, lean_obj::Obj,) = (i1_5.clone(), i1_4.clone(),);
         match i2_2.unbox().unwrap_or_else(|| usize::from(i2_2.tag().expect(
        "an object"))) { 0 => {  i2_1 } 1 => { let i2_3: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(
        0).clone(); let i2_4: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i2_1.clone()).push(i2_3.clone()));
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_5.clone(), i2_4.clone());
        i2_6 } _ => unreachable!("a constructor the case lists") } }; i1_6 } _ => unreachable!(
        "a constructor the case lists") } }; let x_7: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_5.clone(), x_6.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => { let i1_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_2)).iter().cloned().collect())); i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_5: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        let i1_6: lean_obj::Obj = { let (i2_1, i2_2,): (lean_obj::Obj, lean_obj::Obj,) = (i1_2.clone(), i1_4.clone(),);
         match i2_2.unbox().unwrap_or_else(|| usize::from(i2_2.tag().expect(
        "an object"))) { 0 => {  i2_1 } 1 => { let i2_3: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(
        0).clone(); let i2_4: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i2_1.clone()).push(i2_3.clone()));
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_5.clone(), i2_4.clone());
        i2_6 } _ => unreachable!("a constructor the case lists") } }; let i1_7: lean_obj::Obj = { let (i2_1, i2_2,): (
        lean_obj::Obj, lean_obj::Obj,) = (i1_5.clone(), i1_6.clone(),);  match i2_1.unbox().unwrap_or_else(|| usize::from(
        i2_1.tag().expect("an object"))) { 0 => { let i2_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_2)).iter().cloned().collect())); i2_3 } 1 => { let i2_4: lean_obj::Obj = i2_1.ctor().expect(
        "a constructor").field(0).clone(); let i2_5: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(1).clone();
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_2.clone(), i2_4.clone());
        let i2_7: lean_obj::Obj = call_l_private_init_data_list_impl_0_list_flatmaptr_go_at_00lean_lsp_insttojsonleandidopentextdocumentparams_tojson_spec_1(
        i2_5.clone(), i2_6.clone()); i2_7 } _ => unreachable!("a constructor the case lists") } };
        i1_7 } _ => unreachable!("a constructor the case lists") } }; x_7 } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_private_init_data_list_impl_0_list_flatmaptr_go_at_00lean_lsp_insttojsonleandidopentextdocumentparams_tojson_spec_1(
        a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonLeanDidOpenTextDocumentParams_toJson_spec__1";
}

lean_types::lean_items! {
/// `Lean.Lsp.instFromJsonDocumentColorOptions.fromJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDocumentColorOptions.fromJson")]
pub fn lean_lsp_inst_from_json_document_color_options_from_json(
        x: lean_types::lean::data::json::basic::Json) -> lean_types::init::prelude::Except<lean_obj::LString,
        lean_types::Boxed<bool>> {
    except(lean_types::derive::field_error(lean_types::derive::get_obj_val_as::<Rt, bool>(&x, "workDoneProgress"),
        "Lean.Lsp.DocumentColorOptions", "workDoneProgress").map(
        <lean_types::Boxed<bool> as lean_types::BoxedApi<bool>>::new))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instFromJsonDocumentColorOptions.fromJson`.
    pap fn lean_lsp_inst_from_json_document_color_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonDocumentColorOptions_fromJson" / 1;
}
/// `Lean.Lsp.instFromJsonDocumentColorOptions`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonDocumentColorOptions",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_from_json_document_color_options() -> lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::FromJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_from_json_document_color_options_closure()))
}
/// `Lean.Lsp.instToJsonDocumentColorOptions.toJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instToJsonDocumentColorOptions.toJson", boxed)]
pub fn lean_lsp_inst_to_json_document_color_options_to_json(x: bool) -> lean_types::lean::data::json::basic::Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(lean_obj::LString::new("workDoneProgress"), ToJson::to_json::<Rt>(
        &x))])
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instToJsonDocumentColorOptions.toJson`.
    pap fn lean_lsp_inst_to_json_document_color_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDocumentColorOptions_toJson___boxed" / 1;
}
/// `Lean.Lsp.instToJsonDocumentColorOptions`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDocumentColorOptions",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_to_json_document_color_options() -> lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::ToJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_to_json_document_color_options_closure()))
}
/// `Lean.Lsp.instFromJsonDocumentFormattingOptions.fromJson`: `.ok ⟨⟩` from any JSON, as the
/// structure has no fields.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonDocumentFormattingOptions.fromJson",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn lean_lsp_inst_from_json_document_formatting_options_from_json(
        _x: &lean_types::lean::data::json::basic::Json) -> lean_types::init::prelude::Except<lean_obj::LString,
        lean_types::lean::data::lsp::language_features::DocumentFormattingOptions> {
    except(Ok(<lean_types::lean::data::lsp::language_features::DocumentFormattingOptions as lean_types::lean::data::lsp::language_features::DocumentFormattingOptionsApi>::mk_()))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instFromJsonDocumentFormattingOptions.fromJson`.
    pap fn lean_lsp_inst_from_json_document_formatting_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonDocumentFormattingOptions_fromJson___boxed" / 1;
}
/// `Lean.Lsp.instFromJsonDocumentFormattingOptions`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonDocumentFormattingOptions",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_from_json_document_formatting_options() -> lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::DocumentFormattingOptions> {
    <lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::DocumentFormattingOptions> as lean_types::lean::data::json::from_to_json::basic::FromJsonApi<lean_types::lean::data::lsp::language_features::DocumentFormattingOptions>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_from_json_document_formatting_options_closure()))
}
/// `Lean.Lsp.instToJsonDocumentFormattingOptions.toJson`: the empty object, as the structure has
/// no fields.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDocumentFormattingOptions.toJson",
    red_arg(void),
    red_arg_boxed
)]
pub fn lean_lsp_inst_to_json_document_formatting_options_to_json(
        _x: lean_types::lean::data::lsp::language_features::DocumentFormattingOptions) -> lean_types::lean::data::json::basic::Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![])
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instToJsonDocumentFormattingOptions.toJson`.
    pap fn lean_lsp_inst_to_json_document_formatting_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDocumentFormattingOptions_toJson" / 1;
}
/// `Lean.Lsp.instToJsonDocumentFormattingOptions`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonDocumentFormattingOptions",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_to_json_document_formatting_options() -> lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::DocumentFormattingOptions> {
    <lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::DocumentFormattingOptions> as lean_types::lean::data::json::from_to_json::basic::ToJsonApi<lean_types::lean::data::lsp::language_features::DocumentFormattingOptions>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_to_json_document_formatting_options_closure()))
}
/// `Lean.Lsp.instFromJsonReferenceContext.fromJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonReferenceContext.fromJson")]
pub fn lean_lsp_inst_from_json_reference_context_from_json(
        x: lean_types::lean::data::json::basic::Json) -> lean_types::init::prelude::Except<lean_obj::LString,
        lean_types::Boxed<bool>> {
    except(lean_types::derive::field_error(lean_types::derive::get_obj_val_as::<Rt, bool>(&x, "includeDeclaration"),
        "Lean.Lsp.ReferenceContext", "includeDeclaration").map(
        <lean_types::Boxed<bool> as lean_types::BoxedApi<bool>>::new))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instFromJsonReferenceContext.fromJson`.
    pap fn lean_lsp_inst_from_json_reference_context_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonReferenceContext_fromJson" / 1;
}
/// `Lean.Lsp.instFromJsonReferenceContext`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonReferenceContext",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_from_json_reference_context() -> lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::FromJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_from_json_reference_context_closure()))
}
/// `Lean.Lsp.instToJsonReferenceContext.toJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instToJsonReferenceContext.toJson", boxed)]
pub fn lean_lsp_inst_to_json_reference_context_to_json(x: bool) -> lean_types::lean::data::json::basic::Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(lean_obj::LString::new("includeDeclaration"), ToJson::to_json::<Rt>(
        &x))])
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instToJsonReferenceContext.toJson`.
    pap fn lean_lsp_inst_to_json_reference_context_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonReferenceContext_toJson___boxed" / 1;
}
/// `Lean.Lsp.instToJsonReferenceContext`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonReferenceContext",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_to_json_reference_context() -> lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::ToJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_to_json_reference_context_closure()))
}
/// `Lean.Lsp.instFromJsonRenameOptions.fromJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonRenameOptions.fromJson")]
pub fn lean_lsp_inst_from_json_rename_options_from_json(
        x: lean_types::lean::data::json::basic::Json) -> lean_types::init::prelude::Except<lean_obj::LString,
        lean_types::Boxed<bool>> {
    except(lean_types::derive::field_error(lean_types::derive::get_obj_val_as::<Rt, bool>(&x, "prepareProvider"),
        "Lean.Lsp.RenameOptions", "prepareProvider").map(<lean_types::Boxed<bool> as lean_types::BoxedApi<bool>>::new))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instFromJsonRenameOptions.fromJson`.
    pap fn lean_lsp_inst_from_json_rename_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonRenameOptions_fromJson" / 1;
}
/// `Lean.Lsp.instFromJsonRenameOptions`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instFromJsonRenameOptions",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_from_json_rename_options() -> lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::FromJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_from_json_rename_options_closure()))
}
/// `Lean.Lsp.instToJsonRenameOptions.toJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instToJsonRenameOptions.toJson", boxed)]
pub fn lean_lsp_inst_to_json_rename_options_to_json(x: bool) -> lean_types::lean::data::json::basic::Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(lean_obj::LString::new("prepareProvider"), ToJson::to_json::<Rt>(
        &x))])
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instToJsonRenameOptions.toJson`.
    pap fn lean_lsp_inst_to_json_rename_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonRenameOptions_toJson___boxed" / 1;
}
/// `Lean.Lsp.instToJsonRenameOptions`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Lsp.instToJsonRenameOptions",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_to_json_rename_options() -> lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::ToJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_to_json_rename_options_closure()))
}
/// `Lean.Lsp.CompletionItemKind.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.CompletionItemKind.ofNat", boxed, ret_repr = u8, types(x0 = "&lean_obj::Nat"))]
pub fn lean_lsp_completion_item_kind_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(11);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(17); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: lean_obj::Obj = lean_obj::Obj::boxed(20); let x_7: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
        match x_7 as usize { 0 => { let x_8: lean_obj::Obj = lean_obj::Obj::boxed(22); let x_9: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8)));
        match x_9 as usize { 0 => { let x_10: lean_obj::Obj = lean_obj::Obj::boxed(23); let x_11: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_10)));
        match x_11 as usize { 0 => { let x_12: u8 = 24u8; x_12 } 1 => { let x_13: u8 = 23u8; x_13 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_14: lean_obj::Obj = lean_obj::Obj::boxed(21);
        let x_15: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_14)));
        match x_15 as usize { 0 => { let x_16: u8 = 22u8; x_16 } 1 => { let x_17: u8 = 21u8; x_17 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_18: lean_obj::Obj = lean_obj::Obj::boxed(18);
        let x_19: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_18)));
        match x_19 as usize { 0 => { let x_20: lean_obj::Obj = lean_obj::Obj::boxed(19); let x_21: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_20)));
        match x_21 as usize { 0 => { let x_22: u8 = 20u8; x_22 } 1 => { let x_23: u8 = 19u8; x_23 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_24: u8 = 18u8; x_24 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_25: lean_obj::Obj = lean_obj::Obj::boxed(14);
        let x_26: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_25)));
        match x_26 as usize { 0 => { let x_27: lean_obj::Obj = lean_obj::Obj::boxed(15); let x_28: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_27)));
        match x_28 as usize { 0 => { let x_29: lean_obj::Obj = lean_obj::Obj::boxed(16); let x_30: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_29)));
        match x_30 as usize { 0 => { let x_31: u8 = 17u8; x_31 } 1 => { let x_32: u8 = 16u8; x_32 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_33: u8 = 15u8; x_33 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_34: lean_obj::Obj = lean_obj::Obj::boxed(12);
        let x_35: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_34)));
        match x_35 as usize { 0 => { let x_36: lean_obj::Obj = lean_obj::Obj::boxed(13); let x_37: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_36)));
        match x_37 as usize { 0 => { let x_38: u8 = 14u8; x_38 } 1 => { let x_39: u8 = 13u8; x_39 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_40: u8 = 12u8; x_40 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_41: lean_obj::Obj = lean_obj::Obj::boxed(5);
        let x_42: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_41)));
        match x_42 as usize { 0 => { let x_43: lean_obj::Obj = lean_obj::Obj::boxed(8); let x_44: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_43)));
        match x_44 as usize { 0 => { let x_45: lean_obj::Obj = lean_obj::Obj::boxed(9); let x_46: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_45)));
        match x_46 as usize { 0 => { let x_47: lean_obj::Obj = lean_obj::Obj::boxed(10); let x_48: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_47)));
        match x_48 as usize { 0 => { let x_49: u8 = 11u8; x_49 } 1 => { let x_50: u8 = 10u8; x_50 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_51: u8 = 9u8; x_51 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_52: lean_obj::Obj = lean_obj::Obj::boxed(6);
        let x_53: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_52)));
        match x_53 as usize { 0 => { let x_54: lean_obj::Obj = lean_obj::Obj::boxed(7); let x_55: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_54)));
        match x_55 as usize { 0 => { let x_56: u8 = 8u8; x_56 } 1 => { let x_57: u8 = 7u8; x_57 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_58: u8 = 6u8; x_58 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_59: lean_obj::Obj = lean_obj::Obj::boxed(2);
        let x_60: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_59)));
        match x_60 as usize { 0 => { let x_61: lean_obj::Obj = lean_obj::Obj::boxed(3); let x_62: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_61)));
        match x_62 as usize { 0 => { let x_63: lean_obj::Obj = lean_obj::Obj::boxed(4); let x_64: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_63)));
        match x_64 as usize { 0 => { let x_65: u8 = 5u8; x_65 } 1 => { let x_66: u8 = 4u8; x_66 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_67: u8 = 3u8; x_67 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_68: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_69: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_68)));
        match x_69 as usize { 0 => { let x_70: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_71: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_70)));
        match x_71 as usize { 0 => { let x_72: u8 = 2u8; x_72 } 1 => { let x_73: u8 = 1u8; x_73 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_74: u8 = 0u8; x_74 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") }
}
/// `Lean.Lsp.CompletionItemTag.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Lsp.CompletionItemTag.ofNat",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_obj::Nat")
)]
pub fn lean_lsp_completion_item_tag_of_nat<A1: lean_obj::Value>(_x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    x_2
}
/// `Lean.Lsp.instBEqCompletionItem`, from its IR.
#[lean_obj::lean_export(
    "Lean.Lsp.instBEqCompletionItem",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_beq_completion_item() -> lean_obj::Obj {
    K_L_LEAN_LSP_INSTBEQCOMPLETIONITEM.get().clone()
}
/// `Lean.Lsp.instBEqCompletionItem.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Lsp.instBEqCompletionItem.beq",
    boxed,
    types(x0 = "&lean_types::lean::data::lsp::language_features::CompletionItem", x1 = "&lean_types::lean::data::lsp::language_features::CompletionItem")
)]
pub fn lean_lsp_inst_beq_completion_item_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1, x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_6: lean_obj::Obj = x_1.ctor().expect("a constructor").field(3).clone();
    let x_7: lean_obj::Obj = x_1.ctor().expect("a constructor").field(4).clone();
    let x_8: lean_obj::Obj = x_1.ctor().expect("a constructor").field(5).clone();
    let x_9: lean_obj::Obj = x_1.ctor().expect("a constructor").field(6).clone();
    let x_10: lean_obj::Obj = x_1.ctor().expect("a constructor").field(7).clone();
    let x_11: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_12: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_13: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
    let x_14: lean_obj::Obj = x_2.ctor().expect("a constructor").field(3).clone();
    let x_15: lean_obj::Obj = x_2.ctor().expect("a constructor").field(4).clone();
    let x_16: lean_obj::Obj = x_2.ctor().expect("a constructor").field(5).clone();
    let x_17: lean_obj::Obj = x_2.ctor().expect("a constructor").field(6).clone();
    let x_18: lean_obj::Obj = x_2.ctor().expect("a constructor").field(7).clone();
    let x_19: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_11)).as_str());
    (match x_19 as usize { 0 => {  x_19 } 1 => { let x_20: u8 = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (
        x_4.clone(), x_12.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)).as_str()); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_20 as usize { 0 => {  x_20 } 1 => { let x_21: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_5.clone(), x_13.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = call_l_lean_lsp_instdecidableeqmarkupcontent_deceq(&i1_6, &i1_7); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_21 as usize { 0 => {  x_21 } 1 => { let x_22: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_6.clone(), x_14.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64)); let i1_9: lean_obj::Obj = lean_obj::Value::into_obj(
        lean_obj::Nat::from_u64({ let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7);
        o.unbox().unwrap_or_else(|| usize::from(o.tag().expect("an object"))) } as u64)); let i1_10: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_8)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)));
        i1_10 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; match x_22 as usize { 0 => {  x_22 } 1 => { let x_23: u8 = { let (i1_1,
        i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_7.clone(), x_15.clone(),);  match i1_1.unbox().unwrap_or_else(
        || usize::from(i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8;
        i1_4 } _ => unreachable!("a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(
        || usize::from(i1_2.tag().expect("an object"))) { 0 => { let i1_5: u8 = 0u8;
        i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = call_l_lean_lsp_instbeqinsertreplaceedit_beq(&i1_6, &i1_7); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_23 as usize { 0 => {  x_23 } 1 => { let x_24: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_8.clone(), x_16.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)).as_str()); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_24 as usize { 0 => {  x_24 } 1 => { let x_25: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_9.clone(), x_17.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = call_l_private_lean_data_json_basic_0_lean_json_beq_x27(&i1_6, &i1_7); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_25 as usize { 0 => {  x_25 } 1 => { let x_26: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_10.clone(), x_18.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_6)).len() as u64)); let i1_9: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_7)).len() as u64)); let i1_10: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_8)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)));
        match i1_10 as usize { 0 => {  i1_10 } 1 => { let i1_11: u8 = { let (i2_1,): (lean_obj::Obj,) = (i1_8.clone(),);
        let i2_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i2_3: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_2)));
        match i2_3 as usize { 1 => {  i2_3 } 0 => { let i2_4: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_4)))); let i2_6: u8 = { let (i3_1,): (lean_obj::Obj,) = (
        i2_5.clone(),); let i3_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i3_3: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i3_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_2)));
        match i3_3 as usize { 1 => {  i3_3 } 0 => { let i3_4: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i3_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_1)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_4))));
        let i3_6: u8 = call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqcompletionitem_beq_spec_5_spec_5_redarg(
        i3_5.clone()); i3_6 } _ => unreachable!("a constructor the case lists") } }; i2_6 } _ => unreachable!(
        "a constructor the case lists") } }; i1_11 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; x_26 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }) != 0
}
/// `Lean.Lsp.instBEqResolvableCompletionItem`, from its IR.
#[lean_obj::lean_export(
    "Lean.Lsp.instBEqResolvableCompletionItem",
    module = "Lean.Data.Lsp.LanguageFeatures"
)]
pub fn lean_lsp_inst_beq_resolvable_completion_item() -> lean_obj::Obj {
    K_L_LEAN_LSP_INSTBEQRESOLVABLECOMPLETIONITEM.get().clone()
}
/// `Lean.Lsp.instBEqResolvableCompletionItem.beq`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Lsp.instBEqResolvableCompletionItem.beq",
    boxed,
    types(x0 = "&lean_types::lean::data::lsp::language_features::ResolvableCompletionItem", x1 = "&lean_types::lean::data::lsp::language_features::ResolvableCompletionItem")
)]
pub fn lean_lsp_inst_beq_resolvable_completion_item_beq<A1: lean_obj::Value, A2: lean_obj::Value>(x_1: &A1,
        x_2: &A2) -> bool {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: &lean_obj::Obj = lean_obj::Value::as_obj(x_2);
    let x_3: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
    let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
    let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(2).clone();
    let x_6: lean_obj::Obj = x_1.ctor().expect("a constructor").field(3).clone();
    let x_7: lean_obj::Obj = x_1.ctor().expect("a constructor").field(4).clone();
    let x_8: lean_obj::Obj = x_1.ctor().expect("a constructor").field(5).clone();
    let x_9: lean_obj::Obj = x_1.ctor().expect("a constructor").field(6).clone();
    let x_10: lean_obj::Obj = x_1.ctor().expect("a constructor").field(7).clone();
    let x_11: lean_obj::Obj = x_2.ctor().expect("a constructor").field(0).clone();
    let x_12: lean_obj::Obj = x_2.ctor().expect("a constructor").field(1).clone();
    let x_13: lean_obj::Obj = x_2.ctor().expect("a constructor").field(2).clone();
    let x_14: lean_obj::Obj = x_2.ctor().expect("a constructor").field(3).clone();
    let x_15: lean_obj::Obj = x_2.ctor().expect("a constructor").field(4).clone();
    let x_16: lean_obj::Obj = x_2.ctor().expect("a constructor").field(5).clone();
    let x_17: lean_obj::Obj = x_2.ctor().expect("a constructor").field(6).clone();
    let x_18: lean_obj::Obj = x_2.ctor().expect("a constructor").field(7).clone();
    let x_19: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_3)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_11)).as_str());
    (match x_19 as usize { 0 => {  x_19 } 1 => { let x_20: u8 = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (
        x_4.clone(), x_12.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(i1_1.tag().expect(
        "an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)).as_str()); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_20 as usize { 0 => {  x_20 } 1 => { let x_21: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_5.clone(), x_13.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = call_l_lean_lsp_instdecidableeqmarkupcontent_deceq(&i1_6, &i1_7); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_21 as usize { 0 => {  x_21 } 1 => { let x_22: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_6.clone(), x_14.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64)); let i1_9: lean_obj::Obj = lean_obj::Value::into_obj(
        lean_obj::Nat::from_u64({ let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7);
        o.unbox().unwrap_or_else(|| usize::from(o.tag().expect("an object"))) } as u64)); let i1_10: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_8)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)));
        i1_10 } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; match x_22 as usize { 0 => {  x_22 } 1 => { let x_23: u8 = { let (i1_1,
        i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_7.clone(), x_15.clone(),);  match i1_1.unbox().unwrap_or_else(
        || usize::from(i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(
        i1_2.tag().expect("an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8;
        i1_4 } _ => unreachable!("a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(
        || usize::from(i1_2.tag().expect("an object"))) { 0 => { let i1_5: u8 = 0u8;
        i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(0).clone();
        let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = call_l_lean_lsp_instbeqinsertreplaceedit_beq(&i1_6, &i1_7); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_23 as usize { 0 => {  x_23 } 1 => { let x_24: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_8.clone(), x_16.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = u8::from(<lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_6)).as_str() == <lean_obj::LString as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_7)).as_str()); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_24 as usize { 0 => {  x_24 } 1 => { let x_25: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_9.clone(), x_17.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: u8 = call_l_lean_lsp_instbeqresolvablecompletionitemdata_beq(&i1_6, &i1_7); i1_8 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } };
        match x_25 as usize { 0 => {  x_25 } 1 => { let x_26: u8 = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_10.clone(), x_18.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_3: u8 = 1u8; i1_3 } 1 => { let i1_4: u8 = 0u8; i1_4 } _ => unreachable!(
        "a constructor the case lists") } } 1 => {  match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => { let i1_5: u8 = 0u8; i1_5 } 1 => { let i1_6: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_7: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(0).clone();
        let i1_8: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_6)).len() as u64)); let i1_9: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_7)).len() as u64)); let i1_10: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_8)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_9)));
        match i1_10 as usize { 0 => {  i1_10 } 1 => { let i1_11: u8 = { let (i2_1,): (lean_obj::Obj,) = (i1_8.clone(),);
        let i2_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i2_3: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_2)));
        match i2_3 as usize { 1 => {  i2_3 } 0 => { let i2_4: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_4)))); let i2_6: u8 = { let (i3_1,): (lean_obj::Obj,) = (
        i2_5.clone(),); let i3_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i3_3: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i3_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_2)));
        match i3_3 as usize { 1 => {  i3_3 } 0 => { let i3_4: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i3_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_1)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_4))));
        let i3_6: u8 = call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqcompletionitem_beq_spec_5_spec_5_redarg(
        i3_5.clone()); i3_6 } _ => unreachable!("a constructor the case lists") } }; i2_6 } _ => unreachable!(
        "a constructor the case lists") } }; i1_11 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } }; x_26 } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") } } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }) != 0
}
/// `Lean.Lsp.instDecidableEqCompletionItemKind`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instDecidableEqCompletionItemKind", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::data::lsp::language_features::CompletionItemKind", x1 = "lean_types::lean::data::lsp::language_features::CompletionItemKind"))]
pub fn lean_lsp_inst_decidable_eq_completion_item_kind<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(x_2 as usize);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
    (x_7) != 0
}
/// `Lean.Lsp.instDecidableEqCompletionItemTag`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Lsp.instDecidableEqCompletionItemTag",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "lean_types::lean::data::lsp::language_features::CompletionItemTag", x1 = "lean_types::lean::data::lsp::language_features::CompletionItemTag")
)]
pub fn lean_lsp_inst_decidable_eq_completion_item_tag<A1: lean_obj::Value, A2: lean_obj::Value>(_x_1: A1,
        _x_2: A2) -> bool {
    let x_3: u8 = 1u8;
    (x_3) != 0
}
/// `Lean.Lsp.instFromJsonDocumentSymbolAux`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instFromJsonDocumentSymbolAux", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Obj>"))]
pub fn lean_lsp_inst_from_json_document_symbol_aux<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_lsp_instfromjsondocumentsymbolaux_fromjson_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Lean.Lsp.instToJsonDocumentSymbolAux`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Lsp.instToJsonDocumentSymbolAux", erased = [0], red_arg(x1), types(x1 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn lean_lsp_inst_to_json_document_symbol_aux<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_lsp_insttojsondocumentsymbolaux_tojson_2(
        lean_obj::Obj::boxed(0), x_2.clone()));
    x_3
}
/// `Array.isEqvAux._at_.instBEqOption.beq._at_.Lean.Lsp.instBEqCompletionItem.beq.spec_5.spec_5._redArg`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.isEqvAux._at_.instBEqOption.beq._at_.Lean.Lsp.instBEqCompletionItem.beq.spec_5.spec_5._redArg",
    boxed,
    types(x0 = "lean_obj::Obj")
)]
pub fn array_is_eqv_aux_at_inst_beq_option_beq_at_lean_lsp_inst_beq_completion_item_beq_spec_5_spec_5_red_arg<A1: lean_obj::Value>(
        x_1: A1) -> u8 {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 1 => {  x_3 } 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let x_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)))); let x_6: u8 = { let (i1_1,): (lean_obj::Obj,) = (
        x_5.clone(),); let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i1_3: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_2)));
        match i1_3 as usize { 1 => {  i1_3 } 0 => { let i1_4: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i1_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_1)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i1_4)))); let i1_6: u8 = { let (i2_1,): (lean_obj::Obj,) = (
        i1_5.clone(),); let i2_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i2_3: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_2)));
        match i2_3 as usize { 1 => {  i2_3 } 0 => { let i2_4: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_1)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i2_4)))); let i2_6: u8 = { let (i3_1,): (lean_obj::Obj,) = (
        i2_5.clone(),); let i3_2: lean_obj::Obj = lean_obj::Obj::boxed(0); let i3_3: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i3_1)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_2)));
        match i3_3 as usize { 1 => {  i3_3 } 0 => { let i3_4: lean_obj::Obj = lean_obj::Obj::boxed(1);
        let i3_5: lean_obj::Obj = lean_obj::Value::into_obj(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_1)).sub(<lean_obj::Nat as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&i3_4))));
        let i3_6: u8 = call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqcompletionitem_beq_spec_5_spec_5_redarg(
        i3_5.clone()); i3_6 } _ => unreachable!("a constructor the case lists") } }; i2_6 } _ => unreachable!(
        "a constructor the case lists") } }; i1_6 } _ => unreachable!("a constructor the case lists") } };
        x_6 } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.toJson._at_.Lean.Json.opt._at_.Lean.Lsp.instToJsonDocumentSymbolAux.toJson._at_.Lean.Lsp.instToJsonDocumentSymbol.go.spec_0.spec_0.spec_1.spec_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.mapMUnsafe.map._at_.Lean.Array.toJson._at_.Lean.Json.opt._at_.Lean.Lsp.instToJsonDocumentSymbolAux.toJson._at_.Lean.Lsp.instToJsonDocumentSymbol.go.spec_0.spec_0.spec_1.spec_2",
    boxed,
    types(x0 = "usize", x1 = "usize", x2 = "lean_obj::Obj")
)]
pub fn _private_init_data_array_basic_0_array_map_munsafe_map_at_lean_array_to_json_at_lean_json_opt_at_lean_lsp_inst_to_json_document_symbol_aux_to_json_at_lean_lsp_inst_to_json_document_symbol_go_spec_0_spec_0_spec_1_spec_2<A1: lean_types::BoxedScalar,
        A2: lean_types::BoxedScalar, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: usize = lean_types::BoxedScalar::to_bits(x_1) as usize;
    let x_2: usize = lean_types::BoxedScalar::to_bits(x_2) as usize;
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: u8 = u8::from(x_2 < x_1);
    match x_4 as usize { 0 => {  x_3 } 1 => { let x_5: lean_obj::Obj = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(
        std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)).get(x_2).expect("an index in bounds").clone();
        let x_6: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_7: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6))); lean_obj::Value::into_obj(arr) };
        let x_8: lean_obj::Obj = call_l_lean_lsp_insttojsondocumentsymbol_go(x_5.clone()); let x_9: usize = 1usize;
        let x_10: usize = x_2.wrapping_add(x_9);
        let x_11: lean_obj::Obj = { let mut arr = <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_7))); arr.make_mut().set(x_2,
        lean_obj::Obj::clone(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_8))); lean_obj::Value::into_obj(arr) };
        let x_12: lean_obj::Obj = call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_tojson_at_00lean_json_opt_at_00lean_lsp_insttojsondocumentsymbolaux_tojson_at_00lean_lsp_insttojsondocumentsymbol_go_spec_0_spec_0_spec_1_spec_2(
        x_1, x_10, x_11.clone()); x_12 } _ => unreachable!("a constructor the case lists") }
}
/// `_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_.Lean.Lsp.instToJsonCompletionOptions.toJson.spec_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_.Lean.Lsp.instToJsonCompletionOptions.toJson.spec_1",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn _private_init_data_list_impl_0_list_flat_map_tr_go_at_lean_lsp_inst_to_json_completion_options_to_json_spec_1<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: A1, x_2: A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)).iter().cloned().collect())); x_3 } 1 => { let x_4: lean_obj::Obj = x_1.ctor().expect(
        "a constructor").field(0).clone(); let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        let x_6: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj, lean_obj::Obj,) = (x_2.clone(), x_4.clone(),);
         match i1_2.unbox().unwrap_or_else(|| usize::from(i1_2.tag().expect(
        "an object"))) { 0 => {  i1_1 } 1 => { let i1_3: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(
        0).clone(); let i1_4: lean_obj::Obj = i1_2.ctor().expect("a constructor").field(1).clone();
        let i1_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i1_1.clone()).push(i1_3.clone()));
        let i1_6: lean_obj::Obj = { let (i2_1, i2_2,): (lean_obj::Obj, lean_obj::Obj,) = (i1_5.clone(), i1_4.clone(),);
         match i2_2.unbox().unwrap_or_else(|| usize::from(i2_2.tag().expect(
        "an object"))) { 0 => {  i2_1 } 1 => { let i2_3: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(
        0).clone(); let i2_4: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i2_1.clone()).push(i2_3.clone()));
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_5.clone(), i2_4.clone());
        i2_6 } _ => unreachable!("a constructor the case lists") } }; i1_6 } _ => unreachable!(
        "a constructor the case lists") } }; let x_7: lean_obj::Obj = { let (i1_1, i1_2,): (lean_obj::Obj,
        lean_obj::Obj,) = (x_5.clone(), x_6.clone(),);  match i1_1.unbox().unwrap_or_else(|| usize::from(
        i1_1.tag().expect("an object"))) { 0 => { let i1_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i1_2)).iter().cloned().collect())); i1_3 } 1 => { let i1_4: lean_obj::Obj = i1_1.ctor().expect(
        "a constructor").field(0).clone(); let i1_5: lean_obj::Obj = i1_1.ctor().expect("a constructor").field(1).clone();
        let i1_6: lean_obj::Obj = { let (i2_1, i2_2,): (lean_obj::Obj, lean_obj::Obj,) = (i1_2.clone(), i1_4.clone(),);
         match i2_2.unbox().unwrap_or_else(|| usize::from(i2_2.tag().expect(
        "an object"))) { 0 => {  i2_1 } 1 => { let i2_3: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(
        0).clone(); let i2_4: lean_obj::Obj = i2_2.ctor().expect("a constructor").field(1).clone();
        let i2_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(i2_1.clone()).push(i2_3.clone()));
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_5.clone(), i2_4.clone());
        i2_6 } _ => unreachable!("a constructor the case lists") } }; let i1_7: lean_obj::Obj = { let (i2_1, i2_2,): (
        lean_obj::Obj, lean_obj::Obj,) = (i1_5.clone(), i1_6.clone(),);  match i2_1.unbox().unwrap_or_else(|| usize::from(
        i2_1.tag().expect("an object"))) { 0 => { let i2_3: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &i2_2)).iter().cloned().collect())); i2_3 } 1 => { let i2_4: lean_obj::Obj = i2_1.ctor().expect(
        "a constructor").field(0).clone(); let i2_5: lean_obj::Obj = i2_1.ctor().expect("a constructor").field(1).clone();
        let i2_6: lean_obj::Obj = call_l_list_foldl_at_00array_appendlist_spec_0_redarg(i2_2.clone(), i2_4.clone());
        let i2_7: lean_obj::Obj = call_l_private_init_data_list_impl_0_list_flatmaptr_go_at_00lean_lsp_insttojsoncompletionoptions_tojson_spec_1(
        i2_5.clone(), i2_6.clone()); i2_7 } _ => unreachable!("a constructor the case lists") } };
        i1_7 } _ => unreachable!("a constructor the case lists") } }; x_7 } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_iseqvaux_at_00instbeqoption_beq_at_00lean_lsp_instbeqcompletionitem_beq_spec_5_spec_5_redarg(
        a0: lean_obj::Obj) -> u8 = "l_Array_isEqvAux___at___00instBEqOption_beq___at___00Lean_Lsp_instBEqCompletionItem_beq_spec__5_spec__5___redArg";
    fn call_l_lean_lsp_instbeqinsertreplaceedit_beq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Lsp_instBEqInsertReplaceEdit_beq";
    fn call_l_lean_lsp_instbeqresolvablecompletionitemdata_beq(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l_Lean_Lsp_instBEqResolvableCompletionItemData_beq";
    fn call_l_lean_lsp_insttojsondocumentsymbol_go(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Lsp_instToJsonDocumentSymbol_go";
    fn call_l_private_init_data_array_basic_0_array_mapmunsafe_map_at_00lean_array_tojson_at_00lean_json_opt_at_00lean_lsp_insttojsondocumentsymbolaux_tojson_at_00lean_lsp_insttojsondocumentsymbol_go_spec_0_spec_0_spec_1_spec_2(
        a0: usize, a1: usize,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Json_opt___at___00Lean_Lsp_instToJsonDocumentSymbolAux_toJson___at___00Lean_Lsp_instToJsonDocumentSymbol_go_spec__0_spec__0_spec__1_spec__2";
    fn call_l_private_init_data_list_impl_0_list_flatmaptr_go_at_00lean_lsp_insttojsoncompletionoptions_tojson_spec_1(
        a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Lsp_instToJsonCompletionOptions_toJson_spec__1";
    fn call_l_private_lean_data_json_basic_0_lean_json_beq_x27(a0: &lean_obj::Obj,
        a1: &lean_obj::Obj) -> u8 = "l___private_Lean_Data_Json_Basic_0__Lean_Json_beq_x27";
    pap fn pap_l_lean_lsp_instbeqcompletionitem_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Lsp_instBEqCompletionItem_beq___boxed" / 2;
    pap fn pap_l_lean_lsp_instbeqresolvablecompletionitem_beq_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Lsp_instBEqResolvableCompletionItem_beq___boxed" / 2;
    pap fn pap_l_lean_lsp_instfromjsondocumentsymbolaux_fromjson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonDocumentSymbolAux_fromJson" / 3;
    pap fn pap_l_lean_lsp_insttojsondocumentsymbolaux_tojson_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonDocumentSymbolAux_toJson" / 3;
}
lean_types::lean_items! {
/// `Lean.Lsp.instBEqCompletionItem`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTBEQCOMPLETIONITEM: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_LSP_INSTBEQCOMPLETIONITEM___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Lsp.instBEqCompletionItem._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTBEQCOMPLETIONITEM___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_lsp_instbeqcompletionitem_beq_boxed_0());
    x_1
});
/// `Lean.Lsp.instBEqResolvableCompletionItem`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTBEQRESOLVABLECOMPLETIONITEM: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(|| {
    let x_1: lean_obj::Obj = K_L_LEAN_LSP_INSTBEQRESOLVABLECOMPLETIONITEM___CLOSED__0.get().clone();
    x_1
});
/// `Lean.Lsp.instBEqResolvableCompletionItem._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_LSP_INSTBEQRESOLVABLECOMPLETIONITEM___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_lsp_instbeqresolvablecompletionitem_beq_boxed_0());
    x_1
});
}

lean_types::lean_items! {
/// `Lean.Lsp.instFromJsonSaveOptions.fromJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonSaveOptions.fromJson")]
pub fn lean_lsp_inst_from_json_save_options_from_json(
        x: lean_types::lean::data::json::basic::Json) -> lean_types::init::prelude::Except<lean_obj::LString,
        lean_types::Boxed<bool>> {
    except(lean_types::derive::field_error(lean_types::derive::get_obj_val_as::<Rt, bool>(&x, "includeText"),
        "Lean.Lsp.SaveOptions", "includeText").map(<lean_types::Boxed<bool> as lean_types::BoxedApi<bool>>::new))
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instFromJsonSaveOptions.fromJson`.
    pap fn lean_lsp_inst_from_json_save_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFromJsonSaveOptions_fromJson" / 1;
}
/// `Lean.Lsp.instFromJsonSaveOptions`: the closure over its one method.
#[lean_obj::lean_export("Lean.Lsp.instFromJsonSaveOptions", module = "Lean.Data.Lsp.TextSync")]
pub fn lean_lsp_inst_from_json_save_options() -> lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::FromJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_from_json_save_options_closure()))
}
/// `Lean.Lsp.instToJsonSaveOptions.toJson`: its one field's property.
#[lean_obj::lean_export("Lean.Lsp.instToJsonSaveOptions.toJson", boxed)]
pub fn lean_lsp_inst_to_json_save_options_to_json(x: bool) -> lean_types::lean::data::json::basic::Json {
    <Rt as lean_types::derive::JsonRt>::mk_obj(vec![(lean_obj::LString::new("includeText"), ToJson::to_json::<Rt>(&x))])
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Lsp.instToJsonSaveOptions.toJson`.
    pap fn lean_lsp_inst_to_json_save_options_closure() -> lean_obj::closure::Closure = "l_Lean_Lsp_instToJsonSaveOptions_toJson___boxed" / 1;
}
/// `Lean.Lsp.instToJsonSaveOptions`: the closure over its one method.
#[lean_obj::lean_export("Lean.Lsp.instToJsonSaveOptions", module = "Lean.Data.Lsp.TextSync")]
pub fn lean_lsp_inst_to_json_save_options() -> lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> {
    <lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<bool>> as lean_types::lean::data::json::from_to_json::basic::ToJsonApi<lean_types::Boxed<bool>>>::mk(
        lean_obj::Value::into_obj(lean_lsp_inst_to_json_save_options_closure()))
}
}

lean_types::lean_items! {
/// `Lean.Doc.instInhabitedBlock`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedBlock", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_block() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDBLOCK_DEFAULT___CLOSED__0.get().clone();
    x_3
}
/// `Lean.Doc.instInhabitedBlock.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedBlock.default", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_block_default() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDBLOCK_DEFAULT___CLOSED__0.get().clone();
    x_3
}
/// `Lean.Doc.instInhabitedDescItem`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedDescItem", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_desc_item() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDDESCITEM_DEFAULT___CLOSED__0.get().clone();
    x_3
}
/// `Lean.Doc.instInhabitedDescItem.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedDescItem.default", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_desc_item_default() -> lean_obj::Obj {
    let x_3: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDDESCITEM_DEFAULT___CLOSED__0.get().clone();
    x_3
}
/// `Lean.Doc.instInhabitedInline`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedInline", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_inline() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDINLINE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Doc.instInhabitedInline.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedInline.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_inline_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDINLINE_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Doc.instInhabitedListItem`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedListItem", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_list_item() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDLISTITEM_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Doc.instInhabitedListItem.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedListItem.default", erased = [0], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_list_item_default() -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDLISTITEM_DEFAULT___CLOSED__0.get().clone();
    x_2
}
/// `Lean.Doc.instInhabitedPart`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedPart", erased = [0, 1, 2], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_part() -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDPART_DEFAULT___CLOSED__0.get().clone();
    x_4
}
/// `Lean.Doc.instInhabitedPart.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instInhabitedPart.default", erased = [0, 1, 2], red_arg(void), red_arg_boxed)]
pub fn lean_doc_inst_inhabited_part_default() -> lean_obj::Obj {
    let x_4: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDPART_DEFAULT___CLOSED__0.get().clone();
    x_4
}
/// `Lean.Doc.instBEqBlock`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instBEqBlock", erased = [0, 1], red_arg(x2, x3), types(x2 = "lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_doc_inst_beq_block<A3: lean_obj::Value, A4: lean_obj::Value>(x_3: A3, x_4: A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instbeqblock_beq_boxed_4(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), x_3.clone(), x_4.clone()));
    x_5
}
/// `Lean.Doc.instBEqDescItem`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instBEqDescItem", erased = [0, 1], red_arg(x2, x3), types(x2 = "lean_types::init::prelude::BEq<lean_obj::Obj>", x3 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_doc_inst_beq_desc_item<A3: lean_obj::Value, A4: lean_obj::Value>(x_3: A3, x_4: A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instbeqdescitem_beq_boxed_4(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), x_3.clone(), x_4.clone()));
    x_5
}
/// `Lean.Doc.instBEqInline`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instBEqInline", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_doc_inst_beq_inline<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instbeqinline_beq_boxed_2(lean_obj::Obj::boxed(0),
        x_2.clone()));
    x_3
}
/// `Lean.Doc.instBEqListItem`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instBEqListItem", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_doc_inst_beq_list_item<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instbeqlistitem_beq_boxed_2(lean_obj::Obj::boxed(0),
        x_2.clone()));
    x_3
}
/// `Lean.Doc.instBEqPart`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instBEqPart", erased = [0, 1, 2], red_arg(x3, x4, x5), types(x3 = "lean_types::init::prelude::BEq<lean_obj::Obj>", x4 = "lean_types::init::prelude::BEq<lean_obj::Obj>", x5 = "lean_types::init::prelude::BEq<lean_obj::Obj>"))]
pub fn lean_doc_inst_beq_part<A4: lean_obj::Value, A5: lean_obj::Value, A6: lean_obj::Value>(x_4: A4, x_5: A5,
        x_6: A6) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(x_5);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(x_6);
    let x_7: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instbeqpart_beq_boxed_6(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0), x_4.clone(), x_5.clone(), x_6.clone()));
    x_7
}
/// `Lean.Doc.instOrdBlock`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instOrdBlock", erased = [0, 1], red_arg(x2, x3), types(x2 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>", x3 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>"))]
pub fn lean_doc_inst_ord_block<A3: lean_obj::Value, A4: lean_obj::Value>(x_3: A3, x_4: A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instordblock_ord_boxed_4(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), x_3.clone(), x_4.clone()));
    x_5
}
/// `Lean.Doc.instOrdDescItem`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instOrdDescItem", erased = [0, 1], red_arg(x2, x3), types(x2 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>", x3 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>"))]
pub fn lean_doc_inst_ord_desc_item<A3: lean_obj::Value, A4: lean_obj::Value>(x_3: A3, x_4: A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instorddescitem_ord_boxed_4(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), x_3.clone(), x_4.clone()));
    x_5
}
/// `Lean.Doc.instOrdInline`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instOrdInline", erased = [0], red_arg(x1), types(x1 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>"))]
pub fn lean_doc_inst_ord_inline<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instordinline_ord_boxed_2(lean_obj::Obj::boxed(0),
        x_2.clone()));
    x_3
}
/// `Lean.Doc.instOrdListItem`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instOrdListItem", erased = [0], red_arg(x1), types(x1 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>"))]
pub fn lean_doc_inst_ord_list_item<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instordlistitem_ord_boxed_2(lean_obj::Obj::boxed(0),
        x_2.clone()));
    x_3
}
/// `Lean.Doc.instOrdPart`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instOrdPart", erased = [0, 1, 2], red_arg(x3, x4, x5), types(x3 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>", x4 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>", x5 = "lean_types::init::data::ord::basic::Ord<lean_obj::Obj>"))]
pub fn lean_doc_inst_ord_part<A4: lean_obj::Value, A5: lean_obj::Value, A6: lean_obj::Value>(x_4: A4, x_5: A5,
        x_6: A6) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(x_5);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(x_6);
    let x_7: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instordpart_ord_boxed_6(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0), x_4.clone(), x_5.clone(), x_6.clone()));
    x_7
}
/// `Lean.Doc.instReprBlock`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instReprBlock", erased = [0, 1], red_arg(x2, x3), types(x2 = "lean_types::init::data::repr::Repr<lean_obj::Obj>", x3 = "lean_types::init::data::repr::Repr<lean_obj::Obj>"))]
pub fn lean_doc_inst_repr_block<A3: lean_obj::Value, A4: lean_obj::Value>(x_3: A3, x_4: A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instreprblock_repr_boxed_4(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), x_3.clone(), x_4.clone()));
    x_5
}
/// `Lean.Doc.instReprDescItem`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instReprDescItem", erased = [0, 1], red_arg(x2, x3), types(x2 = "lean_types::init::data::repr::Repr<lean_obj::Obj>", x3 = "lean_types::init::data::repr::Repr<lean_obj::Obj>"))]
pub fn lean_doc_inst_repr_desc_item<A3: lean_obj::Value, A4: lean_obj::Value>(x_3: A3, x_4: A4) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instreprdescitem_repr_boxed_4(lean_obj::Obj::boxed(
        0), lean_obj::Obj::boxed(0), x_3.clone(), x_4.clone()));
    x_5
}
/// `Lean.Doc.instReprInline`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instReprInline", erased = [0], red_arg(x1), types(x1 = "lean_types::init::data::repr::Repr<lean_obj::Obj>"))]
pub fn lean_doc_inst_repr_inline<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instreprinline_repr_boxed_2(lean_obj::Obj::boxed(0),
        x_2.clone()));
    x_3
}
/// `Lean.Doc.instReprListItem`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instReprListItem", erased = [0], red_arg(x1), types(x1 = "lean_types::init::data::repr::Repr<lean_obj::Obj>"))]
pub fn lean_doc_inst_repr_list_item<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instreprlistitem_repr_boxed_2(lean_obj::Obj::boxed(
        0), x_2.clone()));
    x_3
}
/// `Lean.Doc.instReprPart`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Doc.instReprPart", erased = [0, 1, 2], red_arg(x3, x4, x5), types(x3 = "lean_types::init::data::repr::Repr<lean_obj::Obj>", x4 = "lean_types::init::data::repr::Repr<lean_obj::Obj>", x5 = "lean_types::init::data::repr::Repr<lean_obj::Obj>"))]
pub fn lean_doc_inst_repr_part<A4: lean_obj::Value, A5: lean_obj::Value, A6: lean_obj::Value>(x_4: A4, x_5: A5,
        x_6: A6) -> lean_obj::Obj {
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(x_4);
    let x_5: lean_obj::Obj = lean_obj::Value::into_obj(x_5);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(x_6);
    let x_7: lean_obj::Obj = lean_obj::Value::into_obj(pap_l_lean_doc_instreprpart_repr_boxed_6(lean_obj::Obj::boxed(0),
        lean_obj::Obj::boxed(0), lean_obj::Obj::boxed(0), x_4.clone(), x_5.clone(), x_6.clone()));
    x_7
}
}
lean_obj::import! {
    pap fn pap_l_lean_doc_instbeqblock_beq_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instBEqBlock_beq___boxed" / 6;
    pap fn pap_l_lean_doc_instbeqdescitem_beq_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instBEqDescItem_beq___boxed" / 6;
    pap fn pap_l_lean_doc_instbeqinline_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instBEqInline_beq___boxed" / 4;
    pap fn pap_l_lean_doc_instbeqlistitem_beq_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instBEqListItem_beq___boxed" / 4;
    pap fn pap_l_lean_doc_instbeqpart_beq_boxed_6(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj, a4: lean_obj::Obj,
        a5: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instBEqPart_beq___boxed" / 8;
    pap fn pap_l_lean_doc_instordblock_ord_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instOrdBlock_ord___boxed" / 6;
    pap fn pap_l_lean_doc_instorddescitem_ord_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instOrdDescItem_ord___boxed" / 6;
    pap fn pap_l_lean_doc_instordinline_ord_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instOrdInline_ord___boxed" / 4;
    pap fn pap_l_lean_doc_instordlistitem_ord_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instOrdListItem_ord___boxed" / 4;
    pap fn pap_l_lean_doc_instordpart_ord_boxed_6(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj, a4: lean_obj::Obj,
        a5: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instOrdPart_ord___boxed" / 8;
    pap fn pap_l_lean_doc_instreprblock_repr_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instReprBlock_repr___boxed" / 6;
    pap fn pap_l_lean_doc_instreprdescitem_repr_boxed_4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instReprDescItem_repr___boxed" / 6;
    pap fn pap_l_lean_doc_instreprinline_repr_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instReprInline_repr___boxed" / 4;
    pap fn pap_l_lean_doc_instreprlistitem_repr_boxed_2(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instReprListItem_repr___boxed" / 4;
    pap fn pap_l_lean_doc_instreprpart_repr_boxed_6(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj,
        a3: lean_obj::Obj, a4: lean_obj::Obj,
        a5: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_instReprPart_repr___boxed" / 8;
}
lean_types::lean_items! {
/// `Lean.Doc.instInhabitedBlock.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDBLOCK_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDBLOCK_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Doc.instInhabitedBlock.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDBLOCK_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Doc.instInhabitedBlock.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDBLOCK_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDBLOCK_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Doc.instInhabitedDescItem.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDDESCITEM_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDDESCITEM_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Doc.instInhabitedDescItem.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDDESCITEM_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDLISTITEM_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone(), x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Doc.instInhabitedInline.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDINLINE_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDINLINE_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Doc.instInhabitedInline.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDINLINE_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(""));
    x_1
});
/// `Lean.Doc.instInhabitedInline.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDINLINE_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDINLINE_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.Doc.instInhabitedListItem.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDLISTITEM_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDLISTITEM_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Doc.instInhabitedListItem.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDLISTITEM_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Doc.instInhabitedPart.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDPART_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDPART_DEFAULT___REDARG___CLOSED__0.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Doc.instInhabitedPart.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_DOC_INSTINHABITEDPART_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDINLINE_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_3: lean_obj::Obj = K_L_LEAN_DOC_INSTINHABITEDBLOCK_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone(), x_2.clone(), x_1.clone(), x_3.clone(), x_3.clone()],
        0).finish();
    x_4
});
}

lean_types::lean_items! {
/// `Lean.Elab.Term.instInhabitedMatchAltView`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Lean.Elab.Term.instInhabitedMatchAltView",
    boxed,
    red_arg(void),
    red_arg_boxed,
    types(x0 = "&lean_types::List<lean_types::init::prelude::Name>")
)]
pub fn lean_elab_term_inst_inhabited_match_alt_view<A1: lean_obj::Value>(_x_1: &A1) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = K_L_LEAN_ELAB_TERM_INSTINHABITEDMATCHALTVIEW_DEFAULT___CLOSED__0.get().clone();
    x_2
}
}
lean_types::lean_items! {
/// `Lean.Elab.Term.instInhabitedMatchAltView.default._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ELAB_TERM_INSTINHABITEDMATCHALTVIEW_DEFAULT___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = { let i1_2: lean_obj::Obj = K_L_LEAN_ELAB_TERM_INSTINHABITEDMATCHALTVIEW_DEFAULT___REDARG___CLOSED__1.get().clone();
        i1_2 };
    x_1
});
/// `Lean.Elab.Term.instInhabitedMatchAltView.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_ELAB_TERM_INSTINHABITEDMATCHALTVIEW_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let _x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LArray::<lean_obj::Obj>::new());
    x_2
});
/// `Lean.Elab.Term.instInhabitedMatchAltView.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_ELAB_TERM_INSTINHABITEDMATCHALTVIEW_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_ELAB_TERM_INSTINHABITEDMATCHALTVIEW_DEFAULT___REDARG___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone(), x_1.clone(), x_2.clone(), x_2.clone()],
        0).finish();
    x_3
});
}

lean_types::lean_items! {
/// `Lean.Meta.CoeFnType.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.CoeFnType.ofNat", boxed, ret_repr = u8, types(x0 = "&lean_obj::Nat"))]
pub fn lean_meta_coe_fn_type_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: u8 = 2u8; x_6 } 1 => { let x_7: u8 = 1u8; x_7 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_8: u8 = 0u8; x_8 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.Meta.instDecidableEqCoeFnType`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.instDecidableEqCoeFnType", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::meta::coe_attr::CoeFnType", x1 = "lean_types::lean::meta::coe_attr::CoeFnType"))]
pub fn lean_meta_inst_decidable_eq_coe_fn_type<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(x_1: A1,
        x_2: A2) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(x_2 as usize);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
    (x_7) != 0
}
}

lean_types::lean_items! {
/// `Lean.Meta.Grind.AC.instHashableExpr_lean.hash`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.instHashableExpr_lean.hash", boxed)]
pub fn lean_meta_grind_ac_inst_hashable_expr_lean_hash(x: &lean_types::init::grind::ac::Expr) -> u64 {
    Hashable::hash(x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.Grind.AC.instHashableExpr_lean.hash`.
    pap fn lean_meta_grind_ac_inst_hashable_expr_lean_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_AC_instHashableExpr__lean_hash___boxed" / 1;
}
/// `Lean.Meta.Grind.AC.instHashableExpr_lean`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.AC.instHashableExpr_lean",
    module = "Lean.Meta.Tactic.Grind.AC.Types"
)]
pub fn lean_meta_grind_ac_inst_hashable_expr_lean() -> lean_types::init::prelude::Hashable<lean_types::init::grind::ac::Expr> {
    <lean_types::init::prelude::Hashable<lean_types::init::grind::ac::Expr> as lean_types::init::prelude::HashableApi<lean_types::init::grind::ac::Expr>>::mk(
        lean_obj::Value::into_obj(lean_meta_grind_ac_inst_hashable_expr_lean_closure()))
}
/// `Lean.Meta.Grind.AC.instHashableSeq_lean.hash`.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.instHashableSeq_lean.hash", boxed)]
pub fn lean_meta_grind_ac_inst_hashable_seq_lean_hash(x: &lean_types::init::grind::ac::Seq) -> u64 {
    Hashable::hash(x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.Grind.AC.instHashableSeq_lean.hash`.
    pap fn lean_meta_grind_ac_inst_hashable_seq_lean_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_AC_instHashableSeq__lean_hash___boxed" / 1;
}
/// `Lean.Meta.Grind.AC.instHashableSeq_lean`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.AC.instHashableSeq_lean",
    module = "Lean.Meta.Tactic.Grind.AC.Types"
)]
pub fn lean_meta_grind_ac_inst_hashable_seq_lean() -> lean_types::init::prelude::Hashable<lean_types::init::grind::ac::Seq> {
    <lean_types::init::prelude::Hashable<lean_types::init::grind::ac::Seq> as lean_types::init::prelude::HashableApi<lean_types::init::grind::ac::Seq>>::mk(
        lean_obj::Value::into_obj(lean_meta_grind_ac_inst_hashable_seq_lean_closure()))
}
}

lean_types::lean_items! {
/// `Lean.Meta.Grind.Arith.Cutsat.instHashablePoly_lean.hash`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.instHashablePoly_lean.hash", boxed)]
pub fn lean_meta_grind_arith_cutsat_inst_hashable_poly_lean_hash(x: &lean_types::init::data::int::linear::Poly) -> u64 {
    Hashable::hash(x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.Grind.Arith.Cutsat.instHashablePoly_lean.hash`.
    pap fn lean_meta_grind_arith_cutsat_inst_hashable_poly_lean_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash___boxed" / 1;
}
/// `Lean.Meta.Grind.Arith.Cutsat.instHashablePoly_lean`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Cutsat.instHashablePoly_lean",
    module = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Types"
)]
pub fn lean_meta_grind_arith_cutsat_inst_hashable_poly_lean() -> lean_types::init::prelude::Hashable<lean_types::init::data::int::linear::Poly> {
    <lean_types::init::prelude::Hashable<lean_types::init::data::int::linear::Poly> as lean_types::init::prelude::HashableApi<lean_types::init::data::int::linear::Poly>>::mk(
        lean_obj::Value::into_obj(lean_meta_grind_arith_cutsat_inst_hashable_poly_lean_closure()))
}
}

lean_types::lean_items! {
/// `Lean.Meta.Grind.Arith.Linear.instHashableExpr_lean.hash`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.instHashableExpr_lean.hash", boxed)]
pub fn lean_meta_grind_arith_linear_inst_hashable_expr_lean_hash(
        x: &lean_types::init::grind::ordered::linarith::Expr) -> u64 {
    Hashable::hash(x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.Grind.Arith.Linear.instHashableExpr_lean.hash`.
    pap fn lean_meta_grind_arith_linear_inst_hashable_expr_lean_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_instHashableExpr__lean_hash___boxed" / 1;
}
/// `Lean.Meta.Grind.Arith.Linear.instHashableExpr_lean`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instHashableExpr_lean",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.Types"
)]
pub fn lean_meta_grind_arith_linear_inst_hashable_expr_lean() -> lean_types::init::prelude::Hashable<lean_types::init::grind::ordered::linarith::Expr> {
    <lean_types::init::prelude::Hashable<lean_types::init::grind::ordered::linarith::Expr> as lean_types::init::prelude::HashableApi<lean_types::init::grind::ordered::linarith::Expr>>::mk(
        lean_obj::Value::into_obj(lean_meta_grind_arith_linear_inst_hashable_expr_lean_closure()))
}
/// `Lean.Meta.Grind.Arith.Linear.instHashablePoly_lean.hash`.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Linear.instHashablePoly_lean.hash", boxed)]
pub fn lean_meta_grind_arith_linear_inst_hashable_poly_lean_hash(
        x: &lean_types::init::grind::ordered::linarith::Poly) -> u64 {
    Hashable::hash(x)
}
lean_obj::import! {
    /// The closure compiled code builds over `Lean.Meta.Grind.Arith.Linear.instHashablePoly_lean.hash`.
    pap fn lean_meta_grind_arith_linear_inst_hashable_poly_lean_closure() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_Arith_Linear_instHashablePoly__lean_hash___boxed" / 1;
}
/// `Lean.Meta.Grind.Arith.Linear.instHashablePoly_lean`: the closure over its one method.
#[lean_obj::lean_export(
    "Lean.Meta.Grind.Arith.Linear.instHashablePoly_lean",
    module = "Lean.Meta.Tactic.Grind.Arith.Linear.Types"
)]
pub fn lean_meta_grind_arith_linear_inst_hashable_poly_lean() -> lean_types::init::prelude::Hashable<lean_types::init::grind::ordered::linarith::Poly> {
    <lean_types::init::prelude::Hashable<lean_types::init::grind::ordered::linarith::Poly> as lean_types::init::prelude::HashableApi<lean_types::init::grind::ordered::linarith::Poly>>::mk(
        lean_obj::Value::into_obj(lean_meta_grind_arith_linear_inst_hashable_poly_lean_closure()))
}
}

lean_types::lean_items! {
/// `Lean.Meta.Grind.Order.instInhabitedCnstr`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Grind.Order.instInhabitedCnstr", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_meta_grind_order_inst_inhabited_cnstr<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),); let i1_2: u8 = 0u8;
        let i1_3: lean_obj::Obj = K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__3.get().clone();
        let i1_5: lean_obj::Obj = lean_obj::Obj::boxed(0); let mut i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [i1_1.clone(), i1_1.clone(), i1_3.clone(), i1_4.clone(), i1_5.clone()], 1).finish(); i1_6.make_mut().expect(
        "a new constructor").set_u8(0, i1_2); i1_6 };
    x_3
}
/// `Lean.Meta.Grind.Order.instInhabitedCnstr.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.Grind.Order.instInhabitedCnstr.default", erased = [0], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_meta_grind_order_inst_inhabited_cnstr_default<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_2.clone(),); let i1_2: u8 = 0u8;
        let i1_3: lean_obj::Obj = K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__0.get().clone();
        let i1_4: lean_obj::Obj = K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__3.get().clone();
        let i1_5: lean_obj::Obj = lean_obj::Obj::boxed(0); let mut i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(0,
        [i1_1.clone(), i1_1.clone(), i1_3.clone(), i1_4.clone(), i1_5.clone()], 1).finish(); i1_6.make_mut().expect(
        "a new constructor").set_u8(0, i1_2); i1_6 };
    x_3
}
}
lean_obj::import! {
    fn call_l_lean_expr_const_override(a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Expr_const___override";
    fn call_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
}
lean_types::lean_items! {
/// `Lean.Meta.Grind.Order.instInhabitedCnstr.default._redArg._closed_0`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Lean.Meta.Grind.Order.instInhabitedCnstr.default._redArg._closed_1`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("_inhabitedExprDummy"));
    x_1
});
/// `Lean.Meta.Grind.Order.instInhabitedCnstr.default._redArg._closed_2`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__1.get().clone();
    let x_2: lean_obj::Obj = call_l_lean_name_mkstr1(x_1.clone());
    x_2
});
/// `Lean.Meta.Grind.Order.instInhabitedCnstr.default._redArg._closed_3`, a closed term the lambdas read, built once.
static K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_2: lean_obj::Obj = K_L_LEAN_META_GRIND_ORDER_INSTINHABITEDCNSTR_DEFAULT___REDARG___CLOSED__2.get().clone();
    let x_3: lean_obj::Obj = call_l_lean_expr_const_override(x_2.clone(), x_1.clone());
    x_3
});
}

lean_types::lean_items! {
/// `Lean.Meta.LibrarySearch.DeclMod.ofNat`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.LibrarySearch.DeclMod.ofNat", boxed, ret_repr = u8, types(x0 = "&lean_obj::Nat"))]
pub fn lean_meta_library_search_decl_mod_of_nat<A1: lean_obj::Value>(x_1: &A1) -> u8 {
    let x_1: &lean_obj::Obj = lean_obj::Value::as_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_3: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_2)));
    match x_3 as usize { 0 => { let x_4: lean_obj::Obj = lean_obj::Obj::boxed(1); let x_5: u8 = u8::from(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)) <= <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_4)));
        match x_5 as usize { 0 => { let x_6: u8 = 2u8; x_6 } 1 => { let x_7: u8 = 1u8; x_7 } _ => unreachable!(
        "a constructor the case lists") } } 1 => { let x_8: u8 = 0u8; x_8 } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Lean.Meta.LibrarySearch.instDecidableEqDeclMod`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Meta.LibrarySearch.instDecidableEqDeclMod", boxed, repr(x0 = u8, x1 = u8), types(x0 = "lean_types::lean::meta::tactic::library_search::DeclMod", x1 = "lean_types::lean::meta::tactic::library_search::DeclMod"))]
pub fn lean_meta_library_search_inst_decidable_eq_decl_mod<A1: lean_types::BoxedScalar, A2: lean_types::BoxedScalar>(
        x_1: A1, x_2: A2) -> bool {
    let x_1: u8 = lean_types::BoxedScalar::to_bits(x_1) as u8;
    let x_2: u8 = lean_types::BoxedScalar::to_bits(x_2) as u8;
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(x_1 as usize);
    let x_4: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_5: lean_obj::Obj = lean_obj::Obj::boxed(x_2 as usize);
    let x_6: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        { let o: &lean_obj::Obj = std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_5); o.unbox().unwrap_or_else(
        || usize::from(o.tag().expect("an object"))) } as u64));
    let x_7: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_4)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_6)));
    (x_7) != 0
}
}

lean_types::lean_items! {
/// `Lean.instReprImport.repr._redArg`: a derived instance of a parametric type (its IR, straight-line).
/// `Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0",
    types(x0 = "lean_obj::Obj")
)]
pub fn array_repr_at_array_repr_at_lean_inst_repr_import_artifacts_repr_spec_0_spec_0<A1: lean_obj::Value>(
        x_1: A1) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).len() as u64));
    let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
    let x_4: u8 = u8::from(<lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_2)) == <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_3)));
    match x_4 as usize { 0 => { let x_5: lean_obj::Obj = lean_obj::Value::into_obj(
        <lean_types::List<lean_obj::Obj> as lean_types::ListApi<lean_obj::Obj>>::from_vec(
        <lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).iter().cloned().collect()));
        let x_6: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__1.get().clone();
        let x_7: lean_obj::Obj = call_l_std_format_joinsep_at_00array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0_spec_1(
        x_5.clone(), x_6.clone());
        let x_8: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__4.get().clone();
        let x_9: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__5.get().clone();
        let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_9.clone(), x_7.clone()], 0).finish();
        let x_11: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__6.get().clone();
        let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_10.clone(), x_11.clone()], 0).finish();
        let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(4, [x_8.clone(), x_12.clone()], 0).finish();
        let x_14: lean_obj::Obj = call_l_std_format_fill(x_13.clone());
        x_14 } 1 => { let x_15: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__8.get().clone();
        x_15 } _ => unreachable!("a constructor the case lists") }
}
/// `List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_1.spec_3`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_1.spec_3",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_std_format_join_sep_at_array_repr_at_lean_inst_repr_import_artifacts_repr_spec_0_spec_1_spec_3<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = call_l_array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0(
        x_4.clone()); let x_10: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_9.clone()], 0).finish();
        let x_11: lean_obj::Obj = call_l_list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_1_spec_3(
        x_1.clone(), x_10.clone(), x_5.clone()); x_11 }; match x_7 as usize { 0 => { x_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); x_6.make_mut().expect("a constructor").set(1, x_1.clone());
        x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_12.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_13: u8 = u8::from(
        !x_3.is_exclusive()); match x_13 as usize { 0 => {  jp_1(x_3.clone(), x_13) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_13) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `Std.Format.joinSep._at_.Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0.spec_1`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "Std.Format.joinSep._at_.Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0.spec_1",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj")
)]
pub fn std_format_join_sep_at_array_repr_at_array_repr_at_lean_inst_repr_import_artifacts_repr_spec_0_spec_0_spec_1<A1: lean_obj::Value,
        A2: lean_obj::Value>(x_1: A1, x_2: A2) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    match x_1.unbox().unwrap_or_else(|| usize::from(x_1.tag().expect(
        "an object"))) { 0 => { let x_3: lean_obj::Obj = lean_obj::Obj::boxed(0);
        x_3 } 1 => { let x_4: lean_obj::Obj = x_1.ctor().expect("a constructor").field(1).clone();
        match x_4.unbox().unwrap_or_else(|| usize::from(x_4.tag().expect(
        "an object"))) { 0 => { let x_5: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_6: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_5.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_3: lean_obj::Obj = K_L_STD_FORMAT_JOINSEP___AT___00ARRAY_REPR___AT___00ARRAY_REPR___AT___00LEAN_INSTREPRIMPORTARTIFACTS_REPR_SPEC__0_SPEC__0_SPEC__1___LAM__0___CLOSED__1.get().clone();
        let i1_4: lean_obj::Obj = call_l_string_quote(i1_1.clone()); let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [i1_4.clone()], 0).finish(); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: lean_obj::Obj = call_l_repr_addappparen(i1_6.clone(), &i1_2); i1_7 };
        x_6 } _ => { let x_7: lean_obj::Obj = x_1.ctor().expect("a constructor").field(0).clone();
        let x_8: lean_obj::Obj = { let (i1_1,): (lean_obj::Obj,) = (x_7.clone(),);
        let i1_2: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let i1_3: lean_obj::Obj = K_L_STD_FORMAT_JOINSEP___AT___00ARRAY_REPR___AT___00ARRAY_REPR___AT___00LEAN_INSTREPRIMPORTARTIFACTS_REPR_SPEC__0_SPEC__0_SPEC__1___LAM__0___CLOSED__1.get().clone();
        let i1_4: lean_obj::Obj = call_l_string_quote(i1_1.clone()); let i1_5: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [i1_4.clone()], 0).finish(); let i1_6: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [i1_3.clone(), i1_5.clone()],
        0).finish(); let i1_7: lean_obj::Obj = call_l_repr_addappparen(i1_6.clone(), &i1_2); i1_7 };
        let x_9: lean_obj::Obj = call_l_list_foldl_at_00std_format_joinsep_at_00array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0_spec_1_spec_2(
        x_2.clone(), x_8.clone(), x_4.clone()); x_9 } } } _ => unreachable!("a constructor the case lists") }
}
/// `List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0.spec_1.spec_2`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0.spec_1.spec_2",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_std_format_join_sep_at_array_repr_at_array_repr_at_lean_inst_repr_import_artifacts_repr_spec_0_spec_0_spec_1_spec_2<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_10: lean_obj::Obj = K_L_STD_FORMAT_JOINSEP___AT___00ARRAY_REPR___AT___00ARRAY_REPR___AT___00LEAN_INSTREPRIMPORTARTIFACTS_REPR_SPEC__0_SPEC__0_SPEC__1___LAM__0___CLOSED__1.get().clone();
        let x_11: lean_obj::Obj = call_l_string_quote(x_4.clone()); let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [x_11.clone()], 0).finish(); let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_10.clone(), x_12.clone()],
        0).finish(); let x_14: lean_obj::Obj = call_l_repr_addappparen(x_13.clone(), &x_9);
        let x_15: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_14.clone()], 0).finish();
        let x_16: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0_spec_1_spec_2_spec_4(
        x_1.clone(), x_15.clone(), x_5.clone()); x_16 }; match x_7 as usize { 0 => { x_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); x_6.make_mut().expect("a constructor").set(1, x_1.clone());
        x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_17: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_17.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_18: u8 = u8::from(
        !x_3.is_exclusive()); match x_18 as usize { 0 => {  jp_1(x_3.clone(), x_18) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_18) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
/// `List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0.spec_1.spec_2.spec_4`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export(
    "List.foldl._at_.List.foldl._at_.Std.Format.joinSep._at_.Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0.spec_1.spec_2.spec_4",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn list_foldl_at_list_foldl_at_std_format_join_sep_at_array_repr_at_array_repr_at_lean_inst_repr_import_artifacts_repr_spec_0_spec_0_spec_1_spec_2_spec_4<A1: lean_obj::Value,
        A2: lean_obj::Value, A3: lean_obj::Value>(x_1: A1, x_2: A2, x_3: A3) -> lean_obj::Obj {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(x_1);
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    match x_3.unbox().unwrap_or_else(|| usize::from(x_3.tag().expect(
        "an object"))) { 0 => {  x_2 } 1 => { let x_4: lean_obj::Obj = x_3.ctor().expect("a constructor").field(
        0).clone(); let x_5: lean_obj::Obj = x_3.ctor().expect("a constructor").field(1).clone();
        let jp_1 = |mut x_6: lean_obj::Obj,
        x_7: u8| { let jp_2 = |x_8: lean_obj::Obj| { let x_9: lean_obj::Obj = lean_obj::Obj::boxed(0);
        let x_10: lean_obj::Obj = K_L_STD_FORMAT_JOINSEP___AT___00ARRAY_REPR___AT___00ARRAY_REPR___AT___00LEAN_INSTREPRIMPORTARTIFACTS_REPR_SPEC__0_SPEC__0_SPEC__1___LAM__0___CLOSED__1.get().clone();
        let x_11: lean_obj::Obj = call_l_string_quote(x_4.clone()); let x_12: lean_obj::Obj = lean_obj::Obj::new_ctor(3,
        [x_11.clone()], 0).finish(); let x_13: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_10.clone(), x_12.clone()],
        0).finish(); let x_14: lean_obj::Obj = call_l_repr_addappparen(x_13.clone(), &x_9);
        let x_15: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_8.clone(), x_14.clone()], 0).finish();
        let x_16: lean_obj::Obj = call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0_spec_1_spec_2_spec_4(
        x_1.clone(), x_15.clone(), x_5.clone()); x_16 }; match x_7 as usize { 0 => { x_6.make_mut().expect(
        "a constructor").set_tag(5, 2, 0); x_6.make_mut().expect("a constructor").set(1, x_1.clone());
        x_6.make_mut().expect("a constructor").set(0, x_2.clone()); jp_2(
        x_6.clone()) } 1 => { let x_17: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()],
        0).finish(); jp_2(x_17.clone()) } _ => unreachable!("a constructor the case lists") } }; let x_18: u8 = u8::from(
        !x_3.is_exclusive()); match x_18 as usize { 0 => {  jp_1(x_3.clone(), x_18) } 1 => {  jp_1(lean_obj::Obj::boxed(
        0), x_18) } _ => unreachable!("a constructor the case lists") } } _ => unreachable!(
        "a constructor the case lists") }
}
}
lean_obj::import! {
    fn call_l_array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0(
        a0: lean_obj::Obj) -> lean_obj::Obj = "l_Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0";
    fn call_l_list_foldl_at_00list_foldl_at_00std_format_joinsep_at_00array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0_spec_1_spec_2_spec_4(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1_spec__2_spec__4";
    fn call_l_list_foldl_at_00std_format_joinsep_at_00array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0_spec_1_spec_2(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1_spec__2";
    fn call_l_list_foldl_at_00std_format_joinsep_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_1_spec_3(
        a0: lean_obj::Obj, a1: lean_obj::Obj,
        a2: lean_obj::Obj) -> lean_obj::Obj = "l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__1_spec__3";
    fn call_l_repr_addappparen(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Repr_addAppParen";
    fn call_l_std_format_fill(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Format_fill";
    fn call_l_std_format_joinsep_at_00array_repr_at_00array_repr_at_00lean_instreprimportartifacts_repr_spec_0_spec_0_spec_1(
        a0: lean_obj::Obj,
        a1: lean_obj::Obj) -> lean_obj::Obj = "l_Std_Format_joinSep___at___00Array_repr___at___00Array_repr___at___00Lean_instReprImportArtifacts_repr_spec__0_spec__0_spec__1";
    fn call_l_string_quote(a0: lean_obj::Obj) -> lean_obj::Obj = "l_String_quote";
}
lean_types::lean_items! {
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_0`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("#["));
    x_1
});
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_1`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Obj::boxed(1);
    let x_2: lean_obj::Obj = K_L_LEAN_INSTREPRIMPORT_REPR___REDARG___CLOSED__9.get().clone();
    let x_3: lean_obj::Obj = lean_obj::Obj::new_ctor(5, [x_2.clone(), x_1.clone()], 0).finish();
    x_3
});
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_2`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__2: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("]"));
    x_1
});
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_3`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__3: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(
        <lean_obj::LString as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(
        &x_1)).as_str().chars().count() as u64));
    x_2
});
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_4`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__4: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__3.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::lean_h::nat_to_int(
        <lean_obj::Nat as lean_obj::Value>::cast_ref(std::borrow::Borrow::<lean_obj::Obj>::borrow(&x_1))));
    x_2
});
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_5`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__5: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_6`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__6: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__2.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_7`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__7: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("#[]"));
    x_1
});
/// `Array.repr._at_.Lean.instReprModuleHeader.repr.spec_0._closed_8`, a closed term the lambdas read, built once.
static K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_ARRAY_REPR___AT___00LEAN_INSTREPRMODULEHEADER_REPR_SPEC__0___CLOSED__7.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Lean.instReprImport.repr._redArg._closed_8`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTREPRIMPORT_REPR___REDARG___CLOSED__8: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new(","));
    x_1
});
/// `Lean.instReprImport.repr._redArg._closed_9`, a closed term the lambdas read, built once.
static K_L_LEAN_INSTREPRIMPORT_REPR___REDARG___CLOSED__9: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_LEAN_INSTREPRIMPORT_REPR___REDARG___CLOSED__8.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
/// `Std.Format.joinSep._at_.Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0.spec_1._lam_0._closed_0`, a closed term the lambdas read, built once.
static K_L_STD_FORMAT_JOINSEP___AT___00ARRAY_REPR___AT___00ARRAY_REPR___AT___00LEAN_INSTREPRIMPORTARTIFACTS_REPR_SPEC__0_SPEC__0_SPEC__1___LAM__0___CLOSED__0: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = lean_obj::Value::into_obj(lean_obj::LString::new("FilePath.mk "));
    x_1
});
/// `Std.Format.joinSep._at_.Array.repr._at_.Array.repr._at_.Lean.instReprImportArtifacts.repr.spec_0.spec_0.spec_1._lam_0._closed_1`, a closed term the lambdas read, built once.
static K_L_STD_FORMAT_JOINSEP___AT___00ARRAY_REPR___AT___00ARRAY_REPR___AT___00LEAN_INSTREPRIMPORTARTIFACTS_REPR_SPEC__0_SPEC__0_SPEC__1___LAM__0___CLOSED__1: lean_obj::LeanLazy<lean_obj::Obj> = lean_obj::LeanLazy::new(
        || {
    let x_1: lean_obj::Obj = K_L_STD_FORMAT_JOINSEP___AT___00ARRAY_REPR___AT___00ARRAY_REPR___AT___00LEAN_INSTREPRIMPORTARTIFACTS_REPR_SPEC__0_SPEC__0_SPEC__1___LAM__0___CLOSED__0.get().clone();
    let x_2: lean_obj::Obj = lean_obj::Obj::new_ctor(3, [x_1.clone()], 0).finish();
    x_2
});
}

lean_types::lean_items! {
/// `Lean.Firefox.instInhabitedMilliseconds.default`: a scalar constant.
#[lean_obj::lean_export(
    "Lean.Firefox.instInhabitedMilliseconds.default",
    module = "Lean.Util.Profiler"
)]
pub fn lean_firefox_inst_inhabited_milliseconds_default() -> f64 {
    0f64
}
/// `Lean.Firefox.instInhabitedMilliseconds`: its default (a one-field class is its field), a scalar constant.
#[lean_obj::lean_export("Lean.Firefox.instInhabitedMilliseconds", module = "Lean.Util.Profiler")]
pub fn lean_firefox_inst_inhabited_milliseconds() -> f64 {
    lean_firefox_inst_inhabited_milliseconds_default()
}
}

lean_types::lean_items! {
/// `Lean.Widget.instInhabitedStrictOrLazy`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Widget.instInhabitedStrictOrLazy", erased = [0, 2], red_arg(x1), types(x1 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_widget_inst_inhabited_strict_or_lazy<A2: lean_obj::Value>(x_2: A2) -> lean_obj::Obj {
    let x_2: lean_obj::Obj = lean_obj::Value::into_obj(x_2);
    let x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_2.clone()], 0).finish();
    x_4
}
/// `Lean.Widget.instInhabitedStrictOrLazy.default`: a derived instance of a parametric type (its IR, straight-line).
#[lean_obj::lean_export("Lean.Widget.instInhabitedStrictOrLazy.default", erased = [0, 1], red_arg(x2), types(x2 = "lean_types::init::prelude::Inhabited<lean_obj::Obj>"))]
pub fn lean_widget_inst_inhabited_strict_or_lazy_default<A3: lean_obj::Value>(x_3: A3) -> lean_obj::Obj {
    let x_3: lean_obj::Obj = lean_obj::Value::into_obj(x_3);
    let x_4: lean_obj::Obj = lean_obj::Obj::new_ctor(0, [x_3.clone()], 0).finish();
    x_4
}
}
