//! The RPC runtime of lean-derive's derived `RpcEncodable` instances (spec 002 FR17):
//! `lean_types::derive_rpc::RpcRt` over this crate's ports of Lean.Server.Rpc.Basic (`rpcStoreRef`,
//! `rpcGetRef`, the wire format's reference field), with slean-data's JSON runtime for the JSON
//! operations, so a derived `enc`/`dec` stores and reads references as Lean's does.

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::derive::JsonRt;
use lean_types::derive_rpc::{RpcRefType, RpcRt};
use lean_types::init::prelude::{Except, ExceptView, Name};
type TypeNameT = lean_types::init::dynamic::TypeName<Obj>;
use crate::data::derive_rt::Rt as J;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::server::rpc::basic::{RpcObjectStore, WithRpcRef};
use lean_types::{Prod, ProdApi};

lean_obj::global! {
    pub static TYPE_NAME_MESSAGE_DATA: Obj = "l_Lean_instTypeNameMessageData";
    pub static TYPE_NAME_INFO_WITH_CTX: Obj = "l_Lean_Widget_instImpl_00___x40_Lean_Widget_Basic_2038268869____hygCtx___hyg_3_";
    pub static TYPE_NAME_CONTEXT_INFO: Obj = "l_Lean_Widget_instImpl_00___x40_Lean_Widget_Basic_2318528980____hygCtx___hyg_3_";
    pub static TYPE_NAME_TERM_INFO: Obj = "l_Lean_Widget_instImpl_00___x40_Lean_Widget_Basic_173954553____hygCtx___hyg_3_";
    pub static TYPE_NAME_LAZY_TRACE_CHILDREN: Obj = "l_Lean_Widget_instImpl_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_14_";
}

/// slean-server's RPC operations (and slean-data's JSON ones), for derived instances.
pub struct Rt;

impl JsonRt for Rt {
    fn mk_obj(pairs: Vec<(LString, Json)>) -> Json {
        J::mk_obj(pairs)
    }
    fn get_obj_val_d(j: &Json, k: &str) -> Json {
        J::get_obj_val_d(j, k)
    }
    fn get_tag_q(j: &Json) -> Option<LString> {
        J::get_tag_q(j)
    }
    fn parse_ctor_fields(
        j: &Json,
        tag: &str,
        n_fields: usize,
        field_names: Option<&[&str]>,
    ) -> Result<Vec<Json>, LString> {
        J::parse_ctor_fields(j, tag, n_fields, field_names)
    }
    fn to_string(j: &Json) -> String {
        J::to_string(j)
    }
    fn name_to_string(n: &Name) -> LString {
        J::name_to_string(n)
    }
    fn name_from_json(j: &Json) -> Result<Name, LString> {
        J::name_from_json(j)
    }
    fn u64_from_json(j: &Json) -> Result<u64, LString> {
        J::u64_from_json(j)
    }
    fn usize_from_json(j: &Json) -> Result<usize, LString> {
        J::usize_from_json(j)
    }
    fn str_map_of_pairs(pairs: Vec<(LString, Obj)>) -> Obj {
        J::str_map_of_pairs(pairs)
    }
    fn set_obj_val(j: Json, k: &str, v: Json) -> Json {
        J::set_obj_val(j, k, v)
    }
    fn string_to_name(s: &LString) -> Name {
        J::string_to_name(s)
    }
    fn name_map_of_pairs(pairs: Vec<(Name, Obj)>) -> Obj {
        J::name_map_of_pairs(pairs)
    }
    fn date_time_to_iso8601(t: Obj) -> LString {
        J::date_time_to_iso8601(t)
    }
    fn date_time_of_iso8601(s: LString) -> Result<Obj, LString> {
        J::date_time_of_iso8601(s)
    }
    fn module_refs_to_json(m: &Obj) -> Json {
        J::module_refs_to_json(m)
    }
    fn module_refs_from_json(j: &Json) -> Result<Obj, LString> {
        J::module_refs_from_json(j)
    }
    fn decls_to_json(m: &Obj) -> Json {
        J::decls_to_json(m)
    }
    fn decls_from_json(j: &Json) -> Result<Obj, LString> {
        J::decls_from_json(j)
    }
    fn json_rpc_message_to_json(m: Obj) -> Json {
        J::json_rpc_message_to_json(m)
    }
    fn json_rpc_message_from_json(j: &Json) -> Result<Obj, LString> {
        J::json_rpc_message_from_json(j)
    }
}

impl RpcRt for Rt {
    fn type_name(t: RpcRefType) -> Obj {
        match t {
            RpcRefType::MessageData => TYPE_NAME_MESSAGE_DATA.get().clone(),
            RpcRefType::InfoWithCtx => TYPE_NAME_INFO_WITH_CTX.get().clone(),
            RpcRefType::ContextInfo => TYPE_NAME_CONTEXT_INFO.get().clone(),
            RpcRefType::TermInfo => TYPE_NAME_TERM_INFO.get().clone(),
            RpcRefType::LazyTraceChildren => TYPE_NAME_LAZY_TRACE_CHILDREN.get().clone(),
        }
    }
    fn with_rpc_ref_encode(type_name: Obj, r: &Obj, st: &mut RpcObjectStore) -> Json {
        let p = Prod::<Json, RpcObjectStore>::from_obj(
            crate::server::server::rpc::basic::inst_rpc_encodable_with_rpc_ref_of_type_name_rpc_encode(
                TypeNameT::from_obj(type_name),
                WithRpcRef::<Obj>::cast_ref(r),
                st.clone(),
            ),
        );
        let (j, s) = p.view();
        *st = s.clone();
        j.clone()
    }
    fn with_rpc_ref_decode(type_name: Obj, j: &Json, st: &RpcObjectStore) -> Result<Obj, LString> {
        let r = Except::<LString, Obj>::from_obj(
            crate::server::server::rpc::basic::inst_rpc_encodable_with_rpc_ref_of_type_name_rpc_decode(
                TypeNameT::from_obj(type_name),
                j.clone(),
                st,
            ),
        );
        match r.view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    fn run_state(x: &Obj, st: &mut RpcObjectStore) -> Json {
        let p = Prod::<Json, RpcObjectStore>::from_obj(
            Closure::cast_ref(x).apply1(st.clone().into_obj()),
        );
        let (j, s) = p.view();
        *st = s.clone();
        j.clone()
    }
    fn pos_to_string(p: &lean_obj::Nat) -> LString {
        crate::data::vocab::sub_expr::to_string(p)
    }
    fn pos_from_string(s: &LString) -> Result<lean_obj::Nat, LString> {
        let r = crate::data::vocab::sub_expr::from_string_q(s.clone());
        match Except::<LString, lean_obj::Nat>::from_obj(r.into_obj()).view() {
            ExceptView::Ok { a0 } => Ok(a0.clone()),
            ExceptView::Error { a0 } => Err(a0.clone()),
            _ => unreachable!(),
        }
    }
    fn pure_state(a: Json) -> Obj {
        // `return a : StateM RpcObjectStore Json`: `fun s => (a, s)`, a transient RPC value.
        let a = lean_obj::Shared::new(a.into_obj());
        crate::server::support::closure_fn(1, move |s| {
            Prod::<Obj, Obj>::new(a.get().clone(), s.into_iter().next().expect("the store"))
                .into_obj()
        })
        .into_obj()
    }
}
