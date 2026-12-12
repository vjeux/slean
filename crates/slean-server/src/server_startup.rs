//! Startup code of the server and widget modules (spec 002 FR24): `builtin_initialize`/`initialize`
//! blocks the oracle's all-Rust finish line lists as init steps. Ported by compiler-ir (the
//! coordinator's reassignment of runtime's remaining init steps, Dec 11).

use lean_obj::Obj;
use lean_types::init::system::io_error::Error as IoError;

/// `src/Lean/Server/Rpc/Deriving.lean`'s `initialize registerDerivingHandler ``RpcEncodable
/// deriveInstance; registerTraceClass `Elab.Deriving.RpcEncodable`: its `initFn` (the handler the
/// pap of the ported `deriveInstance`'s boxed entry, `ref` the initFn's own name), FR25/FR26.
pub fn init_fn_rpc_encodable_deriving() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    let s = |p: &[&str]| lean_obj::Shared::new(slean_core::rt::names::name(p)).into_inner();
    lean_calls::lean::elab::deriving::basic::register_deriving_handler(
        s(&["Lean", "Server", "RpcEncodable"]),
        lean_obj::Shared::new(rpc_encodable_derive_instance().into_obj()).into_inner(),
    )?;
    slean_core::rt::trace::register_trace_classes(
        &[("Elab.Deriving.RpcEncodable", false)],
        slean_core::rt::names::hygienic_private_name(
            &["Lean", "Server", "Rpc", "Deriving"],
            &["Lean", "Server", "RpcEncodable", "initFn"],
            198155338,
            2,
        ),
    )
}

lean_obj::import! {
    pap fn rpc_encodable_derive_instance() -> lean_obj::closure::Closure = "l___private_Lean_Server_Rpc_Deriving_0__Lean_Server_RpcEncodable_deriveInstance___boxed" / 4;
}
