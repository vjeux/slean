//! Lean module `Lean.Server.Rpc.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

/// `Lean.Lsp.RpcRef`, represented by its field `p`.
pub type RpcRef = usize;

#[lean_obj::lean_enum("Lean.Lsp.RpcWireFormat")]
#[derive(LeanToJson, LeanFromJson)]
pub enum RpcWireFormat {
    V0,
    V1,
}

#[lean_obj::lean_struct("Lean.Server.ReferencedObject")]
pub struct ReferencedObject {
    obj_: lean_obj::Obj,
    id: usize,
    rc: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Server.RpcEncodable")]
pub struct RpcEncodable<T0> {
    rpc_encode: lean_obj::Obj,
    rpc_decode: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lean.Server.RpcObjectStore")]
pub struct RpcObjectStore {
    alive_refs: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::Boxed<usize>,
        ReferencedObject,
    >,
    refs_by_id: crate::lean::data::persistent_hash_map::PersistentHashMap<
        crate::Boxed<usize>,
        crate::Boxed<usize>,
    >,
    next_ref: usize,
    #[lean(scalar = u8)]
    wire_format: RpcWireFormat,
}

#[lean_obj::lean_struct(
    "Lean.Server.WithRpcRef",
    ctor = "_private.Lean.Server.Rpc.Basic.0.Lean.Server.WithRpcRef.mk'"
)]
pub struct WithRpcRef<T0> {
    val: T0,
    id: usize,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ReferencedObject;
    pub struct RpcEncodable<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RpcObjectStore;
    pub struct WithRpcRef<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
