//! Lean module `Lean.Server.Rpc.RequestHandling`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct(
    "Lean.Server.RpcProcedure",
    ctor = "_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.RpcProcedure.mk",
    trivial
)]
pub struct RpcProcedure {
    wrapper: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct RpcProcedure;
}
