//! Lean module `Lean.Server.ProtocolOverview`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum(
    "_private.Lean.Server.ProtocolOverview.0.Lean.Server.Overview.MessageOverview"
)]
pub enum MessageOverview {
    Request { o: RequestOverview },
    RpcRequest { o: RpcRequestOverview },
    Notification { o: NotificationOverview },
}

#[lean_obj::lean_struct(
    "_private.Lean.Server.ProtocolOverview.0.Lean.Server.Overview.NotificationOverview"
)]
pub struct NotificationOverview {
    method: lean_obj::LString,
    #[lean(scalar = u8)]
    direction: crate::lean::data::json_rpc::MessageDirection,
    kinds: lean_obj::LArray<ProtocolExtensionKind>,
    description: lean_obj::LString,
}

#[lean_obj::lean_enum(
    "_private.Lean.Server.ProtocolOverview.0.Lean.Server.Overview.ProtocolExtensionKind"
)]
pub enum ProtocolExtensionKind {
    Standard,
    LeanSpecificMethod,
    ExtendedParameterType {
        field_names: lean_obj::LArray<crate::init::prelude::Name>,
    },
    ExtendedResponseType {
        field_names: lean_obj::LArray<crate::init::prelude::Name>,
    },
    ExtendedParameterAndResponseType {
        parameter_field_names: lean_obj::LArray<crate::init::prelude::Name>,
        response_field_names: lean_obj::LArray<crate::init::prelude::Name>,
    },
    StandardViolation {
        description: lean_obj::LString,
    },
}

#[lean_obj::lean_struct(
    "_private.Lean.Server.ProtocolOverview.0.Lean.Server.Overview.RequestOverview"
)]
pub struct RequestOverview {
    method: lean_obj::LString,
    #[lean(scalar = u8)]
    direction: crate::lean::data::json_rpc::MessageDirection,
    kinds: lean_obj::LArray<ProtocolExtensionKind>,
    description: lean_obj::LString,
}

#[lean_obj::lean_struct(
    "_private.Lean.Server.ProtocolOverview.0.Lean.Server.Overview.RpcRequestOverview"
)]
pub struct RpcRequestOverview {
    method: crate::init::prelude::Name,
    description: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct MessageOverview;
    pub struct NotificationOverview;
    pub struct ProtocolExtensionKind;
    pub struct RequestOverview;
    pub struct RpcRequestOverview;
}
