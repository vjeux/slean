//! Lean module `Lean.Data.JsonRpc`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_enum("Lean.JsonRpc.ErrorCode")]
#[derive(LeanBEq, LeanInhabited)]
#[lean(default = crate::lean::data::json_rpc::ErrorCode::ParseError)]
pub enum ErrorCode {
    ParseError,
    InvalidRequest,
    MethodNotFound,
    InvalidParams,
    InternalError,
    ServerNotInitialized,
    UnknownErrorCode,
    ContentModified,
    RequestCancelled,
    RpcNeedsReconnect,
    WorkerExited,
    WorkerCrashed,
}

#[lean_obj::lean_enum("Lean.JsonRpc.Message")]
#[derive(LeanInhabited)]
#[lean(default = <Message as MessageApi>::request(<RequestID as crate::derive::Inhabited>::default_value(), lean_obj::LString::new(""), <crate::Option<crate::lean::data::json::basic::Structured> as crate::OptionApi<_>>::none()))]
pub enum Message {
    Request {
        id: RequestID,
        method: lean_obj::LString,
        #[lean("params?")]
        params_q: crate::Option<crate::lean::data::json::basic::Structured>,
    },
    Notification {
        method: lean_obj::LString,
        #[lean("params?")]
        params_q: crate::Option<crate::lean::data::json::basic::Structured>,
    },
    Response {
        id: RequestID,
        result: crate::lean::data::json::basic::Json,
    },
    ResponseError {
        id: RequestID,
        #[lean(scalar = u8)]
        code: ErrorCode,
        message: lean_obj::LString,
        #[lean("data?")]
        data_q: crate::Option<crate::lean::data::json::basic::Json>,
    },
}

#[lean_obj::lean_enum("Lean.JsonRpc.MessageDirection")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = crate::lean::data::json_rpc::MessageDirection::ClientToServer)]
pub enum MessageDirection {
    ClientToServer,
    ServerToClient,
}

#[lean_obj::lean_enum("Lean.JsonRpc.MessageKind")]
#[derive(LeanToJson, LeanFromJson)]
pub enum MessageKind {
    Request,
    Notification,
    Response,
    ResponseError,
}

#[lean_obj::lean_enum("Lean.JsonRpc.MessageMetaData")]
#[derive(LeanInhabited)]
#[lean(default = <MessageMetaData as MessageMetaDataApi>::request(<RequestID as crate::derive::Inhabited>::default_value(), lean_obj::LString::new("")))]
pub enum MessageMetaData {
    Request {
        id: RequestID,
        method: lean_obj::LString,
    },
    Notification {
        method: lean_obj::LString,
    },
    Response {
        id: RequestID,
    },
    ResponseError {
        id: RequestID,
        #[lean(scalar = u8)]
        code: ErrorCode,
        message: lean_obj::LString,
        #[lean("data?")]
        data_q: crate::Option<crate::lean::data::json::basic::Json>,
    },
}

#[lean_obj::lean_struct("Lean.JsonRpc.Notification")]
#[derive(LeanBEq)]
pub struct Notification<T0> {
    method: lean_obj::LString,
    param: T0,
}

#[lean_obj::lean_struct("Lean.JsonRpc.Request")]
#[derive(LeanBEq)]
pub struct Request<T0> {
    id: RequestID,
    method: lean_obj::LString,
    param: T0,
}

#[lean_obj::lean_enum("Lean.JsonRpc.RequestID")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <RequestID as RequestIDApi>::str(lean_obj::LString::new("")))]
pub enum RequestID {
    Str {
        s: lean_obj::LString,
    },
    Num {
        n: crate::lean::data::json::basic::JsonNumber,
    },
    Null,
}

#[lean_obj::lean_struct("Lean.JsonRpc.Response")]
#[derive(LeanBEq)]
pub struct Response<T0> {
    id: RequestID,
    result: T0,
}

#[lean_obj::lean_struct("Lean.JsonRpc.ResponseError")]
#[derive(LeanBEq)]
pub struct ResponseError<T0> {
    id: RequestID,
    #[lean(scalar = u8)]
    code: ErrorCode,
    message: lean_obj::LString,
    #[lean("data?")]
    data_q: crate::Option<T0>,
}

/// `Hash`/`Eq` of [`RequestID`] from Lean's derived instances, lean-derive's (spec 026 FR8).
impl lean_obj::HashEq for kinds::RequestID {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<RequestID as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <RequestID as lean_obj::Value>::cast_ref(a),
            <RequestID as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Message;
    pub struct MessageMetaData;
    pub struct Notification<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct Request<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RequestID;
    pub struct Response<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct ResponseError<T0>(core::marker::PhantomData<fn() -> (T0,)>);
}
