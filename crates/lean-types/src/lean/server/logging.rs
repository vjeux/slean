//! Lean module `Lean.Server.Logging`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.Logging.LogConfig")]
pub struct LogConfig {
    is_enabled: bool,
    log_file: crate::init::system::file_path::FilePath,
    #[lean("allowedMethods?")]
    allowed_methods_q:
        crate::Option<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::LString>>,
    #[lean("disallowedMethods?")]
    disallowed_methods_q:
        crate::Option<crate::lean_std::data::hash_set::basic::HashSet<lean_obj::LString>>,
}

#[lean_obj::lean_enum("Lean.Server.Logging.MessageMethod")]
#[derive(LeanInhabited)]
#[lean(default = <MessageMethod as MessageMethodApi>::request(lean_obj::LString::new("")))]
pub enum MessageMethod {
    Request { method: lean_obj::LString },
    RpcRequest { method: lean_obj::LString },
    Notification { method: lean_obj::LString },
}

#[lean_obj::lean_struct("_private.Lean.Server.Logging.0.Lean.Server.Logging.LogEntry")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LogEntry {
    time: crate::lean_std::time::date_time::DateTime,
    #[lean(scalar = u8)]
    direction: crate::lean::data::json_rpc::MessageDirection,
    #[lean(scalar = u8)]
    kind: crate::lean::data::json_rpc::MessageKind,
    msg: crate::lean::data::json_rpc::Message,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LogConfig;
    pub struct MessageMethod;
    pub struct LogEntry;
}
