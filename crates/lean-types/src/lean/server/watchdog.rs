//! Lean module `Lean.Server.Watchdog`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.Watchdog.CallHierarchyItemData")]
#[derive(LeanToJson, LeanFromJson)]
pub struct CallHierarchyItemData {
    module: crate::init::prelude::Name,
    name: crate::init::prelude::Name,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.FileWorker")]
pub struct FileWorker {
    doc: crate::lean::server::utils::DocumentMeta,
    proc: crate::init::system::io::Child,
    exit_code: crate::lean_std::sync::mutex::Mutex<crate::Option<crate::Boxed<u32>>>,
    #[lean("commTask?")]
    comm_task_q: crate::Option<crate::lean::server::server_task::ServerTask<WorkerEvent>>,
    state: crate::lean_std::sync::mutex::Mutex<crate::Boxed<WorkerState>>,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.ImportData")]
pub struct ImportData {
    imports: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::LString,
        crate::lean_std::data::tree_set::basic::TreeSet<lean_obj::LString>,
    >,
    imported_by: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::LString,
        crate::lean_std::data::tree_set::basic::TreeSet<lean_obj::LString>,
    >,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.LogData")]
pub struct LogData {
    cfg: crate::lean::server::logging::LogConfig,
    #[lean("chan?")]
    chan_q: crate::Option<crate::lean_std::sync::channel::Channel<LogMsg>>,
}

#[lean_obj::lean_enum("Lean.Server.Watchdog.LogMsg")]
#[derive(LeanInhabited)]
#[lean(default = <LogMsg as LogMsgApi>::deserialized(<crate::lean::data::json_rpc::MessageDirection as crate::derive::Inhabited>::default_value(), <crate::lean::data::json_rpc::Message as crate::derive::Inhabited>::default_value()))]
pub enum LogMsg {
    Deserialized {
        #[lean(scalar = u8)]
        direction: crate::lean::data::json_rpc::MessageDirection,
        msg: crate::lean::data::json_rpc::Message,
    },
    Serialized {
        #[lean(scalar = u8)]
        direction: crate::lean::data::json_rpc::MessageDirection,
        msg: lean_obj::LString,
    },
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.ModuleQueryMatch")]
pub struct ModuleQueryMatch {
    to_module_query_match_score: ModuleQueryMatchScore,
    decl: crate::init::prelude::Name,
    decl_as_string: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.ModuleQueryMatchScore")]
pub struct ModuleQueryMatchScore {
    is_exact_match: bool,
    score: f64,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.ReferenceData")]
pub struct ReferenceData {
    loading_task: crate::lean::server::server_task::ServerTask<lean_obj::Obj>,
    references: crate::lean::server::references::References,
    finalized_worker_i_lean_versions:
        crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, lean_obj::Nat>,
    pending_wait_for_i_lean_requests: lean_obj::LArray<WaitForILeanRequest>,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.ReferenceRequestContext")]
pub struct ReferenceRequestContext {
    file_worker_mods: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::LString,
        crate::init::prelude::Name,
    >,
    references: crate::lean::server::references::References,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.RequestData")]
#[derive(LeanInhabited)]
#[lean(default = <RequestData as RequestDataApi>::mk(<crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, RequestQueueMap> as crate::lean_std::data::tree_map::basic::TreeMapApi<lean_obj::LString, RequestQueueMap>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::LString, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<lean_obj::LString, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::LString, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::LString, lean_obj::Obj>>::leaf())), <crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::data::json_rpc::RequestID, lean_obj::LString> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::data::json_rpc::RequestID, lean_obj::LString>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::data::json_rpc::RequestID, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::data::json_rpc::RequestID, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::data::json_rpc::RequestID, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::data::json_rpc::RequestID, lean_obj::Obj>>::leaf()))))]
pub struct RequestData {
    request_queues:
        crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, RequestQueueMap>,
    uri_by_request: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::data::json_rpc::RequestID,
        lean_obj::LString,
    >,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.RequestIDTranslation")]
pub struct RequestIDTranslation {
    source_uri: lean_obj::LString,
    #[lean("localID")]
    local_id: crate::lean::data::json_rpc::RequestID,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.RequestQueueMap")]
#[derive(LeanInhabited)]
#[lean(default = <RequestQueueMap as RequestQueueMapApi>::mk(lean_obj::Nat::from_u64(0), <crate::lean_std::data::tree_map::basic::TreeMap<crate::lean::data::json_rpc::RequestID, crate::Prod<lean_obj::Nat, crate::lean::data::json_rpc::Request<crate::lean::data::json::basic::Json>>> as crate::lean_std::data::tree_map::basic::TreeMapApi<crate::lean::data::json_rpc::RequestID, crate::Prod<lean_obj::Nat, crate::lean::data::json_rpc::Request<crate::lean::data::json::basic::Json>>>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<crate::lean::data::json_rpc::RequestID, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<crate::lean::data::json_rpc::RequestID, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<crate::lean::data::json_rpc::RequestID, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<crate::lean::data::json_rpc::RequestID, lean_obj::Obj>>::leaf())), <crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::Nat, crate::Prod<crate::lean::data::json_rpc::RequestID, crate::lean::data::json_rpc::Request<crate::lean::data::json::basic::Json>>> as crate::lean_std::data::tree_map::basic::TreeMapApi<lean_obj::Nat, crate::Prod<crate::lean::data::json_rpc::RequestID, crate::lean::data::json_rpc::Request<crate::lean::data::json::basic::Json>>>>::mk(<crate::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_tree_map::basic::DTreeMapApi<lean_obj::Nat, lean_obj::Obj>>::mk(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Nat, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Nat, lean_obj::Obj>>::leaf()))))]
pub struct RequestQueueMap {
    i: lean_obj::Nat,
    reqs: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::data::json_rpc::RequestID,
        crate::Prod<
            lean_obj::Nat,
            crate::lean::data::json_rpc::Request<crate::lean::data::json::basic::Json>,
        >,
    >,
    queue: crate::lean_std::data::tree_map::basic::TreeMap<
        lean_obj::Nat,
        crate::Prod<
            crate::lean::data::json_rpc::RequestID,
            crate::lean::data::json_rpc::Request<crate::lean::data::json::basic::Json>,
        >,
    >,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.ServerContext")]
pub struct ServerContext {
    h_in: crate::init::system::io::Stream,
    h_out: crate::init::system::io::Stream,
    log_data: LogData,
    args: crate::List<lean_obj::LString>,
    file_workers_ref: lean_obj::Obj,
    init_params: crate::lean::data::lsp::init_shutdown::InitializeParams,
    worker_path: crate::init::system::file_path::FilePath,
    reference_data: crate::lean_std::sync::mutex::Mutex<ReferenceData>,
    server_request_data: lean_obj::Obj,
    import_data: lean_obj::Obj,
    request_data: crate::lean_std::sync::mutex::Mutex<RequestData>,
}

#[lean_obj::lean_enum("Lean.Server.Watchdog.ServerEvent")]
pub enum ServerEvent {
    WorkerEvent {
        fw: FileWorker,
        ev: WorkerEvent,
    },
    ClientMsg {
        msg: crate::lean::data::json_rpc::Message,
    },
    ClientError {
        e: crate::init::system::io_error::Error,
    },
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.ServerRequestData")]
pub struct ServerRequestData {
    pending_server_requests: crate::lean_std::data::tree_map::basic::TreeMap<
        crate::lean::data::json_rpc::RequestID,
        RequestIDTranslation,
    >,
    #[lean("freshServerRequestID")]
    fresh_server_request_id: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Server.Watchdog.WaitForILeanRequest")]
pub struct WaitForILeanRequest {
    uri: lean_obj::LString,
    id: crate::lean::data::json_rpc::RequestID,
    version: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Server.Watchdog.WorkerEvent")]
pub enum WorkerEvent {
    Terminated,
    ImportsChanged,
    Crashed {
        exit_code: u32,
    },
    IoError {
        e: crate::init::system::io_error::Error,
    },
}

#[lean_obj::lean_enum("Lean.Server.Watchdog.WorkerState")]
pub enum WorkerState {
    Crashed,
    CannotWrite,
    Terminating,
    Running,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CallHierarchyItemData;
    pub struct FileWorker;
    pub struct ImportData;
    pub struct LogData;
    pub struct LogMsg;
    pub struct ModuleQueryMatch;
    pub struct ModuleQueryMatchScore;
    pub struct ReferenceData;
    pub struct ReferenceRequestContext;
    pub struct RequestData;
    pub struct RequestIDTranslation;
    pub struct RequestQueueMap;
    pub struct ServerContext;
    pub struct ServerEvent;
    pub struct ServerRequestData;
    pub struct WaitForILeanRequest;
    pub struct WorkerEvent;
}
