//! Lean module `Lean.Server.FileWorker.Utils`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Server.FileWorker.DiagnosticsState")]
pub struct DiagnosticsState {
    sticky_diags_ref: lean_obj::Obj,
    diags: crate::lean::data::persistent_array::PersistentArray<
        crate::lean::data::lsp::diagnostics::DiagnosticWith<
            crate::lean::widget::tagged_text::TaggedText<
                crate::lean::widget::interactive_diagnostic::MsgEmbed,
            >,
        >,
    >,
    is_incremental: bool,
    published_diags_amount: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.EditableDocument")]
pub struct EditableDocument {
    to_editable_document_core: EditableDocumentCore,
    reporter: crate::lean::server::server_task::ServerTask<lean_obj::Obj>,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.EditableDocumentCore")]
pub struct EditableDocumentCore {
    meta: crate::lean::server::utils::DocumentMeta,
    init_snap: crate::lean::language::lean::types::HeaderParsedSnapshot,
    cmd_snaps: crate::lean::server::async_list::AsyncList<
        crate::init::system::io_error::Error,
        crate::lean::server::snapshots::Snapshot,
    >,
    diagnostics_mutex: crate::lean_std::sync::mutex::Mutex<DiagnosticsState>,
}

#[lean_obj::lean_struct("Lean.Server.FileWorker.RpcSession")]
pub struct RpcSession {
    objects: crate::lean::server::rpc::basic::RpcObjectStore,
    expire_time: lean_obj::Nat,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DiagnosticsState;
    pub struct EditableDocument;
    pub struct EditableDocumentCore;
    pub struct RpcSession;
}
