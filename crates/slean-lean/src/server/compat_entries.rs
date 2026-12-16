//! Multi-version C-ABI compatibility entry trampolines for `slean-server` (spec 036 FR2, FR4).
//!
//! Referenced only from `crates/slean-server/ports-compat.txt` on non-default Lean versions.

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use lean_obj::{LArray, LString, Obj};
    use lean_types::init::prelude::{Name, PosRaw, Syntax};
    use lean_types::init::system::io_error::Error as IoError;
    use lean_types::lean::data::lsp::extra::LeanDidOpenTextDocumentParams;
    use lean_types::lean::data::position::FileMap;
    use lean_types::lean::server::file_worker::semantic_highlighting::LeanSemanticToken;
    use lean_types::lean::server::file_worker::setup_file::FileSetupResult;
    use lean_types::lean::server::utils::DocumentMeta;
    use lean_types::lean::server::watchdog::ServerContext;
    use lean_types::lean::setup::ModuleHeader;

    pub fn collect_verso_tokens_entry(
        _text: FileMap,
        stx: Syntax,
        get_tokens: Obj,
    ) -> LArray<LeanSemanticToken> {
        crate::server::server::file_worker::semantic_highlighting::verso::collect_verso_tokens_entry(
            stx, get_tokens,
        )
    }

    pub fn collect_verso_tokens_go(
        _text: FileMap,
        get_tokens: Obj,
        stx: Syntax,
        s: LArray<LeanSemanticToken>,
    ) -> Obj {
        crate::server::server::file_worker::semantic_highlighting::verso::collect_verso_tokens_go(
            get_tokens, stx, s,
        )
    }

    pub fn setup_file(
        m: &DocumentMeta,
        header: ModuleHeader,
        handle_stderr: Obj,
    ) -> Result<FileSetupResult, IoError> {
        crate::server::server::file_worker::setup_file::setup_file(m.clone(), header, handle_stderr)
    }

    pub fn kmp_search(query: &LString, text: &LString) -> LArray<PosRaw> {
        crate::server::server::file_worker::widget_requests::kmp_search(query.clone(), text.clone())
    }

    pub fn widget_contains(query: &LString, text: &LString) -> bool {
        crate::server::server::file_worker::widget_requests::widget_contains(query.clone(), text.clone())
    }

    pub fn module_from_document_uri(uri: &LString) -> Result<Name, IoError> {
        crate::server::server::utils::module_from_document_uri(uri.clone())
    }

    pub fn handle_did_open(
        p: &LeanDidOpenTextDocumentParams,
        ctx: &ServerContext,
    ) -> Result<(), IoError> {
        crate::server::server::watchdog::handle_did_open(p.clone(), ctx).map(drop)
    }

    pub fn find_tagged_text_matches_e(
        query: &LString,
        tt: lean_types::lean::widget::tagged_text::TaggedText<Obj>,
        to_text: Obj,
    ) -> LArray<PosRaw> {
        crate::server::server::file_worker::widget_requests::popups::private_entries::find_tagged_text_matches_e(
            query.clone(),
            tt,
            to_text,
        )
    }

    pub fn unfold_message_data_traces_containing_e(
        query: &LString,
        indent: lean_obj::Nat,
        msg: lean_types::lean::message::MessageData,
        nctx: lean_types::lean::message::NamingContext,
        mctx_q: lean_types::Option<lean_types::lean::message::MessageDataContext>,
    ) -> lean_types::Prod<lean_types::lean::message::MessageData, lean_types::Boxed<bool>> {
        crate::server::server::file_worker::widget_requests::popups::private_entries::unfold_message_data_traces_containing_e(
            query.clone(),
            indent,
            msg,
            nctx,
            mctx_q,
        )
    }
}

// v4.33 and v4.34: EmitLLVM's `quoteString` takes its string owned.
slean_version::if_lt_4_35! {
    pub fn quote_string_v434(s: lean_obj::LString) -> lean_obj::LString {
        crate::server::compiler::ir::emit_llvm::quote_string(&s)
    }
}
