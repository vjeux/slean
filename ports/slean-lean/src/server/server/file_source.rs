//! Port of `Lean.Server.FileSource` (`src/Lean/Server/FileSource.lean`): which document a request
//! is about, and its `FileSource` instances (built here, spec 002 FR16).

use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::ExceptView;
use lean_types::lean::data::json::basic::{Json, JsonView};
use lean_types::lean::data::lsp::language_features::CompletionItem;
use lean_types::prelude::*;

/// `Lean.Lsp.CompletionItem.getFileSource! item`: the document URI in the item's `data?` (an
/// object's `uri` field, or an array's first element); panics without one.
#[lean_obj::lean_export("Lean.Lsp.CompletionItem.getFileSource!")]
pub fn completion_item_get_file_source_bang(item: CompletionItem) -> LString {
    let r: Result<LString, LString> = (|| {
        let Some(data) = item.data_q().get() else {
            return Err(LString::new(&format!(
                "no data param on completion item {}",
                item.label().as_str()
            )));
        };
        match data.view() {
            JsonView::Obj { .. } => {
                // `data.getObjValAs? DocumentUri "uri"`.
                let v = crate::data::data::json::get_obj_val_d(data.clone(), &LString::new("uri"));
                match crate::data::data::json::get_str_q(v).view() {
                    ExceptView::Ok { a0 } => Ok(a0.clone()),
                    ExceptView::Error { a0 } => Err(a0.clone()),
                    _ => unreachable!(),
                }
            }
            JsonView::Arr { .. } => {
                let v = match crate::data::data::json::get_arr_val_q(data.clone(), &Nat::small(0))
                    .view()
                {
                    ExceptView::Ok { a0 } => a0.clone(),
                    ExceptView::Error { a0 } => return Err(a0.clone()),
                    _ => unreachable!(),
                };
                match crate::data::data::json::get_str_q(v).view() {
                    ExceptView::Ok { a0 } => Ok(a0.clone()),
                    ExceptView::Error { a0 } => Err(a0.clone()),
                    _ => unreachable!(),
                }
            }
            _ => {
                // `s!"unexpected completion item data: {data}"` (`toString` is `Json.pretty`).
                let s = crate::data::data::json::pretty(data.clone(), &Nat::small(80));
                Err(LString::new(&format!(
                    "unexpected completion item data: {}",
                    s.as_str()
                )))
            }
        }
    })();
    match r {
        Ok(uri) => uri,
        Err(e) => {
            let msg = slean_init::system::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Server.FileSource"),
                &LString::new("Lean.Lsp.CompletionItem.getFileSource!"),
                Nat::small(144),
                Nat::small(22),
                &e,
            );
            lean_types::externs::init::prelude::panic_core::<LString>(
                &lean_types::init::prelude::Inhabited::from_obj(LString::new("").into_obj()),
                msg,
            )
        }
    }
}

#[allow(dead_code)]
fn _unused(_: Obj, _: Json) {
    let _ = &crate::lean_globals::lean::data::json::from_to_json::basic::INST_FROM_JSON_JSON;
}

// The `FileSource` instances: `FileSource` has one field, so an instance is its function.

use lean_types::lean::server::file_source::FileSource;

/// An instance of `fun x => uri x`.
fn instance<T: Value>(uri: fn(&T) -> LString) -> FileSource<T> {
    let f = crate::server::support::closure_fn(1, move |mut args| {
        let x = T::from_obj(args.pop().expect("the value"));
        uri(&x).into_obj()
    });
    FileSource::from_obj(f.into_obj())
}

/// `fileSource p.textDocument` of a `TextDocumentPositionParams`.
fn tdpp_uri(p: &lean_types::lean::data::lsp::basic::TextDocumentPositionParams) -> LString {
    p.text_document().uri().clone()
}

macro_rules! file_source_instances {
    ($($(#[$doc:meta])* $name:ident: $ty:ty = |$x:ident| $body:expr;)*) => {
        $(
            $(#[$doc])*
            pub fn $name() -> FileSource<$ty> {
                instance::<$ty>(|$x: &$ty| $body)
            }
        )*
    };
}

file_source_instances! {
    /// `Lean.Lsp.instFileSourceLocation`: `fun l => l.uri`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceLocation", module = "Lean.Server.FileSource")] inst_file_source_location: lean_types::lean::data::lsp::basic::Location = |l| l.uri().clone();
    /// `Lean.Lsp.instFileSourceTextDocumentIdentifier`: `fun i => i.uri`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceTextDocumentIdentifier", module = "Lean.Server.FileSource")] inst_file_source_text_document_identifier: lean_types::lean::data::lsp::basic::TextDocumentIdentifier = |i| i.uri().clone();
    /// `Lean.Lsp.instFileSourceVersionedTextDocumentIdentifier`: `fun i => i.uri`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceVersionedTextDocumentIdentifier", module = "Lean.Server.FileSource")] inst_file_source_versioned_text_document_identifier: lean_types::lean::data::lsp::basic::VersionedTextDocumentIdentifier = |i| i.uri().clone();
    /// `Lean.Lsp.instFileSourceTextDocumentEdit`: `fun e => fileSource e.textDocument`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceTextDocumentEdit", module = "Lean.Server.FileSource")] inst_file_source_text_document_edit: lean_types::lean::data::lsp::basic::TextDocumentEdit = |e| e.text_document().uri().clone();
    /// `Lean.Lsp.instFileSourceTextDocumentItem`: `fun i => i.uri`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceTextDocumentItem", module = "Lean.Server.FileSource")] inst_file_source_text_document_item: lean_types::lean::data::lsp::basic::TextDocumentItem = |i| i.uri().clone();
    /// `Lean.Lsp.instFileSourceTextDocumentPositionParams`: `fun p => fileSource p.textDocument`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceTextDocumentPositionParams", module = "Lean.Server.FileSource")] inst_file_source_text_document_position_params: lean_types::lean::data::lsp::basic::TextDocumentPositionParams = |p| tdpp_uri(p);
    /// `Lean.Lsp.instFileSourceDidOpenTextDocumentParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDidOpenTextDocumentParams", module = "Lean.Server.FileSource")] inst_file_source_did_open_text_document_params: lean_types::lean::data::lsp::text_sync::DidOpenTextDocumentParams = |p| {
        use lean_types::lean::data::lsp::text_sync::DidOpenTextDocumentParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceDidChangeTextDocumentParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDidChangeTextDocumentParams", module = "Lean.Server.FileSource")] inst_file_source_did_change_text_document_params: lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams = |p| {
        use lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceDidSaveTextDocumentParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDidSaveTextDocumentParams", module = "Lean.Server.FileSource")] inst_file_source_did_save_text_document_params: lean_types::lean::data::lsp::text_sync::DidSaveTextDocumentParams = |p| {
        use lean_types::lean::data::lsp::text_sync::DidSaveTextDocumentParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceDidCloseTextDocumentParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDidCloseTextDocumentParams", module = "Lean.Server.FileSource")] inst_file_source_did_close_text_document_params: lean_types::lean::data::lsp::text_sync::DidCloseTextDocumentParams = |p| {
        use lean_types::lean::data::lsp::text_sync::DidCloseTextDocumentParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceCompletionParams`: `fun h => fileSource h.toTextDocumentPositionParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceCompletionParams", module = "Lean.Server.FileSource")] inst_file_source_completion_params: lean_types::lean::data::lsp::language_features::CompletionParams = |h| {
        use lean_types::lean::data::lsp::language_features::CompletionParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceHoverParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceHoverParams", module = "Lean.Server.FileSource")] inst_file_source_hover_params: lean_types::lean::data::lsp::language_features::HoverParams = |h| {
        use lean_types::lean::data::lsp::language_features::HoverParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceDeclarationParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDeclarationParams", module = "Lean.Server.FileSource")] inst_file_source_declaration_params: lean_types::lean::data::lsp::language_features::DeclarationParams = |h| {
        use lean_types::lean::data::lsp::language_features::DeclarationParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceDefinitionParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDefinitionParams", module = "Lean.Server.FileSource")] inst_file_source_definition_params: lean_types::lean::data::lsp::language_features::DefinitionParams = |h| {
        use lean_types::lean::data::lsp::language_features::DefinitionParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceTypeDefinitionParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceTypeDefinitionParams", module = "Lean.Server.FileSource")] inst_file_source_type_definition_params: lean_types::lean::data::lsp::language_features::TypeDefinitionParams = |h| {
        use lean_types::lean::data::lsp::language_features::TypeDefinitionParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceReferenceParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceReferenceParams", module = "Lean.Server.FileSource")] inst_file_source_reference_params: lean_types::lean::data::lsp::language_features::ReferenceParams = |h| {
        use lean_types::lean::data::lsp::language_features::ReferenceParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceWaitForDiagnosticsParams`: `fun p => p.uri`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceWaitForDiagnosticsParams", module = "Lean.Server.FileSource")] inst_file_source_wait_for_diagnostics_params: lean_types::lean::data::lsp::extra::WaitForDiagnosticsParams = |p| {
        use lean_types::lean::data::lsp::extra::WaitForDiagnosticsParamsApi as _;
        p.uri().clone()
    };
    /// `Lean.Lsp.instFileSourceDocumentHighlightParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDocumentHighlightParams", module = "Lean.Server.FileSource")] inst_file_source_document_highlight_params: lean_types::lean::data::lsp::language_features::DocumentHighlightParams = |h| {
        use lean_types::lean::data::lsp::language_features::DocumentHighlightParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceDocumentSymbolParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDocumentSymbolParams", module = "Lean.Server.FileSource")] inst_file_source_document_symbol_params: lean_types::lean::data::lsp::language_features::DocumentSymbolParams = |p| {
        use lean_types::lean::data::lsp::language_features::DocumentSymbolParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceSemanticTokensParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceSemanticTokensParams", module = "Lean.Server.FileSource")] inst_file_source_semantic_tokens_params: lean_types::lean::data::lsp::language_features::SemanticTokensParams = |p| {
        use lean_types::lean::data::lsp::language_features::SemanticTokensParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceSemanticTokensRangeParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceSemanticTokensRangeParams", module = "Lean.Server.FileSource")] inst_file_source_semantic_tokens_range_params: lean_types::lean::data::lsp::language_features::SemanticTokensRangeParams = |p| {
        use lean_types::lean::data::lsp::language_features::SemanticTokensRangeParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceFoldingRangeParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceFoldingRangeParams", module = "Lean.Server.FileSource")] inst_file_source_folding_range_params: lean_types::lean::data::lsp::language_features::FoldingRangeParams = |p| {
        use lean_types::lean::data::lsp::language_features::FoldingRangeParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourcePlainGoalParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourcePlainGoalParams", module = "Lean.Server.FileSource")] inst_file_source_plain_goal_params: lean_types::lean::data::lsp::extra::PlainGoalParams = |p| {
        use lean_types::lean::data::lsp::extra::PlainGoalParamsApi as _;
        tdpp_uri(p.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourcePlainTermGoalParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourcePlainTermGoalParams", module = "Lean.Server.FileSource")] inst_file_source_plain_term_goal_params: lean_types::lean::data::lsp::extra::PlainTermGoalParams = |p| {
        use lean_types::lean::data::lsp::extra::PlainTermGoalParamsApi as _;
        tdpp_uri(p.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceRpcConnectParams`: `fun p => p.uri`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceRpcConnectParams", module = "Lean.Server.FileSource")] inst_file_source_rpc_connect_params: lean_types::lean::data::lsp::extra::RpcConnectParams = |p| {
        use lean_types::lean::data::lsp::extra::RpcConnectParamsApi as _;
        p.uri().clone()
    };
    /// `Lean.Lsp.instFileSourceRpcCallParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceRpcCallParams", module = "Lean.Server.FileSource")] inst_file_source_rpc_call_params: lean_types::lean::data::lsp::extra::RpcCallParams = |p| {
        use lean_types::lean::data::lsp::extra::RpcCallParamsApi as _;
        tdpp_uri(p.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceRpcReleaseParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceRpcReleaseParams", module = "Lean.Server.FileSource")] inst_file_source_rpc_release_params: lean_types::lean::data::lsp::extra::RpcReleaseParams = |p| {
        use lean_types::lean::data::lsp::extra::RpcReleaseParamsApi as _;
        p.uri().clone()
    };
    /// `Lean.Lsp.instFileSourceRpcKeepAliveParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceRpcKeepAliveParams", module = "Lean.Server.FileSource")] inst_file_source_rpc_keep_alive_params: lean_types::lean::data::lsp::extra::RpcKeepAliveParams = |p| {
        use lean_types::lean::data::lsp::extra::RpcKeepAliveParamsApi as _;
        p.uri().clone()
    };
    /// `Lean.Lsp.instFileSourceCodeActionParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceCodeActionParams", module = "Lean.Server.FileSource")] inst_file_source_code_action_params: lean_types::lean::data::lsp::code_actions::CodeActionParams = |p| {
        use lean_types::lean::data::lsp::code_actions::CodeActionParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceInlayHintParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceInlayHintParams", module = "Lean.Server.FileSource")] inst_file_source_inlay_hint_params: lean_types::lean::data::lsp::language_features::InlayHintParams = |p| {
        use lean_types::lean::data::lsp::language_features::InlayHintParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceSignatureHelpParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceSignatureHelpParams", module = "Lean.Server.FileSource")] inst_file_source_signature_help_params: lean_types::lean::data::lsp::language_features::SignatureHelpParams = |p| {
        use lean_types::lean::data::lsp::language_features::SignatureHelpParamsApi as _;
        tdpp_uri(p.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceDocumentColorParams`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceDocumentColorParams", module = "Lean.Server.FileSource")] inst_file_source_document_color_params: lean_types::lean::data::lsp::language_features::DocumentColorParams = |p| {
        use lean_types::lean::data::lsp::language_features::DocumentColorParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceCompletionItem`: `CompletionItem.getFileSource!`.
    #[lean_obj::lean_export("Lean.Lsp.instFileSourceCompletionItem", module = "Lean.Server.FileSource")] inst_file_source_completion_item: CompletionItem = |item| completion_item_get_file_source_bang(item.clone());
}
/// `instance : FileSource DidCloseTextDocumentParams := ⟨fun p => fileSource p.textDocument⟩`'s
/// compiler-made `_lam_0`: both structures have one field, so the parameters are their URI.
#[lean_obj::lean_export("Lean.Lsp.instFileSourceDidCloseTextDocumentParams._lam_0", boxed)]
pub fn inst_file_source_did_close_text_document_params_lam_0(p: &Obj) -> Obj {
    p.clone()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_lsp_instfilesourcedidclosetextdocumentparams_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Lsp_instFileSourceDidCloseTextDocumentParams___lam__0___boxed" / 1;
    }
    lean_obj::lean_const! { pub(crate) c_l_lean_lsp_instfilesourcedidclosetextdocumentparams_closed_0 "Lean.Lsp.instFileSourceDidCloseTextDocumentParams._closed_0" = {
        let x_1 = obj(p_l_lean_lsp_instfilesourcedidclosetextdocumentparams_lam_0_boxed_0());
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Lsp.instFileSourceDocumentFormattingParams", module = "Lean.Server.FileSource")] pub c_l_lean_lsp_instfilesourcedocumentformattingparams "Lean.Lsp.instFileSourceDocumentFormattingParams" = {
        let x_1 = c_l_lean_lsp_instfilesourcedidclosetextdocumentparams_closed_0();
        x_1
    } }
}
