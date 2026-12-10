//! Port of `Lean.Server.FileSource` (`src/Lean/Server/FileSource.lean`): which document a request
//! is about, and its `FileSource` instances (built here, spec 002 FR16).

use lean_calls::lean::data::json::basic as json_calls;
use lean_calls::lean::data::json::from_to_json::basic as fj;
use lean_calls::lean::data::json::printer as printer_calls;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::ExceptView;
use lean_types::lean::data::json::basic::{Json, JsonView};
use lean_types::lean::data::lsp::language_features::CompletionItem;
use lean_types::prelude::*;

/// `Lean.Lsp.CompletionItem.getFileSource! item`: the document URI in the item's `data?` (an
/// object's `uri` field, or an array's first element); panics without one.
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
                let v = json_calls::get_obj_val_d(data.clone(), &LString::new("uri"));
                match json_calls::get_str_q(v).view() {
                    ExceptView::Ok { a0 } => Ok(a0.clone()),
                    ExceptView::Error { a0 } => Err(a0.clone()),
                    _ => unreachable!(),
                }
            }
            JsonView::Arr { .. } => {
                let v = match json_calls::get_arr_val_q(data.clone(), Nat::small(0)).view() {
                    ExceptView::Ok { a0 } => a0.clone(),
                    ExceptView::Error { a0 } => return Err(a0.clone()),
                    _ => unreachable!(),
                };
                match json_calls::get_str_q(v).view() {
                    ExceptView::Ok { a0 } => Ok(a0.clone()),
                    ExceptView::Error { a0 } => Err(a0.clone()),
                    _ => unreachable!(),
                }
            }
            _ => {
                // `s!"unexpected completion item data: {data}"` (`toString` is `Json.pretty`).
                let s = printer_calls::pretty(data.clone(), &Nat::small(80));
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
            let msg = lean_calls::init::util::mk_panic_message_with_decl(
                &LString::new("Lean.Server.FileSource"),
                &LString::new("Lean.Lsp.CompletionItem.getFileSource!"),
                Nat::small(144),
                Nat::small(22),
                &e,
            );
            lean_calls::init::prelude::panic_core::<LString>(
                &lean_types::init::prelude::Inhabited::from_obj(LString::new("").into_obj()),
                msg,
            )
        }
    }
}

#[allow(dead_code)]
fn _unused(_: Obj, _: Json) {
    let _ = &fj::INST_FROM_JSON_JSON;
}

// The `FileSource` instances: `FileSource` has one field, so an instance is its function.

use lean_obj::closure::Closure;
use lean_types::lean::data::lsp::basic::{
    LocationApi as _, TextDocumentEditApi as _, TextDocumentIdentifierApi as _,
    TextDocumentItemApi as _, TextDocumentPositionParamsApi as _,
    VersionedTextDocumentIdentifierApi as _,
};
use lean_types::lean::server::file_source::FileSource;

/// An instance of `fun x => uri x`.
fn instance<T: Value>(uri: fn(&T) -> LString) -> FileSource<T> {
    let f = Closure::from_fn(1, move |mut args| {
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
    inst_file_source_location: lean_types::lean::data::lsp::basic::Location = |l| l.uri().clone();
    /// `Lean.Lsp.instFileSourceTextDocumentIdentifier`: `fun i => i.uri`.
    inst_file_source_text_document_identifier: lean_types::lean::data::lsp::basic::TextDocumentIdentifier = |i| i.uri().clone();
    /// `Lean.Lsp.instFileSourceVersionedTextDocumentIdentifier`: `fun i => i.uri`.
    inst_file_source_versioned_text_document_identifier: lean_types::lean::data::lsp::basic::VersionedTextDocumentIdentifier = |i| i.uri().clone();
    /// `Lean.Lsp.instFileSourceTextDocumentEdit`: `fun e => fileSource e.textDocument`.
    inst_file_source_text_document_edit: lean_types::lean::data::lsp::basic::TextDocumentEdit = |e| e.text_document().uri().clone();
    /// `Lean.Lsp.instFileSourceTextDocumentItem`: `fun i => i.uri`.
    inst_file_source_text_document_item: lean_types::lean::data::lsp::basic::TextDocumentItem = |i| i.uri().clone();
    /// `Lean.Lsp.instFileSourceTextDocumentPositionParams`: `fun p => fileSource p.textDocument`.
    inst_file_source_text_document_position_params: lean_types::lean::data::lsp::basic::TextDocumentPositionParams = |p| tdpp_uri(p);
    /// `Lean.Lsp.instFileSourceDidOpenTextDocumentParams`.
    inst_file_source_did_open_text_document_params: lean_types::lean::data::lsp::text_sync::DidOpenTextDocumentParams = |p| {
        use lean_types::lean::data::lsp::text_sync::DidOpenTextDocumentParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceDidChangeTextDocumentParams`.
    inst_file_source_did_change_text_document_params: lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams = |p| {
        use lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceDidSaveTextDocumentParams`.
    inst_file_source_did_save_text_document_params: lean_types::lean::data::lsp::text_sync::DidSaveTextDocumentParams = |p| {
        use lean_types::lean::data::lsp::text_sync::DidSaveTextDocumentParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceDidCloseTextDocumentParams`.
    inst_file_source_did_close_text_document_params: lean_types::lean::data::lsp::text_sync::DidCloseTextDocumentParams = |p| {
        use lean_types::lean::data::lsp::text_sync::DidCloseTextDocumentParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceCompletionParams`: `fun h => fileSource h.toTextDocumentPositionParams`.
    inst_file_source_completion_params: lean_types::lean::data::lsp::language_features::CompletionParams = |h| {
        use lean_types::lean::data::lsp::language_features::CompletionParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceHoverParams`.
    inst_file_source_hover_params: lean_types::lean::data::lsp::language_features::HoverParams = |h| {
        use lean_types::lean::data::lsp::language_features::HoverParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceDeclarationParams`.
    inst_file_source_declaration_params: lean_types::lean::data::lsp::language_features::DeclarationParams = |h| {
        use lean_types::lean::data::lsp::language_features::DeclarationParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceDefinitionParams`.
    inst_file_source_definition_params: lean_types::lean::data::lsp::language_features::DefinitionParams = |h| {
        use lean_types::lean::data::lsp::language_features::DefinitionParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceTypeDefinitionParams`.
    inst_file_source_type_definition_params: lean_types::lean::data::lsp::language_features::TypeDefinitionParams = |h| {
        use lean_types::lean::data::lsp::language_features::TypeDefinitionParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceReferenceParams`.
    inst_file_source_reference_params: lean_types::lean::data::lsp::language_features::ReferenceParams = |h| {
        use lean_types::lean::data::lsp::language_features::ReferenceParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceWaitForDiagnosticsParams`: `fun p => p.uri`.
    inst_file_source_wait_for_diagnostics_params: lean_types::lean::data::lsp::extra::WaitForDiagnosticsParams = |p| {
        use lean_types::lean::data::lsp::extra::WaitForDiagnosticsParamsApi as _;
        p.uri().clone()
    };
    /// `Lean.Lsp.instFileSourceDocumentHighlightParams`.
    inst_file_source_document_highlight_params: lean_types::lean::data::lsp::language_features::DocumentHighlightParams = |h| {
        use lean_types::lean::data::lsp::language_features::DocumentHighlightParamsApi as _;
        tdpp_uri(h.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceDocumentSymbolParams`.
    inst_file_source_document_symbol_params: lean_types::lean::data::lsp::language_features::DocumentSymbolParams = |p| {
        use lean_types::lean::data::lsp::language_features::DocumentSymbolParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceSemanticTokensParams`.
    inst_file_source_semantic_tokens_params: lean_types::lean::data::lsp::language_features::SemanticTokensParams = |p| {
        use lean_types::lean::data::lsp::language_features::SemanticTokensParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceSemanticTokensRangeParams`.
    inst_file_source_semantic_tokens_range_params: lean_types::lean::data::lsp::language_features::SemanticTokensRangeParams = |p| {
        use lean_types::lean::data::lsp::language_features::SemanticTokensRangeParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceFoldingRangeParams`.
    inst_file_source_folding_range_params: lean_types::lean::data::lsp::language_features::FoldingRangeParams = |p| {
        use lean_types::lean::data::lsp::language_features::FoldingRangeParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourcePlainGoalParams`.
    inst_file_source_plain_goal_params: lean_types::lean::data::lsp::extra::PlainGoalParams = |p| {
        use lean_types::lean::data::lsp::extra::PlainGoalParamsApi as _;
        tdpp_uri(p.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourcePlainTermGoalParams`.
    inst_file_source_plain_term_goal_params: lean_types::lean::data::lsp::extra::PlainTermGoalParams = |p| {
        use lean_types::lean::data::lsp::extra::PlainTermGoalParamsApi as _;
        tdpp_uri(p.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceRpcConnectParams`: `fun p => p.uri`.
    inst_file_source_rpc_connect_params: lean_types::lean::data::lsp::extra::RpcConnectParams = |p| {
        use lean_types::lean::data::lsp::extra::RpcConnectParamsApi as _;
        p.uri().clone()
    };
    /// `Lean.Lsp.instFileSourceRpcCallParams`.
    inst_file_source_rpc_call_params: lean_types::lean::data::lsp::extra::RpcCallParams = |p| {
        use lean_types::lean::data::lsp::extra::RpcCallParamsApi as _;
        tdpp_uri(p.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceRpcReleaseParams`.
    inst_file_source_rpc_release_params: lean_types::lean::data::lsp::extra::RpcReleaseParams = |p| {
        use lean_types::lean::data::lsp::extra::RpcReleaseParamsApi as _;
        p.uri().clone()
    };
    /// `Lean.Lsp.instFileSourceRpcKeepAliveParams`.
    inst_file_source_rpc_keep_alive_params: lean_types::lean::data::lsp::extra::RpcKeepAliveParams = |p| {
        use lean_types::lean::data::lsp::extra::RpcKeepAliveParamsApi as _;
        p.uri().clone()
    };
    /// `Lean.Lsp.instFileSourceCodeActionParams`.
    inst_file_source_code_action_params: lean_types::lean::data::lsp::code_actions::CodeActionParams = |p| {
        use lean_types::lean::data::lsp::code_actions::CodeActionParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceInlayHintParams`.
    inst_file_source_inlay_hint_params: lean_types::lean::data::lsp::language_features::InlayHintParams = |p| {
        use lean_types::lean::data::lsp::language_features::InlayHintParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceSignatureHelpParams`.
    inst_file_source_signature_help_params: lean_types::lean::data::lsp::language_features::SignatureHelpParams = |p| {
        use lean_types::lean::data::lsp::language_features::SignatureHelpParamsApi as _;
        tdpp_uri(p.to_text_document_position_params())
    };
    /// `Lean.Lsp.instFileSourceDocumentColorParams`.
    inst_file_source_document_color_params: lean_types::lean::data::lsp::language_features::DocumentColorParams = |p| {
        use lean_types::lean::data::lsp::language_features::DocumentColorParamsApi as _;
        p.text_document().uri().clone()
    };
    /// `Lean.Lsp.instFileSourceCompletionItem`: `CompletionItem.getFileSource!`.
    inst_file_source_completion_item: CompletionItem = |item| completion_item_get_file_source_bang(item.clone());
}
