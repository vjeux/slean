//! Lean module `Lean.Data.Lsp.CodeActions`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.CodeAction")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "workDoneToken?", get = to_work_done_progress_params.work_done_token_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "partialResultToken?", get = to_partial_result_params.partial_result_token_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "title", get = title, ty = lean_obj::LString)]
#[lean(field = "kind?", get = kind_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "diagnostics?", get = diagnostics_q, ty = crate::Option<lean_obj::LArray<crate::lean::data::lsp::diagnostics::DiagnosticWith<lean_obj::LString>>>)]
#[lean(field = "isPreferred?", get = is_preferred_q, ty = crate::Option<crate::Boxed<bool>>)]
#[lean(field = "disabled?", get = disabled_q, ty = crate::Option<CodeActionDisabled>)]
#[lean(field = "edit?", get = edit_q, ty = crate::Option<crate::lean::data::lsp::basic::WorkspaceEdit>)]
#[lean(field = "command?", get = command_q, ty = crate::Option<crate::lean::data::lsp::basic::Command>)]
#[lean(field = "data?", get = data_q, ty = crate::Option<crate::lean::data::json::basic::Json>)]
#[lean(mk = <CodeAction as CodeActionApi>::mk(<crate::lean::data::lsp::basic::WorkDoneProgressParams as crate::lean::data::lsp::basic::WorkDoneProgressParamsApi>::mk(work_done_token_q), <crate::lean::data::lsp::basic::PartialResultParams as crate::lean::data::lsp::basic::PartialResultParamsApi>::mk(partial_result_token_q), title, kind_q, diagnostics_q, is_preferred_q, disabled_q, edit_q, command_q, data_q))]
pub struct CodeAction {
    to_work_done_progress_params: crate::lean::data::lsp::basic::WorkDoneProgressParams,
    to_partial_result_params: crate::lean::data::lsp::basic::PartialResultParams,
    title: lean_obj::LString,
    #[lean("kind?")]
    kind_q: crate::Option<lean_obj::LString>,
    #[lean("diagnostics?")]
    diagnostics_q: crate::Option<
        lean_obj::LArray<crate::lean::data::lsp::diagnostics::DiagnosticWith<lean_obj::LString>>,
    >,
    #[lean("isPreferred?")]
    is_preferred_q: crate::Option<crate::Boxed<bool>>,
    #[lean("disabled?")]
    disabled_q: crate::Option<CodeActionDisabled>,
    #[lean("edit?")]
    edit_q: crate::Option<crate::lean::data::lsp::basic::WorkspaceEdit>,
    #[lean("command?")]
    command_q: crate::Option<crate::lean::data::lsp::basic::Command>,
    #[lean("data?")]
    data_q: crate::Option<crate::lean::data::json::basic::Json>,
}

#[lean_obj::lean_struct("Lean.Lsp.CodeActionClientCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
pub struct CodeActionClientCapabilities {
    #[lean("dynamicRegistration?")]
    dynamic_registration_q: crate::Option<crate::Boxed<bool>>,
    #[lean("isPreferredSupport?")]
    is_preferred_support_q: crate::Option<crate::Boxed<bool>>,
    #[lean("disabledSupport?")]
    disabled_support_q: crate::Option<crate::Boxed<bool>>,
    #[lean("dataSupport?")]
    data_support_q: crate::Option<crate::Boxed<bool>>,
    #[lean("honorsChangeAnnotations?")]
    honors_change_annotations_q: crate::Option<crate::Boxed<bool>>,
    #[lean("codeActionLiteralSupport?")]
    code_action_literal_support_q: crate::Option<CodeActionLiteralSupport>,
    #[lean("resolveSupport?")]
    resolve_support_q: crate::Option<crate::lean::data::lsp::basic::ResolveSupport>,
}

#[lean_obj::lean_struct("Lean.Lsp.CodeActionContext")]
#[derive(LeanToJson, LeanFromJson)]
pub struct CodeActionContext {
    diagnostics:
        lean_obj::LArray<crate::lean::data::lsp::diagnostics::DiagnosticWith<lean_obj::LString>>,
    #[lean("only?")]
    only_q: crate::Option<lean_obj::LArray<lean_obj::LString>>,
    #[lean("triggerKind?")]
    trigger_kind_q: crate::Option<crate::Boxed<CodeActionTriggerKind>>,
}

#[lean_obj::lean_struct("Lean.Lsp.CodeActionDisabled", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct CodeActionDisabled {
    reason: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Lsp.CodeActionLiteralSupport", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct CodeActionLiteralSupport {
    code_action_kind: CodeActionLiteralSupportValueSet,
}

#[lean_obj::lean_struct("Lean.Lsp.CodeActionLiteralSupportValueSet", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct CodeActionLiteralSupportValueSet {
    value_set: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.CodeActionOptions")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "workDoneProgress", get = to_work_done_progress_options, ty = bool)]
#[lean(field = "codeActionKinds?", get = code_action_kinds_q, ty = crate::Option<lean_obj::LArray<lean_obj::LString>>)]
#[lean(field = "resolveProvider?", get = resolve_provider_q, ty = crate::Option<crate::Boxed<bool>>)]
pub struct CodeActionOptions {
    to_work_done_progress_options: bool,
    #[lean("codeActionKinds?")]
    code_action_kinds_q: crate::Option<lean_obj::LArray<lean_obj::LString>>,
    #[lean("resolveProvider?")]
    resolve_provider_q: crate::Option<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Lean.Lsp.CodeActionParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "workDoneToken?", get = to_work_done_progress_params.work_done_token_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "partialResultToken?", get = to_partial_result_params.partial_result_token_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "textDocument", get = text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "range", get = range, ty = crate::lean::data::lsp::basic_aux::Range)]
#[lean(field = "context", get = context, ty = CodeActionContext)]
#[lean(mk = <CodeActionParams as CodeActionParamsApi>::mk(<crate::lean::data::lsp::basic::WorkDoneProgressParams as crate::lean::data::lsp::basic::WorkDoneProgressParamsApi>::mk(work_done_token_q), <crate::lean::data::lsp::basic::PartialResultParams as crate::lean::data::lsp::basic::PartialResultParamsApi>::mk(partial_result_token_q), text_document, range, context))]
pub struct CodeActionParams {
    to_work_done_progress_params: crate::lean::data::lsp::basic::WorkDoneProgressParams,
    to_partial_result_params: crate::lean::data::lsp::basic::PartialResultParams,
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
    range: crate::lean::data::lsp::basic_aux::Range,
    context: CodeActionContext,
}

#[lean_obj::lean_enum("Lean.Lsp.CodeActionTriggerKind")]
pub enum CodeActionTriggerKind {
    Invoked,
    Automatic,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CodeAction;
    pub struct CodeActionClientCapabilities;
    pub struct CodeActionContext;
    pub struct CodeActionDisabled;
    pub struct CodeActionLiteralSupport;
    pub struct CodeActionLiteralSupportValueSet;
    pub struct CodeActionOptions;
    pub struct CodeActionParams;
}
