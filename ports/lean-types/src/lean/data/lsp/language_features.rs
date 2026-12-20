//! Lean module `Lean.Data.Lsp.LanguageFeatures`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lean.Lsp.CallHierarchyIncomingCall")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = <CallHierarchyIncomingCall as CallHierarchyIncomingCallApi>::mk(<CallHierarchyItem as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::lean::data::lsp::basic_aux::Range>>::new()))]
pub struct CallHierarchyIncomingCall {
    from: CallHierarchyItem,
    from_ranges: lean_obj::LArray<crate::lean::data::lsp::basic_aux::Range>,
}

#[lean_obj::lean_struct("Lean.Lsp.CallHierarchyIncomingCallsParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct CallHierarchyIncomingCallsParams {
    item: CallHierarchyItem,
}

#[lean_obj::lean_struct("Lean.Lsp.CallHierarchyItem")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = <CallHierarchyItem as CallHierarchyItemApi>::mk(lean_obj::LString::new(""), <SymbolKind as crate::derive::Inhabited>::default_value(), <crate::Option<lean_obj::LArray<SymbolTag>> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), lean_obj::LString::new(""), <crate::lean::data::lsp::basic_aux::Range as crate::derive::Inhabited>::default_value(), <crate::lean::data::lsp::basic_aux::Range as crate::derive::Inhabited>::default_value(), <crate::Option<crate::lean::data::json::basic::Json> as crate::OptionApi<_>>::none()))]
pub struct CallHierarchyItem {
    name: lean_obj::LString,
    #[lean(scalar = u8)]
    kind: SymbolKind,
    #[lean("tags?")]
    tags_q: crate::Option<lean_obj::LArray<SymbolTag>>,
    #[lean("detail?")]
    detail_q: crate::Option<lean_obj::LString>,
    uri: lean_obj::LString,
    range: crate::lean::data::lsp::basic_aux::Range,
    selection_range: crate::lean::data::lsp::basic_aux::Range,
    #[lean("data?")]
    data_q: crate::Option<crate::lean::data::json::basic::Json>,
}

#[lean_obj::lean_struct("Lean.Lsp.CallHierarchyOutgoingCall")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = <CallHierarchyOutgoingCall as CallHierarchyOutgoingCallApi>::mk(<CallHierarchyItem as crate::derive::Inhabited>::default_value(), <lean_obj::LArray<crate::lean::data::lsp::basic_aux::Range>>::new()))]
pub struct CallHierarchyOutgoingCall {
    to: CallHierarchyItem,
    from_ranges: lean_obj::LArray<crate::lean::data::lsp::basic_aux::Range>,
}

#[lean_obj::lean_struct("Lean.Lsp.CallHierarchyOutgoingCallsParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct CallHierarchyOutgoingCallsParams {
    item: CallHierarchyItem,
}

#[lean_obj::lean_struct("Lean.Lsp.CallHierarchyPrepareParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <CallHierarchyPrepareParams as CallHierarchyPrepareParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct CallHierarchyPrepareParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

#[lean_obj::lean_struct("Lean.Lsp.Color")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct Color {
    red: f64,
    green: f64,
    blue: f64,
    alpha: f64,
}

#[lean_obj::lean_struct("Lean.Lsp.ColorInformation")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ColorInformation {
    range: crate::lean::data::lsp::basic_aux::Range,
    color: Color,
}

#[lean_obj::lean_enum("Lean.Lsp.CompletionIdentifier")]
#[derive(LeanBEq, LeanHashable)]
pub enum CompletionIdentifier {
    Const {
        decl_name: crate::init::prelude::Name,
    },
    Fvar {
        id: crate::lean::expr::FVarId,
    },
}

#[lean_obj::lean_struct("Lean.Lsp.CompletionItem")]
#[derive(LeanToJson, LeanFromJson, LeanHashable, LeanInhabited)]
#[lean(default = <CompletionItem as CompletionItemApi>::mk(lean_obj::LString::new(""), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::data::lsp::basic::MarkupContent> as crate::OptionApi<_>>::none(), <crate::Option<crate::Boxed<CompletionItemKind>> as crate::OptionApi<_>>::none(), <crate::Option<InsertReplaceEdit> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::data::json::basic::Json> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LArray<CompletionItemTag>> as crate::OptionApi<_>>::none()))]
pub struct CompletionItem {
    label: lean_obj::LString,
    #[lean("detail?")]
    detail_q: crate::Option<lean_obj::LString>,
    #[lean("documentation?")]
    documentation_q: crate::Option<crate::lean::data::lsp::basic::MarkupContent>,
    #[lean("kind?")]
    kind_q: crate::Option<crate::Boxed<CompletionItemKind>>,
    #[lean("textEdit?")]
    text_edit_q: crate::Option<InsertReplaceEdit>,
    #[lean("sortText?")]
    sort_text_q: crate::Option<lean_obj::LString>,
    #[lean("data?")]
    data_q: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("tags?")]
    tags_q: crate::Option<lean_obj::LArray<CompletionItemTag>>,
}

#[lean_obj::lean_enum("Lean.Lsp.CompletionItemKind")]
#[derive(LeanHashable, LeanRepr, LeanInhabited)]
#[lean(default = crate::lean::data::lsp::language_features::CompletionItemKind::Text)]
pub enum CompletionItemKind {
    Text,
    Method,
    Function,
    Constructor,
    Field,
    Variable,
    Class,
    Interface,
    Module,
    Property,
    Unit,
    Value,
    Enum,
    Keyword,
    Snippet,
    Color,
    File,
    Reference,
    Folder,
    EnumMember,
    Constant,
    Struct,
    Event,
    Operator,
    TypeParameter,
}

#[lean_obj::lean_enum("Lean.Lsp.CompletionItemTag", inductive)]
#[derive(LeanHashable, LeanRepr, LeanInhabited)]
#[lean(owned(Hashable))]
#[lean(default = <CompletionItemTag as CompletionItemTagApi>::deprecated())]
pub enum CompletionItemTag {
    Deprecated,
}

#[lean_obj::lean_struct("Lean.Lsp.CompletionList")]
#[derive(LeanToJson, LeanFromJson)]
pub struct CompletionList {
    is_incomplete: bool,
    items: lean_obj::LArray<CompletionItem>,
}

#[lean_obj::lean_struct("Lean.Lsp.CompletionOptions")]
#[derive(LeanToJson, LeanFromJson)]
pub struct CompletionOptions {
    #[lean("triggerCharacters?")]
    trigger_characters_q: crate::Option<lean_obj::LArray<lean_obj::LString>>,
    #[lean("allCommitCharacters?")]
    all_commit_characters_q: crate::Option<lean_obj::LArray<lean_obj::LString>>,
    resolve_provider: bool,
}

#[lean_obj::lean_struct("Lean.Lsp.CompletionParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <CompletionParams as CompletionParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct CompletionParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

#[lean_obj::lean_struct("Lean.Lsp.DeclarationParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <DeclarationParams as DeclarationParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct DeclarationParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

#[lean_obj::lean_struct("Lean.Lsp.DefinitionParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <DefinitionParams as DefinitionParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct DefinitionParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

/// `Lean.Lsp.DocumentColorOptions`, represented by its field `toWorkDoneProgressOptions`.
pub type DocumentColorOptions = bool;

#[lean_obj::lean_struct("Lean.Lsp.DocumentColorParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "workDoneToken?", get = to_work_done_progress_params.work_done_token_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "partialResultToken?", get = to_partial_result_params.partial_result_token_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "textDocument", get = text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(mk = <DocumentColorParams as DocumentColorParamsApi>::mk(<crate::lean::data::lsp::basic::WorkDoneProgressParams as crate::lean::data::lsp::basic::WorkDoneProgressParamsApi>::mk(work_done_token_q), <crate::lean::data::lsp::basic::PartialResultParams as crate::lean::data::lsp::basic::PartialResultParamsApi>::mk(partial_result_token_q), text_document))]
pub struct DocumentColorParams {
    to_work_done_progress_params: crate::lean::data::lsp::basic::WorkDoneProgressParams,
    to_partial_result_params: crate::lean::data::lsp::basic::PartialResultParams,
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
}

#[lean_obj::lean_struct("Lean.Lsp.DocumentHighlight")]
#[derive(LeanToJson)]
pub struct DocumentHighlight {
    range: crate::lean::data::lsp::basic_aux::Range,
    #[lean("kind?")]
    kind_q: crate::Option<crate::Boxed<DocumentHighlightKind>>,
}

#[lean_obj::lean_enum("Lean.Lsp.DocumentHighlightKind")]
pub enum DocumentHighlightKind {
    Text,
    Read,
    Write,
}

#[lean_obj::lean_struct("Lean.Lsp.DocumentHighlightParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <DocumentHighlightParams as DocumentHighlightParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct DocumentHighlightParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

#[lean_obj::lean_struct("Lean.Lsp.DocumentSymbol")]
pub struct DocumentSymbol {
    sym: DocumentSymbolAux<DocumentSymbol>,
}

#[lean_obj::lean_struct("Lean.Lsp.DocumentSymbolAux")]
#[derive(LeanToJson, LeanFromJson)]
pub struct DocumentSymbolAux<T0> {
    name: lean_obj::LString,
    #[lean("detail?")]
    detail_q: crate::Option<lean_obj::LString>,
    #[lean(scalar = u8)]
    kind: SymbolKind,
    range: crate::lean::data::lsp::basic_aux::Range,
    selection_range: crate::lean::data::lsp::basic_aux::Range,
    #[lean("children?")]
    children_q: crate::Option<lean_obj::LArray<T0>>,
}

#[lean_obj::lean_struct("Lean.Lsp.DocumentSymbolParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct DocumentSymbolParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
}

#[lean_obj::lean_struct("Lean.Lsp.DocumentSymbolResult", trivial)]
pub struct DocumentSymbolResult {
    syms: lean_obj::LArray<DocumentSymbol>,
}

#[lean_obj::lean_struct("Lean.Lsp.FoldingRange")]
#[derive(LeanToJson)]
pub struct FoldingRange {
    start_line: lean_obj::Nat,
    end_line: lean_obj::Nat,
    #[lean("kind?")]
    kind_q: crate::Option<crate::Boxed<FoldingRangeKind>>,
}

#[lean_obj::lean_enum("Lean.Lsp.FoldingRangeKind")]
#[lean(skip(Elim))]
pub enum FoldingRangeKind {
    Comment,
    Imports,
    Region,
    Proof,
}

#[lean_obj::lean_struct("Lean.Lsp.FoldingRangeParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct FoldingRangeParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
}

#[lean_obj::lean_struct("Lean.Lsp.Hover")]
#[derive(LeanToJson, LeanFromJson)]
pub struct Hover {
    contents: crate::lean::data::lsp::basic::MarkupContent,
    #[lean("range?")]
    range_q: crate::Option<crate::lean::data::lsp::basic_aux::Range>,
}

#[lean_obj::lean_struct("Lean.Lsp.HoverParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <HoverParams as HoverParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct HoverParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

#[lean_obj::lean_struct("Lean.Lsp.InlayHint")]
#[derive(LeanToJson, LeanFromJson)]
pub struct InlayHint {
    position: crate::lean::data::lsp::basic_aux::Position,
    label: InlayHintLabel,
    #[lean("kind?")]
    kind_q: crate::Option<crate::Boxed<InlayHintKind>>,
    #[lean("textEdits?")]
    text_edits_q: crate::Option<lean_obj::LArray<crate::lean::data::lsp::basic::TextEdit>>,
    #[lean("tooltip?")]
    tooltip_q: crate::Option<InlayHintTooltip>,
    #[lean("paddingLeft?")]
    padding_left_q: crate::Option<crate::Boxed<bool>>,
    #[lean("paddingRight?")]
    padding_right_q: crate::Option<crate::Boxed<bool>>,
    #[lean("data?")]
    data_q: crate::Option<crate::lean::data::json::basic::Json>,
}

#[lean_obj::lean_struct("Lean.Lsp.InlayHintClientCapabilities")]
#[derive(LeanToJson, LeanFromJson)]
pub struct InlayHintClientCapabilities {
    #[lean("dynamicRegistration?")]
    dynamic_registration_q: crate::Option<crate::Boxed<bool>>,
    #[lean("resolveSupport?")]
    resolve_support_q: crate::Option<crate::lean::data::lsp::basic::ResolveSupport>,
}

#[lean_obj::lean_enum("Lean.Lsp.InlayHintKind")]
pub enum InlayHintKind {
    Type,
    Parameter,
}

#[lean_obj::lean_enum("Lean.Lsp.InlayHintLabel")]
pub enum InlayHintLabel {
    Name {
        n: lean_obj::LString,
    },
    Parts {
        p: lean_obj::LArray<InlayHintLabelPart>,
    },
}

#[lean_obj::lean_struct("Lean.Lsp.InlayHintLabelPart")]
#[derive(LeanToJson, LeanFromJson)]
pub struct InlayHintLabelPart {
    value: lean_obj::LString,
    #[lean("tooltip?")]
    tooltip_q: crate::Option<InlayHintTooltip>,
    #[lean("location?")]
    location_q: crate::Option<crate::lean::data::lsp::basic::Location>,
    #[lean("command?")]
    command_q: crate::Option<crate::lean::data::lsp::basic::Command>,
}

#[lean_obj::lean_struct("Lean.Lsp.InlayHintOptions")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
#[lean(field = "workDoneProgress", get = to_work_done_progress_options, ty = bool)]
#[lean(field = "resolveProvider?", get = resolve_provider_q, ty = crate::Option<crate::Boxed<bool>>)]
pub struct InlayHintOptions {
    to_work_done_progress_options: bool,
    #[lean("resolveProvider?")]
    resolve_provider_q: crate::Option<crate::Boxed<bool>>,
}

#[lean_obj::lean_struct("Lean.Lsp.InlayHintParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "workDoneToken?", get = to_work_done_progress_params.work_done_token_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "textDocument", get = text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "range", get = range, ty = crate::lean::data::lsp::basic_aux::Range)]
#[lean(mk = <InlayHintParams as InlayHintParamsApi>::mk(<crate::lean::data::lsp::basic::WorkDoneProgressParams as crate::lean::data::lsp::basic::WorkDoneProgressParamsApi>::mk(work_done_token_q), text_document, range))]
pub struct InlayHintParams {
    to_work_done_progress_params: crate::lean::data::lsp::basic::WorkDoneProgressParams,
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
    range: crate::lean::data::lsp::basic_aux::Range,
}

#[lean_obj::lean_enum("Lean.Lsp.InlayHintTooltip")]
pub enum InlayHintTooltip {
    Plaintext {
        text: lean_obj::LString,
    },
    Markdown {
        markup: crate::lean::data::lsp::basic::MarkupContent,
    },
}

#[lean_obj::lean_struct("Lean.Lsp.InsertReplaceEdit")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanHashable)]
pub struct InsertReplaceEdit {
    new_text: lean_obj::LString,
    insert: crate::lean::data::lsp::basic_aux::Range,
    replace: crate::lean::data::lsp::basic_aux::Range,
}

#[lean_obj::lean_struct("Lean.Lsp.ParameterInformation")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ParameterInformation {
    label: ParameterInformationLabel,
    #[lean("documentation?")]
    documentation_q: crate::Option<crate::lean::data::lsp::basic::MarkupContent>,
}

#[lean_obj::lean_enum("Lean.Lsp.ParameterInformationLabel")]
pub enum ParameterInformationLabel {
    Name {
        name: lean_obj::LString,
    },
    Range {
        start_utf16_offset: lean_obj::Nat,
        end_utf16_offset: lean_obj::Nat,
    },
}

#[lean_obj::lean_struct("Lean.Lsp.PrepareRenameParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <PrepareRenameParams as PrepareRenameParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct PrepareRenameParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

/// `Lean.Lsp.ReferenceContext`, represented by its field `includeDeclaration`.
pub type ReferenceContext = bool;

#[lean_obj::lean_struct("Lean.Lsp.ReferenceParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(field = "context", get = context, ty = bool, via = ReferenceContextJson)]
#[lean(mk = <ReferenceParams as ReferenceParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position), context))]
pub struct ReferenceParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
    context: bool,
}

/// `Lean.Lsp.RenameOptions`, represented by its field `prepareProvider`.
pub type RenameOptions = bool;

#[lean_obj::lean_struct("Lean.Lsp.RenameParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(field = "newName", get = new_name, ty = lean_obj::LString)]
#[lean(mk = <RenameParams as RenameParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position), new_name))]
pub struct RenameParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
    new_name: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Lsp.ResolvableCompletionItem")]
#[derive(LeanHashable, LeanInhabited, LeanToJson, LeanFromJson)]
#[lean(default = <ResolvableCompletionItem as ResolvableCompletionItemApi>::mk(lean_obj::LString::new(""), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<crate::lean::data::lsp::basic::MarkupContent> as crate::OptionApi<_>>::none(), <crate::Option<crate::Boxed<CompletionItemKind>> as crate::OptionApi<_>>::none(), <crate::Option<InsertReplaceEdit> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LString> as crate::OptionApi<_>>::none(), <crate::Option<ResolvableCompletionItemData> as crate::OptionApi<_>>::none(), <crate::Option<lean_obj::LArray<CompletionItemTag>> as crate::OptionApi<_>>::none()))]
#[lean(field = "label", get = label, ty = lean_obj::LString)]
#[lean(field = "detail?", get = detail_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "documentation?", get = documentation_q, ty = crate::Option<crate::lean::data::lsp::basic::MarkupContent>)]
#[lean(field = "kind?", get = kind_q, ty = crate::Option<crate::Boxed<crate::lean::data::lsp::language_features::CompletionItemKind>>)]
#[lean(field = "textEdit?", get = text_edit_q, ty = crate::Option<crate::lean::data::lsp::language_features::InsertReplaceEdit>)]
#[lean(field = "sortText?", get = sort_text_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "data?", get = data_q, ty = crate::Option<crate::lean::data::lsp::language_features::ResolvableCompletionItemData>)]
#[lean(field = "tags?", get = tags_q, ty = crate::Option<lean_obj::LArray<crate::lean::data::lsp::language_features::CompletionItemTag>>)]
#[lean(mk = <crate::lean::data::lsp::language_features::ResolvableCompletionItem as crate::lean::data::lsp::language_features::ResolvableCompletionItemApi>::mk(label, detail_q, documentation_q, kind_q, text_edit_q, sort_text_q, data_q, tags_q))]
pub struct ResolvableCompletionItem {
    label: lean_obj::LString,
    #[lean("detail?")]
    detail_q: crate::Option<lean_obj::LString>,
    #[lean("documentation?")]
    documentation_q: crate::Option<crate::lean::data::lsp::basic::MarkupContent>,
    #[lean("kind?")]
    kind_q: crate::Option<crate::Boxed<CompletionItemKind>>,
    #[lean("textEdit?")]
    text_edit_q: crate::Option<InsertReplaceEdit>,
    #[lean("sortText?")]
    sort_text_q: crate::Option<lean_obj::LString>,
    #[lean("data?")]
    data_q: crate::Option<ResolvableCompletionItemData>,
    #[lean("tags?")]
    tags_q: crate::Option<lean_obj::LArray<CompletionItemTag>>,
}

#[lean_obj::lean_struct("Lean.Lsp.ResolvableCompletionItemData")]
#[derive(LeanBEq, LeanHashable)]
pub struct ResolvableCompletionItemData {
    uri: lean_obj::LString,
    pos: crate::lean::data::lsp::basic_aux::Position,
    #[lean("cPos?")]
    c_pos_q: crate::Option<lean_obj::Nat>,
    #[lean("id?")]
    id_q: crate::Option<CompletionIdentifier>,
}

#[lean_obj::lean_struct("Lean.Lsp.ResolvableCompletionList")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "isIncomplete", get = is_incomplete, ty = bool)]
#[lean(field = "items", get = items, ty = lean_obj::LArray<crate::lean::data::lsp::language_features::ResolvableCompletionItem>)]
#[lean(mk = <crate::lean::data::lsp::language_features::ResolvableCompletionList as crate::lean::data::lsp::language_features::ResolvableCompletionListApi>::mk(is_incomplete, items))]
pub struct ResolvableCompletionList {
    is_incomplete: bool,
    items: lean_obj::LArray<ResolvableCompletionItem>,
}

#[lean_obj::lean_enum("Lean.Lsp.SemanticTokenModifier")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanHashable, LeanRepr)]
#[lean(skip(Elim))]
pub enum SemanticTokenModifier {
    Declaration,
    Definition,
    Readonly,
    Static,
    Deprecated,
    Abstract,
    Async,
    Modification,
    Documentation,
    DefaultLibrary,
    MarkupBold,
    MarkupItalic,
    MarkupSyntax,
}

#[lean_obj::lean_struct(
    "Lean.Lsp.SemanticTokenModifiers",
    ctor = "_private.Lean.Data.Lsp.LanguageFeatures.0.Lean.Lsp.SemanticTokenModifiers.mk",
    trivial
)]
#[derive(LeanHashable, LeanInhabited, LeanDecidableEq, LeanBEq)]
#[lean(default = <SemanticTokenModifiers as SemanticTokenModifiersApi>::mk(lean_obj::Nat::from_u64(0)))]
#[lean(skip(BEq))]
pub struct SemanticTokenModifiers {
    to_bits: lean_obj::Nat,
}

#[lean_obj::lean_enum("Lean.Lsp.SemanticTokenType")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanHashable)]
#[lean(skip(Elim))]
pub enum SemanticTokenType {
    Keyword,
    Variable,
    Property,
    Function,
    Namespace,
    Type,
    Class,
    Enum,
    Interface,
    Struct,
    TypeParameter,
    Parameter,
    EnumMember,
    Event,
    Method,
    Macro,
    Modifier,
    Comment,
    String,
    Number,
    Regexp,
    Operator,
    Decorator,
    LeanSorryLike,
    MarkupText,
    MarkupHeading,
    MarkupQuote,
    MarkupList,
    MarkupInlineCode,
    MarkupCodeBlock,
    MarkupUrl,
    MarkupCrossReference,
}

#[lean_obj::lean_struct("Lean.Lsp.SemanticTokens")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SemanticTokens {
    #[lean("resultId?")]
    result_id_q: crate::Option<lean_obj::LString>,
    data: lean_obj::LArray<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Lsp.SemanticTokensLegend")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SemanticTokensLegend {
    token_types: lean_obj::LArray<lean_obj::LString>,
    token_modifiers: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.SemanticTokensOptions")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SemanticTokensOptions {
    legend: SemanticTokensLegend,
    range: bool,
    full: bool,
}

#[lean_obj::lean_struct("Lean.Lsp.SemanticTokensParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct SemanticTokensParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
}

#[lean_obj::lean_struct("Lean.Lsp.SemanticTokensRangeParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SemanticTokensRangeParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
    range: crate::lean::data::lsp::basic_aux::Range,
}

#[lean_obj::lean_struct("Lean.Lsp.SignatureHelp")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SignatureHelp {
    signatures: lean_obj::LArray<SignatureInformation>,
    #[lean("activeSignature?")]
    active_signature_q: crate::Option<lean_obj::Nat>,
    #[lean("activeParameter?")]
    active_parameter_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Lsp.SignatureHelpContext")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SignatureHelpContext {
    #[lean(scalar = u8)]
    trigger_kind: SignatureHelpTriggerKind,
    #[lean("triggerCharacter?")]
    trigger_character_q: crate::Option<lean_obj::LString>,
    is_retrigger: bool,
    #[lean("activeSignatureHelp?")]
    active_signature_help_q: crate::Option<SignatureHelp>,
}

#[lean_obj::lean_struct("Lean.Lsp.SignatureHelpOptions")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "workDoneProgress", get = to_work_done_progress_options, ty = bool)]
#[lean(field = "triggerCharacters?", get = trigger_characters_q, ty = crate::Option<lean_obj::LArray<lean_obj::LString>>)]
#[lean(field = "retriggerCharacters?", get = retrigger_characters_q, ty = crate::Option<lean_obj::LArray<lean_obj::LString>>)]
pub struct SignatureHelpOptions {
    to_work_done_progress_options: bool,
    #[lean("triggerCharacters?")]
    trigger_characters_q: crate::Option<lean_obj::LArray<lean_obj::LString>>,
    #[lean("retriggerCharacters?")]
    retrigger_characters_q: crate::Option<lean_obj::LArray<lean_obj::LString>>,
}

#[lean_obj::lean_struct("Lean.Lsp.SignatureHelpParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(field = "workDoneToken?", get = to_work_done_progress_params.work_done_token_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "context?", get = context_q, ty = crate::Option<SignatureHelpContext>)]
#[lean(mk = <SignatureHelpParams as SignatureHelpParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position), <crate::lean::data::lsp::basic::WorkDoneProgressParams as crate::lean::data::lsp::basic::WorkDoneProgressParamsApi>::mk(work_done_token_q), context_q))]
pub struct SignatureHelpParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
    to_work_done_progress_params: crate::lean::data::lsp::basic::WorkDoneProgressParams,
    #[lean("context?")]
    context_q: crate::Option<SignatureHelpContext>,
}

#[lean_obj::lean_enum("Lean.Lsp.SignatureHelpTriggerKind")]
pub enum SignatureHelpTriggerKind {
    Invoked,
    TriggerCharacter,
    ContentChange,
}

#[lean_obj::lean_struct("Lean.Lsp.SignatureInformation")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SignatureInformation {
    label: lean_obj::LString,
    #[lean("documentation?")]
    documentation_q: crate::Option<crate::lean::data::lsp::basic::MarkupContent>,
    #[lean("parameters?")]
    parameters_q: crate::Option<lean_obj::LArray<ParameterInformation>>,
    #[lean("activeParameter?")]
    active_parameter_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Lsp.SymbolInformation")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SymbolInformation {
    name: lean_obj::LString,
    #[lean(scalar = u8)]
    kind: SymbolKind,
    tags: lean_obj::LArray<SymbolTag>,
    location: crate::lean::data::lsp::basic::Location,
    #[lean("containerName?")]
    container_name_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_enum("Lean.Lsp.SymbolKind")]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(default = crate::lean::data::lsp::language_features::SymbolKind::File)]
pub enum SymbolKind {
    File,
    Module,
    Namespace,
    Package,
    Class,
    Method,
    Property,
    Field,
    Constructor,
    Enum,
    Interface,
    Function,
    Variable,
    Constant,
    String,
    Number,
    Boolean,
    Array,
    Object,
    Key,
    Null,
    EnumMember,
    Struct,
    Event,
    Operator,
    TypeParameter,
}

#[lean_obj::lean_enum("Lean.Lsp.SymbolTag", inductive)]
#[derive(LeanBEq, LeanHashable, LeanInhabited)]
#[lean(owned(BEq), owned(Hashable))]
#[lean(default = <SymbolTag as SymbolTagApi>::deprecated())]
pub enum SymbolTag {
    Deprecated,
}

#[lean_obj::lean_struct("Lean.Lsp.TypeDefinitionParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = to_text_document_position_params.text_document, ty = crate::lean::data::lsp::basic::TextDocumentIdentifier)]
#[lean(field = "position", get = to_text_document_position_params.position, ty = crate::lean::data::lsp::basic_aux::Position)]
#[lean(mk = <TypeDefinitionParams as TypeDefinitionParamsApi>::mk(<crate::lean::data::lsp::basic::TextDocumentPositionParams as crate::lean::data::lsp::basic::TextDocumentPositionParamsApi>::mk(text_document, position)))]
pub struct TypeDefinitionParams {
    to_text_document_position_params: crate::lean::data::lsp::basic::TextDocumentPositionParams,
}

#[lean_obj::lean_struct("Lean.Lsp.WorkspaceSymbolParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct WorkspaceSymbolParams {
    query: lean_obj::LString,
}

/// `Lean.Lsp.DocumentColorOptions`'s derived JSON, the object with its one field. `Lean.Lsp.DocumentColorOptions` is its `bool` in Rust,
/// so other types' fields reach it through this wrapper (lean-derive's `via`, spec 002 FR17).
pub struct DocumentColorOptionsJson(pub bool);

impl From<bool> for DocumentColorOptionsJson {
    fn from(v: bool) -> Self {
        Self(v)
    }
}

impl From<DocumentColorOptionsJson> for bool {
    fn from(w: DocumentColorOptionsJson) -> Self {
        w.0
    }
}

impl crate::derive::ToJson for DocumentColorOptionsJson {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::mk_obj(vec![(
            lean_obj::LString::new("workDoneProgress"),
            crate::derive::ToJson::to_json::<R>(&self.0),
        )])
    }
}

impl crate::derive::FromJson for DocumentColorOptionsJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        crate::derive::field_error(
            crate::derive::get_obj_val_as::<R, bool>(j, "workDoneProgress"),
            "Lean.Lsp.DocumentColorOptions",
            "workDoneProgress",
        )
        .map(Self)
    }
}

/// `Lean.Lsp.ReferenceContext`'s derived JSON, the object with its one field. `Lean.Lsp.ReferenceContext` is its `bool` in Rust,
/// so other types' fields reach it through this wrapper (lean-derive's `via`, spec 002 FR17).
pub struct ReferenceContextJson(pub bool);

impl From<bool> for ReferenceContextJson {
    fn from(v: bool) -> Self {
        Self(v)
    }
}

impl From<ReferenceContextJson> for bool {
    fn from(w: ReferenceContextJson) -> Self {
        w.0
    }
}

impl crate::derive::ToJson for ReferenceContextJson {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::mk_obj(vec![(
            lean_obj::LString::new("includeDeclaration"),
            crate::derive::ToJson::to_json::<R>(&self.0),
        )])
    }
}

impl crate::derive::FromJson for ReferenceContextJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        crate::derive::field_error(
            crate::derive::get_obj_val_as::<R, bool>(j, "includeDeclaration"),
            "Lean.Lsp.ReferenceContext",
            "includeDeclaration",
        )
        .map(Self)
    }
}

/// `Lean.Lsp.RenameOptions`'s derived JSON, the object with its one field. `Lean.Lsp.RenameOptions` is its `bool` in Rust,
/// so other types' fields reach it through this wrapper (lean-derive's `via`, spec 002 FR17).
pub struct RenameOptionsJson(pub bool);

impl From<bool> for RenameOptionsJson {
    fn from(v: bool) -> Self {
        Self(v)
    }
}

impl From<RenameOptionsJson> for bool {
    fn from(w: RenameOptionsJson) -> Self {
        w.0
    }
}

impl crate::derive::ToJson for RenameOptionsJson {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::mk_obj(vec![(
            lean_obj::LString::new("prepareProvider"),
            crate::derive::ToJson::to_json::<R>(&self.0),
        )])
    }
}

impl crate::derive::FromJson for RenameOptionsJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        crate::derive::field_error(
            crate::derive::get_obj_val_as::<R, bool>(j, "prepareProvider"),
            "Lean.Lsp.RenameOptions",
            "prepareProvider",
        )
        .map(Self)
    }
}

/// `Hash`/`Eq` of [`CallHierarchyItem`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::CallHierarchyItem {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<CallHierarchyItem as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <CallHierarchyItem as lean_obj::Value>::cast_ref(a),
            <CallHierarchyItem as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`CompletionIdentifier`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::CompletionIdentifier {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<CompletionIdentifier as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <CompletionIdentifier as lean_obj::Value>::cast_ref(a),
            <CompletionIdentifier as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`CompletionItem`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::CompletionItem {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Lsp_instHashableCompletionItem_hash(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Lsp_instBEqCompletionItem_beq(a, b)
    }
}

/// `Hash`/`Eq` of [`InsertReplaceEdit`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::InsertReplaceEdit {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<InsertReplaceEdit as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <InsertReplaceEdit as lean_obj::Value>::cast_ref(a),
            <InsertReplaceEdit as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`ResolvableCompletionItem`] from Lean's instances (spec 016).
impl lean_obj::HashEq for kinds::ResolvableCompletionItem {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        lean_glue::instances::l_Lean_Lsp_instHashableResolvableCompletionItem_hash(o)
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        lean_glue::instances::l_Lean_Lsp_instBEqResolvableCompletionItem_beq(a, b)
    }
}

/// `Hash`/`Eq` of [`ResolvableCompletionItemData`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::ResolvableCompletionItemData {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<ResolvableCompletionItemData as lean_obj::Value>::cast_ref(
            o,
        ))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <ResolvableCompletionItemData as lean_obj::Value>::cast_ref(a),
            <ResolvableCompletionItemData as lean_obj::Value>::cast_ref(b),
        )
    }
}

/// `Hash`/`Eq` of [`SymbolTag`] from Lean's derived instances, lean-derive's (spec 016).
impl lean_obj::HashEq for kinds::SymbolTag {
    fn lean_hash(o: &lean_obj::Obj) -> u64 {
        crate::derive::Hashable::hash(<SymbolTag as lean_obj::Value>::cast_ref(o))
    }
    fn lean_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
        crate::derive::BEq::beq(
            <SymbolTag as lean_obj::Value>::cast_ref(a),
            <SymbolTag as lean_obj::Value>::cast_ref(b),
        )
    }
}

#[lean_obj::lean_enum("Lean.Lsp.DocumentFormattingOptions", inductive)]
pub enum DocumentFormattingOptions {
    #[lean(fn = mk_)]
    Mk,
}

impl crate::derive::ToJson for DocumentFormattingOptions {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::mk_obj(vec![])
    }
}

impl crate::derive::FromJson for DocumentFormattingOptions {
    fn from_json<R: crate::derive::JsonRt>(
        _j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        Ok(DocumentFormattingOptions::mk_())
    }
}

#[lean_obj::lean_struct("Lean.Lsp.DocumentFormattingParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct DocumentFormattingParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CallHierarchyIncomingCall;
    pub struct CallHierarchyIncomingCallsParams;
    pub struct CallHierarchyItem;
    pub struct CallHierarchyOutgoingCall;
    pub struct CallHierarchyOutgoingCallsParams;
    pub struct CallHierarchyPrepareParams;
    pub struct Color;
    pub struct ColorInformation;
    pub struct CompletionIdentifier;
    pub struct CompletionItem;
    pub struct CompletionItemTag;
    pub struct CompletionList;
    pub struct CompletionOptions;
    pub struct CompletionParams;
    pub struct DeclarationParams;
    pub struct DefinitionParams;
    pub struct DocumentColorParams;
    pub struct DocumentHighlight;
    pub struct DocumentHighlightParams;
    pub struct DocumentSymbol;
    pub struct DocumentSymbolAux<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct DocumentSymbolParams;
    pub struct DocumentSymbolResult;
    pub struct FoldingRange;
    pub struct FoldingRangeParams;
    pub struct Hover;
    pub struct HoverParams;
    pub struct InlayHint;
    pub struct InlayHintClientCapabilities;
    pub struct InlayHintLabel;
    pub struct InlayHintLabelPart;
    pub struct InlayHintOptions;
    pub struct InlayHintParams;
    pub struct InlayHintTooltip;
    pub struct InsertReplaceEdit;
    pub struct ParameterInformation;
    pub struct ParameterInformationLabel;
    pub struct PrepareRenameParams;
    pub struct ReferenceParams;
    pub struct RenameParams;
    pub struct ResolvableCompletionItem;
    pub struct ResolvableCompletionItemData;
    pub struct ResolvableCompletionList;
    pub struct SemanticTokenModifiers;
    pub struct SemanticTokens;
    pub struct SemanticTokensLegend;
    pub struct SemanticTokensOptions;
    pub struct SemanticTokensParams;
    pub struct SemanticTokensRangeParams;
    pub struct SignatureHelp;
    pub struct SignatureHelpContext;
    pub struct SignatureHelpOptions;
    pub struct SignatureHelpParams;
    pub struct SignatureInformation;
    pub struct SymbolInformation;
    pub struct SymbolTag;
    pub struct TypeDefinitionParams;
    pub struct WorkspaceSymbolParams;
    pub struct DocumentFormattingOptions;
    pub struct DocumentFormattingParams;
}
