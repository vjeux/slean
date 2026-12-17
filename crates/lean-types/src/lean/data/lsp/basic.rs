//! Lean module `Lean.Data.Lsp.Basic`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.ApplyWorkspaceEditParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ApplyWorkspaceEditParams {
    #[lean("label?")]
    label_q: crate::Option<lean_obj::LString>,
    edit: WorkspaceEdit,
}

#[lean_obj::lean_struct("Lean.Lsp.ChangeAnnotation")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ChangeAnnotation {
    label: lean_obj::LString,
    needs_confirmation: bool,
    #[lean("description?")]
    description_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.Command")]
#[derive(LeanToJson, LeanFromJson)]
pub struct Command {
    title: lean_obj::LString,
    command: lean_obj::LString,
    #[lean("arguments?")]
    arguments_q: crate::Option<lean_obj::LArray<crate::lean::data::json::basic::Json>>,
}

#[lean_obj::lean_struct("Lean.Lsp.CreateFile")]
#[derive(LeanToJson, LeanFromJson)]
pub struct CreateFile {
    uri: lean_obj::LString,
    #[lean("options?")]
    options_q: crate::Option<CreateFileOptions>,
    #[lean("annotationId?")]
    annotation_id_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.CreateFile.Options")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct CreateFileOptions {
    overwrite: bool,
    ignore_if_exists: bool,
}

#[lean_obj::lean_struct("Lean.Lsp.DeleteFile")]
#[derive(LeanToJson, LeanFromJson)]
pub struct DeleteFile {
    uri: lean_obj::LString,
    #[lean("options?")]
    options_q: crate::Option<DeleteFileOptions>,
    #[lean("annotationId?")]
    annotation_id_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.DeleteFile.Options")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct DeleteFileOptions {
    recursive: bool,
    ignore_if_not_exists: bool,
}

#[lean_obj::lean_enum("Lean.Lsp.DocumentChange")]
pub enum DocumentChange {
    Create(CreateFile),
    Rename(RenameFile),
    Delete(DeleteFile),
    Edit(TextDocumentEdit),
}

#[lean_obj::lean_struct("Lean.Lsp.DocumentFilter")]
#[derive(LeanToJson, LeanFromJson)]
pub struct DocumentFilter {
    #[lean("language?")]
    language_q: crate::Option<lean_obj::LString>,
    #[lean("scheme?")]
    scheme_q: crate::Option<lean_obj::LString>,
    #[lean("pattern?")]
    pattern_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.Location")]
#[derive(LeanToJson, LeanFromJson, LeanBEq, LeanInhabited, LeanOrd)]
#[lean(default = <Location as LocationApi>::mk(lean_obj::LString::new(""), <crate::lean::data::lsp::basic_aux::Range as crate::derive::Inhabited>::default_value()))]
pub struct Location {
    uri: lean_obj::LString,
    range: crate::lean::data::lsp::basic_aux::Range,
}

#[lean_obj::lean_struct("Lean.Lsp.LocationLink")]
#[derive(LeanToJson, LeanFromJson)]
pub struct LocationLink {
    #[lean("originSelectionRange?")]
    origin_selection_range_q: crate::Option<crate::lean::data::lsp::basic_aux::Range>,
    target_uri: lean_obj::LString,
    target_range: crate::lean::data::lsp::basic_aux::Range,
    target_selection_range: crate::lean::data::lsp::basic_aux::Range,
}

#[lean_obj::lean_struct("Lean.Lsp.MarkupContent")]
#[derive(LeanToJson, LeanFromJson, LeanHashable)]
#[lean(borrowed(ToJson))]
pub struct MarkupContent {
    #[lean(scalar = u8)]
    kind: MarkupKind,
    value: lean_obj::LString,
}

#[lean_obj::lean_enum("Lean.Lsp.MarkupKind")]
#[derive(LeanHashable)]
pub enum MarkupKind {
    Plaintext,
    Markdown,
}

#[lean_obj::lean_struct("Lean.Lsp.PartialResultParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct PartialResultParams {
    #[lean("partialResultToken?")]
    partial_result_token_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.ProgressParams")]
#[derive(LeanToJson)]
pub struct ProgressParams<T0> {
    token: lean_obj::LString,
    value: T0,
}

#[lean_obj::lean_struct("Lean.Lsp.RenameFile")]
#[derive(LeanToJson, LeanFromJson)]
pub struct RenameFile {
    old_uri: lean_obj::LString,
    new_uri: lean_obj::LString,
    #[lean("options?")]
    options_q: crate::Option<CreateFileOptions>,
    #[lean("annotationId?")]
    annotation_id_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.ResolveSupport", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct ResolveSupport {
    properties: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.SnippetString", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct SnippetString {
    value: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Lsp.StaticRegistrationOptions", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct StaticRegistrationOptions {
    #[lean("id?")]
    id_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.TextDocumentEdit")]
#[derive(LeanToJson, LeanFromJson)]
pub struct TextDocumentEdit {
    text_document: VersionedTextDocumentIdentifier,
    edits: lean_obj::LArray<TextEdit>,
}

#[lean_obj::lean_struct("Lean.Lsp.TextDocumentIdentifier", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct TextDocumentIdentifier {
    uri: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Lsp.TextDocumentItem")]
#[derive(LeanToJson, LeanFromJson)]
pub struct TextDocumentItem {
    uri: lean_obj::LString,
    language_id: lean_obj::LString,
    version: lean_obj::Nat,
    text: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Lsp.TextDocumentPositionParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct TextDocumentPositionParams {
    text_document: TextDocumentIdentifier,
    position: crate::lean::data::lsp::basic_aux::Position,
}

#[lean_obj::lean_struct("Lean.Lsp.TextDocumentRegistrationOptions", trivial)]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "documentSelector?", get = document_selector_q, ty = crate::Option<lean_obj::LArray<DocumentFilter>>)]
pub struct TextDocumentRegistrationOptions {
    #[lean("documentSelector?")]
    document_selector_q: crate::Option<lean_obj::LArray<DocumentFilter>>,
}

#[lean_obj::lean_struct("Lean.Lsp.TextEdit")]
#[derive(LeanToJson, LeanFromJson)]
pub struct TextEdit {
    range: crate::lean::data::lsp::basic_aux::Range,
    new_text: lean_obj::LString,
    #[lean("leanExtSnippet?")]
    lean_ext_snippet_q: crate::Option<SnippetString>,
    #[lean("annotationId?")]
    annotation_id_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.VersionedTextDocumentIdentifier")]
#[derive(LeanToJson, LeanFromJson)]
pub struct VersionedTextDocumentIdentifier {
    uri: lean_obj::LString,
    #[lean("version?")]
    version_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Lsp.WorkDoneProgressBegin")]
#[derive(LeanToJson)]
#[lean(field = "kind", get = to_work_done_progress_report.kind, ty = lean_obj::LString)]
#[lean(field = "message?", get = to_work_done_progress_report.message_q, ty = crate::Option<lean_obj::LString>)]
#[lean(field = "cancellable", get = to_work_done_progress_report.cancellable, ty = bool)]
#[lean(field = "percentage?", get = to_work_done_progress_report.percentage_q, ty = crate::Option<lean_obj::Nat>)]
#[lean(field = "title", get = title, ty = lean_obj::LString)]
pub struct WorkDoneProgressBegin {
    to_work_done_progress_report: WorkDoneProgressReport,
    title: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Lsp.WorkDoneProgressEnd")]
#[derive(LeanToJson)]
pub struct WorkDoneProgressEnd {
    kind: lean_obj::LString,
    #[lean("message?")]
    message_q: crate::Option<lean_obj::LString>,
}

/// `Lean.Lsp.WorkDoneProgressOptions`, represented by its field `workDoneProgress`.
pub type WorkDoneProgressOptions = bool;

#[lean_obj::lean_struct("Lean.Lsp.WorkDoneProgressParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct WorkDoneProgressParams {
    #[lean("workDoneToken?")]
    work_done_token_q: crate::Option<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Lsp.WorkDoneProgressReport")]
#[derive(LeanToJson)]
pub struct WorkDoneProgressReport {
    kind: lean_obj::LString,
    #[lean("message?")]
    message_q: crate::Option<lean_obj::LString>,
    cancellable: bool,
    #[lean("percentage?")]
    percentage_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Lsp.WorkspaceEdit")]
#[derive(LeanToJson, LeanFromJson)]
pub struct WorkspaceEdit {
    #[lean("changes?")]
    changes_q: crate::Option<
        crate::lean_std::data::tree_map::basic::TreeMap<
            lean_obj::LString,
            lean_obj::LArray<TextEdit>,
        >,
    >,
    #[lean("documentChanges?")]
    document_changes_q: crate::Option<lean_obj::LArray<DocumentChange>>,
    #[lean("changeAnnotations?")]
    change_annotations_q: crate::Option<
        crate::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, ChangeAnnotation>,
    >,
}

/// `Lean.Lsp.WorkDoneProgressOptions`'s derived JSON, the object with its one field. `Lean.Lsp.WorkDoneProgressOptions` is its `bool` in Rust,
/// so other types' fields reach it through this wrapper (lean-derive's `via`, spec 002 FR17).
pub struct WorkDoneProgressOptionsJson(pub bool);

impl From<bool> for WorkDoneProgressOptionsJson {
    fn from(v: bool) -> Self {
        Self(v)
    }
}

impl From<WorkDoneProgressOptionsJson> for bool {
    fn from(w: WorkDoneProgressOptionsJson) -> Self {
        w.0
    }
}

impl crate::derive::ToJson for WorkDoneProgressOptionsJson {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::mk_obj(vec![(
            lean_obj::LString::new("workDoneProgress"),
            crate::derive::ToJson::to_json::<R>(&self.0),
        )])
    }
}

impl crate::derive::FromJson for WorkDoneProgressOptionsJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        crate::derive::field_error(
            crate::derive::get_obj_val_as::<R, bool>(j, "workDoneProgress"),
            "Lean.Lsp.WorkDoneProgressOptions",
            "workDoneProgress",
        )
        .map(Self)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct ApplyWorkspaceEditParams;
    pub struct ChangeAnnotation;
    pub struct Command;
    pub struct CreateFile;
    pub struct CreateFileOptions;
    pub struct DeleteFile;
    pub struct DeleteFileOptions;
    pub struct DocumentChange;
    pub struct DocumentFilter;
    pub struct Location;
    pub struct LocationLink;
    pub struct MarkupContent;
    pub struct PartialResultParams;
    pub struct ProgressParams<T0>(core::marker::PhantomData<fn() -> (T0,)>);
    pub struct RenameFile;
    pub struct ResolveSupport;
    pub struct SnippetString;
    pub struct StaticRegistrationOptions;
    pub struct TextDocumentEdit;
    pub struct TextDocumentIdentifier;
    pub struct TextDocumentItem;
    pub struct TextDocumentPositionParams;
    pub struct TextDocumentRegistrationOptions;
    pub struct TextEdit;
    pub struct VersionedTextDocumentIdentifier;
    pub struct WorkDoneProgressBegin;
    pub struct WorkDoneProgressEnd;
    pub struct WorkDoneProgressParams;
    pub struct WorkDoneProgressReport;
    pub struct WorkspaceEdit;
}
