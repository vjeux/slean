//! Lean module `Lean.Data.Lsp.TextSync`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.DidChangeTextDocumentParams")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(field = "textDocument", get = text_document, ty = crate::lean::data::lsp::basic::VersionedTextDocumentIdentifier)]
#[lean(field = "contentChanges", get = content_changes, ty = lean_obj::LArray<crate::lean::data::lsp::text_sync::TextDocumentContentChangeEvent>)]
#[lean(mk = <crate::lean::data::lsp::text_sync::DidChangeTextDocumentParams as crate::lean::data::lsp::text_sync::DidChangeTextDocumentParamsApi>::mk(text_document, content_changes))]
pub struct DidChangeTextDocumentParams {
    text_document: crate::lean::data::lsp::basic::VersionedTextDocumentIdentifier,
    content_changes: lean_obj::LArray<TextDocumentContentChangeEvent>,
}

#[lean_obj::lean_struct("Lean.Lsp.DidCloseTextDocumentParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct DidCloseTextDocumentParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
}

#[lean_obj::lean_struct("Lean.Lsp.DidOpenTextDocumentParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct DidOpenTextDocumentParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentItem,
}

#[lean_obj::lean_struct("Lean.Lsp.DidSaveTextDocumentParams")]
#[derive(LeanToJson, LeanFromJson)]
pub struct DidSaveTextDocumentParams {
    text_document: crate::lean::data::lsp::basic::TextDocumentIdentifier,
    #[lean("text?")]
    text_q: crate::Option<lean_obj::LString>,
}

/// `Lean.Lsp.SaveOptions`, represented by its field `includeText`.
pub type SaveOptions = bool;

#[lean_obj::lean_struct("Lean.Lsp.TextDocumentChangeRegistrationOptions")]
#[derive(LeanFromJson)]
pub struct TextDocumentChangeRegistrationOptions {
    #[lean("documentSelector?")]
    document_selector_q:
        crate::Option<lean_obj::LArray<crate::lean::data::lsp::basic::DocumentFilter>>,
    #[lean(scalar = u8)]
    sync_kind: TextDocumentSyncKind,
}

#[lean_obj::lean_enum("Lean.Lsp.TextDocumentContentChangeEvent")]
pub enum TextDocumentContentChangeEvent {
    RangeChange {
        range: crate::lean::data::lsp::basic_aux::Range,
        text: lean_obj::LString,
    },
    FullChange {
        text: lean_obj::LString,
    },
}

#[lean_obj::lean_enum("Lean.Lsp.TextDocumentSyncKind")]
pub enum TextDocumentSyncKind {
    None,
    Full,
    Incremental,
}

#[lean_obj::lean_struct("Lean.Lsp.TextDocumentSyncOptions")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
#[lean(field = "openClose", get = open_close, ty = bool)]
#[lean(field = "change", get = change, ty = TextDocumentSyncKind)]
#[lean(field = "willSave", get = will_save, ty = bool)]
#[lean(field = "willSaveWaitUntil", get = will_save_wait_until, ty = bool)]
#[lean(field = "save?", get = save_q, ty = crate::Option<crate::Boxed<bool>>, via_opt = SaveOptionsJson)]
pub struct TextDocumentSyncOptions {
    open_close: bool,
    #[lean(scalar = u8)]
    change: TextDocumentSyncKind,
    will_save: bool,
    will_save_wait_until: bool,
    #[lean("save?")]
    save_q: crate::Option<crate::Boxed<bool>>,
}

/// `Lean.Lsp.SaveOptions`'s derived JSON, the object with its one field. `Lean.Lsp.SaveOptions` is its `bool` in Rust,
/// so other types' fields reach it through this wrapper (lean-derive's `via`, spec 002 FR17).
pub struct SaveOptionsJson(pub bool);

impl From<bool> for SaveOptionsJson {
    fn from(v: bool) -> Self {
        Self(v)
    }
}

impl From<SaveOptionsJson> for bool {
    fn from(w: SaveOptionsJson) -> Self {
        w.0
    }
}

impl crate::derive::ToJson for SaveOptionsJson {
    fn to_json<R: crate::derive::JsonRt>(&self) -> crate::lean::data::json::basic::Json {
        R::mk_obj(vec![(
            lean_obj::LString::new("includeText"),
            crate::derive::ToJson::to_json::<R>(&self.0),
        )])
    }
}

impl crate::derive::FromJson for SaveOptionsJson {
    fn from_json<R: crate::derive::JsonRt>(
        j: &crate::lean::data::json::basic::Json,
    ) -> Result<Self, lean_obj::LString> {
        crate::derive::field_error(
            crate::derive::get_obj_val_as::<R, bool>(j, "includeText"),
            "Lean.Lsp.SaveOptions",
            "includeText",
        )
        .map(Self)
    }
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DidChangeTextDocumentParams;
    pub struct DidCloseTextDocumentParams;
    pub struct DidOpenTextDocumentParams;
    pub struct DidSaveTextDocumentParams;
    pub struct TextDocumentChangeRegistrationOptions;
    pub struct TextDocumentContentChangeEvent;
    pub struct TextDocumentSyncOptions;
}
