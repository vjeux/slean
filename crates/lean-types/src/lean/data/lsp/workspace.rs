//! Lean module `Lean.Data.Lsp.Workspace`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Lsp.DidChangeWatchedFilesParams", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct DidChangeWatchedFilesParams {
    changes: lean_obj::LArray<FileEvent>,
}

#[lean_obj::lean_struct("Lean.Lsp.DidChangeWatchedFilesRegistrationOptions", trivial)]
#[derive(LeanToJson, LeanFromJson)]
pub struct DidChangeWatchedFilesRegistrationOptions {
    watchers: lean_obj::LArray<FileSystemWatcher>,
}

#[lean_obj::lean_enum("Lean.Lsp.FileChangeType")]
pub enum FileChangeType {
    #[lean("Created")]
    Created,
    #[lean("Changed")]
    Changed,
    #[lean("Deleted")]
    Deleted,
}

#[lean_obj::lean_struct("Lean.Lsp.FileEvent")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct FileEvent {
    uri: lean_obj::LString,
    #[lean(scalar = u8)]
    r#type: FileChangeType,
}

#[lean_obj::lean_struct("Lean.Lsp.FileSystemWatcher")]
#[derive(LeanToJson, LeanFromJson)]
pub struct FileSystemWatcher {
    glob_pattern: lean_obj::LString,
    #[lean("kind?")]
    kind_q: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Lsp.WorkspaceFolder")]
#[derive(LeanToJson, LeanFromJson)]
pub struct WorkspaceFolder {
    uri: lean_obj::LString,
    name: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct DidChangeWatchedFilesParams;
    pub struct DidChangeWatchedFilesRegistrationOptions;
    pub struct FileEvent;
    pub struct FileSystemWatcher;
    pub struct WorkspaceFolder;
}
