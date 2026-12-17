//! Lean module `Lake.Config.WorkspaceConfig`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.WorkspaceConfig", trivial)]
#[derive(LeanRepr, LeanInhabited)]
#[lean(default = <WorkspaceConfig as WorkspaceConfigApi>::mk(<crate::init::system::file_path::FilePath as crate::init::system::file_path::FilePathApi>::mk(lean_obj::LString::new(".lake/packages"))))]
pub struct WorkspaceConfig {
    packages_dir: crate::init::system::file_path::FilePath,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct WorkspaceConfig;
}
