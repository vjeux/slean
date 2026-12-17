//! Lean module `Lake.Config.LeanLibConfig`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.LeanLibConfig")]
pub struct LeanLibConfig {
    to_lean_config: crate::lake::config::lean_config::LeanConfig,
    src_dir: crate::init::system::file_path::FilePath,
    roots: lean_obj::LArray<crate::init::prelude::Name>,
    globs: lean_obj::LArray<crate::lake::config::glob::Glob>,
    lib_name: lean_obj::LString,
    lib_prefix_on_windows: bool,
    needs: lean_obj::LArray<crate::lake::build::key::BuildKey>,
    extra_dep_targets: lean_obj::LArray<crate::init::prelude::Name>,
    precompile_library: bool,
    precompile_modules: bool,
    default_facets: lean_obj::LArray<crate::init::prelude::Name>,
    native_facets: lean_obj::Obj,
    allow_import_all: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct LeanLibConfig;
}
