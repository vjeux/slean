//! Lean module `Lake.Config.PackageConfig`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.PackageConfig")]
pub struct PackageConfig {
    to_workspace_config: crate::lake::config::workspace_config::WorkspaceConfig,
    to_lean_config: crate::lake::config::lean_config::LeanConfig,
    bootstrap: bool,
    extra_dep_targets: lean_obj::LArray<crate::init::prelude::Name>,
    precompile_modules: bool,
    more_global_server_args: lean_obj::LArray<lean_obj::LString>,
    src_dir: crate::init::system::file_path::FilePath,
    build_dir: crate::init::system::file_path::FilePath,
    lean_lib_dir: crate::init::system::file_path::FilePath,
    native_lib_dir: crate::init::system::file_path::FilePath,
    bin_dir: crate::init::system::file_path::FilePath,
    ir_dir: crate::init::system::file_path::FilePath,
    release_repo: crate::Option<lean_obj::LString>,
    build_archive: crate::Option<lean_obj::LString>,
    prefer_release_build: bool,
    #[lean("downloadCacheService?")]
    download_cache_service_q: crate::Option<lean_obj::LString>,
    test_driver: lean_obj::LString,
    test_driver_args: lean_obj::LArray<lean_obj::LString>,
    lint_driver: lean_obj::LString,
    lint_driver_args: lean_obj::LArray<lean_obj::LString>,
    version: crate::lake::util::version::StdVer,
    version_tags: crate::lake::config::pattern::Pattern<
        lean_obj::LString,
        crate::lake::config::pattern::StrPatDescr,
    >,
    description: lean_obj::LString,
    keywords: lean_obj::LArray<lean_obj::LString>,
    homepage: lean_obj::LString,
    license: lean_obj::LString,
    license_files: lean_obj::LArray<crate::init::system::file_path::FilePath>,
    readme_file: crate::init::system::file_path::FilePath,
    reservoir: bool,
    #[lean("enableArtifactCache?")]
    enable_artifact_cache_q: crate::Option<crate::Boxed<bool>>,
    #[lean("restoreAllArtifacts?")]
    restore_all_artifacts_q: crate::Option<crate::Boxed<bool>>,
    lib_prefix_on_windows: bool,
    allow_import_all: bool,
    #[lean("builtinLint?")]
    builtin_lint_q: crate::Option<crate::Boxed<bool>>,
    checks: lean_obj::LArray<crate::init::prelude::Name>,
    fixed_toolchain: bool,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct PackageConfig;
}
