//! Lean module `Lake.Config.Package`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.NPackage", trivial)]
pub struct NPackage {
    to_package: Package,
}

#[lean_obj::lean_struct("Lake.Package")]
pub struct Package {
    ws_idx: lean_obj::Nat,
    base_name: crate::init::prelude::Name,
    key_name: crate::init::prelude::Name,
    orig_name: crate::init::prelude::Name,
    dir: crate::init::system::file_path::FilePath,
    rel_dir: crate::init::system::file_path::FilePath,
    config: crate::lake::config::package_config::PackageConfig,
    config_file: crate::init::system::file_path::FilePath,
    rel_config_file: crate::init::system::file_path::FilePath,
    rel_manifest_file: crate::init::system::file_path::FilePath,
    scope: lean_obj::LString,
    remote_url: lean_obj::LString,
    dep_configs: lean_obj::LArray<crate::lake::config::dependency::Dependency>,
    dep_idxs: lean_obj::LArray<lean_obj::Nat>,
    dep_pkgs: lean_obj::LArray<Package>,
    target_decls: lean_obj::LArray<crate::lake::config::config_decl::PConfigDecl>,
    target_decl_map: lean_obj::Obj,
    default_targets: lean_obj::LArray<crate::init::prelude::Name>,
    cache_services: lean_obj::Obj,
    scripts: lean_obj::Obj,
    default_scripts: lean_obj::LArray<crate::lake::config::script::Script>,
    post_update_hooks: lean_obj::LArray<lean_obj::Obj>,
    build_archive: lean_obj::LString,
    test_driver: lean_obj::LString,
    lint_driver: lean_obj::LString,
}

#[lean_obj::lean_struct("Lake.PostUpdateHook", trivial)]
pub struct PostUpdateHook {
    r#fn: lean_obj::Obj,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct NPackage;
    pub struct Package;
    pub struct PostUpdateHook;
}
