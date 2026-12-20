//! Lean module `Lake.Config.Env`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.Env")]
pub struct Env {
    lake: crate::lake::config::install_path::LakeInstall,
    lean: crate::lake::config::install_path::LeanInstall,
    #[lean("elan?")]
    elan_q: crate::Option<crate::lake::config::install_path::ElanInstall>,
    reservoir_api_url: lean_obj::LString,
    githash_override: lean_obj::LString,
    pkg_url_map: lean_obj::Obj,
    no_cache: bool,
    sandbox: bool,
    no_sandbox: bool,
    #[lean("enableArtifactCache?")]
    enable_artifact_cache_q: crate::Option<crate::Boxed<bool>>,
    #[lean("restoreAllArtifacts?")]
    restore_all_artifacts_q: crate::Option<crate::Boxed<bool>>,
    no_system_cache: bool,
    #[lean("lakeCache?")]
    lake_cache_q: crate::Option<crate::lake::config::cache::Cache>,
    #[lean("lakeSystemCache?")]
    lake_system_cache_q: crate::Option<crate::lake::config::cache::Cache>,
    #[lean("lakeConfig?")]
    lake_config_q: crate::Option<crate::init::system::file_path::FilePath>,
    #[lean("cacheKey?")]
    cache_key_q: crate::Option<lean_obj::LString>,
    #[lean("cacheSessionToken?")]
    cache_session_token_q: crate::Option<lean_obj::LString>,
    #[lean("cacheArtifactEndpoint?")]
    cache_artifact_endpoint_q: crate::Option<lean_obj::LString>,
    #[lean("cacheRevisionEndpoint?")]
    cache_revision_endpoint_q: crate::Option<lean_obj::LString>,
    #[lean("cacheService?")]
    cache_service_q: crate::Option<crate::lake::config::cache::CacheServiceName>,
    init_lean_path: crate::List<crate::init::system::file_path::FilePath>,
    init_lean_src_path: crate::List<crate::init::system::file_path::FilePath>,
    init_shared_lib_path: crate::List<crate::init::system::file_path::FilePath>,
    init_path: crate::List<crate::init::system::file_path::FilePath>,
    toolchain: lean_obj::LString,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Env;
}
