//! Lean module `Lake.Config.LakeConfig`: its structures and inductive types as Rust items (spec 016):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016).

#[lean_obj::lean_struct("Lake.CacheConfig")]
#[derive(LeanInhabited)]
#[lean(default = <CacheConfig as CacheConfigApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf())))]
pub struct CacheConfig {
    default_service: lean_obj::LString,
    default_upload_service: lean_obj::LString,
    services: lean_obj::Obj,
}

#[lean_obj::lean_struct("Lake.CacheServiceReservoirConfig", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <CacheServiceReservoirConfig as CacheServiceReservoirConfigApi>::mk(lean_obj::LString::new("")))]
pub struct CacheServiceReservoirConfig {
    api_endpoint: lean_obj::LString,
}

#[lean_obj::lean_struct("Lake.CacheServiceS3Config")]
#[derive(LeanInhabited)]
#[lean(skip(Inhabited))]
#[lean(default = <CacheServiceS3Config as CacheServiceS3ConfigApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), true))]
pub struct CacheServiceS3Config {
    artifact_endpoint: lean_obj::LString,
    revision_endpoint: lean_obj::LString,
    has_package_scopes: bool,
}

#[lean_obj::lean_struct("Lake.LakeConfig", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <LakeConfig as LakeConfigApi>::mk(<CacheConfig as CacheConfigApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::Value::into_obj(<crate::lean_std::data::d_tree_map::internal::def::Impl<lean_obj::Obj, lean_obj::Obj> as crate::lean_std::data::d_tree_map::internal::def::ImplApi<lean_obj::Obj, lean_obj::Obj>>::leaf()))))]
pub struct LakeConfig {
    cache: CacheConfig,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CacheConfig;
    pub struct CacheServiceReservoirConfig;
    pub struct CacheServiceS3Config;
    pub struct LakeConfig;
}
