//! Lean module `Lake.Config.LakeConfig`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lake.CacheConfig")]
#[derive(LeanInhabited)]
#[lean(default = <CacheConfig as CacheConfigApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LArray::from_vec(vec![])))]
pub struct CacheConfig {
    default_service: lean_obj::LString,
    default_upload_service: lean_obj::LString,
    services: lean_obj::LArray<CacheServiceConfig>,
}

#[lean_obj::lean_struct("Lake.CacheServiceConfig")]
#[derive(LeanInhabited)]
#[lean(default = <CacheServiceConfig as CacheServiceConfigApi>::mk(lean_obj::LString::new(""), crate::lake::config::lake_config::CacheServiceKind::Undef, lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LString::new("")))]
pub struct CacheServiceConfig {
    name: lean_obj::LString,
    #[lean(scalar = u8)]
    kind: CacheServiceKind,
    api_endpoint: lean_obj::LString,
    artifact_endpoint: lean_obj::LString,
    revision_endpoint: lean_obj::LString,
}

#[lean_obj::lean_enum("Lake.CacheServiceKind")]
#[derive(LeanInhabited)]
#[lean(default = crate::lake::config::lake_config::CacheServiceKind::Undef)]
pub enum CacheServiceKind {
    Undef,
    Reservoir,
    S3,
}

#[lean_obj::lean_struct("Lake.LakeConfig", trivial)]
#[derive(LeanInhabited)]
#[lean(default = <LakeConfig as LakeConfigApi>::mk(<CacheConfig as CacheConfigApi>::mk(lean_obj::LString::new(""), lean_obj::LString::new(""), lean_obj::LArray::from_vec(vec![]))))]
pub struct LakeConfig {
    cache: CacheConfig,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct CacheConfig;
    pub struct CacheServiceConfig;
    pub struct LakeConfig;
}
