//! Port of Lake's `Lake.Config.LakeConfig` (`src/lake/Lake/Config/LakeConfig.lean`): the cache
//! service kinds of Lake's own configuration. The configuration structures are the original's.
//! Lake code is not under a heartbeat budget.
//!
//! `CacheServiceKind`: 0 `undef`, 1 `reservoir`, 2 `s3`.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

/// `Lake.CacheServiceKind.ofString?`: `reservoir` or `s3`.
pub fn cache_service_kind_of_string_q(s: &LString) -> LOption<Obj> {
    match s.as_str() {
        "reservoir" => LOption::some(Obj::boxed(1)),
        "s3" => LOption::some(Obj::boxed(2)),
        _ => LOption::none(),
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16): the default configurations
// and what `configuration` generates for each field and structure (see `lean_config`).

use crate::config::lean_config::{config_field_info, config_info, config_proj_fn};

config_proj_fn! {
    /// `Lake.CacheConfig.defaultService._proj`.
    default_service_proj: default_service_get = "l_Lake_CacheConfig_defaultService___proj___lam__0___boxed", default_service_set = "l_Lake_CacheConfig_defaultService___proj___lam__1", default_service_modify = "l_Lake_CacheConfig_defaultService___proj___lam__2", default_service_default = "l_Lake_CacheConfig_defaultService___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheConfig.defaultUploadService._proj`.
    default_upload_service_proj: default_upload_service_get = "l_Lake_CacheConfig_defaultUploadService___proj___lam__0___boxed", default_upload_service_set = "l_Lake_CacheConfig_defaultUploadService___proj___lam__1", default_upload_service_modify = "l_Lake_CacheConfig_defaultUploadService___proj___lam__2", default_upload_service_default = "l_Lake_CacheConfig_defaultService___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheConfig.services._proj`.
    services_proj: services_get = "l_Lake_CacheConfig_services___proj___lam__0___boxed", services_set = "l_Lake_CacheConfig_services___proj___lam__1", services_modify = "l_Lake_CacheConfig_services___proj___lam__2", services_default = "l_Lake_CacheConfig_services___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheServiceConfig.name._proj`.
    name_proj: name_get = "l_Lake_CacheServiceConfig_name___proj___lam__0___boxed", name_set = "l_Lake_CacheServiceConfig_name___proj___lam__1", name_modify = "l_Lake_CacheServiceConfig_name___proj___lam__2", name_default = "l_Lake_CacheServiceConfig_name___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheServiceConfig.kind._proj`.
    kind_proj: kind_get = "l_Lake_CacheServiceConfig_kind___proj___lam__0___boxed", kind_set = "l_Lake_CacheServiceConfig_kind___proj___lam__1___boxed", kind_modify = "l_Lake_CacheServiceConfig_kind___proj___lam__2", kind_default = "l_Lake_CacheServiceConfig_kind___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheServiceConfig.apiEndpoint._proj`.
    api_endpoint_proj: api_endpoint_get = "l_Lake_CacheServiceConfig_apiEndpoint___proj___lam__0___boxed", api_endpoint_set = "l_Lake_CacheServiceConfig_apiEndpoint___proj___lam__1", api_endpoint_modify = "l_Lake_CacheServiceConfig_apiEndpoint___proj___lam__2", api_endpoint_default = "l_Lake_CacheServiceConfig_name___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheServiceConfig.artifactEndpoint._proj`.
    artifact_endpoint_proj: artifact_endpoint_get = "l_Lake_CacheServiceConfig_artifactEndpoint___proj___lam__0___boxed", artifact_endpoint_set = "l_Lake_CacheServiceConfig_artifactEndpoint___proj___lam__1", artifact_endpoint_modify = "l_Lake_CacheServiceConfig_artifactEndpoint___proj___lam__2", artifact_endpoint_default = "l_Lake_CacheServiceConfig_name___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheServiceConfig.revisionEndpoint._proj`.
    revision_endpoint_proj: revision_endpoint_get = "l_Lake_CacheServiceConfig_revisionEndpoint___proj___lam__0___boxed", revision_endpoint_set = "l_Lake_CacheServiceConfig_revisionEndpoint___proj___lam__1", revision_endpoint_modify = "l_Lake_CacheServiceConfig_revisionEndpoint___proj___lam__2", revision_endpoint_default = "l_Lake_CacheServiceConfig_name___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LakeConfig.cache._proj`.
    cache_proj: cache_get = "l_Lake_LakeConfig_cache___proj___lam__0___boxed", cache_set = "l_Lake_LakeConfig_cache___proj___lam__1___boxed", cache_modify = "l_Lake_LakeConfig_cache___proj___lam__2", cache_default = "l_Lake_LakeConfig_cache___proj___lam__3___boxed";
}

/// `Lake.CacheConfig._fields` and `Lake.CacheConfig.instConfigFields` (`service` an alias of
/// `services`).
pub fn cache_config_fields() -> Obj {
    LArray::from_vec(vec![
        config_field_info("defaultService", "defaultService", true, false),
        config_field_info("defaultUploadService", "defaultUploadService", true, false),
        config_field_info("service", "services", true, false),
    ])
    .into_obj()
}

/// `Lake.CacheServiceConfig._fields` and `Lake.CacheServiceConfig.instConfigFields` (`type` an
/// alias of `kind`).
pub fn cache_service_config_fields() -> Obj {
    LArray::from_vec(vec![
        config_field_info("name", "name", true, false),
        config_field_info("kind", "kind", true, false),
        config_field_info("type", "kind", false, false),
        config_field_info("apiEndpoint", "apiEndpoint", true, false),
        config_field_info("artifactEndpoint", "artifactEndpoint", true, false),
        config_field_info("revisionEndpoint", "revisionEndpoint", true, false),
    ])
    .into_obj()
}

/// `Lake.LakeConfig._fields` and `Lake.LakeConfig.instConfigFields`.
pub fn lake_config_fields() -> Obj {
    LArray::from_vec(vec![config_field_info("cache", "cache", true, false)]).into_obj()
}

/// `Lake.CacheConfig.instConfigInfo`.
pub fn cache_config_inst_config_info() -> Obj {
    config_info(cache_config_fields(), 0)
}

/// `Lake.CacheServiceConfig.instConfigInfo`.
pub fn cache_service_config_inst_config_info() -> Obj {
    config_info(cache_service_config_fields(), 0)
}

/// `Lake.LakeConfig.instConfigInfo`.
pub fn lake_config_inst_config_info() -> Obj {
    config_info(lake_config_fields(), 0)
}

/// `Lake.instInhabitedCacheConfig.default`, `Lake.instInhabitedCacheConfig` and
/// `Lake.CacheConfig.instEmptyCollection`: `⟨"", "", #[]⟩`; also the `LakeConfig` ones (a
/// configuration of one field is that field).
pub fn inst_inhabited_cache_config() -> Obj {
    Obj::new_ctor(
        0,
        [
            LString::new("").into_obj(),
            LString::new("").into_obj(),
            LArray::<Obj>::new().into_obj(),
        ],
        0,
    )
    .finish()
}

/// `Lake.instInhabitedCacheServiceConfig.default`, `Lake.instInhabitedCacheServiceConfig` and
/// `Lake.CacheServiceConfig.instEmptyCollection`: empty strings and the kind `.default`.
pub fn inst_inhabited_cache_service_config() -> Obj {
    let e = || LString::new("").into_obj();
    Obj::new_ctor(0, [e(), e(), e(), e()], 1).u8(0, 0).finish()
}
