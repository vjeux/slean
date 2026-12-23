//! Port of Lake's `Lake.Config.LakeConfig` (`src/lake/Lake/Config/LakeConfig.lean`): the
//! configuration of Lake itself (v4.37: its cache configuration's services are a
//! `CacheServiceMap`, each decoded from an S3 or Reservoir service configuration, both
//! parametric in the service's name; `CacheServiceKind` moved to `Lake.Config.Cache`). What
//! `configuration` generates for each structure is the original's. Lake code is not under a
//! heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};

// ----- The module's closed terms, built in Rust (spec 002 FR16): the default configurations
// and what `configuration` generates for each field and structure (see `lean_config`).

use crate::config::lean_config::{config_field_info, config_info, config_proj_fn};

config_proj_fn! {
    /// `Lake.CacheConfig.defaultService._proj`.
    #[lean_obj::lean_export("Lake.CacheConfig.defaultService.instConfigField", module = "Lake.Config.LakeConfig")] #[lean_obj::lean_export("Lake.CacheConfig.defaultService._proj", module = "Lake.Config.LakeConfig")] default_service_proj: default_service_get = "l_Lake_CacheConfig_defaultService___proj___lam__0___boxed", default_service_set = "l_Lake_CacheConfig_defaultService___proj___lam__1", default_service_modify = "l_Lake_CacheConfig_defaultService___proj___lam__2", default_service_default = "l_Lake_CacheConfig_defaultService___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheConfig.defaultUploadService._proj`.
    #[lean_obj::lean_export("Lake.CacheConfig.defaultUploadService.instConfigField", module = "Lake.Config.LakeConfig")] #[lean_obj::lean_export("Lake.CacheConfig.defaultUploadService._proj", module = "Lake.Config.LakeConfig")] default_upload_service_proj: default_upload_service_get = "l_Lake_CacheConfig_defaultUploadService___proj___lam__0___boxed", default_upload_service_set = "l_Lake_CacheConfig_defaultUploadService___proj___lam__1", default_upload_service_modify = "l_Lake_CacheConfig_defaultUploadService___proj___lam__2", default_upload_service_default = "l_Lake_CacheConfig_defaultService___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheConfig.services._proj`.
    #[lean_obj::lean_export("Lake.CacheConfig.service.instConfigField", module = "Lake.Config.LakeConfig")] #[lean_obj::lean_export("Lake.CacheConfig.services._proj", module = "Lake.Config.LakeConfig")] services_proj: services_get = "l_Lake_CacheConfig_services___proj___lam__0___boxed", services_set = "l_Lake_CacheConfig_services___proj___lam__1", services_modify = "l_Lake_CacheConfig_services___proj___lam__2", services_default = "l_Lake_CacheConfig_services___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.LakeConfig.cache._proj`.
    #[lean_obj::lean_export("Lake.LakeConfig.cache.instConfigField", module = "Lake.Config.LakeConfig")] #[lean_obj::lean_export("Lake.LakeConfig.cache._proj", module = "Lake.Config.LakeConfig")] cache_proj: cache_get = "l_Lake_LakeConfig_cache___proj___lam__0___boxed", cache_set = "l_Lake_LakeConfig_cache___proj___lam__1___boxed", cache_modify = "l_Lake_LakeConfig_cache___proj___lam__2", cache_default = "l_Lake_LakeConfig_cache___proj___lam__3___boxed";
}

// The service configurations' fields (v4.37): their projections take the structure's parameter,
// the service's name, so the closed terms are the `_proj._redArg` forms (the name erased), as
// `package_config`'s. The compiler shares equal lambdas between fields (`revisionEndpoint`'s
// default is `artifactEndpoint`'s).
config_proj_fn! {
    /// `Lake.CacheServiceS3Config.artifactEndpoint._proj._redArg`: the field's `ConfigProj`.
    #[lean_obj::lean_export("Lake.CacheServiceS3Config.artifactEndpoint._proj._redArg", world, boxed)] s3_artifact_endpoint_proj_red_arg: s3_artifact_endpoint_get = "l_Lake_CacheServiceS3Config_artifactEndpoint___proj___redArg___lam__0___boxed", s3_artifact_endpoint_set = "l_Lake_CacheServiceS3Config_artifactEndpoint___proj___redArg___lam__1", s3_artifact_endpoint_modify = "l_Lake_CacheServiceS3Config_artifactEndpoint___proj___redArg___lam__2", s3_artifact_endpoint_default = "l_Lake_CacheServiceS3Config_artifactEndpoint___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheServiceS3Config.revisionEndpoint._proj._redArg`: the field's `ConfigProj`.
    #[lean_obj::lean_export("Lake.CacheServiceS3Config.revisionEndpoint._proj._redArg", world, boxed)] s3_revision_endpoint_proj_red_arg: s3_revision_endpoint_get = "l_Lake_CacheServiceS3Config_revisionEndpoint___proj___redArg___lam__0___boxed", s3_revision_endpoint_set = "l_Lake_CacheServiceS3Config_revisionEndpoint___proj___redArg___lam__1", s3_revision_endpoint_modify = "l_Lake_CacheServiceS3Config_revisionEndpoint___proj___redArg___lam__2", s3_revision_endpoint_default = "l_Lake_CacheServiceS3Config_artifactEndpoint___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheServiceS3Config.hasPackageScopes._proj._redArg`: the field's `ConfigProj`.
    #[lean_obj::lean_export("Lake.CacheServiceS3Config.hasPackageScopes._proj._redArg", world, boxed)] s3_has_package_scopes_proj_red_arg: s3_has_package_scopes_get = "l_Lake_CacheServiceS3Config_hasPackageScopes___proj___redArg___lam__0___boxed", s3_has_package_scopes_set = "l_Lake_CacheServiceS3Config_hasPackageScopes___proj___redArg___lam__1___boxed", s3_has_package_scopes_modify = "l_Lake_CacheServiceS3Config_hasPackageScopes___proj___redArg___lam__2", s3_has_package_scopes_default = "l_Lake_CacheServiceS3Config_hasPackageScopes___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.CacheServiceReservoirConfig.apiEndpoint._proj._redArg`: the field's `ConfigProj`.
    #[lean_obj::lean_export("Lake.CacheServiceReservoirConfig.apiEndpoint._proj._redArg", world, boxed)] reservoir_api_endpoint_proj_red_arg: reservoir_api_endpoint_get = "l_Lake_CacheServiceReservoirConfig_apiEndpoint___proj___redArg___lam__0___boxed", reservoir_api_endpoint_set = "l_Lake_CacheServiceReservoirConfig_apiEndpoint___proj___redArg___lam__1___boxed", reservoir_api_endpoint_modify = "l_Lake_CacheServiceReservoirConfig_apiEndpoint___proj___redArg___lam__2", reservoir_api_endpoint_default = "l_Lake_CacheServiceReservoirConfig_apiEndpoint___proj___redArg___lam__3___boxed";
}

/// Each service configuration field's `instConfigField` (v4.37), of the structure's parameter
/// (the service's name, unused): the projection's `ConfigProj`.
macro_rules! service_inst_config_field {
    ($($(#[$doc:meta])* $f:ident = $proj:ident;)*) => {
        $(
            $(#[$doc])*
            pub fn $f(_name: &LString) -> Obj {
                $proj()
            }
        )*
    };
}

service_inst_config_field! {
    /// `Lake.CacheServiceS3Config.artifactEndpoint.instConfigField`.
    #[lean_obj::lean_export("Lake.CacheServiceS3Config.artifactEndpoint.instConfigField", boxed, red_arg(void), red_arg_boxed)] s3_artifact_endpoint_inst_config_field = s3_artifact_endpoint_proj_red_arg;
    /// `Lake.CacheServiceS3Config.revisionEndpoint.instConfigField`.
    #[lean_obj::lean_export("Lake.CacheServiceS3Config.revisionEndpoint.instConfigField", boxed, red_arg(void), red_arg_boxed)] s3_revision_endpoint_inst_config_field = s3_revision_endpoint_proj_red_arg;
    /// `Lake.CacheServiceS3Config.hasPackageScopes.instConfigField`.
    #[lean_obj::lean_export("Lake.CacheServiceS3Config.hasPackageScopes.instConfigField", boxed, red_arg(void), red_arg_boxed)] s3_has_package_scopes_inst_config_field = s3_has_package_scopes_proj_red_arg;
    /// `Lake.CacheServiceReservoirConfig.apiEndpoint.instConfigField`.
    #[lean_obj::lean_export("Lake.CacheServiceReservoirConfig.apiEndpoint.instConfigField", boxed, red_arg(void), red_arg_boxed)] reservoir_api_endpoint_inst_config_field = reservoir_api_endpoint_proj_red_arg;
}

/// `Lake.CacheConfig._fields` and `Lake.CacheConfig.instConfigFields` (`service` the name of
/// `services`).
#[lean_obj::lean_export("Lake.CacheConfig.instConfigFields", module = "Lake.Config.LakeConfig")]
#[lean_obj::lean_export("Lake.CacheConfig._fields", module = "Lake.Config.LakeConfig")]
pub fn cache_config_fields() -> Obj {
    LArray::from_vec(vec![
        config_field_info(
            name!("defaultService"),
            name!("defaultService"),
            true,
            false,
        ),
        config_field_info(
            name!("defaultUploadService"),
            name!("defaultUploadService"),
            true,
            false,
        ),
        config_field_info(name!("service"), name!("services"), true, false),
    ])
    .into_obj()
}

/// `Lake.CacheServiceS3Config._fields` (v4.37).
#[lean_obj::lean_export("Lake.CacheServiceS3Config._fields", module = "Lake.Config.LakeConfig")]
pub fn cache_service_s3_config_fields() -> Obj {
    LArray::from_vec(vec![
        config_field_info(
            name!("artifactEndpoint"),
            name!("artifactEndpoint"),
            true,
            false,
        ),
        config_field_info(
            name!("revisionEndpoint"),
            name!("revisionEndpoint"),
            true,
            false,
        ),
        config_field_info(
            name!("hasPackageScopes"),
            name!("hasPackageScopes"),
            true,
            false,
        ),
    ])
    .into_obj()
}

/// `Lake.CacheServiceS3Config.instConfigFields name` (v4.37): the fields.
#[lean_obj::lean_export(
    "Lake.CacheServiceS3Config.instConfigFields",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn cache_service_s3_config_inst_config_fields(_name: &LString) -> Obj {
    cache_service_s3_config_fields()
}

/// `Lake.CacheServiceReservoirConfig._fields` (v4.37).
#[lean_obj::lean_export(
    "Lake.CacheServiceReservoirConfig._fields",
    module = "Lake.Config.LakeConfig"
)]
pub fn cache_service_reservoir_config_fields() -> Obj {
    LArray::from_vec(vec![config_field_info(
        name!("apiEndpoint"),
        name!("apiEndpoint"),
        true,
        false,
    )])
    .into_obj()
}

/// `Lake.CacheServiceReservoirConfig.instConfigFields name` (v4.37): the fields.
#[lean_obj::lean_export(
    "Lake.CacheServiceReservoirConfig.instConfigFields",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn cache_service_reservoir_config_inst_config_fields(_name: &LString) -> Obj {
    cache_service_reservoir_config_fields()
}

/// `Lake.LakeConfig._fields` and `Lake.LakeConfig.instConfigFields`.
#[lean_obj::lean_export("Lake.LakeConfig.instConfigFields", module = "Lake.Config.LakeConfig")]
#[lean_obj::lean_export("Lake.LakeConfig._fields", module = "Lake.Config.LakeConfig")]
pub fn lake_config_fields() -> Obj {
    LArray::from_vec(vec![config_field_info(
        name!("cache"),
        name!("cache"),
        true,
        false,
    )])
    .into_obj()
}

/// `Lake.CacheConfig.instConfigInfo`.
#[lean_obj::lean_export("Lake.CacheConfig.instConfigInfo", module = "Lake.Config.LakeConfig")]
pub fn cache_config_inst_config_info() -> Obj {
    config_info(cache_config_fields(), 0)
}

/// `Lake.CacheServiceS3Config.instConfigInfo` (v4.37; one parameter, the service's name).
#[lean_obj::lean_export(
    "Lake.CacheServiceS3Config.instConfigInfo",
    module = "Lake.Config.LakeConfig"
)]
pub fn cache_service_s3_config_inst_config_info() -> Obj {
    config_info(cache_service_s3_config_fields(), 1)
}

/// `Lake.CacheServiceReservoirConfig.instConfigInfo` (v4.37; one parameter, the service's name).
#[lean_obj::lean_export(
    "Lake.CacheServiceReservoirConfig.instConfigInfo",
    module = "Lake.Config.LakeConfig"
)]
pub fn cache_service_reservoir_config_inst_config_info() -> Obj {
    config_info(cache_service_reservoir_config_fields(), 1)
}

/// `Lake.LakeConfig.instConfigInfo`.
#[lean_obj::lean_export("Lake.LakeConfig.instConfigInfo", module = "Lake.Config.LakeConfig")]
pub fn lake_config_inst_config_info() -> Obj {
    config_info(lake_config_fields(), 0)
}

/// `Lake.instInhabitedCacheConfig.default`, `Lake.instInhabitedCacheConfig` and
/// `Lake.CacheConfig.instEmptyCollection`: `⟨"", "", {}⟩` (v4.37: `services` an empty
/// `NameMap`, the tree's leaf); also the `LakeConfig` ones (a configuration of one field is that
/// field).
#[lean_obj::lean_export(
    "Lake.LakeConfig.instEmptyCollection",
    module = "Lake.Config.LakeConfig"
)]
#[lean_obj::lean_export(
    "Lake.CacheConfig.instEmptyCollection",
    module = "Lake.Config.LakeConfig"
)]
pub fn inst_inhabited_cache_config() -> Obj {
    Obj::new_ctor(
        0,
        [
            LString::new("").into_obj(),
            LString::new("").into_obj(),
            Obj::boxed(1),
        ],
        0,
    )
    .finish()
}

/// `Lake.instInhabitedCacheServiceS3Config.default name` (v4.37): `⟨"", "", true⟩`.
#[lean_obj::lean_export(
    "Lake.instInhabitedCacheServiceS3Config.default",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_inhabited_cache_service_s3_config_default(_name: &LString) -> Obj {
    let e = || LString::new("").into_obj();
    Obj::new_ctor(0, [e(), e()], 1).u8(0, 1).finish()
}

/// `Lake.instInhabitedCacheServiceS3Config name` and `Lake.CacheServiceS3Config.instEmptyCollection
/// name` (v4.37): the default (`instInhabitedCacheServiceS3Config.default`'s value).
#[lean_obj::lean_export(
    "Lake.CacheServiceS3Config.instEmptyCollection",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
#[lean_obj::lean_export(
    "Lake.instInhabitedCacheServiceS3Config",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_inhabited_cache_service_s3_config(name: &LString) -> Obj {
    inst_inhabited_cache_service_s3_config_default(name)
}

/// `Lake.instInhabitedCacheServiceReservoirConfig name`, its `default` and
/// `Lake.CacheServiceReservoirConfig.instEmptyCollection name` (v4.37): `⟨""⟩` (a one-field
/// structure: its string).
#[lean_obj::lean_export(
    "Lake.CacheServiceReservoirConfig.instEmptyCollection",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
#[lean_obj::lean_export(
    "Lake.instInhabitedCacheServiceReservoirConfig.default",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
#[lean_obj::lean_export(
    "Lake.instInhabitedCacheServiceReservoirConfig",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_inhabited_cache_service_reservoir_config(_name: &LString) -> Obj {
    LString::new("").into_obj()
}

// ----- The closures of the field projections (see `lean_config`'s helpers).

/// The `CacheConfig` (objects `defaultService` 0, `defaultUploadService` 1, `services` 2),
/// `CacheServiceS3Config` (objects `artifactEndpoint` 0, `revisionEndpoint` 1, byte
/// `hasPackageScopes` 0), `CacheServiceReservoirConfig` and `LakeConfig` (their one field, the
/// configuration itself) fields' closures.
pub mod lake_config_lams {
    use crate::config::lean_config::{obj_field_lams, u8_field_lams};
    use lean_obj::{LString, Obj, Value};

    obj_field_lams!("CacheConfig.defaultService": #[lean_obj::lean_export("Lake.CacheConfig.defaultService._proj._lam_0", boxed)] default_service_get, #[lean_obj::lean_export("Lake.CacheConfig.defaultService._proj._lam_1")] default_service_set, #[lean_obj::lean_export("Lake.CacheConfig.defaultService._proj._lam_2")] default_service_modify = 0);
    obj_field_lams!("CacheConfig.defaultUploadService": #[lean_obj::lean_export("Lake.CacheConfig.defaultUploadService._proj._lam_0", boxed)] default_upload_service_get, #[lean_obj::lean_export("Lake.CacheConfig.defaultUploadService._proj._lam_1")] default_upload_service_set, #[lean_obj::lean_export("Lake.CacheConfig.defaultUploadService._proj._lam_2")] default_upload_service_modify = 1);
    obj_field_lams!("CacheConfig.services": #[lean_obj::lean_export("Lake.CacheConfig.services._proj._lam_0", boxed)] services_get, #[lean_obj::lean_export("Lake.CacheConfig.services._proj._lam_1")] services_set, #[lean_obj::lean_export("Lake.CacheConfig.services._proj._lam_2")] services_modify = 2);
    obj_field_lams!("CacheServiceS3Config.artifactEndpoint": #[lean_obj::lean_export("Lake.CacheServiceS3Config.artifactEndpoint._proj._redArg._lam_0", boxed)] s3_artifact_endpoint_get, #[lean_obj::lean_export("Lake.CacheServiceS3Config.artifactEndpoint._proj._redArg._lam_1")] s3_artifact_endpoint_set, #[lean_obj::lean_export("Lake.CacheServiceS3Config.artifactEndpoint._proj._redArg._lam_2")] s3_artifact_endpoint_modify = 0);
    obj_field_lams!("CacheServiceS3Config.revisionEndpoint": #[lean_obj::lean_export("Lake.CacheServiceS3Config.revisionEndpoint._proj._redArg._lam_0", boxed)] s3_revision_endpoint_get, #[lean_obj::lean_export("Lake.CacheServiceS3Config.revisionEndpoint._proj._redArg._lam_1")] s3_revision_endpoint_set, #[lean_obj::lean_export("Lake.CacheServiceS3Config.revisionEndpoint._proj._redArg._lam_2")] s3_revision_endpoint_modify = 1);
    u8_field_lams!("CacheServiceS3Config.hasPackageScopes": #[lean_obj::lean_export("Lake.CacheServiceS3Config.hasPackageScopes._proj._redArg._lam_0", boxed)] s3_has_package_scopes_get, #[lean_obj::lean_export("Lake.CacheServiceS3Config.hasPackageScopes._proj._redArg._lam_1", boxed)] s3_has_package_scopes_set, #[lean_obj::lean_export("Lake.CacheServiceS3Config.hasPackageScopes._proj._redArg._lam_2")] s3_has_package_scopes_modify = 0);

    /// The get closure of `LakeConfig.cache` (the configuration is its one field).
    #[lean_obj::lean_export("Lake.LakeConfig.cache._proj._lam_0", boxed)]
    pub fn cache_get(cfg: &Obj) -> Obj {
        cfg.clone()
    }

    /// The set closure of `LakeConfig.cache`: the new value is the configuration.
    #[lean_obj::lean_export("Lake.LakeConfig.cache._proj._lam_1", boxed)]
    pub fn cache_set(v: &Obj, _cfg: &Obj) -> Obj {
        v.clone()
    }

    /// The modify closure of `LakeConfig.cache`: `f cfg`.
    #[lean_obj::lean_export("Lake.LakeConfig.cache._proj._lam_2")]
    pub fn cache_modify(f: Obj, cfg: Obj) -> Obj {
        lean_obj::closure::Closure::from_obj(f).into_apply(vec![cfg])
    }

    /// `LakeConfig.cache`'s default (the default `CacheConfig`).
    #[lean_obj::lean_export("Lake.LakeConfig.cache._proj._lam_3", boxed)]
    pub fn cache_default(_cfg: &Obj) -> Obj {
        super::inst_inhabited_cache_config()
    }

    /// `CacheConfig.defaultService`'s default (`""`; also `defaultUploadService`'s).
    #[lean_obj::lean_export("Lake.CacheConfig.defaultService._proj._lam_3", boxed)]
    pub fn default_service_default(_cfg: &Obj) -> Obj {
        LString::new("").into_obj()
    }

    /// `CacheConfig.services`'s default (`{}`, v4.37: an empty `NameMap`, the tree's leaf).
    #[lean_obj::lean_export("Lake.CacheConfig.services._proj._lam_3", boxed)]
    pub fn services_default(_cfg: &Obj) -> Obj {
        Obj::boxed(1)
    }

    /// `CacheServiceS3Config.artifactEndpoint`'s default (`""`; also `revisionEndpoint`'s).
    #[lean_obj::lean_export(
        "Lake.CacheServiceS3Config.artifactEndpoint._proj._redArg._lam_3",
        boxed
    )]
    pub fn s3_artifact_endpoint_default(_cfg: &Obj) -> Obj {
        LString::new("").into_obj()
    }

    /// `CacheServiceS3Config.hasPackageScopes`'s default (`true`).
    #[lean_obj::lean_export(
        "Lake.CacheServiceS3Config.hasPackageScopes._proj._redArg._lam_3",
        boxed
    )]
    pub fn s3_has_package_scopes_default(_cfg: &Obj) -> u8 {
        1
    }

    /// The get closure of `CacheServiceReservoirConfig.apiEndpoint` (the configuration is its
    /// one field).
    #[lean_obj::lean_export(
        "Lake.CacheServiceReservoirConfig.apiEndpoint._proj._redArg._lam_0",
        boxed
    )]
    pub fn reservoir_api_endpoint_get(cfg: &Obj) -> Obj {
        cfg.clone()
    }

    /// The set closure of `CacheServiceReservoirConfig.apiEndpoint`: the new value is the
    /// configuration.
    #[lean_obj::lean_export(
        "Lake.CacheServiceReservoirConfig.apiEndpoint._proj._redArg._lam_1",
        boxed
    )]
    pub fn reservoir_api_endpoint_set(v: &Obj, _cfg: &Obj) -> Obj {
        v.clone()
    }

    /// The modify closure of `CacheServiceReservoirConfig.apiEndpoint`: `f cfg`.
    #[lean_obj::lean_export("Lake.CacheServiceReservoirConfig.apiEndpoint._proj._redArg._lam_2")]
    pub fn reservoir_api_endpoint_modify(f: Obj, cfg: Obj) -> Obj {
        lean_obj::closure::Closure::cast_ref(&f).apply(vec![cfg])
    }

    /// `CacheServiceReservoirConfig.apiEndpoint`'s default (`""`).
    #[lean_obj::lean_export(
        "Lake.CacheServiceReservoirConfig.apiEndpoint._proj._redArg._lam_3",
        boxed
    )]
    pub fn reservoir_api_endpoint_default(_cfg: &Obj) -> Obj {
        LString::new("").into_obj()
    }
}
