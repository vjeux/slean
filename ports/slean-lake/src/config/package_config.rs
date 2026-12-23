//! Port of Lake's `Lake.Config.PackageConfig` (`src/lake/Lake/Config/PackageConfig.lean`): the
//! package configuration's default build archive name, its abbreviations, and what
//! `configuration` generates for the structure (its fields and `ConfigInfo`; the field
//! projections take the structure's parameters, so they are functions, the original's).

#![forbid(unsafe_code)]

use crate::config::lean_config::{
    LEAN_CONFIG_FIELDS, canonical_fields, config_field_info, config_info, config_proj_fn,
};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;

/// `Lake.defaultBuildArchive name`: `s!"{name.toString false}-{System.Platform.target}.tar.gz"`.
#[lean_obj::lean_export("Lake.defaultBuildArchive")]
pub fn default_build_archive(name: Name) -> LString {
    let n = slean_init::core_data::init::data::to_string::name::name_to_string(name, false);
    let target = crate::build::common::PLATFORM_TARGET.get();
    LString::new(&format!("{}-{}.tar.gz", n.as_str(), target.as_str()))
}

/// `Lake.PackageConfig.origName cfg`: the configuration's original name parameter `n`.
#[lean_obj::lean_export("Lake.PackageConfig.origName", boxed)]
pub fn package_config_orig_name(_p: &Name, n: &Name, _cfg: &Obj) -> Name {
    n.clone()
}

/// `Lake.PackageConfig.origName._redArg`.
#[lean_obj::lean_export("Lake.PackageConfig.origName._redArg", boxed)]
pub fn package_config_orig_name_red_arg(n: &Obj) -> Obj {
    n.clone()
}

/// `Lake.PackageDecl.name decl`: its key name (`@keyName`, the declaration's second field).
#[lean_obj::lean_export("Lake.PackageDecl.name", boxed)]
pub fn package_decl_name(decl: &Obj) -> Name {
    Name::cast_ref(decl.ctor().expect("a PackageDecl").field(1)).clone()
}

/// `Lake.PackageConfig._fields`: its own fields (aliases not canonical), then those of its
/// parents `WorkspaceConfig` and `LeanConfig`, each followed by the parent projection.
#[lean_obj::lean_export("Lake.PackageConfig._fields", module = "Lake.Config.PackageConfig")]
pub fn package_config_fields() -> Obj {
    let own = [
        (name!("bootstrap"), name!("bootstrap")),
        (name!("extraDepTargets"), name!("extraDepTargets")),
        (name!("precompileModules"), name!("precompileModules")),
        (name!("moreGlobalServerArgs"), name!("moreGlobalServerArgs")),
        (name!("moreServerArgs"), name!("moreGlobalServerArgs")),
        (name!("srcDir"), name!("srcDir")),
        (name!("buildDir"), name!("buildDir")),
        (name!("leanLibDir"), name!("leanLibDir")),
        (name!("nativeLibDir"), name!("nativeLibDir")),
        (name!("binDir"), name!("binDir")),
        (name!("irDir"), name!("irDir")),
        (name!("releaseRepo"), name!("releaseRepo")),
        (name!("releaseRepo?"), name!("releaseRepo")),
        (name!("buildArchive"), name!("buildArchive")),
        (name!("buildArchive?"), name!("buildArchive")),
        (name!("preferReleaseBuild"), name!("preferReleaseBuild")),
        (name!("testDriver"), name!("testDriver")),
        (name!("testRunner"), name!("testDriver")),
        (name!("testDriverArgs"), name!("testDriverArgs")),
        (name!("lintDriver"), name!("lintDriver")),
        (name!("lintDriverArgs"), name!("lintDriverArgs")),
        (name!("version"), name!("version")),
        (name!("versionTags"), name!("versionTags")),
        (name!("description"), name!("description")),
        (name!("keywords"), name!("keywords")),
        (name!("homepage"), name!("homepage")),
        (name!("license"), name!("license")),
        (name!("licenseFiles"), name!("licenseFiles")),
        (name!("readmeFile"), name!("readmeFile")),
        (name!("reservoir"), name!("reservoir")),
        (name!("enableArtifactCache?"), name!("enableArtifactCache?")),
        (name!("enableArtifactCache"), name!("enableArtifactCache?")),
        (name!("restoreAllArtifacts?"), name!("restoreAllArtifacts?")),
        (name!("restoreAllArtifacts"), name!("restoreAllArtifacts?")),
        (name!("libPrefixOnWindows"), name!("libPrefixOnWindows")),
        (name!("allowImportAll"), name!("allowImportAll")),
        (name!("builtinLint?"), name!("builtinLint?")),
        (name!("builtinLint"), name!("builtinLint?")),
        (name!("fixedToolchain"), name!("fixedToolchain")),
    ];
    let mut fields: Vec<Obj> = own
        .iter()
        .map(|(name, real)| config_field_info(*name, *real, name == real, false))
        .collect();
    // `WorkspaceConfig`'s one field
    fields.extend(canonical_fields(&[name!("packagesDir")]));
    fields.push(config_field_info(
        name!("toWorkspaceConfig"),
        name!("toWorkspaceConfig"),
        false,
        true,
    ));
    fields.extend(canonical_fields(&LEAN_CONFIG_FIELDS));
    fields.push(config_field_info(
        name!("toLeanConfig"),
        name!("toLeanConfig"),
        false,
        true,
    ));
    LArray::from_vec(fields).into_obj()
}

/// `Lake.PackageConfig.instConfigInfo`: the fields of the structure (of two parameters, the
/// package's key and original names).
#[lean_obj::lean_export(
    "Lake.PackageConfig.instConfigInfo",
    module = "Lake.Config.PackageConfig"
)]
pub fn package_config_inst_config_info() -> Obj {
    config_info(package_config_fields(), 2)
}

/// `Lake.instTypeNamePackageDecl` (`deriving TypeName`, and its hygienic `instImpl`).
#[lean_obj::lean_export(
    "Lake.instImpl._@.Lake.Config.PackageConfig.1370621153._hygCtx._hyg.18",
    module = "Lake.Config.PackageConfig"
)]
#[lean_obj::lean_export("Lake.instTypeNamePackageDecl", module = "Lake.Config.PackageConfig")]
pub fn inst_type_name_package_decl() -> Obj {
    lean_name!("Lake.PackageDecl").into_obj()
}

// ----- What `configuration` generates for each field: its `ConfigProj` (get, set, modify and
// default closures over the compiled lambdas, as `lean_config.rs`'s), of the structure's
// parameters (the package's names, which the closed term ignores), returned shared. The
// compiler shares equal lambdas between fields (a default such as `false` is `bootstrap`'s), so
// each field names the lambdas its compiled closed term holds.
config_proj_fn! {
    /// `Lake.PackageConfig.allowImportAll._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.allowImportAll._proj", boxed)] allow_import_all_proj(_p: &Name, _n: &Name): allow_import_all_get = "l_Lake_PackageConfig_allowImportAll___proj___lam__0___boxed", allow_import_all_set = "l_Lake_PackageConfig_allowImportAll___proj___lam__1___boxed", allow_import_all_modify = "l_Lake_PackageConfig_allowImportAll___proj___lam__2", allow_import_all_default = "l_Lake_PackageConfig_bootstrap___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.binDir._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.binDir._proj", boxed)] bin_dir_proj(_p: &Name, _n: &Name): bin_dir_get = "l_Lake_PackageConfig_binDir___proj___lam__0___boxed", bin_dir_set = "l_Lake_PackageConfig_binDir___proj___lam__1", bin_dir_modify = "l_Lake_PackageConfig_binDir___proj___lam__2", bin_dir_default = "l_Lake_PackageConfig_binDir___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.bootstrap._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.bootstrap._proj", boxed)] bootstrap_proj(_p: &Name, _n: &Name): bootstrap_get = "l_Lake_PackageConfig_bootstrap___proj___lam__0___boxed", bootstrap_set = "l_Lake_PackageConfig_bootstrap___proj___lam__1___boxed", bootstrap_modify = "l_Lake_PackageConfig_bootstrap___proj___lam__2", bootstrap_default = "l_Lake_PackageConfig_bootstrap___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.buildArchive._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.buildArchive._proj", boxed)] build_archive_proj(_p: &Name, _n: &Name): build_archive_get = "l_Lake_PackageConfig_buildArchive___proj___lam__0___boxed", build_archive_set = "l_Lake_PackageConfig_buildArchive___proj___lam__1", build_archive_modify = "l_Lake_PackageConfig_buildArchive___proj___lam__2", build_archive_default = "l_Lake_PackageConfig_releaseRepo___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.buildDir._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.buildDir._proj", boxed)] build_dir_proj(_p: &Name, _n: &Name): build_dir_get = "l_Lake_PackageConfig_buildDir___proj___lam__0___boxed", build_dir_set = "l_Lake_PackageConfig_buildDir___proj___lam__1", build_dir_modify = "l_Lake_PackageConfig_buildDir___proj___lam__2", build_dir_default = "l_Lake_PackageConfig_buildDir___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.builtinLint?._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.builtinLint?._proj", boxed)] builtin_lint_q_proj(_p: &Name, _n: &Name): builtin_lint_q_get = "l_Lake_PackageConfig_builtinLint_x3f___proj___lam__0___boxed", builtin_lint_q_set = "l_Lake_PackageConfig_builtinLint_x3f___proj___lam__1", builtin_lint_q_modify = "l_Lake_PackageConfig_builtinLint_x3f___proj___lam__2", builtin_lint_q_default = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.description._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.description._proj", boxed)] description_proj(_p: &Name, _n: &Name): description_get = "l_Lake_PackageConfig_description___proj___lam__0___boxed", description_set = "l_Lake_PackageConfig_description___proj___lam__1", description_modify = "l_Lake_PackageConfig_description___proj___lam__2", description_default = "l_Lake_PackageConfig_testDriver___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.enableArtifactCache?._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.enableArtifactCache?._proj", boxed)] enable_artifact_cache_q_proj(_p: &Name, _n: &Name): enable_artifact_cache_q_get = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___lam__0___boxed", enable_artifact_cache_q_set = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___lam__1", enable_artifact_cache_q_modify = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___lam__2", enable_artifact_cache_q_default = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.extraDepTargets._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.extraDepTargets._proj", boxed)] extra_dep_targets_proj(_p: &Name, _n: &Name): extra_dep_targets_get = "l_Lake_PackageConfig_extraDepTargets___proj___lam__0___boxed", extra_dep_targets_set = "l_Lake_PackageConfig_extraDepTargets___proj___lam__1", extra_dep_targets_modify = "l_Lake_PackageConfig_extraDepTargets___proj___lam__2", extra_dep_targets_default = "l_Lake_PackageConfig_extraDepTargets___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.fixedToolchain._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.fixedToolchain._proj", boxed)] fixed_toolchain_proj(_p: &Name, _n: &Name): fixed_toolchain_get = "l_Lake_PackageConfig_fixedToolchain___proj___lam__0___boxed", fixed_toolchain_set = "l_Lake_PackageConfig_fixedToolchain___proj___lam__1___boxed", fixed_toolchain_modify = "l_Lake_PackageConfig_fixedToolchain___proj___lam__2", fixed_toolchain_default = "l_Lake_PackageConfig_bootstrap___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.homepage._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.homepage._proj", boxed)] homepage_proj(_p: &Name, _n: &Name): homepage_get = "l_Lake_PackageConfig_homepage___proj___lam__0___boxed", homepage_set = "l_Lake_PackageConfig_homepage___proj___lam__1", homepage_modify = "l_Lake_PackageConfig_homepage___proj___lam__2", homepage_default = "l_Lake_PackageConfig_testDriver___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.irDir._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.irDir._proj", boxed)] ir_dir_proj(_p: &Name, _n: &Name): ir_dir_get = "l_Lake_PackageConfig_irDir___proj___lam__0___boxed", ir_dir_set = "l_Lake_PackageConfig_irDir___proj___lam__1", ir_dir_modify = "l_Lake_PackageConfig_irDir___proj___lam__2", ir_dir_default = "l_Lake_PackageConfig_irDir___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.keywords._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.keywords._proj", boxed)] keywords_proj(_p: &Name, _n: &Name): keywords_get = "l_Lake_PackageConfig_keywords___proj___lam__0___boxed", keywords_set = "l_Lake_PackageConfig_keywords___proj___lam__1", keywords_modify = "l_Lake_PackageConfig_keywords___proj___lam__2", keywords_default = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.leanLibDir._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.leanLibDir._proj", boxed)] lean_lib_dir_proj(_p: &Name, _n: &Name): lean_lib_dir_get = "l_Lake_PackageConfig_leanLibDir___proj___lam__0___boxed", lean_lib_dir_set = "l_Lake_PackageConfig_leanLibDir___proj___lam__1", lean_lib_dir_modify = "l_Lake_PackageConfig_leanLibDir___proj___lam__2", lean_lib_dir_default = "l_Lake_PackageConfig_leanLibDir___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.libPrefixOnWindows._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.libPrefixOnWindows._proj", boxed)] lib_prefix_on_windows_proj(_p: &Name, _n: &Name): lib_prefix_on_windows_get = "l_Lake_PackageConfig_libPrefixOnWindows___proj___lam__0___boxed", lib_prefix_on_windows_set = "l_Lake_PackageConfig_libPrefixOnWindows___proj___lam__1___boxed", lib_prefix_on_windows_modify = "l_Lake_PackageConfig_libPrefixOnWindows___proj___lam__2", lib_prefix_on_windows_default = "l_Lake_PackageConfig_bootstrap___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.license._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.license._proj", boxed)] license_proj(_p: &Name, _n: &Name): license_get = "l_Lake_PackageConfig_license___proj___lam__0___boxed", license_set = "l_Lake_PackageConfig_license___proj___lam__1", license_modify = "l_Lake_PackageConfig_license___proj___lam__2", license_default = "l_Lake_PackageConfig_testDriver___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.licenseFiles._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.licenseFiles._proj", boxed)] license_files_proj(_p: &Name, _n: &Name): license_files_get = "l_Lake_PackageConfig_licenseFiles___proj___lam__0___boxed", license_files_set = "l_Lake_PackageConfig_licenseFiles___proj___lam__1", license_files_modify = "l_Lake_PackageConfig_licenseFiles___proj___lam__2", license_files_default = "l_Lake_PackageConfig_licenseFiles___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.lintDriver._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.lintDriver._proj", boxed)] lint_driver_proj(_p: &Name, _n: &Name): lint_driver_get = "l_Lake_PackageConfig_lintDriver___proj___lam__0___boxed", lint_driver_set = "l_Lake_PackageConfig_lintDriver___proj___lam__1", lint_driver_modify = "l_Lake_PackageConfig_lintDriver___proj___lam__2", lint_driver_default = "l_Lake_PackageConfig_testDriver___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.lintDriverArgs._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.lintDriverArgs._proj", boxed)] lint_driver_args_proj(_p: &Name, _n: &Name): lint_driver_args_get = "l_Lake_PackageConfig_lintDriverArgs___proj___lam__0___boxed", lint_driver_args_set = "l_Lake_PackageConfig_lintDriverArgs___proj___lam__1", lint_driver_args_modify = "l_Lake_PackageConfig_lintDriverArgs___proj___lam__2", lint_driver_args_default = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.moreGlobalServerArgs._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.moreGlobalServerArgs._proj", boxed)] more_global_server_args_proj(_p: &Name, _n: &Name): more_global_server_args_get = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___lam__0___boxed", more_global_server_args_set = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___lam__1", more_global_server_args_modify = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___lam__2", more_global_server_args_default = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.nativeLibDir._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.nativeLibDir._proj", boxed)] native_lib_dir_proj(_p: &Name, _n: &Name): native_lib_dir_get = "l_Lake_PackageConfig_nativeLibDir___proj___lam__0___boxed", native_lib_dir_set = "l_Lake_PackageConfig_nativeLibDir___proj___lam__1", native_lib_dir_modify = "l_Lake_PackageConfig_nativeLibDir___proj___lam__2", native_lib_dir_default = "l_Lake_PackageConfig_nativeLibDir___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.precompileModules._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.precompileModules._proj", boxed)] precompile_modules_proj(_p: &Name, _n: &Name): precompile_modules_get = "l_Lake_PackageConfig_precompileModules___proj___lam__0___boxed", precompile_modules_set = "l_Lake_PackageConfig_precompileModules___proj___lam__1___boxed", precompile_modules_modify = "l_Lake_PackageConfig_precompileModules___proj___lam__2", precompile_modules_default = "l_Lake_PackageConfig_bootstrap___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.preferReleaseBuild._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.preferReleaseBuild._proj", boxed)] prefer_release_build_proj(_p: &Name, _n: &Name): prefer_release_build_get = "l_Lake_PackageConfig_preferReleaseBuild___proj___lam__0___boxed", prefer_release_build_set = "l_Lake_PackageConfig_preferReleaseBuild___proj___lam__1___boxed", prefer_release_build_modify = "l_Lake_PackageConfig_preferReleaseBuild___proj___lam__2", prefer_release_build_default = "l_Lake_PackageConfig_bootstrap___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.readmeFile._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.readmeFile._proj", boxed)] readme_file_proj(_p: &Name, _n: &Name): readme_file_get = "l_Lake_PackageConfig_readmeFile___proj___lam__0___boxed", readme_file_set = "l_Lake_PackageConfig_readmeFile___proj___lam__1", readme_file_modify = "l_Lake_PackageConfig_readmeFile___proj___lam__2", readme_file_default = "l_Lake_PackageConfig_readmeFile___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.releaseRepo._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.releaseRepo._proj", boxed)] release_repo_proj(_p: &Name, _n: &Name): release_repo_get = "l_Lake_PackageConfig_releaseRepo___proj___lam__0___boxed", release_repo_set = "l_Lake_PackageConfig_releaseRepo___proj___lam__1", release_repo_modify = "l_Lake_PackageConfig_releaseRepo___proj___lam__2", release_repo_default = "l_Lake_PackageConfig_releaseRepo___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.reservoir._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.reservoir._proj", boxed)] reservoir_proj(_p: &Name, _n: &Name): reservoir_get = "l_Lake_PackageConfig_reservoir___proj___lam__0___boxed", reservoir_set = "l_Lake_PackageConfig_reservoir___proj___lam__1___boxed", reservoir_modify = "l_Lake_PackageConfig_reservoir___proj___lam__2", reservoir_default = "l_Lake_PackageConfig_reservoir___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.restoreAllArtifacts?._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.restoreAllArtifacts?._proj", boxed)] restore_all_artifacts_q_proj(_p: &Name, _n: &Name): restore_all_artifacts_q_get = "l_Lake_PackageConfig_restoreAllArtifacts_x3f___proj___lam__0___boxed", restore_all_artifacts_q_set = "l_Lake_PackageConfig_restoreAllArtifacts_x3f___proj___lam__1", restore_all_artifacts_q_modify = "l_Lake_PackageConfig_restoreAllArtifacts_x3f___proj___lam__2", restore_all_artifacts_q_default = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.srcDir._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.srcDir._proj", boxed)] src_dir_proj(_p: &Name, _n: &Name): src_dir_get = "l_Lake_PackageConfig_srcDir___proj___lam__0___boxed", src_dir_set = "l_Lake_PackageConfig_srcDir___proj___lam__1", src_dir_modify = "l_Lake_PackageConfig_srcDir___proj___lam__2", src_dir_default = "l_Lake_PackageConfig_srcDir___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.testDriver._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.testDriver._proj", boxed)] test_driver_proj(_p: &Name, _n: &Name): test_driver_get = "l_Lake_PackageConfig_testDriver___proj___lam__0___boxed", test_driver_set = "l_Lake_PackageConfig_testDriver___proj___lam__1", test_driver_modify = "l_Lake_PackageConfig_testDriver___proj___lam__2", test_driver_default = "l_Lake_PackageConfig_testDriver___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.testDriverArgs._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.testDriverArgs._proj", boxed)] test_driver_args_proj(_p: &Name, _n: &Name): test_driver_args_get = "l_Lake_PackageConfig_testDriverArgs___proj___lam__0___boxed", test_driver_args_set = "l_Lake_PackageConfig_testDriverArgs___proj___lam__1", test_driver_args_modify = "l_Lake_PackageConfig_testDriverArgs___proj___lam__2", test_driver_args_default = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.toLeanConfig._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.toLeanConfig._proj", boxed)] to_lean_config_proj(_p: &Name, _n: &Name): to_lean_config_get = "l_Lake_PackageConfig_toLeanConfig___proj___lam__0___boxed", to_lean_config_set = "l_Lake_PackageConfig_toLeanConfig___proj___lam__1", to_lean_config_modify = "l_Lake_PackageConfig_toLeanConfig___proj___lam__2", to_lean_config_default = "l_Lake_PackageConfig_toLeanConfig___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.toWorkspaceConfig._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.toWorkspaceConfig._proj", boxed)] to_workspace_config_proj(_p: &Name, _n: &Name): to_workspace_config_get = "l_Lake_PackageConfig_toWorkspaceConfig___proj___lam__0___boxed", to_workspace_config_set = "l_Lake_PackageConfig_toWorkspaceConfig___proj___lam__1", to_workspace_config_modify = "l_Lake_PackageConfig_toWorkspaceConfig___proj___lam__2", to_workspace_config_default = "l_Lake_PackageConfig_toWorkspaceConfig___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.version._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.version._proj", boxed)] version_proj(_p: &Name, _n: &Name): version_get = "l_Lake_PackageConfig_version___proj___lam__0___boxed", version_set = "l_Lake_PackageConfig_version___proj___lam__1", version_modify = "l_Lake_PackageConfig_version___proj___lam__2", version_default = "l_Lake_PackageConfig_version___proj___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.versionTags._proj p n`: the field's `ConfigProj` (`configuration`).
    #[lean_obj::lean_export("Lake.PackageConfig.versionTags._proj", boxed)] version_tags_proj(_p: &Name, _n: &Name): version_tags_get = "l_Lake_PackageConfig_versionTags___proj___lam__0___boxed", version_tags_set = "l_Lake_PackageConfig_versionTags___proj___lam__1", version_tags_modify = "l_Lake_PackageConfig_versionTags___proj___lam__2", version_tags_default = "l_Lake_PackageConfig_versionTags___proj___lam__3___boxed";
}

/// Each field's `instConfigField` (and the parents' `instConfigParent`), of the structure's
/// parameters (the package's key and original names, unused): the projection's `ConfigProj`, the
/// closed term the compiled instance returns. The compiler shares one closed term between fields
/// of equal projections, so some instances name another field's (`moreServerArgs` returns
/// `moreGlobalServerArgs`'s, `testRunner` `testDriver`'s, `buildArchive?` `buildArchive`'s).
macro_rules! package_inst_config_field {
    ($($(#[$doc:meta])* $f:ident = $proj:ident;)*) => {
        $(
            $(#[$doc])*
            pub fn $f(p: &Name, n: &Name) -> Obj {
                $proj(p, n)
            }
        )*
    };
}

package_inst_config_field! {
    /// `Lake.PackageConfig.allowImportAll.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.allowImportAll.instConfigField", boxed)] allow_import_all_inst_config_field = allow_import_all_proj;
    /// `Lake.PackageConfig.binDir.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.binDir.instConfigField", boxed)] bin_dir_inst_config_field = bin_dir_proj;
    /// `Lake.PackageConfig.bootstrap.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.bootstrap.instConfigField", boxed)] bootstrap_inst_config_field = bootstrap_proj;
    /// `Lake.PackageConfig.buildArchive.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.buildArchive.instConfigField", boxed)] build_archive_inst_config_field = build_archive_proj;
    /// `Lake.PackageConfig.buildArchive?.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.buildArchive?.instConfigField", boxed)] build_archive_q_inst_config_field = build_archive_proj;
    /// `Lake.PackageConfig.buildDir.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.buildDir.instConfigField", boxed)] build_dir_inst_config_field = build_dir_proj;
    /// `Lake.PackageConfig.builtinLint.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.builtinLint.instConfigField", boxed)] builtin_lint_inst_config_field = builtin_lint_q_proj;
    /// `Lake.PackageConfig.builtinLint?.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.builtinLint?.instConfigField", boxed)] builtin_lint_q_inst_config_field = builtin_lint_q_proj;
    /// `Lake.PackageConfig.description.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.description.instConfigField", boxed)] description_inst_config_field = description_proj;
    /// `Lake.PackageConfig.enableArtifactCache.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.enableArtifactCache.instConfigField", boxed)] enable_artifact_cache_inst_config_field = enable_artifact_cache_q_proj;
    /// `Lake.PackageConfig.enableArtifactCache?.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.enableArtifactCache?.instConfigField", boxed)] enable_artifact_cache_q_inst_config_field = enable_artifact_cache_q_proj;
    /// `Lake.PackageConfig.extraDepTargets.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.extraDepTargets.instConfigField", boxed)] extra_dep_targets_inst_config_field = extra_dep_targets_proj;
    /// `Lake.PackageConfig.fixedToolchain.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.fixedToolchain.instConfigField", boxed)] fixed_toolchain_inst_config_field = fixed_toolchain_proj;
    /// `Lake.PackageConfig.homepage.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.homepage.instConfigField", boxed)] homepage_inst_config_field = homepage_proj;
    /// `Lake.PackageConfig.irDir.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.irDir.instConfigField", boxed)] ir_dir_inst_config_field = ir_dir_proj;
    /// `Lake.PackageConfig.keywords.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.keywords.instConfigField", boxed)] keywords_inst_config_field = keywords_proj;
    /// `Lake.PackageConfig.leanLibDir.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.leanLibDir.instConfigField", boxed)] lean_lib_dir_inst_config_field = lean_lib_dir_proj;
    /// `Lake.PackageConfig.libPrefixOnWindows.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.libPrefixOnWindows.instConfigField", boxed)] lib_prefix_on_windows_inst_config_field = lib_prefix_on_windows_proj;
    /// `Lake.PackageConfig.license.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.license.instConfigField", boxed)] license_inst_config_field = license_proj;
    /// `Lake.PackageConfig.licenseFiles.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.licenseFiles.instConfigField", boxed)] license_files_inst_config_field = license_files_proj;
    /// `Lake.PackageConfig.lintDriver.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.lintDriver.instConfigField", boxed)] lint_driver_inst_config_field = lint_driver_proj;
    /// `Lake.PackageConfig.lintDriverArgs.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.lintDriverArgs.instConfigField", boxed)] lint_driver_args_inst_config_field = lint_driver_args_proj;
    /// `Lake.PackageConfig.moreGlobalServerArgs.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.moreGlobalServerArgs.instConfigField", boxed)] more_global_server_args_inst_config_field = more_global_server_args_proj;
    /// `Lake.PackageConfig.moreServerArgs.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.moreServerArgs.instConfigField", boxed)] more_server_args_inst_config_field = more_global_server_args_proj;
    /// `Lake.PackageConfig.nativeLibDir.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.nativeLibDir.instConfigField", boxed)] native_lib_dir_inst_config_field = native_lib_dir_proj;
    /// `Lake.PackageConfig.precompileModules.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.precompileModules.instConfigField", boxed)] precompile_modules_inst_config_field = precompile_modules_proj;
    /// `Lake.PackageConfig.preferReleaseBuild.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.preferReleaseBuild.instConfigField", boxed)] prefer_release_build_inst_config_field = prefer_release_build_proj;
    /// `Lake.PackageConfig.readmeFile.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.readmeFile.instConfigField", boxed)] readme_file_inst_config_field = readme_file_proj;
    /// `Lake.PackageConfig.releaseRepo.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.releaseRepo.instConfigField", boxed)] release_repo_inst_config_field = release_repo_proj;
    /// `Lake.PackageConfig.releaseRepo?.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.releaseRepo?.instConfigField", boxed)] release_repo_q_inst_config_field = release_repo_proj;
    /// `Lake.PackageConfig.reservoir.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.reservoir.instConfigField", boxed)] reservoir_inst_config_field = reservoir_proj;
    /// `Lake.PackageConfig.restoreAllArtifacts.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.restoreAllArtifacts.instConfigField", boxed)] restore_all_artifacts_inst_config_field = restore_all_artifacts_q_proj;
    /// `Lake.PackageConfig.restoreAllArtifacts?.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.restoreAllArtifacts?.instConfigField", boxed)] restore_all_artifacts_q_inst_config_field = restore_all_artifacts_q_proj;
    /// `Lake.PackageConfig.srcDir.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.srcDir.instConfigField", boxed)] src_dir_inst_config_field = src_dir_proj;
    /// `Lake.PackageConfig.testDriver.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.testDriver.instConfigField", boxed)] test_driver_inst_config_field = test_driver_proj;
    /// `Lake.PackageConfig.testDriverArgs.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.testDriverArgs.instConfigField", boxed)] test_driver_args_inst_config_field = test_driver_args_proj;
    /// `Lake.PackageConfig.testRunner.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.testRunner.instConfigField", boxed)] test_runner_inst_config_field = test_driver_proj;
    /// `Lake.PackageConfig.version.instConfigField`.
    #[lean_obj::lean_export("Lake.PackageConfig.version.instConfigField", boxed)] version_inst_config_field = version_proj;
    /// `Lake.PackageConfig.toLeanConfig.instConfigParent`.
    #[lean_obj::lean_export("Lake.PackageConfig.toLeanConfig.instConfigParent", boxed)] to_lean_config_inst_config_parent = to_lean_config_proj;
    /// `Lake.PackageConfig.toWorkspaceConfig.instConfigParent`.
    #[lean_obj::lean_export("Lake.PackageConfig.toWorkspaceConfig.instConfigParent", boxed)] to_workspace_config_inst_config_parent = to_workspace_config_proj;
}

/// `Lake.PackageConfig.instEmptyCollection p n` (`{}`): every field's default. Its compiled
/// closed term is `instInhabitedPackageConfig.default`'s value: the parent `LeanConfig`'s `{}` is
/// `LeanConfig`'s `Inhabited` default, and the other fields' closed terms are equal.
#[lean_obj::lean_export("Lake.PackageConfig.instEmptyCollection", boxed)]
pub fn inst_empty_collection(p: &Name, n: &Name) -> lean_types::init::core::EmptyCollection<Obj> {
    lean_types::init::core::EmptyCollection::from_obj(
        crate::config::package_config::derived::lake_inst_inhabited_package_config_default(p, n),
    )
}

/// `{}`'s `StdVer` (`v!"0.0.0"`): version `0.0.0` with no special descriptor.
pub fn default_std_ver() -> Obj {
    let zero = || lean_obj::Nat::from_u64(0).into_obj();
    let core = lean_obj::Obj::new_ctor(0, [zero(), zero(), zero()], 0).finish();
    lean_obj::Obj::new_ctor(0, [core, LString::new("").into_obj()], 0).finish()
}

/// The default `LeanConfig` (`{}`): every argument and library array empty,
/// `platformIndependent := none`, `buildType := .release`, `backend := .default` and the flags
/// (`requiresModuleSystem`, `allowNonModules`) `false`: 13 objects, 4 bytes.
pub fn default_lean_config() -> Obj {
    let e = || LArray::<Obj>::new().into_obj();
    lean_obj::Obj::new_ctor(
        0,
        [
            e(),
            e(),
            e(),
            e(),
            e(),
            e(),
            e(),
            e(),
            e(),
            e(),
            Obj::boxed(0),
            e(),
            e(),
        ],
        4,
    )
    .u8(0, 3)
    .u8(1, 2)
    .finish()
}

/// The `PackageConfig` fields' closures (`_proj._lam_0` get, `_lam_1` set, `_lam_2` modify,
/// `_lam_3` default), exported for the `_proj` paps (an image's closure finds its function by
/// symbol): objects `toWorkspaceConfig` 0 … `builtinLint?` 26, bytes `bootstrap` 0 …
/// `fixedToolchain` 6.
pub mod package_config_lams {
    use crate::config::lean_config::{obj_field_lams, u8_field_lams};
    use lean_obj::{LArray, LString, Obj, Value};

    obj_field_lams!("PackageConfig.toWorkspaceConfig": #[lean_obj::lean_export("Lake.PackageConfig.toWorkspaceConfig._proj._lam_0", boxed)] to_workspace_config_get, #[lean_obj::lean_export("Lake.PackageConfig.toWorkspaceConfig._proj._lam_1")] to_workspace_config_set, #[lean_obj::lean_export("Lake.PackageConfig.toWorkspaceConfig._proj._lam_2")] to_workspace_config_modify = 0);
    obj_field_lams!("PackageConfig.toLeanConfig": #[lean_obj::lean_export("Lake.PackageConfig.toLeanConfig._proj._lam_0", boxed)] to_lean_config_get, #[lean_obj::lean_export("Lake.PackageConfig.toLeanConfig._proj._lam_1")] to_lean_config_set, #[lean_obj::lean_export("Lake.PackageConfig.toLeanConfig._proj._lam_2")] to_lean_config_modify = 1);
    obj_field_lams!("PackageConfig.extraDepTargets": #[lean_obj::lean_export("Lake.PackageConfig.extraDepTargets._proj._lam_0", boxed)] extra_dep_targets_get, #[lean_obj::lean_export("Lake.PackageConfig.extraDepTargets._proj._lam_1")] extra_dep_targets_set, #[lean_obj::lean_export("Lake.PackageConfig.extraDepTargets._proj._lam_2")] extra_dep_targets_modify = 2);
    obj_field_lams!("PackageConfig.moreGlobalServerArgs": #[lean_obj::lean_export("Lake.PackageConfig.moreGlobalServerArgs._proj._lam_0", boxed)] more_global_server_args_get, #[lean_obj::lean_export("Lake.PackageConfig.moreGlobalServerArgs._proj._lam_1")] more_global_server_args_set, #[lean_obj::lean_export("Lake.PackageConfig.moreGlobalServerArgs._proj._lam_2")] more_global_server_args_modify = 3);
    obj_field_lams!("PackageConfig.srcDir": #[lean_obj::lean_export("Lake.PackageConfig.srcDir._proj._lam_0", boxed)] src_dir_get, #[lean_obj::lean_export("Lake.PackageConfig.srcDir._proj._lam_1")] src_dir_set, #[lean_obj::lean_export("Lake.PackageConfig.srcDir._proj._lam_2")] src_dir_modify = 4);
    obj_field_lams!("PackageConfig.buildDir": #[lean_obj::lean_export("Lake.PackageConfig.buildDir._proj._lam_0", boxed)] build_dir_get, #[lean_obj::lean_export("Lake.PackageConfig.buildDir._proj._lam_1")] build_dir_set, #[lean_obj::lean_export("Lake.PackageConfig.buildDir._proj._lam_2")] build_dir_modify = 5);
    obj_field_lams!("PackageConfig.leanLibDir": #[lean_obj::lean_export("Lake.PackageConfig.leanLibDir._proj._lam_0", boxed)] lean_lib_dir_get, #[lean_obj::lean_export("Lake.PackageConfig.leanLibDir._proj._lam_1")] lean_lib_dir_set, #[lean_obj::lean_export("Lake.PackageConfig.leanLibDir._proj._lam_2")] lean_lib_dir_modify = 6);
    obj_field_lams!("PackageConfig.nativeLibDir": #[lean_obj::lean_export("Lake.PackageConfig.nativeLibDir._proj._lam_0", boxed)] native_lib_dir_get, #[lean_obj::lean_export("Lake.PackageConfig.nativeLibDir._proj._lam_1")] native_lib_dir_set, #[lean_obj::lean_export("Lake.PackageConfig.nativeLibDir._proj._lam_2")] native_lib_dir_modify = 7);
    obj_field_lams!("PackageConfig.binDir": #[lean_obj::lean_export("Lake.PackageConfig.binDir._proj._lam_0", boxed)] bin_dir_get, #[lean_obj::lean_export("Lake.PackageConfig.binDir._proj._lam_1")] bin_dir_set, #[lean_obj::lean_export("Lake.PackageConfig.binDir._proj._lam_2")] bin_dir_modify = 8);
    obj_field_lams!("PackageConfig.irDir": #[lean_obj::lean_export("Lake.PackageConfig.irDir._proj._lam_0", boxed)] ir_dir_get, #[lean_obj::lean_export("Lake.PackageConfig.irDir._proj._lam_1")] ir_dir_set, #[lean_obj::lean_export("Lake.PackageConfig.irDir._proj._lam_2")] ir_dir_modify = 9);
    obj_field_lams!("PackageConfig.releaseRepo": #[lean_obj::lean_export("Lake.PackageConfig.releaseRepo._proj._lam_0", boxed)] release_repo_get, #[lean_obj::lean_export("Lake.PackageConfig.releaseRepo._proj._lam_1")] release_repo_set, #[lean_obj::lean_export("Lake.PackageConfig.releaseRepo._proj._lam_2")] release_repo_modify = 10);
    obj_field_lams!("PackageConfig.buildArchive": #[lean_obj::lean_export("Lake.PackageConfig.buildArchive._proj._lam_0", boxed)] build_archive_get, #[lean_obj::lean_export("Lake.PackageConfig.buildArchive._proj._lam_1")] build_archive_set, #[lean_obj::lean_export("Lake.PackageConfig.buildArchive._proj._lam_2")] build_archive_modify = 11);
    obj_field_lams!("PackageConfig.testDriver": #[lean_obj::lean_export("Lake.PackageConfig.testDriver._proj._lam_0", boxed)] test_driver_get, #[lean_obj::lean_export("Lake.PackageConfig.testDriver._proj._lam_1")] test_driver_set, #[lean_obj::lean_export("Lake.PackageConfig.testDriver._proj._lam_2")] test_driver_modify = 12);
    obj_field_lams!("PackageConfig.testDriverArgs": #[lean_obj::lean_export("Lake.PackageConfig.testDriverArgs._proj._lam_0", boxed)] test_driver_args_get, #[lean_obj::lean_export("Lake.PackageConfig.testDriverArgs._proj._lam_1")] test_driver_args_set, #[lean_obj::lean_export("Lake.PackageConfig.testDriverArgs._proj._lam_2")] test_driver_args_modify = 13);
    obj_field_lams!("PackageConfig.lintDriver": #[lean_obj::lean_export("Lake.PackageConfig.lintDriver._proj._lam_0", boxed)] lint_driver_get, #[lean_obj::lean_export("Lake.PackageConfig.lintDriver._proj._lam_1")] lint_driver_set, #[lean_obj::lean_export("Lake.PackageConfig.lintDriver._proj._lam_2")] lint_driver_modify = 14);
    obj_field_lams!("PackageConfig.lintDriverArgs": #[lean_obj::lean_export("Lake.PackageConfig.lintDriverArgs._proj._lam_0", boxed)] lint_driver_args_get, #[lean_obj::lean_export("Lake.PackageConfig.lintDriverArgs._proj._lam_1")] lint_driver_args_set, #[lean_obj::lean_export("Lake.PackageConfig.lintDriverArgs._proj._lam_2")] lint_driver_args_modify = 15);
    obj_field_lams!("PackageConfig.version": #[lean_obj::lean_export("Lake.PackageConfig.version._proj._lam_0", boxed)] version_get, #[lean_obj::lean_export("Lake.PackageConfig.version._proj._lam_1")] version_set, #[lean_obj::lean_export("Lake.PackageConfig.version._proj._lam_2")] version_modify = 16);
    obj_field_lams!("PackageConfig.versionTags": #[lean_obj::lean_export("Lake.PackageConfig.versionTags._proj._lam_0", boxed)] version_tags_get, #[lean_obj::lean_export("Lake.PackageConfig.versionTags._proj._lam_1")] version_tags_set, #[lean_obj::lean_export("Lake.PackageConfig.versionTags._proj._lam_2")] version_tags_modify = 17);
    obj_field_lams!("PackageConfig.description": #[lean_obj::lean_export("Lake.PackageConfig.description._proj._lam_0", boxed)] description_get, #[lean_obj::lean_export("Lake.PackageConfig.description._proj._lam_1")] description_set, #[lean_obj::lean_export("Lake.PackageConfig.description._proj._lam_2")] description_modify = 18);
    obj_field_lams!("PackageConfig.keywords": #[lean_obj::lean_export("Lake.PackageConfig.keywords._proj._lam_0", boxed)] keywords_get, #[lean_obj::lean_export("Lake.PackageConfig.keywords._proj._lam_1")] keywords_set, #[lean_obj::lean_export("Lake.PackageConfig.keywords._proj._lam_2")] keywords_modify = 19);
    obj_field_lams!("PackageConfig.homepage": #[lean_obj::lean_export("Lake.PackageConfig.homepage._proj._lam_0", boxed)] homepage_get, #[lean_obj::lean_export("Lake.PackageConfig.homepage._proj._lam_1")] homepage_set, #[lean_obj::lean_export("Lake.PackageConfig.homepage._proj._lam_2")] homepage_modify = 20);
    obj_field_lams!("PackageConfig.license": #[lean_obj::lean_export("Lake.PackageConfig.license._proj._lam_0", boxed)] license_get, #[lean_obj::lean_export("Lake.PackageConfig.license._proj._lam_1")] license_set, #[lean_obj::lean_export("Lake.PackageConfig.license._proj._lam_2")] license_modify = 21);
    obj_field_lams!("PackageConfig.licenseFiles": #[lean_obj::lean_export("Lake.PackageConfig.licenseFiles._proj._lam_0", boxed)] license_files_get, #[lean_obj::lean_export("Lake.PackageConfig.licenseFiles._proj._lam_1")] license_files_set, #[lean_obj::lean_export("Lake.PackageConfig.licenseFiles._proj._lam_2")] license_files_modify = 22);
    obj_field_lams!("PackageConfig.readmeFile": #[lean_obj::lean_export("Lake.PackageConfig.readmeFile._proj._lam_0", boxed)] readme_file_get, #[lean_obj::lean_export("Lake.PackageConfig.readmeFile._proj._lam_1")] readme_file_set, #[lean_obj::lean_export("Lake.PackageConfig.readmeFile._proj._lam_2")] readme_file_modify = 23);
    obj_field_lams!("PackageConfig.enableArtifactCache?": #[lean_obj::lean_export("Lake.PackageConfig.enableArtifactCache?._proj._lam_0", boxed)] enable_artifact_cache_q_get, #[lean_obj::lean_export("Lake.PackageConfig.enableArtifactCache?._proj._lam_1")] enable_artifact_cache_q_set, #[lean_obj::lean_export("Lake.PackageConfig.enableArtifactCache?._proj._lam_2")] enable_artifact_cache_q_modify = 24);
    obj_field_lams!("PackageConfig.restoreAllArtifacts?": #[lean_obj::lean_export("Lake.PackageConfig.restoreAllArtifacts?._proj._lam_0", boxed)] restore_all_artifacts_q_get, #[lean_obj::lean_export("Lake.PackageConfig.restoreAllArtifacts?._proj._lam_1")] restore_all_artifacts_q_set, #[lean_obj::lean_export("Lake.PackageConfig.restoreAllArtifacts?._proj._lam_2")] restore_all_artifacts_q_modify = 25);
    obj_field_lams!("PackageConfig.builtinLint?": #[lean_obj::lean_export("Lake.PackageConfig.builtinLint?._proj._lam_0", boxed)] builtin_lint_q_get, #[lean_obj::lean_export("Lake.PackageConfig.builtinLint?._proj._lam_1")] builtin_lint_q_set, #[lean_obj::lean_export("Lake.PackageConfig.builtinLint?._proj._lam_2")] builtin_lint_q_modify = 26);
    u8_field_lams!("PackageConfig.bootstrap": #[lean_obj::lean_export("Lake.PackageConfig.bootstrap._proj._lam_0", boxed)] bootstrap_get, #[lean_obj::lean_export("Lake.PackageConfig.bootstrap._proj._lam_1", boxed)] bootstrap_set, #[lean_obj::lean_export("Lake.PackageConfig.bootstrap._proj._lam_2")] bootstrap_modify = 0);
    u8_field_lams!("PackageConfig.precompileModules": #[lean_obj::lean_export("Lake.PackageConfig.precompileModules._proj._lam_0", boxed)] precompile_modules_get, #[lean_obj::lean_export("Lake.PackageConfig.precompileModules._proj._lam_1", boxed)] precompile_modules_set, #[lean_obj::lean_export("Lake.PackageConfig.precompileModules._proj._lam_2")] precompile_modules_modify = 1);
    u8_field_lams!("PackageConfig.preferReleaseBuild": #[lean_obj::lean_export("Lake.PackageConfig.preferReleaseBuild._proj._lam_0", boxed)] prefer_release_build_get, #[lean_obj::lean_export("Lake.PackageConfig.preferReleaseBuild._proj._lam_1", boxed)] prefer_release_build_set, #[lean_obj::lean_export("Lake.PackageConfig.preferReleaseBuild._proj._lam_2")] prefer_release_build_modify = 2);
    u8_field_lams!("PackageConfig.reservoir": #[lean_obj::lean_export("Lake.PackageConfig.reservoir._proj._lam_0", boxed)] reservoir_get, #[lean_obj::lean_export("Lake.PackageConfig.reservoir._proj._lam_1", boxed)] reservoir_set, #[lean_obj::lean_export("Lake.PackageConfig.reservoir._proj._lam_2")] reservoir_modify = 3);
    u8_field_lams!("PackageConfig.libPrefixOnWindows": #[lean_obj::lean_export("Lake.PackageConfig.libPrefixOnWindows._proj._lam_0", boxed)] lib_prefix_on_windows_get, #[lean_obj::lean_export("Lake.PackageConfig.libPrefixOnWindows._proj._lam_1", boxed)] lib_prefix_on_windows_set, #[lean_obj::lean_export("Lake.PackageConfig.libPrefixOnWindows._proj._lam_2")] lib_prefix_on_windows_modify = 4);
    u8_field_lams!("PackageConfig.allowImportAll": #[lean_obj::lean_export("Lake.PackageConfig.allowImportAll._proj._lam_0", boxed)] allow_import_all_get, #[lean_obj::lean_export("Lake.PackageConfig.allowImportAll._proj._lam_1", boxed)] allow_import_all_set, #[lean_obj::lean_export("Lake.PackageConfig.allowImportAll._proj._lam_2")] allow_import_all_modify = 5);
    u8_field_lams!("PackageConfig.fixedToolchain": #[lean_obj::lean_export("Lake.PackageConfig.fixedToolchain._proj._lam_0", boxed)] fixed_toolchain_get, #[lean_obj::lean_export("Lake.PackageConfig.fixedToolchain._proj._lam_1", boxed)] fixed_toolchain_set, #[lean_obj::lean_export("Lake.PackageConfig.fixedToolchain._proj._lam_2")] fixed_toolchain_modify = 6);

    /// `PackageConfig.binDir`'s default (`defaultBinDir`).
    #[lean_obj::lean_export("Lake.PackageConfig.binDir._proj._lam_3", boxed)]
    pub fn bin_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_bin_dir().into_obj()
    }
    /// `PackageConfig.bootstrap`'s default (`false`).
    #[lean_obj::lean_export("Lake.PackageConfig.bootstrap._proj._lam_3", boxed)]
    pub fn bootstrap_default(_cfg: &Obj) -> u8 {
        0
    }
    /// `PackageConfig.buildDir`'s default (`defaultBuildDir`).
    #[lean_obj::lean_export("Lake.PackageConfig.buildDir._proj._lam_3", boxed)]
    pub fn build_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_build_dir().into_obj()
    }
    /// `PackageConfig.extraDepTargets`'s default (`#[]`).
    #[lean_obj::lean_export("Lake.PackageConfig.extraDepTargets._proj._lam_3", boxed)]
    pub fn extra_dep_targets_default(_cfg: &Obj) -> Obj {
        LArray::<Obj>::new().into_obj()
    }
    /// `PackageConfig.irDir`'s default (`defaultIrDir`).
    #[lean_obj::lean_export("Lake.PackageConfig.irDir._proj._lam_3", boxed)]
    pub fn ir_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_ir_dir().into_obj()
    }
    /// `PackageConfig.leanLibDir`'s default (`defaultLeanLibDir`).
    #[lean_obj::lean_export("Lake.PackageConfig.leanLibDir._proj._lam_3", boxed)]
    pub fn lean_lib_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_lean_lib_dir().into_obj()
    }
    /// `PackageConfig.licenseFiles`'s default (`#["LICENSE"]`).
    #[lean_obj::lean_export("Lake.PackageConfig.licenseFiles._proj._lam_3", boxed)]
    pub fn license_files_default(_cfg: &Obj) -> Obj {
        LArray::<Obj>::new()
            .push(LString::new("LICENSE").into_obj())
            .into_obj()
    }
    /// `PackageConfig.moreGlobalServerArgs`'s default (`#[]`).
    #[lean_obj::lean_export("Lake.PackageConfig.moreGlobalServerArgs._proj._lam_3", boxed)]
    pub fn more_global_server_args_default(_cfg: &Obj) -> Obj {
        LArray::<Obj>::new().into_obj()
    }
    /// `PackageConfig.nativeLibDir`'s default (`defaultNativeLibDir`).
    #[lean_obj::lean_export("Lake.PackageConfig.nativeLibDir._proj._lam_3", boxed)]
    pub fn native_lib_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_native_lib_dir().into_obj()
    }
    /// `PackageConfig.readmeFile`'s default (`"README.md"`).
    #[lean_obj::lean_export("Lake.PackageConfig.readmeFile._proj._lam_3", boxed)]
    pub fn readme_file_default(_cfg: &Obj) -> Obj {
        LString::new("README.md").into_obj()
    }
    /// `PackageConfig.releaseRepo`'s default (`none`).
    #[lean_obj::lean_export("Lake.PackageConfig.releaseRepo._proj._lam_3", boxed)]
    pub fn release_repo_default(_cfg: &Obj) -> Obj {
        Obj::boxed(0)
    }
    /// `PackageConfig.reservoir`'s default (`true`).
    #[lean_obj::lean_export("Lake.PackageConfig.reservoir._proj._lam_3", boxed)]
    pub fn reservoir_default(_cfg: &Obj) -> u8 {
        1
    }
    /// `PackageConfig.srcDir`'s default (`"."`).
    #[lean_obj::lean_export("Lake.PackageConfig.srcDir._proj._lam_3", boxed)]
    pub fn src_dir_default(_cfg: &Obj) -> Obj {
        LString::new(".").into_obj()
    }
    /// `PackageConfig.testDriver`'s default (`""`).
    #[lean_obj::lean_export("Lake.PackageConfig.testDriver._proj._lam_3", boxed)]
    pub fn test_driver_default(_cfg: &Obj) -> Obj {
        LString::new("").into_obj()
    }
    /// `PackageConfig.toLeanConfig`'s default (the default `LeanConfig` (`{}`)).
    #[lean_obj::lean_export("Lake.PackageConfig.toLeanConfig._proj._lam_3", boxed)]
    pub fn to_lean_config_default(_cfg: &Obj) -> Obj {
        crate::config::package_config::default_lean_config()
    }
    /// `PackageConfig.toWorkspaceConfig`'s default (`{ packagesDir := defaultPackagesDir }` (a structure of one field, represented as it)).
    #[lean_obj::lean_export("Lake.PackageConfig.toWorkspaceConfig._proj._lam_3", boxed)]
    pub fn to_workspace_config_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_packages_dir().into_obj()
    }
    /// `PackageConfig.version`'s default (`{}` (`v!"0.0.0"`)).
    #[lean_obj::lean_export("Lake.PackageConfig.version._proj._lam_3", boxed)]
    pub fn version_default(_cfg: &Obj) -> Obj {
        crate::config::package_config::default_std_ver()
    }
    /// `PackageConfig.versionTags`'s default (`defaultVersionTags`).
    #[lean_obj::lean_export("Lake.PackageConfig.versionTags._proj._lam_3", boxed)]
    pub fn version_tags_default(_cfg: &Obj) -> Obj {
        crate::config::pattern::default_version_tags()
    }
    /// `PackageConfig.enableArtifactCache?`'s default (`none`).
    #[lean_obj::lean_export("Lake.PackageConfig.enableArtifactCache?._proj._lam_3", boxed)]
    pub fn enable_artifact_cache_q_default(_cfg: &Obj) -> Obj {
        Obj::boxed(0)
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "package_config/derived.rs"]
pub mod derived;
