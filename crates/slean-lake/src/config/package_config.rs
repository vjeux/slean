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
pub fn default_build_archive(name: Name) -> LString {
    let n = slean_init::core_data::init::data::to_string::name::name_to_string(name, false);
    let target = crate::build::common::PLATFORM_TARGET.get();
    LString::new(&format!("{}-{}.tar.gz", n.as_str(), target.as_str()))
}

/// `Lake.PackageConfig.origName cfg`: the configuration's original name parameter `n`.
pub fn package_config_orig_name(_p: &Name, n: &Name, _cfg: &Obj) -> Name {
    n.clone()
}

/// `Lake.PackageConfig.origName._redArg`.
pub fn package_config_orig_name_red_arg(n: &Obj) -> Obj {
    n.clone()
}

/// `Lake.PackageDecl.name decl`: its key name (`@keyName`, the declaration's second field).
pub fn package_decl_name(decl: &Obj) -> Name {
    Name::cast_ref(decl.ctor().expect("a PackageDecl").field(1)).clone()
}

/// `Lake.PackageConfig._fields`: its own fields (aliases not canonical), then those of its
/// parents `WorkspaceConfig` and `LeanConfig`, each followed by the parent projection.
pub fn package_config_fields() -> Obj {
    let own = [
        ("bootstrap", "bootstrap"),
        ("extraDepTargets", "extraDepTargets"),
        ("precompileModules", "precompileModules"),
        ("moreGlobalServerArgs", "moreGlobalServerArgs"),
        ("moreServerArgs", "moreGlobalServerArgs"),
        ("srcDir", "srcDir"),
        ("buildDir", "buildDir"),
        ("leanLibDir", "leanLibDir"),
        ("nativeLibDir", "nativeLibDir"),
        ("binDir", "binDir"),
        ("irDir", "irDir"),
        ("releaseRepo", "releaseRepo"),
        ("releaseRepo?", "releaseRepo"),
        ("buildArchive", "buildArchive"),
        ("buildArchive?", "buildArchive"),
        ("preferReleaseBuild", "preferReleaseBuild"),
        ("testDriver", "testDriver"),
        ("testRunner", "testDriver"),
        ("testDriverArgs", "testDriverArgs"),
        ("lintDriver", "lintDriver"),
        ("lintDriverArgs", "lintDriverArgs"),
        ("version", "version"),
        ("versionTags", "versionTags"),
        ("description", "description"),
        ("keywords", "keywords"),
        ("homepage", "homepage"),
        ("license", "license"),
        ("licenseFiles", "licenseFiles"),
        ("readmeFile", "readmeFile"),
        ("reservoir", "reservoir"),
        ("enableArtifactCache?", "enableArtifactCache?"),
        ("enableArtifactCache", "enableArtifactCache?"),
        ("restoreAllArtifacts?", "restoreAllArtifacts?"),
        ("restoreAllArtifacts", "restoreAllArtifacts?"),
        ("libPrefixOnWindows", "libPrefixOnWindows"),
        ("allowImportAll", "allowImportAll"),
        ("builtinLint?", "builtinLint?"),
        ("builtinLint", "builtinLint?"),
        ("checks", "checks"),
        ("fixedToolchain", "fixedToolchain"),
    ];
    let mut fields: Vec<Obj> = own
        .iter()
        .map(|(name, real)| config_field_info(name, real, name == real, false))
        .collect();
    // `WorkspaceConfig`'s one field
    fields.extend(canonical_fields(&["packagesDir"]));
    fields.push(config_field_info(
        "toWorkspaceConfig",
        "toWorkspaceConfig",
        false,
        true,
    ));
    fields.extend(canonical_fields(&LEAN_CONFIG_FIELDS));
    fields.push(config_field_info(
        "toLeanConfig",
        "toLeanConfig",
        false,
        true,
    ));
    LArray::from_vec(fields).into_obj()
}

/// `Lake.PackageConfig.instConfigInfo`: the fields of the structure (of two parameters, the
/// package's key and original names).
pub fn package_config_inst_config_info() -> Obj {
    config_info(package_config_fields(), 2)
}

/// `Lake.instTypeNamePackageDecl` (`deriving TypeName`, and its hygienic `instImpl`).
pub fn inst_type_name_package_decl() -> Obj {
    crate::util::insts::dotted("Lake.PackageDecl").into_obj()
}

// ----- What `configuration` generates for each field: its `ConfigProj` (get, set, modify and
// default closures over the compiled lambdas, as `lean_config.rs`'s), here the `_proj._redArg`
// form (the projection's parameters, the package's names, are erased), returned shared. The
// compiler shares equal lambdas between fields (a default such as `false` is `bootstrap`'s), so
// each field names the lambdas its compiled closed term holds.
config_proj_fn! {
    /// `Lake.PackageConfig.allowImportAll._proj._redArg`: the field's `ConfigProj` (`configuration`).
    allow_import_all_proj_red_arg: allow_import_all_get = "l_Lake_PackageConfig_allowImportAll___proj___redArg___lam__0___boxed", allow_import_all_set = "l_Lake_PackageConfig_allowImportAll___proj___redArg___lam__1___boxed", allow_import_all_modify = "l_Lake_PackageConfig_allowImportAll___proj___redArg___lam__2", allow_import_all_default = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.binDir._proj._redArg`: the field's `ConfigProj` (`configuration`).
    bin_dir_proj_red_arg: bin_dir_get = "l_Lake_PackageConfig_binDir___proj___redArg___lam__0___boxed", bin_dir_set = "l_Lake_PackageConfig_binDir___proj___redArg___lam__1", bin_dir_modify = "l_Lake_PackageConfig_binDir___proj___redArg___lam__2", bin_dir_default = "l_Lake_PackageConfig_binDir___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.bootstrap._proj._redArg`: the field's `ConfigProj` (`configuration`).
    bootstrap_proj_red_arg: bootstrap_get = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__0___boxed", bootstrap_set = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__1___boxed", bootstrap_modify = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__2", bootstrap_default = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.buildArchive._proj._redArg`: the field's `ConfigProj` (`configuration`).
    build_archive_proj_red_arg: build_archive_get = "l_Lake_PackageConfig_buildArchive___proj___redArg___lam__0___boxed", build_archive_set = "l_Lake_PackageConfig_buildArchive___proj___redArg___lam__1", build_archive_modify = "l_Lake_PackageConfig_buildArchive___proj___redArg___lam__2", build_archive_default = "l_Lake_PackageConfig_releaseRepo___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.buildDir._proj._redArg`: the field's `ConfigProj` (`configuration`).
    build_dir_proj_red_arg: build_dir_get = "l_Lake_PackageConfig_buildDir___proj___redArg___lam__0___boxed", build_dir_set = "l_Lake_PackageConfig_buildDir___proj___redArg___lam__1", build_dir_modify = "l_Lake_PackageConfig_buildDir___proj___redArg___lam__2", build_dir_default = "l_Lake_PackageConfig_buildDir___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.builtinLint?._proj._redArg`: the field's `ConfigProj` (`configuration`).
    builtin_lint_q_proj_red_arg: builtin_lint_q_get = "l_Lake_PackageConfig_builtinLint_x3f___proj___redArg___lam__0___boxed", builtin_lint_q_set = "l_Lake_PackageConfig_builtinLint_x3f___proj___redArg___lam__1", builtin_lint_q_modify = "l_Lake_PackageConfig_builtinLint_x3f___proj___redArg___lam__2", builtin_lint_q_default = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.checks._proj._redArg`: the field's `ConfigProj` (`configuration`).
    checks_proj_red_arg: checks_get = "l_Lake_PackageConfig_checks___proj___redArg___lam__0___boxed", checks_set = "l_Lake_PackageConfig_checks___proj___redArg___lam__1", checks_modify = "l_Lake_PackageConfig_checks___proj___redArg___lam__2", checks_default = "l_Lake_PackageConfig_extraDepTargets___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.description._proj._redArg`: the field's `ConfigProj` (`configuration`).
    description_proj_red_arg: description_get = "l_Lake_PackageConfig_description___proj___redArg___lam__0___boxed", description_set = "l_Lake_PackageConfig_description___proj___redArg___lam__1", description_modify = "l_Lake_PackageConfig_description___proj___redArg___lam__2", description_default = "l_Lake_PackageConfig_testDriver___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.enableArtifactCache?._proj._redArg`: the field's `ConfigProj` (`configuration`).
    enable_artifact_cache_q_proj_red_arg: enable_artifact_cache_q_get = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___redArg___lam__0___boxed", enable_artifact_cache_q_set = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___redArg___lam__1", enable_artifact_cache_q_modify = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___redArg___lam__2", enable_artifact_cache_q_default = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.extraDepTargets._proj._redArg`: the field's `ConfigProj` (`configuration`).
    extra_dep_targets_proj_red_arg: extra_dep_targets_get = "l_Lake_PackageConfig_extraDepTargets___proj___redArg___lam__0___boxed", extra_dep_targets_set = "l_Lake_PackageConfig_extraDepTargets___proj___redArg___lam__1", extra_dep_targets_modify = "l_Lake_PackageConfig_extraDepTargets___proj___redArg___lam__2", extra_dep_targets_default = "l_Lake_PackageConfig_extraDepTargets___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.fixedToolchain._proj._redArg`: the field's `ConfigProj` (`configuration`).
    fixed_toolchain_proj_red_arg: fixed_toolchain_get = "l_Lake_PackageConfig_fixedToolchain___proj___redArg___lam__0___boxed", fixed_toolchain_set = "l_Lake_PackageConfig_fixedToolchain___proj___redArg___lam__1___boxed", fixed_toolchain_modify = "l_Lake_PackageConfig_fixedToolchain___proj___redArg___lam__2", fixed_toolchain_default = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.homepage._proj._redArg`: the field's `ConfigProj` (`configuration`).
    homepage_proj_red_arg: homepage_get = "l_Lake_PackageConfig_homepage___proj___redArg___lam__0___boxed", homepage_set = "l_Lake_PackageConfig_homepage___proj___redArg___lam__1", homepage_modify = "l_Lake_PackageConfig_homepage___proj___redArg___lam__2", homepage_default = "l_Lake_PackageConfig_testDriver___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.irDir._proj._redArg`: the field's `ConfigProj` (`configuration`).
    ir_dir_proj_red_arg: ir_dir_get = "l_Lake_PackageConfig_irDir___proj___redArg___lam__0___boxed", ir_dir_set = "l_Lake_PackageConfig_irDir___proj___redArg___lam__1", ir_dir_modify = "l_Lake_PackageConfig_irDir___proj___redArg___lam__2", ir_dir_default = "l_Lake_PackageConfig_irDir___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.keywords._proj._redArg`: the field's `ConfigProj` (`configuration`).
    keywords_proj_red_arg: keywords_get = "l_Lake_PackageConfig_keywords___proj___redArg___lam__0___boxed", keywords_set = "l_Lake_PackageConfig_keywords___proj___redArg___lam__1", keywords_modify = "l_Lake_PackageConfig_keywords___proj___redArg___lam__2", keywords_default = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.leanLibDir._proj._redArg`: the field's `ConfigProj` (`configuration`).
    lean_lib_dir_proj_red_arg: lean_lib_dir_get = "l_Lake_PackageConfig_leanLibDir___proj___redArg___lam__0___boxed", lean_lib_dir_set = "l_Lake_PackageConfig_leanLibDir___proj___redArg___lam__1", lean_lib_dir_modify = "l_Lake_PackageConfig_leanLibDir___proj___redArg___lam__2", lean_lib_dir_default = "l_Lake_PackageConfig_leanLibDir___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.libPrefixOnWindows._proj._redArg`: the field's `ConfigProj` (`configuration`).
    lib_prefix_on_windows_proj_red_arg: lib_prefix_on_windows_get = "l_Lake_PackageConfig_libPrefixOnWindows___proj___redArg___lam__0___boxed", lib_prefix_on_windows_set = "l_Lake_PackageConfig_libPrefixOnWindows___proj___redArg___lam__1___boxed", lib_prefix_on_windows_modify = "l_Lake_PackageConfig_libPrefixOnWindows___proj___redArg___lam__2", lib_prefix_on_windows_default = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.license._proj._redArg`: the field's `ConfigProj` (`configuration`).
    license_proj_red_arg: license_get = "l_Lake_PackageConfig_license___proj___redArg___lam__0___boxed", license_set = "l_Lake_PackageConfig_license___proj___redArg___lam__1", license_modify = "l_Lake_PackageConfig_license___proj___redArg___lam__2", license_default = "l_Lake_PackageConfig_testDriver___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.licenseFiles._proj._redArg`: the field's `ConfigProj` (`configuration`).
    license_files_proj_red_arg: license_files_get = "l_Lake_PackageConfig_licenseFiles___proj___redArg___lam__0___boxed", license_files_set = "l_Lake_PackageConfig_licenseFiles___proj___redArg___lam__1", license_files_modify = "l_Lake_PackageConfig_licenseFiles___proj___redArg___lam__2", license_files_default = "l_Lake_PackageConfig_licenseFiles___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.lintDriver._proj._redArg`: the field's `ConfigProj` (`configuration`).
    lint_driver_proj_red_arg: lint_driver_get = "l_Lake_PackageConfig_lintDriver___proj___redArg___lam__0___boxed", lint_driver_set = "l_Lake_PackageConfig_lintDriver___proj___redArg___lam__1", lint_driver_modify = "l_Lake_PackageConfig_lintDriver___proj___redArg___lam__2", lint_driver_default = "l_Lake_PackageConfig_testDriver___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.lintDriverArgs._proj._redArg`: the field's `ConfigProj` (`configuration`).
    lint_driver_args_proj_red_arg: lint_driver_args_get = "l_Lake_PackageConfig_lintDriverArgs___proj___redArg___lam__0___boxed", lint_driver_args_set = "l_Lake_PackageConfig_lintDriverArgs___proj___redArg___lam__1", lint_driver_args_modify = "l_Lake_PackageConfig_lintDriverArgs___proj___redArg___lam__2", lint_driver_args_default = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.moreGlobalServerArgs._proj._redArg`: the field's `ConfigProj` (`configuration`).
    more_global_server_args_proj_red_arg: more_global_server_args_get = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___redArg___lam__0___boxed", more_global_server_args_set = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___redArg___lam__1", more_global_server_args_modify = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___redArg___lam__2", more_global_server_args_default = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.nativeLibDir._proj._redArg`: the field's `ConfigProj` (`configuration`).
    native_lib_dir_proj_red_arg: native_lib_dir_get = "l_Lake_PackageConfig_nativeLibDir___proj___redArg___lam__0___boxed", native_lib_dir_set = "l_Lake_PackageConfig_nativeLibDir___proj___redArg___lam__1", native_lib_dir_modify = "l_Lake_PackageConfig_nativeLibDir___proj___redArg___lam__2", native_lib_dir_default = "l_Lake_PackageConfig_nativeLibDir___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.precompileModules._proj._redArg`: the field's `ConfigProj` (`configuration`).
    precompile_modules_proj_red_arg: precompile_modules_get = "l_Lake_PackageConfig_precompileModules___proj___redArg___lam__0___boxed", precompile_modules_set = "l_Lake_PackageConfig_precompileModules___proj___redArg___lam__1___boxed", precompile_modules_modify = "l_Lake_PackageConfig_precompileModules___proj___redArg___lam__2", precompile_modules_default = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.preferReleaseBuild._proj._redArg`: the field's `ConfigProj` (`configuration`).
    prefer_release_build_proj_red_arg: prefer_release_build_get = "l_Lake_PackageConfig_preferReleaseBuild___proj___redArg___lam__0___boxed", prefer_release_build_set = "l_Lake_PackageConfig_preferReleaseBuild___proj___redArg___lam__1___boxed", prefer_release_build_modify = "l_Lake_PackageConfig_preferReleaseBuild___proj___redArg___lam__2", prefer_release_build_default = "l_Lake_PackageConfig_bootstrap___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.readmeFile._proj._redArg`: the field's `ConfigProj` (`configuration`).
    readme_file_proj_red_arg: readme_file_get = "l_Lake_PackageConfig_readmeFile___proj___redArg___lam__0___boxed", readme_file_set = "l_Lake_PackageConfig_readmeFile___proj___redArg___lam__1", readme_file_modify = "l_Lake_PackageConfig_readmeFile___proj___redArg___lam__2", readme_file_default = "l_Lake_PackageConfig_readmeFile___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.releaseRepo._proj._redArg`: the field's `ConfigProj` (`configuration`).
    release_repo_proj_red_arg: release_repo_get = "l_Lake_PackageConfig_releaseRepo___proj___redArg___lam__0___boxed", release_repo_set = "l_Lake_PackageConfig_releaseRepo___proj___redArg___lam__1", release_repo_modify = "l_Lake_PackageConfig_releaseRepo___proj___redArg___lam__2", release_repo_default = "l_Lake_PackageConfig_releaseRepo___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.reservoir._proj._redArg`: the field's `ConfigProj` (`configuration`).
    reservoir_proj_red_arg: reservoir_get = "l_Lake_PackageConfig_reservoir___proj___redArg___lam__0___boxed", reservoir_set = "l_Lake_PackageConfig_reservoir___proj___redArg___lam__1___boxed", reservoir_modify = "l_Lake_PackageConfig_reservoir___proj___redArg___lam__2", reservoir_default = "l_Lake_PackageConfig_reservoir___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.restoreAllArtifacts?._proj._redArg`: the field's `ConfigProj` (`configuration`).
    restore_all_artifacts_q_proj_red_arg: restore_all_artifacts_q_get = "l_Lake_PackageConfig_restoreAllArtifacts_x3f___proj___redArg___lam__0___boxed", restore_all_artifacts_q_set = "l_Lake_PackageConfig_restoreAllArtifacts_x3f___proj___redArg___lam__1", restore_all_artifacts_q_modify = "l_Lake_PackageConfig_restoreAllArtifacts_x3f___proj___redArg___lam__2", restore_all_artifacts_q_default = "l_Lake_PackageConfig_enableArtifactCache_x3f___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.srcDir._proj._redArg`: the field's `ConfigProj` (`configuration`).
    src_dir_proj_red_arg: src_dir_get = "l_Lake_PackageConfig_srcDir___proj___redArg___lam__0___boxed", src_dir_set = "l_Lake_PackageConfig_srcDir___proj___redArg___lam__1", src_dir_modify = "l_Lake_PackageConfig_srcDir___proj___redArg___lam__2", src_dir_default = "l_Lake_PackageConfig_srcDir___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.testDriver._proj._redArg`: the field's `ConfigProj` (`configuration`).
    test_driver_proj_red_arg: test_driver_get = "l_Lake_PackageConfig_testDriver___proj___redArg___lam__0___boxed", test_driver_set = "l_Lake_PackageConfig_testDriver___proj___redArg___lam__1", test_driver_modify = "l_Lake_PackageConfig_testDriver___proj___redArg___lam__2", test_driver_default = "l_Lake_PackageConfig_testDriver___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.testDriverArgs._proj._redArg`: the field's `ConfigProj` (`configuration`).
    test_driver_args_proj_red_arg: test_driver_args_get = "l_Lake_PackageConfig_testDriverArgs___proj___redArg___lam__0___boxed", test_driver_args_set = "l_Lake_PackageConfig_testDriverArgs___proj___redArg___lam__1", test_driver_args_modify = "l_Lake_PackageConfig_testDriverArgs___proj___redArg___lam__2", test_driver_args_default = "l_Lake_PackageConfig_moreGlobalServerArgs___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.toLeanConfig._proj._redArg`: the field's `ConfigProj` (`configuration`).
    to_lean_config_proj_red_arg: to_lean_config_get = "l_Lake_PackageConfig_toLeanConfig___proj___redArg___lam__0___boxed", to_lean_config_set = "l_Lake_PackageConfig_toLeanConfig___proj___redArg___lam__1", to_lean_config_modify = "l_Lake_PackageConfig_toLeanConfig___proj___redArg___lam__2", to_lean_config_default = "l_Lake_PackageConfig_toLeanConfig___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.toWorkspaceConfig._proj._redArg`: the field's `ConfigProj` (`configuration`).
    to_workspace_config_proj_red_arg: to_workspace_config_get = "l_Lake_PackageConfig_toWorkspaceConfig___proj___redArg___lam__0___boxed", to_workspace_config_set = "l_Lake_PackageConfig_toWorkspaceConfig___proj___redArg___lam__1", to_workspace_config_modify = "l_Lake_PackageConfig_toWorkspaceConfig___proj___redArg___lam__2", to_workspace_config_default = "l_Lake_PackageConfig_toWorkspaceConfig___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.version._proj._redArg`: the field's `ConfigProj` (`configuration`).
    version_proj_red_arg: version_get = "l_Lake_PackageConfig_version___proj___redArg___lam__0___boxed", version_set = "l_Lake_PackageConfig_version___proj___redArg___lam__1", version_modify = "l_Lake_PackageConfig_version___proj___redArg___lam__2", version_default = "l_Lake_PackageConfig_version___proj___redArg___lam__3___boxed";
}
config_proj_fn! {
    /// `Lake.PackageConfig.versionTags._proj._redArg`: the field's `ConfigProj` (`configuration`).
    version_tags_proj_red_arg: version_tags_get = "l_Lake_PackageConfig_versionTags___proj___redArg___lam__0___boxed", version_tags_set = "l_Lake_PackageConfig_versionTags___proj___redArg___lam__1", version_tags_modify = "l_Lake_PackageConfig_versionTags___proj___redArg___lam__2", version_tags_default = "l_Lake_PackageConfig_versionTags___proj___redArg___lam__3___boxed";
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
            pub fn $f(_p: &Name, _n: &Name) -> Obj {
                $proj()
            }
        )*
    };
}

package_inst_config_field! {
    /// `Lake.PackageConfig.allowImportAll.instConfigField`.
    allow_import_all_inst_config_field = allow_import_all_proj_red_arg;
    /// `Lake.PackageConfig.binDir.instConfigField`.
    bin_dir_inst_config_field = bin_dir_proj_red_arg;
    /// `Lake.PackageConfig.bootstrap.instConfigField`.
    bootstrap_inst_config_field = bootstrap_proj_red_arg;
    /// `Lake.PackageConfig.buildArchive.instConfigField`.
    build_archive_inst_config_field = build_archive_proj_red_arg;
    /// `Lake.PackageConfig.buildArchive?.instConfigField`.
    build_archive_q_inst_config_field = build_archive_proj_red_arg;
    /// `Lake.PackageConfig.buildDir.instConfigField`.
    build_dir_inst_config_field = build_dir_proj_red_arg;
    /// `Lake.PackageConfig.builtinLint.instConfigField`.
    builtin_lint_inst_config_field = builtin_lint_q_proj_red_arg;
    /// `Lake.PackageConfig.builtinLint?.instConfigField`.
    builtin_lint_q_inst_config_field = builtin_lint_q_proj_red_arg;
    /// `Lake.PackageConfig.checks.instConfigField`.
    checks_inst_config_field = checks_proj_red_arg;
    /// `Lake.PackageConfig.description.instConfigField`.
    description_inst_config_field = description_proj_red_arg;
    /// `Lake.PackageConfig.enableArtifactCache.instConfigField`.
    enable_artifact_cache_inst_config_field = enable_artifact_cache_q_proj_red_arg;
    /// `Lake.PackageConfig.enableArtifactCache?.instConfigField`.
    enable_artifact_cache_q_inst_config_field = enable_artifact_cache_q_proj_red_arg;
    /// `Lake.PackageConfig.extraDepTargets.instConfigField`.
    extra_dep_targets_inst_config_field = extra_dep_targets_proj_red_arg;
    /// `Lake.PackageConfig.fixedToolchain.instConfigField`.
    fixed_toolchain_inst_config_field = fixed_toolchain_proj_red_arg;
    /// `Lake.PackageConfig.homepage.instConfigField`.
    homepage_inst_config_field = homepage_proj_red_arg;
    /// `Lake.PackageConfig.irDir.instConfigField`.
    ir_dir_inst_config_field = ir_dir_proj_red_arg;
    /// `Lake.PackageConfig.keywords.instConfigField`.
    keywords_inst_config_field = keywords_proj_red_arg;
    /// `Lake.PackageConfig.leanLibDir.instConfigField`.
    lean_lib_dir_inst_config_field = lean_lib_dir_proj_red_arg;
    /// `Lake.PackageConfig.libPrefixOnWindows.instConfigField`.
    lib_prefix_on_windows_inst_config_field = lib_prefix_on_windows_proj_red_arg;
    /// `Lake.PackageConfig.license.instConfigField`.
    license_inst_config_field = license_proj_red_arg;
    /// `Lake.PackageConfig.licenseFiles.instConfigField`.
    license_files_inst_config_field = license_files_proj_red_arg;
    /// `Lake.PackageConfig.lintDriver.instConfigField`.
    lint_driver_inst_config_field = lint_driver_proj_red_arg;
    /// `Lake.PackageConfig.lintDriverArgs.instConfigField`.
    lint_driver_args_inst_config_field = lint_driver_args_proj_red_arg;
    /// `Lake.PackageConfig.moreGlobalServerArgs.instConfigField`.
    more_global_server_args_inst_config_field = more_global_server_args_proj_red_arg;
    /// `Lake.PackageConfig.moreServerArgs.instConfigField`.
    more_server_args_inst_config_field = more_global_server_args_proj_red_arg;
    /// `Lake.PackageConfig.nativeLibDir.instConfigField`.
    native_lib_dir_inst_config_field = native_lib_dir_proj_red_arg;
    /// `Lake.PackageConfig.precompileModules.instConfigField`.
    precompile_modules_inst_config_field = precompile_modules_proj_red_arg;
    /// `Lake.PackageConfig.preferReleaseBuild.instConfigField`.
    prefer_release_build_inst_config_field = prefer_release_build_proj_red_arg;
    /// `Lake.PackageConfig.readmeFile.instConfigField`.
    readme_file_inst_config_field = readme_file_proj_red_arg;
    /// `Lake.PackageConfig.releaseRepo.instConfigField`.
    release_repo_inst_config_field = release_repo_proj_red_arg;
    /// `Lake.PackageConfig.releaseRepo?.instConfigField`.
    release_repo_q_inst_config_field = release_repo_proj_red_arg;
    /// `Lake.PackageConfig.reservoir.instConfigField`.
    reservoir_inst_config_field = reservoir_proj_red_arg;
    /// `Lake.PackageConfig.restoreAllArtifacts.instConfigField`.
    restore_all_artifacts_inst_config_field = restore_all_artifacts_q_proj_red_arg;
    /// `Lake.PackageConfig.restoreAllArtifacts?.instConfigField`.
    restore_all_artifacts_q_inst_config_field = restore_all_artifacts_q_proj_red_arg;
    /// `Lake.PackageConfig.srcDir.instConfigField`.
    src_dir_inst_config_field = src_dir_proj_red_arg;
    /// `Lake.PackageConfig.testDriver.instConfigField`.
    test_driver_inst_config_field = test_driver_proj_red_arg;
    /// `Lake.PackageConfig.testDriverArgs.instConfigField`.
    test_driver_args_inst_config_field = test_driver_args_proj_red_arg;
    /// `Lake.PackageConfig.testRunner.instConfigField`.
    test_runner_inst_config_field = test_driver_proj_red_arg;
    /// `Lake.PackageConfig.version.instConfigField`.
    version_inst_config_field = version_proj_red_arg;
    /// `Lake.PackageConfig.toLeanConfig.instConfigParent`.
    to_lean_config_inst_config_parent = to_lean_config_proj_red_arg;
    /// `Lake.PackageConfig.toWorkspaceConfig.instConfigParent`.
    to_workspace_config_inst_config_parent = to_workspace_config_proj_red_arg;
}

/// `Lake.PackageConfig.instEmptyCollection p n` (`{}`): every field's default. Its compiled
/// closed term is `instInhabitedPackageConfig.default`'s value: the parent `LeanConfig`'s `{}` is
/// `LeanConfig`'s `Inhabited` default, and the other fields' closed terms are equal.
pub fn inst_empty_collection(_p: &Name, _n: &Name) -> lean_types::init::core::EmptyCollection<Obj> {
    lean_types::init::core::EmptyCollection::from_obj(
        crate::derived::lake_inst_inhabited_package_config_default_red_arg(),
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
/// `false`.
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
        5,
    )
    .u8(0, 3)
    .u8(1, 2)
    .finish()
}

/// The `PackageConfig` fields' closures (`_proj._redArg._lam_0` get, `_lam_1` set, `_lam_2`
/// modify, `_lam_3` default), exported for the `_proj` paps (an image's closure finds its
/// function by symbol): objects `toWorkspaceConfig` 0 … `checks` 27, bytes `bootstrap` 0 …
/// `fixedToolchain` 6.
pub mod package_config_lams {
    use crate::config::lean_config::{obj_field_lams, u8_field_lams};
    use lean_obj::{LArray, LString, Obj, Value};

    obj_field_lams!("PackageConfig.toWorkspaceConfig": to_workspace_config_get, to_workspace_config_set, to_workspace_config_modify = 0);
    obj_field_lams!("PackageConfig.toLeanConfig": to_lean_config_get, to_lean_config_set, to_lean_config_modify = 1);
    obj_field_lams!("PackageConfig.extraDepTargets": extra_dep_targets_get, extra_dep_targets_set, extra_dep_targets_modify = 2);
    obj_field_lams!("PackageConfig.moreGlobalServerArgs": more_global_server_args_get, more_global_server_args_set, more_global_server_args_modify = 3);
    obj_field_lams!("PackageConfig.srcDir": src_dir_get, src_dir_set, src_dir_modify = 4);
    obj_field_lams!("PackageConfig.buildDir": build_dir_get, build_dir_set, build_dir_modify = 5);
    obj_field_lams!("PackageConfig.leanLibDir": lean_lib_dir_get, lean_lib_dir_set, lean_lib_dir_modify = 6);
    obj_field_lams!("PackageConfig.nativeLibDir": native_lib_dir_get, native_lib_dir_set, native_lib_dir_modify = 7);
    obj_field_lams!("PackageConfig.binDir": bin_dir_get, bin_dir_set, bin_dir_modify = 8);
    obj_field_lams!("PackageConfig.irDir": ir_dir_get, ir_dir_set, ir_dir_modify = 9);
    obj_field_lams!("PackageConfig.releaseRepo": release_repo_get, release_repo_set, release_repo_modify = 10);
    obj_field_lams!("PackageConfig.buildArchive": build_archive_get, build_archive_set, build_archive_modify = 11);
    obj_field_lams!("PackageConfig.testDriver": test_driver_get, test_driver_set, test_driver_modify = 12);
    obj_field_lams!("PackageConfig.testDriverArgs": test_driver_args_get, test_driver_args_set, test_driver_args_modify = 13);
    obj_field_lams!("PackageConfig.lintDriver": lint_driver_get, lint_driver_set, lint_driver_modify = 14);
    obj_field_lams!("PackageConfig.lintDriverArgs": lint_driver_args_get, lint_driver_args_set, lint_driver_args_modify = 15);
    obj_field_lams!("PackageConfig.version": version_get, version_set, version_modify = 16);
    obj_field_lams!("PackageConfig.versionTags": version_tags_get, version_tags_set, version_tags_modify = 17);
    obj_field_lams!("PackageConfig.description": description_get, description_set, description_modify = 18);
    obj_field_lams!("PackageConfig.keywords": keywords_get, keywords_set, keywords_modify = 19);
    obj_field_lams!("PackageConfig.homepage": homepage_get, homepage_set, homepage_modify = 20);
    obj_field_lams!("PackageConfig.license": license_get, license_set, license_modify = 21);
    obj_field_lams!("PackageConfig.licenseFiles": license_files_get, license_files_set, license_files_modify = 22);
    obj_field_lams!("PackageConfig.readmeFile": readme_file_get, readme_file_set, readme_file_modify = 23);
    obj_field_lams!("PackageConfig.enableArtifactCache?": enable_artifact_cache_q_get, enable_artifact_cache_q_set, enable_artifact_cache_q_modify = 24);
    obj_field_lams!("PackageConfig.restoreAllArtifacts?": restore_all_artifacts_q_get, restore_all_artifacts_q_set, restore_all_artifacts_q_modify = 25);
    obj_field_lams!("PackageConfig.builtinLint?": builtin_lint_q_get, builtin_lint_q_set, builtin_lint_q_modify = 26);
    obj_field_lams!("PackageConfig.checks": checks_get, checks_set, checks_modify = 27);
    u8_field_lams!("PackageConfig.bootstrap": bootstrap_get, bootstrap_set, bootstrap_modify = 0);
    u8_field_lams!("PackageConfig.precompileModules": precompile_modules_get, precompile_modules_set, precompile_modules_modify = 1);
    u8_field_lams!("PackageConfig.preferReleaseBuild": prefer_release_build_get, prefer_release_build_set, prefer_release_build_modify = 2);
    u8_field_lams!("PackageConfig.reservoir": reservoir_get, reservoir_set, reservoir_modify = 3);
    u8_field_lams!("PackageConfig.libPrefixOnWindows": lib_prefix_on_windows_get, lib_prefix_on_windows_set, lib_prefix_on_windows_modify = 4);
    u8_field_lams!("PackageConfig.allowImportAll": allow_import_all_get, allow_import_all_set, allow_import_all_modify = 5);
    u8_field_lams!("PackageConfig.fixedToolchain": fixed_toolchain_get, fixed_toolchain_set, fixed_toolchain_modify = 6);

    /// `PackageConfig.binDir`'s default (`defaultBinDir`).
    pub fn bin_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_bin_dir().into_obj()
    }
    /// `PackageConfig.bootstrap`'s default (`false`).
    pub fn bootstrap_default(_cfg: &Obj) -> u8 {
        0
    }
    /// `PackageConfig.buildDir`'s default (`defaultBuildDir`).
    pub fn build_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_build_dir().into_obj()
    }
    /// `PackageConfig.extraDepTargets`'s default (`#[]`).
    pub fn extra_dep_targets_default(_cfg: &Obj) -> Obj {
        LArray::<Obj>::new().into_obj()
    }
    /// `PackageConfig.irDir`'s default (`defaultIrDir`).
    pub fn ir_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_ir_dir().into_obj()
    }
    /// `PackageConfig.leanLibDir`'s default (`defaultLeanLibDir`).
    pub fn lean_lib_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_lean_lib_dir().into_obj()
    }
    /// `PackageConfig.licenseFiles`'s default (`#["LICENSE"]`).
    pub fn license_files_default(_cfg: &Obj) -> Obj {
        LArray::<Obj>::new()
            .push(LString::new("LICENSE").into_obj())
            .into_obj()
    }
    /// `PackageConfig.moreGlobalServerArgs`'s default (`#[]`).
    pub fn more_global_server_args_default(_cfg: &Obj) -> Obj {
        LArray::<Obj>::new().into_obj()
    }
    /// `PackageConfig.nativeLibDir`'s default (`defaultNativeLibDir`).
    pub fn native_lib_dir_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_native_lib_dir().into_obj()
    }
    /// `PackageConfig.readmeFile`'s default (`"README.md"`).
    pub fn readme_file_default(_cfg: &Obj) -> Obj {
        LString::new("README.md").into_obj()
    }
    /// `PackageConfig.releaseRepo`'s default (`none`).
    pub fn release_repo_default(_cfg: &Obj) -> Obj {
        Obj::boxed(0)
    }
    /// `PackageConfig.reservoir`'s default (`true`).
    pub fn reservoir_default(_cfg: &Obj) -> u8 {
        1
    }
    /// `PackageConfig.srcDir`'s default (`"."`).
    pub fn src_dir_default(_cfg: &Obj) -> Obj {
        LString::new(".").into_obj()
    }
    /// `PackageConfig.testDriver`'s default (`""`).
    pub fn test_driver_default(_cfg: &Obj) -> Obj {
        LString::new("").into_obj()
    }
    /// `PackageConfig.toLeanConfig`'s default (the default `LeanConfig` (`{}`)).
    pub fn to_lean_config_default(_cfg: &Obj) -> Obj {
        crate::config::package_config::default_lean_config()
    }
    /// `PackageConfig.toWorkspaceConfig`'s default (`{ packagesDir := defaultPackagesDir }` (a structure of one field, represented as it)).
    pub fn to_workspace_config_default(_cfg: &Obj) -> Obj {
        crate::config::defaults::default_packages_dir().into_obj()
    }
    /// `PackageConfig.version`'s default (`{}` (`v!"0.0.0"`)).
    pub fn version_default(_cfg: &Obj) -> Obj {
        crate::config::package_config::default_std_ver()
    }
    /// `PackageConfig.versionTags`'s default (`defaultVersionTags`).
    pub fn version_tags_default(_cfg: &Obj) -> Obj {
        crate::config::pattern::default_version_tags()
    }
    /// `PackageConfig.enableArtifactCache?`'s default (`none`).
    pub fn enable_artifact_cache_q_default(_cfg: &Obj) -> Obj {
        Obj::boxed(0)
    }
}
