//! Port of Lake's `Lake.Config.PackageConfig` (`src/lake/Lake/Config/PackageConfig.lean`): the
//! package configuration's default build archive name, its abbreviations, and what
//! `configuration` generates for the structure (its fields and `ConfigInfo`; the field
//! projections take the structure's parameters, so they are functions, the original's).

#![forbid(unsafe_code)]

use crate::config::lean_config::{
    LEAN_CONFIG_FIELDS, canonical_fields, config_field_info, config_info,
};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;

/// `Lake.defaultBuildArchive name`: `s!"{name.toString false}-{System.Platform.target}.tar.gz"`.
pub fn default_build_archive(name: Name) -> LString {
    let n = lean_calls::init::data::to_string::name::to_string(name, false);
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
