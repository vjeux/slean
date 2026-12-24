//! Port of Lake's `Lake.Config.Package` (`src/lake/Lake/Config/Package.lean`): a package's
//! directories and files. The rest (its targets, configuration accessors and instances) is the
//! original's. Lake code is not under a heartbeat budget.
//!
//! A `Package` holds `wsIdx` (field 0), `baseName` (1), `dir` (4), `config` (6) and
//! `relManifestFile` (9); its `PackageConfig` holds `toWorkspaceConfig` (0, the packages
//! directory), `srcDir` (4), `buildDir` (5), `leanLibDir` (6), `binDir` (8) and `irDir` (9), as the
//! compiled code reads them.

#![forbid(unsafe_code)]

use crate::config::defaults::default_lake_dir;
use crate::config::module::normalize;
use crate::util::file_path::join_relative_port;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn fp(o: &Obj) -> FilePath {
    FilePath::cast_ref(o).clone()
}

/// The path `base` joined with each of `rels`, normalized, in turn (`joinRelative dir (normalize
/// rel)`), as a string: on the paths' strings, no Lean object made (every module's files ask for
/// the same few directories, its `oleanFile`, `traceFile`, ...).
pub(crate) fn joined(base: &Obj, rels: &[&Obj]) -> String {
    use crate::util::file_path::{Joined, join_relative_str};
    let mut dir = FilePath::cast_ref(base).to_string().as_str().to_string();
    for rel in rels {
        let rel =
            crate::util::path_ops::normalize_str(FilePath::cast_ref(rel).to_string().as_str())
                .into_owned();
        dir = match join_relative_str(&dir, &rel) {
            Joined::First => dir,
            Joined::Second => rel,
            Joined::Both(joined) => joined,
        };
    }
    dir
}

/// `pkg.dir` joined with the configuration's field `i`, normalized.
fn dir_with(pkg: &Obj, i: usize) -> FilePath {
    FilePath::mk(LString::new(&joined(
        field(pkg, 4),
        &[field(field(pkg, 6), i)],
    )))
}

/// `pkg.buildDir` joined with the configuration's field `i`.
fn build_with(pkg: &Obj, i: usize) -> FilePath {
    let cfg = field(pkg, 6);
    FilePath::mk(LString::new(&joined(
        field(pkg, 4),
        &[field(cfg, 5), field(cfg, i)],
    )))
}

/// `Lake.Package.buildDir`.
#[lean_obj::lean_export("Lake.Package.buildDir")]
pub fn build_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 5)
}

/// `Lake.Package.leanLibDir`.
#[lean_obj::lean_export("Lake.Package.leanLibDir")]
pub fn lean_lib_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 6)
}

/// `Lake.Package.irDir`.
#[lean_obj::lean_export("Lake.Package.irDir")]
pub fn ir_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 9)
}

/// `Lake.Package.binDir`.
#[lean_obj::lean_export("Lake.Package.binDir")]
pub fn bin_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 8)
}

/// `Lake.Package.srcDir`.
#[lean_obj::lean_export("Lake.Package.srcDir")]
pub fn src_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 4)
}

/// `Lake.Package.rootDir`.
#[lean_obj::lean_export("Lake.Package.rootDir")]
pub fn root_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 4)
}

/// `Lake.Package.lakeDir`: `dir / defaultLakeDir` (`.lake`).
#[lean_obj::lean_export("Lake.Package.lakeDir")]
pub fn lake_dir(pkg: Obj) -> FilePath {
    join_relative_port(fp(field(&pkg, 4)), default_lake_dir())
}

/// Where the package keeps its files (spec 031 FR135).
pub fn layout(pkg: &Obj) -> slean_base::layout::Layout {
    let at = |f: FilePath| std::path::PathBuf::from(f.to_string().as_str());
    let name = slean_init::core_data::init::data::to_string::name::name_to_string(name(pkg), true);
    slean_base::layout::Layout {
        name: name.as_str().to_string(),
        dir: at(fp(field(pkg, 4))),
        build: at(build_dir(pkg.clone())),
        lib: at(lean_lib_dir(pkg.clone())),
        ir: at(ir_dir(pkg.clone())),
    }
}

/// `Lake.Package.manifestFile`: `dir / relManifestFile`.
#[lean_obj::lean_export("Lake.Package.manifestFile")]
pub fn manifest_file(pkg: Obj) -> FilePath {
    join_relative_port(fp(field(&pkg, 4)), fp(field(&pkg, 9)))
}

/// `Lake.Package.relPkgsDir`: the configuration's packages directory, normalized.
#[lean_obj::lean_export("Lake.Package.relPkgsDir")]
pub fn rel_pkgs_dir(pkg: Obj) -> FilePath {
    normalize(fp(field(field(&pkg, 6), 0)))
}

/// `Lake.Package.pkgsDir`: `dir / relPkgsDir`.
#[lean_obj::lean_export("Lake.Package.pkgsDir")]
pub fn pkgs_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 0)
}

/// `Lake.Package.name`: the package's base name.
#[lean_obj::lean_export("Lake.Package.name", boxed)]
pub fn name(pkg: &Obj) -> Name {
    Name::cast_ref(field(pkg, 1)).clone()
}

/// `Lake.Package.isRoot`: workspace index 0.
#[lean_obj::lean_export("Lake.Package.isRoot", boxed)]
pub fn is_root(pkg: &Obj) -> bool {
    Nat::cast_ref(field(pkg, 0)).is_zero()
}

// ----- The package's configuration as `Package` accessors.
//
// A `Package` holds `wsIdx`, `baseName`, `keyName`, `origName`, `dir` (4), `relDir`, `config`
// (6), …, `scope` (10), `remoteUrl` (11), …, `cacheServices` (18, v4.37), …, `buildArchive`
// (22). Its `PackageConfig` holds `toLeanConfig` (1), `extraDepTargets` (2),
// `moreGlobalServerArgs` (3), `buildDir` (5), `nativeLibDir` (7), `releaseRepo` (10),
// `downloadCacheService?` (12, v4.37), `testDriverArgs` (14), `lintDriverArgs` (16), `version`
// (17), `versionTags` (18), `description` (19), `keywords` (20), `homepage` (21), `license`
// (22), `licenseFiles` (23), `readmeFile` (24), `enableArtifactCache?` (25) and
// `restoreAllArtifacts?` (26), then the bytes `bootstrap`, `precompileModules`,
// `preferReleaseBuild`, `reservoir`, `libPrefixOnWindows`, `allowImportAll` and
// `fixedToolchain`. Its `LeanConfig` holds `leanOptions`, `moreLeanArgs`, `weakLeanArgs`,
// `moreLeancArgs`, `moreServerOptions`, `weakLeancArgs`, `moreLinkObjs`, `moreLinkLibs`,
// `moreLinkArgs`, `weakLinkArgs`, `platformIndependent`, `dynlibs` and `plugins` (0–12), then
// the bytes `buildType`, `backend`, `precompileImports`, `requiresModuleSystem` and
// `allowNonModules`.

use lean_obj::LArray;
use lean_types::containers::{BoxedApi, OptionApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::util::lean_options::LeanOptions;
use lean_types::{Boxed, Option as LOption};

lean_obj::import! {
    /// `Lean.LeanOptions.ofArray`
    fn lean_options_of_array(opts0: &LArray<Obj>) -> LeanOptions = "l_Lean_LeanOptions_ofArray";
    /// `Lean.LeanOptions.appendArray`
    fn lean_options_append_array(self0: LeanOptions, opts1: &LArray<Obj>) -> LeanOptions = "l_Lean_LeanOptions_appendArray";
}

const PKG_OBJECTS: usize = 29;
const LEAN_OBJECTS: usize = 13;

fn cfg(pkg: &Obj) -> &Obj {
    field(pkg, 6)
}

fn lean_cfg(pkg: &Obj) -> &Obj {
    field(cfg(pkg), 1)
}

fn cfg_byte(pkg: &Obj, i: usize) -> u8 {
    let _ = PKG_OBJECTS;
    cfg(pkg).ctor().expect("a PackageConfig").u8(i)
}

fn lean_byte(pkg: &Obj, i: usize) -> u8 {
    let _ = LEAN_OBJECTS;
    lean_cfg(pkg).ctor().expect("a LeanConfig").u8(i)
}

fn plain(n: &Obj) -> LString {
    slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::cast_ref(n).clone(),
        false,
    )
}

fn under(base: FilePath, sub: &str) -> FilePath {
    join_relative_port(base, FilePath::mk(LString::new(sub)))
}

macro_rules! cfg_fields {
    ($($(#[$doc:meta])* $name:ident -> $ty:ty = $sel:ident($i:expr);)*) => {$(
        $(#[$doc])*
        pub fn $name(pkg: &Obj) -> $ty {
            <$ty>::cast_ref(field($sel(pkg), $i)).clone()
        }
    )*};
}

cfg_fields! {
    /// `Lake.Package.description`.
    #[lean_obj::lean_export("Lake.Package.description", boxed)] description -> LString = cfg(19);
    /// `Lake.Package.homepage`.
    #[lean_obj::lean_export("Lake.Package.homepage", boxed)] homepage -> LString = cfg(21);
    /// `Lake.Package.license`.
    #[lean_obj::lean_export("Lake.Package.license", boxed)] license -> LString = cfg(22);
    /// `Lake.Package.keywords`.
    #[lean_obj::lean_export("Lake.Package.keywords", boxed)] keywords -> LArray<LString> = cfg(20);
    /// `Lake.Package.extraDepTargets`.
    #[lean_obj::lean_export("Lake.Package.extraDepTargets", boxed)] extra_dep_targets -> LArray<Name> = cfg(2);
    /// `Lake.Package.moreGlobalServerArgs`.
    #[lean_obj::lean_export("Lake.Package.moreGlobalServerArgs", boxed)] more_global_server_args -> LArray<LString> = cfg(3);
    /// `Lake.Package.testDriverArgs`.
    #[lean_obj::lean_export("Lake.Package.testDriverArgs", boxed)] test_driver_args -> LArray<LString> = cfg(14);
    /// `Lake.Package.lintDriverArgs`.
    #[lean_obj::lean_export("Lake.Package.lintDriverArgs", boxed)] lint_driver_args -> LArray<LString> = cfg(16);
    /// `Lake.Package.version`.
    #[lean_obj::lean_export("Lake.Package.version", boxed)] version -> Obj = cfg(17);
    /// `Lake.Package.versionTags`.
    #[lean_obj::lean_export("Lake.Package.versionTags", boxed)] version_tags -> Obj = cfg(18);
    /// `Lake.Package.releaseRepo?`.
    #[lean_obj::lean_export("Lake.Package.releaseRepo?", boxed)] release_repo_q -> LOption<LString> = cfg(10);
    /// `Lake.Package.enableArtifactCache?`.
    #[lean_obj::lean_export("Lake.Package.enableArtifactCache?", boxed)] enable_artifact_cache_q -> LOption<Boxed<bool>> = cfg(25);
    /// `Lake.Package.restoreAllArtifacts?`.
    #[lean_obj::lean_export("Lake.Package.restoreAllArtifacts?", boxed)] restore_all_artifacts_q -> LOption<Boxed<bool>> = cfg(26);
    /// `Lake.Package.moreLeanArgs`.
    #[lean_obj::lean_export("Lake.Package.moreLeanArgs", boxed)] more_lean_args -> LArray<LString> = lean_cfg(1);
    /// `Lake.Package.weakLeanArgs`.
    #[lean_obj::lean_export("Lake.Package.weakLeanArgs", boxed)] weak_lean_args -> LArray<LString> = lean_cfg(2);
    /// `Lake.Package.moreLeancArgs`.
    #[lean_obj::lean_export("Lake.Package.moreLeancArgs", boxed)] more_leanc_args -> LArray<LString> = lean_cfg(3);
    /// `Lake.Package.weakLeancArgs`.
    #[lean_obj::lean_export("Lake.Package.weakLeancArgs", boxed)] weak_leanc_args -> LArray<LString> = lean_cfg(5);
    /// `Lake.Package.moreLinkObjs`.
    #[lean_obj::lean_export("Lake.Package.moreLinkObjs", boxed)] more_link_objs -> Obj = lean_cfg(6);
    /// `Lake.Package.moreLinkLibs`.
    #[lean_obj::lean_export("Lake.Package.moreLinkLibs", boxed)] more_link_libs -> Obj = lean_cfg(7);
    /// `Lake.Package.moreLinkArgs`.
    #[lean_obj::lean_export("Lake.Package.moreLinkArgs", boxed)] more_link_args -> LArray<LString> = lean_cfg(8);
    /// `Lake.Package.weakLinkArgs`.
    #[lean_obj::lean_export("Lake.Package.weakLinkArgs", boxed)] weak_link_args -> LArray<LString> = lean_cfg(9);
    /// `Lake.Package.platformIndependent`.
    #[lean_obj::lean_export("Lake.Package.platformIndependent", boxed)] platform_independent -> LOption<Boxed<bool>> = lean_cfg(10);
    /// `Lake.Package.dynlibs`.
    #[lean_obj::lean_export("Lake.Package.dynlibs", boxed)] dynlibs -> Obj = lean_cfg(11);
    /// `Lake.Package.plugins`.
    #[lean_obj::lean_export("Lake.Package.plugins", boxed)] plugins -> Obj = lean_cfg(12);
}

macro_rules! cfg_flags {
    ($($(#[$doc:meta])* $name:ident = $sel:ident($i:expr);)*) => {$(
        $(#[$doc])*
        pub fn $name(pkg: &Obj) -> bool {
            $sel(pkg, $i) != 0
        }
    )*};
}

cfg_flags! {
    /// `Lake.Package.bootstrap`.
    #[lean_obj::lean_export("Lake.Package.bootstrap", boxed)] bootstrap = cfg_byte(0);
    /// `Lake.Package.precompileModules`.
    #[lean_obj::lean_export("Lake.Package.precompileModules", boxed)] precompile_modules = cfg_byte(1);
    /// `Lake.Package.preferReleaseBuild`.
    #[lean_obj::lean_export("Lake.Package.preferReleaseBuild", boxed)] prefer_release_build = cfg_byte(2);
    /// `Lake.Package.reservoir`.
    #[lean_obj::lean_export("Lake.Package.reservoir", boxed)] reservoir = cfg_byte(3);
    /// `Lake.Package.libPrefixOnWindows`.
    #[lean_obj::lean_export("Lake.Package.libPrefixOnWindows", boxed)] lib_prefix_on_windows = cfg_byte(4);
    /// `Lake.Package.allowImportAll`.
    #[lean_obj::lean_export("Lake.Package.allowImportAll", boxed)] allow_import_all = cfg_byte(5);
    /// `Lake.Package.fixedToolchain`.
    #[lean_obj::lean_export("Lake.Package.fixedToolchain", boxed)] fixed_toolchain = cfg_byte(6);
    /// `Lake.Package.precompileImports`.
    #[lean_obj::lean_export("Lake.Package.precompileImports", boxed)] precompile_imports = lean_byte(2);
    /// `Lake.Package.requiresModuleSystem`.
    #[lean_obj::lean_export("Lake.Package.requiresModuleSystem", boxed)] requires_module_system = lean_byte(3);
    /// `Lake.Package.allowNonModules`.
    #[lean_obj::lean_export("Lake.Package.allowNonModules", boxed)] allow_non_modules = lean_byte(4);
}

/// `Lake.Package.buildType` (`BuildType`'s index).
#[lean_obj::lean_export("Lake.Package.buildType", boxed)]
pub fn build_type(pkg: &Obj) -> u8 {
    lean_byte(pkg, 0)
}

/// `Lake.Package.backend` (`Backend`'s index).
#[lean_obj::lean_export("Lake.Package.backend", boxed)]
pub fn backend(pkg: &Obj) -> u8 {
    lean_byte(pkg, 1)
}

/// `Lake.Package.isPlatformIndependent`: `platformIndependent == some true`.
#[lean_obj::lean_export("Lake.Package.isPlatformIndependent", boxed)]
pub fn is_platform_independent(pkg: Obj) -> bool {
    platform_independent(&pkg).get().is_some_and(|b| b.get())
}

/// `Lake.Package.downloadCacheService?` (v4.37): the package's `downloadCacheService?`
/// configuration (a `CacheServiceName` is its string).
#[lean_obj::lean_export("Lake.Package.downloadCacheService?")]
pub fn download_cache_service_q(pkg: Obj) -> LOption<LString> {
    LOption::<LString>::cast_ref(field(cfg(&pkg), 12)).clone()
}

/// `Lake.Internal.cacheToolchain pkg toolchain` (v4.37, for internal use): none for a package
/// with a fixed toolchain or a bootstrapped one, else `toolchain`.
#[lean_obj::lean_export("Lake.Internal.cacheToolchain", boxed)]
pub fn internal_cache_toolchain(pkg: &Obj, toolchain: &Obj) -> Obj {
    if fixed_toolchain(pkg) || bootstrap(pkg) {
        crate::config::cache::cache_toolchain_none()
    } else {
        toolchain.clone()
    }
}

/// `Lake.Internal.cachePlatform pkg platform` (v4.37, for internal use): none for a
/// platform-independent package, else `platform`.
#[lean_obj::lean_export("Lake.Internal.cachePlatform", boxed)]
pub fn internal_cache_platform(pkg: Obj, platform: &Obj) -> Obj {
    if is_platform_independent(pkg) {
        crate::config::cache::cache_platform_none()
    } else {
        platform.clone()
    }
}

/// `Lake.Package.leanOptions`: the configuration's options as `LeanOptions`.
#[lean_obj::lean_export("Lake.Package.leanOptions", boxed)]
pub fn lean_options(pkg: &Obj) -> LeanOptions {
    lean_options_of_array(LArray::cast_ref(field(lean_cfg(pkg), 0)))
}

/// `Lake.Package.moreServerOptions`: the options, then the server's additional ones.
#[lean_obj::lean_export("Lake.Package.moreServerOptions", boxed)]
pub fn more_server_options(pkg: &Obj) -> LeanOptions {
    let base = lean_options(pkg);
    lean_options_append_array(base, LArray::cast_ref(field(lean_cfg(pkg), 4)))
}

/// `Lake.Package.id?`: the package's original name, unless it is bootstrapped.
#[lean_obj::lean_export("Lake.Package.id?")]
pub fn id_q(pkg: Obj) -> LOption<LString> {
    if bootstrap(&pkg) {
        LOption::none()
    } else {
        LOption::some(plain(field(&pkg, 3)))
    }
}

/// `Lake.Package.prettyName`: the base name, unescaped.
#[lean_obj::lean_export("Lake.Package.prettyName")]
pub fn pretty_name(pkg: Obj) -> LString {
    plain(field(&pkg, 1))
}

/// `Lake.Package.cacheScope`: the base name, unescaped.
#[lean_obj::lean_export("Lake.Package.cacheScope")]
pub fn cache_scope(pkg: Obj) -> LString {
    plain(field(&pkg, 1))
}

/// `Lake.Package.reservoirName`: the original name, unescaped.
#[lean_obj::lean_export("Lake.Package.reservoirName")]
pub fn reservoir_name(pkg: Obj) -> LString {
    plain(field(&pkg, 3))
}

/// `Lake.PackageSet.empty`: `∅`.
#[lean_obj::lean_export("Lake.PackageSet.empty", module = "Lake.Config.Package")]
pub fn package_set_empty() -> Obj {
    crate::config::module::module_set_empty()
}

/// `Lake.OrdPackageSet.empty`: `OrdHashSet.empty`.
#[lean_obj::lean_export("Lake.OrdPackageSet.empty", module = "Lake.Config.Package")]
pub fn ord_package_set_empty() -> Obj {
    crate::config::module::ord_module_set_empty()
}

/// `Lake.Package.reservoirScope` (private): `<scope>/<original name>`, unescaped.
#[lean_obj::lean_export("_private.Lake.Config.Package.0.Lake.Package.reservoirScope")]
pub fn reservoir_scope(pkg: Obj) -> Obj {
    let scope = LString::cast_ref(field(&pkg, 10)).as_str();
    let s = format!("{scope}/{}", plain(field(&pkg, 3)).as_str());
    crate::config::cache::scope_of_string(LString::new(&s))
}

/// `Lake.Package.reservoirScope?`: `reservoirScope`, unless the scope is empty.
#[lean_obj::lean_export("Lake.Package.reservoirScope?")]
pub fn reservoir_scope_q(pkg: Obj) -> LOption<Obj> {
    if LString::cast_ref(field(&pkg, 10)).as_str().is_empty() {
        LOption::none()
    } else {
        LOption::some(reservoir_scope(pkg))
    }
}

/// `Lake.Package.remoteUrl?`: the remote URL, unless it is empty.
#[lean_obj::lean_export("Lake.Package.remoteUrl?", boxed)]
pub fn remote_url_q(pkg: &Obj) -> LOption<LString> {
    let url = LString::cast_ref(field(pkg, 11));
    if url.as_str().is_empty() {
        LOption::none()
    } else {
        LOption::some(url.clone())
    }
}

/// `Lake.Package.relLakeDir`: `.lake`.
#[lean_obj::lean_export("Lake.Package.relLakeDir", boxed)]
pub fn rel_lake_dir(_pkg: &Obj) -> FilePath {
    default_lake_dir()
}

/// `Lake.Package.relLakeDir._redArg`: `.lake`, whatever the package.
#[lean_obj::lean_export("Lake.Package.relLakeDir._redArg", world, boxed)]
pub fn rel_lake_dir_red_arg() -> FilePath {
    default_lake_dir()
}

/// `Lake.Package.buildArchiveFile`: the build archive in the Lake directory.
#[lean_obj::lean_export("Lake.Package.buildArchiveFile")]
pub fn build_archive_file(pkg: Obj) -> FilePath {
    let archive = LString::cast_ref(field(&pkg, 22)).as_str().to_string();
    under(lake_dir(pkg), &archive)
}

/// `Lake.Package.barrelFile`: `build.barrel` in the Lake directory.
#[lean_obj::lean_export("Lake.Package.barrelFile")]
pub fn barrel_file(pkg: Obj) -> FilePath {
    under(lake_dir(pkg), "build.barrel")
}

/// `Lake.Package.bootstrapIncludeDir`: `include` in the build directory.
#[lean_obj::lean_export("Lake.Package.bootstrapIncludeDir")]
pub fn bootstrap_include_dir(pkg: Obj) -> FilePath {
    under(build_dir(pkg), "include")
}

/// The native library directory (`nativeLibDir`) in the build directory.
fn native_lib_dir(pkg: Obj) -> FilePath {
    let sub = normalize(fp(field(cfg(&pkg), 7)));
    join_relative_port(build_dir(pkg), sub)
}

/// `Lake.Package.staticLibDir`.
#[lean_obj::lean_export("Lake.Package.staticLibDir")]
pub fn static_lib_dir(pkg: Obj) -> FilePath {
    native_lib_dir(pkg)
}

/// `Lake.Package.sharedLibDir`.
#[lean_obj::lean_export("Lake.Package.sharedLibDir")]
pub fn shared_lib_dir(pkg: Obj) -> FilePath {
    native_lib_dir(pkg)
}

/// `Lake.Package.relLicenseFiles`: the configured license files, normalized.
#[lean_obj::lean_export("Lake.Package.relLicenseFiles")]
pub fn rel_license_files(pkg: Obj) -> LArray<FilePath> {
    let files = LArray::<FilePath>::cast_ref(field(cfg(&pkg), 23));
    LArray::from_vec(files.iter().map(|f| normalize(f.clone())).collect())
}

/// `Lake.Package.licenseFiles`: the license files in the package directory.
#[lean_obj::lean_export("Lake.Package.licenseFiles")]
pub fn license_files(pkg: Obj) -> LArray<FilePath> {
    let dir = fp(field(&pkg, 4));
    let rel = rel_license_files(pkg);
    LArray::from_vec(
        rel.iter()
            .map(|f| join_relative_port(dir.clone(), normalize(f.clone())))
            .collect(),
    )
}

/// `Lake.Package.relReadmeFile`: the configured readme, normalized.
#[lean_obj::lean_export("Lake.Package.relReadmeFile")]
pub fn rel_readme_file(pkg: Obj) -> FilePath {
    normalize(fp(field(cfg(&pkg), 24)))
}

/// `Lake.Package.readmeFile`: the readme in the package directory.
#[lean_obj::lean_export("Lake.Package.readmeFile")]
pub fn readme_file(pkg: Obj) -> FilePath {
    let dir = fp(field(&pkg, 4));
    join_relative_port(dir, rel_readme_file(pkg))
}

/// `Lake.Package.clean`: remove the build directory.
#[lean_obj::lean_export("Lake.Package.clean", io, boxed)]
pub fn clean(pkg: Obj) -> Result<(), IoError> {
    crate::util::io::remove_dir_all_if_exists(&build_dir(pkg))
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn beq_pap() -> lean_obj::closure::Closure = "l_Lake_Package_instBEq___lam__0___boxed" / 2;
    pap fn hash_pap() -> lean_obj::closure::Closure = "l_Lake_Package_instHashable___lam__0___boxed" / 1;
    pap fn query_json_pap() -> lean_obj::closure::Closure = "l_Lake_Package_instQueryJson___lam__0" / 1;
    pap fn query_text_pap() -> lean_obj::closure::Closure = "l_Lake_Package_instQueryText___lam__0" / 1;
}

/// `Lake.Package.instBEq`: `beq p1 p2 := p1.wsIdx == p2.wsIdx`.
#[lean_obj::lean_export("Lake.Package.instBEq", module = "Lake.Config.Package")]
pub fn package_inst_beq() -> Obj {
    beq_pap().into_obj()
}

/// `Lake.Package.instHashable`: `hash pkg := hash pkg.keyName`.
#[lean_obj::lean_export("Lake.Package.instHashable", module = "Lake.Config.Package")]
pub fn package_inst_hashable() -> Obj {
    hash_pap().into_obj()
}

/// `Lake.Package.instQueryJson`: `⟨(toJson ·.keyName)⟩`.
#[lean_obj::lean_export("Lake.Package.instQueryJson", module = "Lake.Config.Package")]
pub fn package_inst_query_json() -> Obj {
    query_json_pap().into_obj()
}

/// `Lake.Package.instQueryText`: `⟨(·.prettyName)⟩`.
#[lean_obj::lean_export("Lake.Package.instQueryText", module = "Lake.Config.Package")]
pub fn package_inst_query_text() -> Obj {
    query_text_pap().into_obj()
}

lean_obj::import! {
    /// `Lake.instInhabitedPackageConfig.default` (`Lake.Config.PackageConfig`, derived; its two
    /// arguments are erased types).
    fn package_config_default(a: &Obj, b: &Obj) -> Obj = "l_Lake_instInhabitedPackageConfig_default";
}

/// `Lake.instInhabitedPackage.default` and `Lake.instInhabitedPackage`: the derived default,
/// each field with no default value its type's (index 0, anonymous names, empty paths, the
/// default configuration) and the others their default values (`keyName := baseName.num wsIdx`,
/// empty collections, `buildArchive`, `testDriver` and `lintDriver` from the configuration).
pub fn inst_inhabited_package() -> Obj {
    use lean_types::init::prelude::NameApi;
    let config = package_config_default(&Obj::boxed(0), &Obj::boxed(0));
    let c = config.ctor().expect("a PackageConfig");
    // `config.buildArchive`, else `defaultBuildArchive baseName` (`baseName.toString false`)
    let build_archive = match c.field(11).ctor() {
        Some(s) => s.field(0).clone(),
        None => {
            let target = crate::build::common::PLATFORM_TARGET.get();
            LString::new(&format!("[anonymous]-{}.tar.gz", target.as_str())).into_obj()
        }
    };
    let (test_driver, lint_driver) = (c.field(13).clone(), c.field(15).clone());
    let anon = || Obj::boxed(0);
    let empty = || LString::new("").into_obj();
    let arr = || LArray::<Obj>::new().into_obj();
    let key_name = Name::num(Name::anonymous(), Nat::from_u64(0)).into_obj();
    let fields = [
        Nat::from_u64(0).into_obj(),
        anon(),
        key_name,
        anon(),
        empty(),
        empty(),
        config.clone(),
        empty(),
        empty(),
        empty(),
        empty(),
        empty(),
        arr(),
        arr(),
        arr(),
        arr(),
        // `targetDeclMap`, `cacheServices` (v4.37) and `scripts`: empty maps, the tree's `leaf`
        Obj::boxed(1),
        arr(),
        Obj::boxed(1),
        Obj::boxed(1),
        arr(),
        arr(),
        build_archive,
        test_driver,
        lint_driver,
    ];
    Obj::new_ctor(0, fields, 0).finish()
}

/// `Lake.instTypeNamePostUpdateHookDecl` (`deriving TypeName`, and its hygienic `instImpl`).
#[lean_obj::lean_export(
    "Lake.instImpl._@.Lake.Config.Package.1275829001._hygCtx._hyg.12",
    module = "Lake.Config.Package"
)]
#[lean_obj::lean_export("Lake.instTypeNamePostUpdateHookDecl", module = "Lake.Config.Package")]
pub fn inst_type_name_post_update_hook_decl() -> Obj {
    lean_name!("Lake.PostUpdateHookDecl").into_obj()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.Package.instBEq._lam_0`: `p1.wsIdx == p2.wsIdx`.
#[lean_obj::lean_export("Lake.Package.instBEq._lam_0", boxed)]
pub fn package_inst_beq_lam_0(p1: &Obj, p2: &Obj) -> u8 {
    let idx = |p: &Obj| Nat::cast_ref(p.ctor().expect("a Package").field(0)).clone();
    (idx(p1) == idx(p2)) as u8
}

/// `Lake.Package.instHashable._lam_0`: `hash pkg.keyName`.
#[lean_obj::lean_export("Lake.Package.instHashable._lam_0", boxed)]
pub fn package_inst_hashable_lam_0(p: &Obj) -> u64 {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(
        p.ctor().expect("a Package").field(2),
    )
}

/// `Lake.Package.instQueryJson._lam_0`: `toJson pkg.keyName` (its string).
#[lean_obj::lean_export("Lake.Package.instQueryJson._lam_0")]
pub fn package_inst_query_json_lam_0(p: Obj) -> Obj {
    let n = Name::cast_ref(p.ctor().expect("a Package").field(2)).clone();
    Obj::new_ctor(
        3,
        [slean_init::core_data::init::data::to_string::name::name_to_string(n, true).into_obj()],
        0,
    )
    .finish()
}

/// `Lake.Package.instQueryText._lam_0`: `pkg.prettyName` (`baseName.toString false`).
#[lean_obj::lean_export("Lake.Package.instQueryText._lam_0")]
pub fn package_inst_query_text_lam_0(p: Obj) -> Obj {
    let n = Name::cast_ref(p.ctor().expect("a Package").field(1)).clone();
    slean_init::core_data::init::data::to_string::name::name_to_string(n, false).into_obj()
}

/// `Array.foldl` over `targetDecls[i:stop]` in `Package`'s derived `default` (Package.lean:
/// `targetDeclMap := targetDecls.foldl (fun m d => m.insert d.name (.mk d rfl)) {}`), specialized
/// (`Array.foldlMUnsafe.fold` at `instInhabitedPackage.default`): each declaration under its name
/// (`ConfigDecl.name`, its second field); an `NConfigDecl` is represented as its declaration.
#[lean_obj::lean_export(
    "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lake.instInhabitedPackage.default.spec_1",
    boxed
)]
pub fn target_decl_map_fold(decls: &Obj, i: usize, stop: usize, init: Obj) -> Obj {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    let decls = lean_obj::LArray::<Obj>::cast_ref(decls);
    let mut map = init;
    for j in i..stop {
        let Some(d) = decls.get(j) else { break };
        let name = Name::from_obj(field(d, 1).clone());
        map = TreeMap::<Name, Obj>::from_obj(map)
            .insert(slean_rt::containers::name::quick_cmp, name, d.clone())
            .into_obj();
    }
    map
}

/// `Std.DTreeMap.Internal.Impl.insert k v t` of the `DNameMap` in `Package`'s derived `default`
/// (Package.lean's `targetDeclMap`, specialized at `instInhabitedPackage.default`; Lake's compiled
/// wrapper of the specialization still calls it): `v` under the name `k` (`Name.quickCmp`).
#[lean_obj::lean_export(
    "Std.DTreeMap.Internal.Impl.insert._at_.Lake.instInhabitedPackage.default.spec_0._redArg"
)]
pub fn target_decl_map_insert(k: Obj, v: Obj, t: Obj) -> Obj {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt as _;
    TreeMap::<Name, Obj>::from_obj(t)
        .insert(slean_rt::containers::name::quick_cmp, Name::from_obj(k), v)
        .into_obj()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn path(s: &str) -> Obj {
        FilePath::mk(LString::new(s)).into_obj()
    }

    /// spec 031 FR85 step 2.1: a package's directories joined on their strings are the joins of
    /// the Lean paths themselves (`joinRelative` of the normalized parts): relative parts, an
    /// absolute part, and `.` on either side.
    #[test]
    fn joined_directories_are_lakes_joins() {
        let (dir, build, lib) = (path("/w/pkg"), path(".lake/build"), path("lib/lean"));
        let lake = join_relative_port(
            join_relative_port(fp(&dir), normalize(fp(&build))),
            normalize(fp(&lib)),
        );
        let first = joined(&dir, &[&build, &lib]);
        assert_eq!(first, lake.to_string().as_str());
        assert_eq!(joined(&dir, &[&build, &lib]), first);
        let sep = std::path::MAIN_SEPARATOR;
        let below = [".lake", "build"].join(&sep.to_string());
        assert_eq!(joined(&dir, &[&build]), format!("/w/pkg{sep}{below}"));
        assert_ne!(joined(&path("/w/other"), &[&build, &lib]), first);
        let abs = format!("{sep}abs{sep}build");
        assert_eq!(joined(&dir, &[&path(&abs)]), abs);
        assert_eq!(joined(&dir, &[&path(".")]), "/w/pkg");
        assert_eq!(joined(&path("."), &[&build]), below);
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lake_instinhabitedpackageconfig_default_redarg() -> lean_obj::Obj = "l_Lake_instInhabitedPackageConfig_default___redArg";
        fn f_l_lean_name_num_override(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_num___override";
        fn f_l_lean_name_tostring(a0: lean_obj::Obj, a1: u8) -> lean_obj::Obj = "l_Lean_Name_toString";
        fn f_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lake_instinhabitedpackage_default_spec_1(a0: &lean_obj::Obj, a1: usize, a2: usize, a3: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_instInhabitedPackage_default_spec__1";
    }
    lean_obj::global! {
        pub static G_L_SYSTEM_PLATFORM_TARGET: lean_obj::Obj = "l_System_Platform_target";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedPackage", module = "Lake.Config.Package")] pub c_l_lake_instinhabitedpackage "Lake.instInhabitedPackage" = { c_l_lake_instinhabitedpackage_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instInhabitedPackage.default", module = "Lake.Config.Package")] pub c_l_lake_instinhabitedpackage_default "Lake.instInhabitedPackage.default" = {
        let x_1 = nat(0);
        let x_2 = boxed(0);
        let x_3 = c_l_lake_instinhabitedpackage_default_closed_0();
        let x_4 = c_l_lake_instinhabitedpackage_default_closed_1();
        let x_5 = c_l_lake_instinhabitedpackage_default_closed_2();
        let x_6 = c_l_lake_instinhabitedpackage_default_closed_3();
        let x_21 = boxed(1);
        let x_22 = c_l_lake_instinhabitedpackage_default_closed_11();
        match x_22 {
        0 => {
        let x_16 = x_21.clone();
        let x_17 = x_5.ctor().expect("a constructor object").field(11).clone();
        let x_18 = boxed(1);
        match x_17.unbox().unwrap_or_else(|| usize::from(x_17.tag().expect("an object"))) {
        1 => {
        let x_19 = x_17.ctor().expect("a constructor object").field(0).clone();
        let x_7 = x_18.clone();
        let x_8 = x_16.clone();
        let x_9 = x_6.clone();
        let x_10 = x_6.clone();
        let x_11 = x_6.clone();
        let x_12 = x_19.clone();
        let x_13 = x_5.ctor().expect("a constructor object").field(13).clone();
        let x_14 = x_5.ctor().expect("a constructor object").field(15).clone();
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone(), x_2.clone(), x_4.clone(), x_4.clone(), x_5.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_6.clone(), x_6.clone(), x_6.clone(), x_6.clone(), x_8.clone(), x_9.clone(), x_7.clone(), x_7.clone(), x_11.clone(), x_10.clone(), x_12.clone(), x_13.clone(), x_14.clone()], 0).finish()
        }
        _ => {
        let x_20 = c_l_lake_instinhabitedpackage_default_closed_9();
        let x_7 = x_18.clone();
        let x_8 = x_16.clone();
        let x_9 = x_6.clone();
        let x_10 = x_6.clone();
        let x_11 = x_6.clone();
        let x_12 = x_20.clone();
        let x_13 = x_5.ctor().expect("a constructor object").field(13).clone();
        let x_14 = x_5.ctor().expect("a constructor object").field(15).clone();
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone(), x_2.clone(), x_4.clone(), x_4.clone(), x_5.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_6.clone(), x_6.clone(), x_6.clone(), x_6.clone(), x_8.clone(), x_9.clone(), x_7.clone(), x_7.clone(), x_11.clone(), x_10.clone(), x_12.clone(), x_13.clone(), x_14.clone()], 0).finish()
        }
        }
        }
        1 => {
        let x_23 = c_l_lake_instinhabitedpackage_default_closed_13();
        let x_16 = x_23.clone();
        let x_17 = x_5.ctor().expect("a constructor object").field(11).clone();
        let x_18 = boxed(1);
        match x_17.unbox().unwrap_or_else(|| usize::from(x_17.tag().expect("an object"))) {
        1 => {
        let x_19 = x_17.ctor().expect("a constructor object").field(0).clone();
        let x_7 = x_18.clone();
        let x_8 = x_16.clone();
        let x_9 = x_6.clone();
        let x_10 = x_6.clone();
        let x_11 = x_6.clone();
        let x_12 = x_19.clone();
        let x_13 = x_5.ctor().expect("a constructor object").field(13).clone();
        let x_14 = x_5.ctor().expect("a constructor object").field(15).clone();
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone(), x_2.clone(), x_4.clone(), x_4.clone(), x_5.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_6.clone(), x_6.clone(), x_6.clone(), x_6.clone(), x_8.clone(), x_9.clone(), x_7.clone(), x_7.clone(), x_11.clone(), x_10.clone(), x_12.clone(), x_13.clone(), x_14.clone()], 0).finish()
        }
        _ => {
        let x_20 = c_l_lake_instinhabitedpackage_default_closed_9();
        let x_7 = x_18.clone();
        let x_8 = x_16.clone();
        let x_9 = x_6.clone();
        let x_10 = x_6.clone();
        let x_11 = x_6.clone();
        let x_12 = x_20.clone();
        let x_13 = x_5.ctor().expect("a constructor object").field(13).clone();
        let x_14 = x_5.ctor().expect("a constructor object").field(15).clone();
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone(), x_2.clone(), x_4.clone(), x_4.clone(), x_5.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_4.clone(), x_6.clone(), x_6.clone(), x_6.clone(), x_6.clone(), x_8.clone(), x_9.clone(), x_7.clone(), x_7.clone(), x_11.clone(), x_10.clone(), x_12.clone(), x_13.clone(), x_14.clone()], 0).finish()
        }
        }
        }
        _ => unreachable!("a case with no alternative for its value"),
        }
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedpackage_default_closed_0 "Lake.instInhabitedPackage.default._closed_0" = {
        let x_1 = nat(0);
        let x_2 = boxed(0);
        f_l_lean_name_num_override(x_2.clone(), x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedpackage_default_closed_1 "Lake.instInhabitedPackage.default._closed_1" = { s("") } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedpackage_default_closed_10 "Lake.instInhabitedPackage.default._closed_10" = {
        let x_1 = c_l_lake_instinhabitedpackage_default_closed_3();
        nat(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(&x_1).len() as u64)
    } }
    /// `Lake.instInhabitedPackage.default._closed_11`
    pub(crate) fn c_l_lake_instinhabitedpackage_default_closed_11() -> u8 {
        let x_1 = c_l_lake_instinhabitedpackage_default_closed_10();
        let x_2 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        (<lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2)
            < <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_1)) as u8
    }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedpackage_default_closed_13 "Lake.instInhabitedPackage.default._closed_13" = {
        let x_1 = boxed(1);
        let v242_x_1 = c_l_lake_instinhabitedpackage_default_closed_10();
        let x_2 = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v242_x_1).low_u64() as usize;
        let x_3 = 0usize;
        let x_4 = c_l_lake_instinhabitedpackage_default_closed_3();
        f_l_private_init_data_array_basic_0_array_foldlmunsafe_fold_at_00lake_instinhabitedpackage_default_spec_1(&x_4, x_3, x_2, x_1.clone())
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedpackage_default_closed_2 "Lake.instInhabitedPackage.default._closed_2" = { f_l_lake_instinhabitedpackageconfig_default_redarg() } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedpackage_default_closed_3 "Lake.instInhabitedPackage.default._closed_3" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lake_instinhabitedpackage_default_closed_9 "Lake.instInhabitedPackage.default._closed_9" = {
        let x_1 = s(".tar.gz");
        let v246_x_1 = G_L_SYSTEM_PLATFORM_TARGET.get().clone();
        let v245_x_1 = s("-");
        let v243_x_1 = 0u8;
        let v243_x_2 = boxed(0);
        let v245_x_2 = f_l_lean_name_tostring(v243_x_2.clone(), v243_x_1);
        let v246_x_2 = s(&format!("{}{}", <lean_obj::LString as lean_obj::Value>::cast_ref(&v245_x_2).as_str(), <lean_obj::LString as lean_obj::Value>::cast_ref(&v245_x_1).as_str()));
        let x_2 = s(&format!("{}{}", <lean_obj::LString as lean_obj::Value>::cast_ref(&v246_x_2).as_str(), <lean_obj::LString as lean_obj::Value>::cast_ref(&v246_x_1).as_str()));
        s(&format!("{}{}", <lean_obj::LString as lean_obj::Value>::cast_ref(&x_2).as_str(), <lean_obj::LString as lean_obj::Value>::cast_ref(&x_1).as_str()))
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "package/derived.rs"]
pub mod derived;
