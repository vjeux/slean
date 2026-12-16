//! Port of Lake's `Lake.Config.Package` (`src/lake/Lake/Config/Package.lean`): a package's
//! directories and files. The rest (its targets, configuration accessors and instances) is the
//! original's. Lake code is not under a heartbeat budget.
//!
//! A `Package` holds `wsIdx` (field 0), `baseName` (1), `dir` (4), `config` (6) and
//! `relManifestFile` (9); its `PackageConfig` holds `toWorkspaceConfig` (0, the packages
//! directory), `srcDir` (4), `buildDir` (5), `leanLibDir` (6), `binDir` (8) and `irDir` (9), as the
//! compiled code reads them.

#![forbid(unsafe_code)]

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
/// rel)`), as a string. Each thread keeps the ones it joined, by the strings they come from (spec 031
/// FR85 step 2.1: every module's files ask for the same few directories, its `oleanFile`,
/// `traceFile`, ...; `joinRelative` and `normalize` are functions of their strings).
pub(crate) fn joined(base: &Obj, rels: &[&Obj]) -> String {
    type Joined = Vec<(Vec<String>, String)>;
    thread_local! {
        static JOINED: std::cell::RefCell<Joined> = const { std::cell::RefCell::new(Vec::new()) };
    }
    let key: Vec<&str> = std::iter::once(base)
        .chain(rels.iter().copied())
        .map(|o| FilePath::cast_ref(o).to_string().as_str())
        .collect();
    let hit = JOINED.with(|j| {
        j.borrow()
            .iter()
            .find(|(k, _)| k.len() == key.len() && k.iter().zip(&key).all(|(a, b)| a == b))
            .map(|(_, v)| v.clone())
    });
    if let Some(hit) = hit {
        return hit;
    }
    let mut dir = fp(base);
    for rel in rels {
        dir = join_relative_port(dir, normalize(fp(rel)));
    }
    let out = dir.to_string().as_str().to_string();
    JOINED.with(|j| {
        let mut j = j.borrow_mut();
        if j.len() < 64 {
            j.push((key.iter().map(|s| s.to_string()).collect(), out.clone()));
        }
    });
    out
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
pub fn build_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 5)
}

/// `Lake.Package.leanLibDir`.
pub fn lean_lib_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 6)
}

/// `Lake.Package.irDir`.
pub fn ir_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 9)
}

/// `Lake.Package.binDir`.
pub fn bin_dir(pkg: Obj) -> FilePath {
    build_with(&pkg, 8)
}

/// `Lake.Package.srcDir`.
pub fn src_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 4)
}

/// `Lake.Package.rootDir`.
pub fn root_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 4)
}

/// `Lake.Package.lakeDir`: `dir / defaultLakeDir` (`.lake`).
pub fn lake_dir(pkg: Obj) -> FilePath {
    join_relative_port(fp(field(&pkg, 4)), FilePath::mk(LString::new(".lake")))
}

/// `Lake.Package.manifestFile`: `dir / relManifestFile`.
pub fn manifest_file(pkg: Obj) -> FilePath {
    join_relative_port(fp(field(&pkg, 4)), fp(field(&pkg, 9)))
}

/// `Lake.Package.relPkgsDir`: the configuration's packages directory, normalized.
pub fn rel_pkgs_dir(pkg: Obj) -> FilePath {
    normalize(fp(field(field(&pkg, 6), 0)))
}

/// `Lake.Package.pkgsDir`: `dir / relPkgsDir`.
pub fn pkgs_dir(pkg: Obj) -> FilePath {
    dir_with(&pkg, 0)
}

/// `Lake.Package.name`: the package's base name.
pub fn name(pkg: &Obj) -> Name {
    Name::cast_ref(field(pkg, 1)).clone()
}

/// `Lake.Package.isRoot`: workspace index 0.
pub fn is_root(pkg: &Obj) -> bool {
    Nat::cast_ref(field(pkg, 0)).is_zero()
}

// ----- The package's configuration as `Package` accessors.
//
// A `Package` holds `wsIdx`, `baseName`, `keyName`, `origName`, `dir` (4), `relDir`, `config`
// (6), …, `scope` (10), `remoteUrl` (11), …, `buildArchive` (21). Its `PackageConfig` holds
// `toLeanConfig` (1), `extraDepTargets` (2), `moreGlobalServerArgs` (3), `buildDir` (5),
// `nativeLibDir` (7), `releaseRepo` (10), `testDriverArgs` (13), `lintDriverArgs` (15),
// `version` (16), `versionTags` (17), `description` (18), `keywords` (19), `homepage` (20),
// `license` (21), `licenseFiles` (22), `readmeFile` (23), `enableArtifactCache?` (24) and
// `restoreAllArtifacts?` (25), then the bytes `bootstrap`, `precompileModules`,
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

const PKG_OBJECTS: usize = 28;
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
    description -> LString = cfg(18);
    /// `Lake.Package.homepage`.
    homepage -> LString = cfg(20);
    /// `Lake.Package.license`.
    license -> LString = cfg(21);
    /// `Lake.Package.keywords`.
    keywords -> LArray<LString> = cfg(19);
    /// `Lake.Package.extraDepTargets`.
    extra_dep_targets -> LArray<Name> = cfg(2);
    /// `Lake.Package.moreGlobalServerArgs`.
    more_global_server_args -> LArray<LString> = cfg(3);
    /// `Lake.Package.testDriverArgs`.
    test_driver_args -> LArray<LString> = cfg(13);
    /// `Lake.Package.lintDriverArgs`.
    lint_driver_args -> LArray<LString> = cfg(15);
    /// `Lake.Package.version`.
    version -> Obj = cfg(16);
    /// `Lake.Package.versionTags`.
    version_tags -> Obj = cfg(17);
    /// `Lake.Package.releaseRepo?`.
    release_repo_q -> LOption<LString> = cfg(10);
    /// `Lake.Package.enableArtifactCache?`.
    enable_artifact_cache_q -> LOption<Boxed<bool>> = cfg(24);
    /// `Lake.Package.restoreAllArtifacts?`.
    restore_all_artifacts_q -> LOption<Boxed<bool>> = cfg(25);
    /// `Lake.Package.moreLeanArgs`.
    more_lean_args -> LArray<LString> = lean_cfg(1);
    /// `Lake.Package.weakLeanArgs`.
    weak_lean_args -> LArray<LString> = lean_cfg(2);
    /// `Lake.Package.moreLeancArgs`.
    more_leanc_args -> LArray<LString> = lean_cfg(3);
    /// `Lake.Package.weakLeancArgs`.
    weak_leanc_args -> LArray<LString> = lean_cfg(5);
    /// `Lake.Package.moreLinkObjs`.
    more_link_objs -> Obj = lean_cfg(6);
    /// `Lake.Package.moreLinkLibs`.
    more_link_libs -> Obj = lean_cfg(7);
    /// `Lake.Package.moreLinkArgs`.
    more_link_args -> LArray<LString> = lean_cfg(8);
    /// `Lake.Package.weakLinkArgs`.
    weak_link_args -> LArray<LString> = lean_cfg(9);
    /// `Lake.Package.platformIndependent`.
    platform_independent -> LOption<Boxed<bool>> = lean_cfg(10);
    /// `Lake.Package.dynlibs`.
    dynlibs -> Obj = lean_cfg(11);
    /// `Lake.Package.plugins`.
    plugins -> Obj = lean_cfg(12);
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
    bootstrap = cfg_byte(0);
    /// `Lake.Package.precompileModules`.
    precompile_modules = cfg_byte(1);
    /// `Lake.Package.preferReleaseBuild`.
    prefer_release_build = cfg_byte(2);
    /// `Lake.Package.reservoir`.
    reservoir = cfg_byte(3);
    /// `Lake.Package.libPrefixOnWindows`.
    lib_prefix_on_windows = cfg_byte(4);
    /// `Lake.Package.allowImportAll`.
    allow_import_all = cfg_byte(5);
    /// `Lake.Package.fixedToolchain`.
    fixed_toolchain = cfg_byte(6);
    /// `Lake.Package.precompileImports`.
    precompile_imports = lean_byte(2);
    /// `Lake.Package.requiresModuleSystem`.
    requires_module_system = lean_byte(3);
    /// `Lake.Package.allowNonModules`.
    allow_non_modules = lean_byte(4);
}

/// `Lake.Package.buildType` (`BuildType`'s index).
pub fn build_type(pkg: &Obj) -> u8 {
    lean_byte(pkg, 0)
}

/// `Lake.Package.backend` (`Backend`'s index).
pub fn backend(pkg: &Obj) -> u8 {
    lean_byte(pkg, 1)
}

/// `Lake.Package.isPlatformIndependent`: `platformIndependent == some true`.
pub fn is_platform_independent(pkg: Obj) -> bool {
    platform_independent(&pkg).get().is_some_and(|b| b.get())
}

/// `Lake.Package.leanOptions`: the configuration's options as `LeanOptions`.
pub fn lean_options(pkg: &Obj) -> LeanOptions {
    lean_options_of_array(LArray::cast_ref(field(lean_cfg(pkg), 0)))
}

/// `Lake.Package.moreServerOptions`: the options, then the server's additional ones.
pub fn more_server_options(pkg: &Obj) -> LeanOptions {
    let base = lean_options(pkg);
    lean_options_append_array(base, LArray::cast_ref(field(lean_cfg(pkg), 4)))
}

/// `Lake.Package.id?`: the package's original name, unless it is bootstrapped.
pub fn id_q(pkg: Obj) -> LOption<LString> {
    if bootstrap(&pkg) {
        LOption::none()
    } else {
        LOption::some(plain(field(&pkg, 3)))
    }
}

/// `Lake.Package.prettyName`: the base name, unescaped.
pub fn pretty_name(pkg: Obj) -> LString {
    plain(field(&pkg, 1))
}

/// `Lake.Package.cacheScope`: the base name, unescaped.
pub fn cache_scope(pkg: Obj) -> LString {
    plain(field(&pkg, 1))
}

/// `Lake.Package.reservoirName`: the original name, unescaped.
pub fn reservoir_name(pkg: Obj) -> LString {
    plain(field(&pkg, 3))
}

/// `Lake.PackageSet.empty`: `∅`.
pub fn package_set_empty() -> Obj {
    crate::config::module::module_set_empty()
}

/// `Lake.OrdPackageSet.empty`: `OrdHashSet.empty`.
pub fn ord_package_set_empty() -> Obj {
    crate::config::module::ord_module_set_empty()
}

/// `Lake.Package.reservoirScope` (private): `<scope>/<original name>`, unescaped.
pub fn reservoir_scope(pkg: Obj) -> Obj {
    let scope = LString::cast_ref(field(&pkg, 10)).as_str();
    let s = format!("{scope}/{}", plain(field(&pkg, 3)).as_str());
    crate::config::cache::scope_of_string(LString::new(&s))
}

/// `Lake.Package.reservoirScope?`: `reservoirScope`, unless the scope is empty.
pub fn reservoir_scope_q(pkg: Obj) -> LOption<Obj> {
    if LString::cast_ref(field(&pkg, 10)).as_str().is_empty() {
        LOption::none()
    } else {
        LOption::some(reservoir_scope(pkg))
    }
}

/// `Lake.Package.remoteUrl?`: the remote URL, unless it is empty.
pub fn remote_url_q(pkg: &Obj) -> LOption<LString> {
    let url = LString::cast_ref(field(pkg, 11));
    if url.as_str().is_empty() {
        LOption::none()
    } else {
        LOption::some(url.clone())
    }
}

/// `Lake.Package.relLakeDir`: `.lake`.
pub fn rel_lake_dir(_pkg: &Obj) -> FilePath {
    FilePath::mk(LString::new(".lake"))
}

/// `Lake.Package.relLakeDir._redArg`: `.lake`, whatever the package.
pub fn rel_lake_dir_red_arg() -> FilePath {
    FilePath::mk(LString::new(".lake"))
}

/// `Lake.Package.buildArchiveFile`: the build archive in the Lake directory.
pub fn build_archive_file(pkg: Obj) -> FilePath {
    let archive = LString::cast_ref(field(&pkg, 21)).as_str().to_string();
    under(lake_dir(pkg), &archive)
}

/// `Lake.Package.barrelFile`: `build.barrel` in the Lake directory.
pub fn barrel_file(pkg: Obj) -> FilePath {
    under(lake_dir(pkg), "build.barrel")
}

/// `Lake.Package.bootstrapIncludeDir`: `include` in the build directory.
pub fn bootstrap_include_dir(pkg: Obj) -> FilePath {
    under(build_dir(pkg), "include")
}

/// The native library directory (`nativeLibDir`) in the build directory.
fn native_lib_dir(pkg: Obj) -> FilePath {
    let sub = normalize(fp(field(cfg(&pkg), 7)));
    join_relative_port(build_dir(pkg), sub)
}

/// `Lake.Package.staticLibDir`.
pub fn static_lib_dir(pkg: Obj) -> FilePath {
    native_lib_dir(pkg)
}

/// `Lake.Package.sharedLibDir`.
pub fn shared_lib_dir(pkg: Obj) -> FilePath {
    native_lib_dir(pkg)
}

/// `Lake.Package.relLicenseFiles`: the configured license files, normalized.
pub fn rel_license_files(pkg: Obj) -> LArray<FilePath> {
    let files = LArray::<FilePath>::cast_ref(field(cfg(&pkg), 22));
    LArray::from_vec(files.iter().map(|f| normalize(f.clone())).collect())
}

/// `Lake.Package.licenseFiles`: the license files in the package directory.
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
pub fn rel_readme_file(pkg: Obj) -> FilePath {
    normalize(fp(field(cfg(&pkg), 23)))
}

/// `Lake.Package.readmeFile`: the readme in the package directory.
pub fn readme_file(pkg: Obj) -> FilePath {
    let dir = fp(field(&pkg, 4));
    join_relative_port(dir, rel_readme_file(pkg))
}

/// `Lake.Package.clean`: remove the build directory.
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
pub fn package_inst_beq() -> Obj {
    beq_pap().into_obj()
}

/// `Lake.Package.instHashable`: `hash pkg := hash pkg.keyName`.
pub fn package_inst_hashable() -> Obj {
    hash_pap().into_obj()
}

/// `Lake.Package.instQueryJson`: `⟨(toJson ·.keyName)⟩`.
pub fn package_inst_query_json() -> Obj {
    query_json_pap().into_obj()
}

/// `Lake.Package.instQueryText`: `⟨(·.prettyName)⟩`.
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
    let (test_driver, lint_driver) = (c.field(12).clone(), c.field(14).clone());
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
        // `targetDeclMap` and `scripts`: empty maps, the tree's `leaf`
        Obj::boxed(1),
        arr(),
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
pub fn inst_type_name_post_update_hook_decl() -> Obj {
    crate::util::insts::dotted("Lake.PostUpdateHookDecl").into_obj()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.Package.instBEq._lam_0`: `p1.wsIdx == p2.wsIdx`.
pub fn package_inst_beq_lam_0(p1: &Obj, p2: &Obj) -> u8 {
    let idx = |p: &Obj| Nat::cast_ref(p.ctor().expect("a Package").field(0)).clone();
    (idx(p1) == idx(p2)) as u8
}

/// `Lake.Package.instHashable._lam_0`: `hash pkg.keyName`.
pub fn package_inst_hashable_lam_0(p: &Obj) -> u64 {
    <lean_types::init::prelude::kinds::Name as lean_obj::HashEq>::lean_hash(
        p.ctor().expect("a Package").field(2),
    )
}

/// `Lake.Package.instQueryJson._lam_0`: `toJson pkg.keyName` (its string).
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
pub fn package_inst_query_text_lam_0(p: Obj) -> Obj {
    let n = Name::cast_ref(p.ctor().expect("a Package").field(1)).clone();
    slean_init::core_data::init::data::to_string::name::name_to_string(n, false).into_obj()
}

/// `Array.foldl` over `targetDecls[i:stop]` in `Package`'s derived `default` (Package.lean:
/// `targetDeclMap := targetDecls.foldl (fun m d => m.insert d.name (.mk d rfl)) {}`), specialized
/// (`Array.foldlMUnsafe.fold` at `instInhabitedPackage.default`): each declaration under its name
/// (`ConfigDecl.name`, its second field); an `NConfigDecl` is represented as its declaration.
pub fn target_decl_map_fold(decls: &Obj, i: usize, stop: usize, init: Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    let decls = lean_obj::LArray::<Obj>::cast_ref(decls);
    let mut map = init;
    for j in i..stop {
        let Some(d) = decls.get(j) else { break };
        let name = Name::from_obj(field(d, 1).clone());
        map = TreeMap::<Name, Obj>::from_obj(map)
            .insert(lean_containers::name::quick_cmp, name, d.clone())
            .into_obj();
    }
    map
}

/// `Std.DTreeMap.Internal.Impl.insert k v t` of the `DNameMap` in `Package`'s derived `default`
/// (Package.lean's `targetDeclMap`, specialized at `instInhabitedPackage.default`; Lake's compiled
/// wrapper of the specialization still calls it): `v` under the name `k` (`Name.quickCmp`).
pub fn target_decl_map_insert(k: Obj, v: Obj, t: Obj) -> Obj {
    use lean_containers::TreeMapExt as _;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    TreeMap::<Name, Obj>::from_obj(t)
        .insert(lean_containers::name::quick_cmp, Name::from_obj(k), v)
        .into_obj()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn path(s: &str) -> Obj {
        FilePath::mk(LString::new(s)).into_obj()
    }

    /// spec 031 FR85 step 2.1: a package's directories joined once per thread are the joins
    /// themselves (`joinRelative` of the normalized parts), the same again when asked again,
    /// distinct for distinct parts.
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
        assert_eq!(joined(&dir, &[&build]), "/w/pkg/.lake/build");
        assert_ne!(joined(&path("/w/other"), &[&build, &lib]), first);
        assert_eq!(joined(&dir, &[&path("/abs/build")]), "/abs/build");
    }
}
