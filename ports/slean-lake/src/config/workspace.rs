//! Port of Lake's `Lake.Config.Workspace` (`src/lake/Lake/Config/Workspace.lean`): the workspace's
//! root package and its directories. The rest (package and facet lookups, search paths, the
//! artifact cache settings, ...) is the original's. Lake code is not under a heartbeat budget.
//!
//! A `Workspace` holds its `packages` (field 4), the root package first (the structure's
//! invariant), as the compiled code reads it.

#![forbid(unsafe_code)]

use crate::config::defaults::default_lake_dir;
use crate::util::file_path::join_relative_port;
use crate::util::native_lib::{path_vars, program_path, search_path_string};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `ws.root`: `packages[0]`, which the workspace always has.
fn root_of(ws: &Obj) -> &Obj {
    LArray::<Obj>::cast_ref(field(ws, 4))
        .get(0)
        .expect("a workspace has its root package")
}

fn root_dir(ws: &Obj) -> FilePath {
    FilePath::cast_ref(field(root_of(ws), 4)).clone()
}

/// `Lake.Workspace.root`.
#[lean_obj::lean_export("Lake.Workspace.root", boxed)]
pub fn root(ws: &Obj) -> Obj {
    root_of(ws).clone()
}

/// `Lake.Workspace.dir`: the root package's directory.
#[lean_obj::lean_export("Lake.Workspace.dir", boxed)]
pub fn dir(ws: &Obj) -> FilePath {
    root_dir(ws)
}

/// Where the workspace's packages keep their files, its own first (spec 031 FR135).
pub fn layouts(ws: &Obj) -> slean_base::layout::Workspace {
    slean_base::layout::Workspace {
        dir: dir(ws).to_string().as_str().into(),
        packages: packages(ws)
            .iter()
            .map(crate::config::package::layout)
            .collect(),
    }
}

/// `Lake.Workspace.lakeDir`: `root.dir / defaultLakeDir` (`.lake`).
#[lean_obj::lean_export("Lake.Workspace.lakeDir", boxed)]
pub fn lake_dir(ws: &Obj) -> FilePath {
    join_relative_port(root_dir(ws), default_lake_dir())
}

/// `Lake.Workspace.manifestFile`: the root package's manifest file.
#[lean_obj::lean_export("Lake.Workspace.manifestFile", boxed)]
pub fn manifest_file(ws: &Obj) -> FilePath {
    let rel = FilePath::cast_ref(field(root_of(ws), 9)).clone();
    join_relative_port(root_dir(ws), rel)
}

/// `Lake.Workspace.pkgsDir`: the root package's packages directory.
#[lean_obj::lean_export("Lake.Workspace.pkgsDir", boxed)]
pub fn pkgs_dir(ws: &Obj) -> FilePath {
    let cfg = field(root_of(ws), 6);
    let rel = FilePath::cast_ref(field(cfg, 0)).clone();
    join_relative_port(root_dir(ws), crate::config::module::normalize(rel))
}

// ----- The workspace's settings, search paths and environment.
//
// A `Workspace` is its `Workspace.Raw` (its well-formedness proof is erased): `lakeEnv` (0),
// `lakeConfig` (1: a `LoadedLakeConfig`, whose fields 1 and 2 are the default cache service and
// upload service), `lakeCache` (2), `lakeArgs?` (3), `packages` (4), `packageMap` (5) and
// `facetConfigs` (6). The root package's `PackageConfig` holds its `WorkspaceConfig` first.

use lean_types::containers::{BoxedApi, ListApi, OptionApi, ProdApi};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::util::lean_options::LeanOptions;
use lean_types::{Boxed, List, Option as LOption, Prod};

/// `ws.packages`: the workspace's packages.
pub fn packages(ws: &Obj) -> &LArray<Obj> {
    LArray::cast_ref(field(ws, 4))
}

fn lake_env(ws: &Obj) -> &Obj {
    field(ws, 0)
}

/// `Lake.computeLakeCache pkg lakeEnv`: the environment's cache (its system cache for a
/// bootstrapped package), else `<lakeDir>/cache`.
#[lean_obj::lean_export("Lake.computeLakeCache", boxed)]
pub fn compute_lake_cache(pkg: Obj, env: &Obj) -> Obj {
    let i = if crate::config::package::bootstrap(&pkg) {
        9
    } else {
        8
    };
    match LOption::<Obj>::cast_ref(field(env, i)).get() {
        Some(c) => c.clone(),
        None => {
            let dir = crate::config::package::lake_dir(pkg);
            crate::util::file_path::join_relative_port(dir, FilePath::mk(LString::new("cache")))
                .into_obj()
        }
    }
}

/// `Lake.Workspace.bootstrap`: the root package's.
#[lean_obj::lean_export("_private.Lake.Config.Workspace.0.Lake.Workspace.bootstrap", boxed)]
pub fn bootstrap(ws: &Obj) -> bool {
    crate::config::package::bootstrap(root_of(ws))
}

/// `Lake.Workspace.config`: the root package's `WorkspaceConfig`.
#[lean_obj::lean_export("Lake.Workspace.config", boxed)]
pub fn config(ws: &Obj) -> Obj {
    field(field(root_of(ws), 6), 0).clone()
}

/// `Lake.Workspace.relLakeDir`: `.lake`.
#[lean_obj::lean_export("Lake.Workspace.relLakeDir", boxed)]
pub fn rel_lake_dir(_ws: &Obj) -> FilePath {
    default_lake_dir()
}

/// `Lake.Workspace.relLakeDir._redArg`: `.lake`, whatever the workspace.
#[lean_obj::lean_export("Lake.Workspace.relLakeDir._redArg", world, boxed)]
pub fn rel_lake_dir_red_arg() -> FilePath {
    default_lake_dir()
}

fn or_root(ws: &Obj, env_field: usize, pkg_field: usize) -> LOption<Boxed<bool>> {
    let own = LOption::<Boxed<bool>>::cast_ref(field(lake_env(ws), env_field));
    if own.get().is_some() {
        own.clone()
    } else {
        LOption::cast_ref(field(field(root_of(ws), 6), pkg_field)).clone()
    }
}

/// `Lake.Workspace.enableArtifactCache?`: the environment's setting, else the root package's.
#[lean_obj::lean_export("Lake.Workspace.enableArtifactCache?", boxed)]
pub fn enable_artifact_cache_q(ws: &Obj) -> LOption<Boxed<bool>> {
    or_root(ws, 6, 24)
}

/// `Lake.Workspace.enableArtifactCache`.
#[lean_obj::lean_export("Lake.Workspace.enableArtifactCache", boxed)]
pub fn enable_artifact_cache(ws: &Obj) -> bool {
    enable_artifact_cache_q(ws).get().is_some_and(|b| b.get())
}

/// `Lake.Workspace.isRootArtifactCacheWritable`.
#[lean_obj::lean_export("Lake.Workspace.isRootArtifactCacheWritable", boxed)]
pub fn is_root_artifact_cache_writable(ws: &Obj) -> bool {
    enable_artifact_cache(ws)
}

/// `Lake.Workspace.isRootArtifactCacheEnabled`.
#[lean_obj::lean_export("Lake.Workspace.isRootArtifactCacheEnabled", boxed)]
pub fn is_root_artifact_cache_enabled(ws: &Obj) -> bool {
    enable_artifact_cache(ws)
}

/// `Lake.Workspace.restoreAllArtifacts?`: the environment's setting, else the root package's.
#[lean_obj::lean_export("Lake.Workspace.restoreAllArtifacts?", boxed)]
pub fn restore_all_artifacts_q(ws: &Obj) -> LOption<Boxed<bool>> {
    or_root(ws, 7, 25)
}

/// `Lake.Workspace.cacheToolchain`: the environment's toolchain.
#[lean_obj::lean_export("Lake.Workspace.cacheToolchain", boxed)]
pub fn cache_toolchain(ws: &Obj) -> Obj {
    field(lake_env(ws), 19).clone()
}

/// The [`cache_toolchain`] that this Lake asks a cache service for, and files under. What a release of slean's makes is filed with what its Lean makes, since any of
/// them can take it (spec 031 FR132, FR145).
pub(crate) fn own_cache_toolchain(ws: &Obj) -> Obj {
    let named = cache_toolchain(ws);
    let its = slean_base::releases::as_its_lean(LString::cast_ref(&named).as_str());
    LString::new(&its).into_obj()
}

/// `Lake.Workspace.defaultCacheService`.
#[lean_obj::lean_export("Lake.Workspace.defaultCacheService", boxed)]
pub fn default_cache_service(ws: &Obj) -> Obj {
    field(field(ws, 1), 1).clone()
}

/// `Lake.Workspace.defaultCacheUploadService?`.
#[lean_obj::lean_export("Lake.Workspace.defaultCacheUploadService?", boxed)]
pub fn default_cache_upload_service_q(ws: &Obj) -> LOption<Obj> {
    LOption::cast_ref(field(field(ws, 1), 2)).clone()
}

/// `Lake.Workspace.relPkgsDir`: the root package's.
#[lean_obj::lean_export("Lake.Workspace.relPkgsDir", boxed)]
pub fn rel_pkgs_dir(ws: &Obj) -> FilePath {
    crate::config::package::rel_pkgs_dir(root_of(ws).clone())
}

/// `Lake.Workspace.leanArgs`: the root package's additional Lean arguments.
#[lean_obj::lean_export("Lake.Workspace.leanArgs", boxed)]
pub fn lean_args(ws: &Obj) -> LArray<LString> {
    crate::config::package::more_lean_args(root_of(ws))
}

/// `Lake.Workspace.leanOptions`: the root package's.
#[lean_obj::lean_export("Lake.Workspace.leanOptions", boxed)]
pub fn lean_options(ws: &Obj) -> LeanOptions {
    crate::config::package::lean_options(root_of(ws))
}

/// `Lake.Workspace.serverOptions`: the root package's server options.
#[lean_obj::lean_export("Lake.Workspace.serverOptions", boxed)]
pub fn server_options(ws: &Obj) -> LeanOptions {
    crate::config::package::more_server_options(root_of(ws))
}

/// `Lake.Workspace.packageOverridesFile`: `package-overrides.json` in the Lake directory.
#[lean_obj::lean_export("Lake.Workspace.packageOverridesFile", boxed)]
pub fn package_overrides_file(ws: &Obj) -> FilePath {
    let dir = lake_dir(ws);
    crate::util::file_path::join_relative_port(
        dir,
        FilePath::mk(LString::new("package-overrides.json")),
    )
}

/// `Lake.Workspace.findPackageByName? name`: the first package of that base name.
#[lean_obj::lean_export("Lake.Workspace.findPackageByName?")]
pub fn find_package_by_name_q(name: Name, ws: Obj) -> LOption<Obj> {
    let found = packages(&ws)
        .iter()
        .find(|p| lean_types::externs::init::prelude::name_beq(Name::cast_ref(field(p, 1)), &name))
        .cloned();
    LOption::from_option(found)
}

/// The packages' directories, each package's prepended (so the last package comes first).
fn fold_prepend(packages: &LArray<Obj>, dir: impl Fn(Obj) -> FilePath) -> List<FilePath> {
    let mut v: Vec<FilePath> = packages.iter().map(|p| dir(p.clone())).collect();
    v.reverse();
    List::from_vec(v)
}

/// `Lake.Workspace.binPath`.
#[lean_obj::lean_export("Lake.Workspace.binPath", boxed)]
pub fn bin_path(ws: &Obj) -> List<FilePath> {
    fold_prepend(packages(ws), crate::config::package::bin_dir)
}

/// `Lake.Workspace.leanPath`.
#[lean_obj::lean_export("Lake.Workspace.leanPath", boxed)]
pub fn lean_path(ws: &Obj) -> List<FilePath> {
    lean_path_of(packages(ws))
}

/// [`lean_path`] of a workspace with these packages.
pub(crate) fn lean_path_of(packages: &LArray<Obj>) -> List<FilePath> {
    fold_prepend(packages, crate::config::package::lean_lib_dir)
}

/// `Lake.Workspace.sharedLibPath`: each package's shared library directory, in order.
#[lean_obj::lean_export("Lake.Workspace.sharedLibPath", boxed)]
pub fn shared_lib_path(ws: &Obj) -> List<FilePath> {
    List::from_vec(
        packages(ws)
            .iter()
            .map(|p| crate::config::package::shared_lib_dir(p.clone()))
            .collect(),
    )
}

/// `Lake.Workspace.leanSrcPath`: each library's source directory, the packages in reverse.
#[lean_obj::lean_export("Lake.Workspace.leanSrcPath", boxed)]
pub fn lean_src_path(ws: &Obj) -> List<FilePath> {
    let mut dirs: Vec<FilePath> = Vec::new();
    for pkg in packages(ws).iter() {
        // `targetDecls.foldr (init := dirs)`: this package's libraries, in order, before the
        // directories of the packages folded so far.
        let src = crate::config::package::src_dir(pkg.clone());
        let mut mine: Vec<FilePath> = Vec::new();
        for decl in LArray::<Obj>::cast_ref(field(pkg, 15)).iter() {
            if let Some(cfg) = crate::config::config_decl::config_decl_lean_lib_config_q(decl).get()
            {
                let sub = FilePath::cast_ref(field(cfg, 1)).clone();
                mine.push(crate::util::file_path::join_relative_port(src.clone(), sub));
            }
        }
        mine.extend(dirs);
        dirs = mine;
    }
    List::from_vec(dirs)
}

fn append(a: List<FilePath>, b: List<FilePath>) -> List<FilePath> {
    List::from_vec_onto(a.iter().cloned().collect(), b)
}

/// `Lake.Workspace.augmentedPath`: the packages' binary directories, on Windows those of their shared libraries, then the
/// environment's.
#[lean_obj::lean_export("Lake.Workspace.augmentedPath", boxed)]
pub fn augmented_path(ws: &Obj) -> List<FilePath> {
    let env = crate::config::env::env_path(lake_env(ws));
    program_path(bin_path(ws), || shared_lib_path(ws), env)
}

/// `Lake.Workspace.augmentedLeanPath`.
#[lean_obj::lean_export("Lake.Workspace.augmentedLeanPath", boxed)]
pub fn augmented_lean_path(ws: &Obj) -> List<FilePath> {
    append(lean_path(ws), crate::config::env::lean_path(lake_env(ws)))
}

/// `Lake.Workspace.augmentedLeanSrcPath`.
#[lean_obj::lean_export("Lake.Workspace.augmentedLeanSrcPath", boxed)]
pub fn augmented_lean_src_path(ws: &Obj) -> List<FilePath> {
    append(
        lean_src_path(ws),
        crate::config::env::lean_src_path(lake_env(ws)),
    )
}

fn augmented_shared(ws: &Obj) -> List<FilePath> {
    let env = lake_env(ws);
    let lean = crate::config::install_path::lean_install_shared_lib_path(field(env, 1));
    let init = List::<FilePath>::cast_ref(field(env, 17)).clone();
    append(append(lean, shared_lib_path(ws)), init)
}

/// `Lake.Workspace.augmentedSharedLibPath`: Lean's, the packages', then the initial one.
#[lean_obj::lean_export("Lake.Workspace.augmentedSharedLibPath")]
pub fn augmented_shared_lib_path(ws: Obj) -> List<FilePath> {
    augmented_shared(&ws)
}

/// `Lake.Workspace.augmentedEnvVars`: the variables `lake env` sets for the workspace.
#[lean_obj::lean_export("Lake.Workspace.augmentedEnvVars")]
pub fn augmented_env_vars(ws: Obj) -> LArray<Prod<LString, LOption<LString>>> {
    let env = lake_env(&ws).clone();
    let mut v: Vec<Prod<LString, LOption<LString>>> = crate::config::env::base_vars(env.clone())
        .iter()
        .cloned()
        .collect();
    let some = |s: String| LOption::some(LString::new(&s));
    let var = |k: &str, val: LOption<LString>| Prod::new(LString::new(k), val);
    let flag = |o: LOption<Boxed<bool>>| match o.get() {
        Some(b) => if b.get() { "true" } else { "false" }.to_string(),
        None => String::new(),
    };
    let cache = FilePath::cast_ref(field(&ws, 2))
        .to_string()
        .as_str()
        .to_string();
    v.push(var("LAKE_CACHE_DIR", some(cache)));
    v.push(var(
        "LAKE_ARTIFACT_CACHE",
        some(flag(enable_artifact_cache_q(&ws))),
    ));
    v.push(var(
        "LAKE_RESTORE_ARTIFACTS",
        some(flag(restore_all_artifacts_q(&ws))),
    ));
    v.push(var(
        "LEAN_PATH",
        some(search_path_string(&augmented_lean_path(&ws))),
    ));
    v.push(var(
        "LEAN_SRC_PATH",
        some(search_path_string(&augmented_lean_src_path(&ws))),
    ));
    let githash = if bootstrap(&ws) {
        LOption::none()
    } else {
        LOption::some(crate::config::env::lean_githash(&env))
    };
    v.push(var("LEAN_GITHASH", githash));
    let paths = path_vars(&augmented_path(&ws), &augmented_shared(&ws));
    v.extend(paths.into_iter().map(|(k, dirs)| var(&k, some(dirs))));
    LArray::from_vec(v)
}

/// `Lake.Workspace.clean`: clean every package.
#[lean_obj::lean_export("Lake.Workspace.clean", io, boxed)]
pub fn clean(ws: &Obj) -> Result<(), IoError> {
    for p in packages(ws).iter() {
        crate::config::package::clean(p.clone())?;
    }
    Ok(())
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn unsafe_get_pap() -> lean_obj::closure::Closure = "l___private_Lake_Config_Workspace_0__Lake_OpaqueWorkspace_unsafeGet___boxed" / 1;
    pap fn unsafe_mk_pap() -> lean_obj::closure::Closure = "l___private_Lake_Config_Workspace_0__Lake_OpaqueWorkspace_unsafeMk___boxed" / 1;
}

/// `Lake.OpaqueWorkspace.instCoeGet`: `⟨unsafeGet⟩`.
#[lean_obj::lean_export("Lake.OpaqueWorkspace.instCoeGet", module = "Lake.Config.Workspace")]
pub fn opaque_workspace_inst_coe_get() -> Obj {
    unsafe_get_pap().into_obj()
}

/// `Lake.OpaqueWorkspace.instCoeMk`: `⟨unsafeMk⟩`.
#[lean_obj::lean_export("Lake.OpaqueWorkspace.instCoeMk", module = "Lake.Config.Workspace")]
pub fn opaque_workspace_inst_coe_mk() -> Obj {
    unsafe_mk_pap().into_obj()
}
