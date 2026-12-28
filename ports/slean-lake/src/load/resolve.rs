//! Port of Lake's `Lake.Load.Resolve` (`src/lake/Lake/Load/Resolve.lean`): resolving a
//! workspace's dependencies, from its manifest (`Workspace.materializeDeps`) or by updating them
//! (`Workspace.updateAndMaterialize`, with the toolchain update and the new manifest). The
//! materialization of each package (`PackageEntry.materialize`, `Dependency.materialize`), the
//! loading of its configuration (`resolveConfigFile`, `loadConfigFile`, `mkPackage`) and
//! manifest I/O are the originals', called through their C symbols. Lake code is not under a
//! heartbeat budget.
//!
//! Layouts (`cargo xtask abi-gen --stats`). A `Workspace` is its `Workspace.Raw`: `lakeEnv`,
//! `lakeConfig`, `lakeCache`, `lakeArgs?`, `packages`, `packageMap`, `facetConfigs` (0–6). A
//! `Package` holds `wsIdx` (0), `baseName` (1), `keyName` (2), `dir` (4), `relDir` (5), `config`
//! (6), `relConfigFile` (8), `relManifestFile` (9), `depConfigs` (12), `depIdxs` (13), `depPkgs`
//! (14) and `postUpdateHooks` (20) among its 24 fields. A `Dependency`: `name`, `scope`,
//! `version`, `src?`, `opts`; its `src?`, a `DependencySrc`: 0 `path dir` (+ `copy`), 1 `git url
//! rev? subDir?`. A `MaterializedDep`: `pkgDir`, `relPkgDir`, `remoteUrl`, `manifest?` (an
//! `Except IO.Error Manifest`), `manifestEntry`. A `PackageEntry`: `name`, `scope`,
//! `configFile`, `manifestFile?`, `src` and the `inherited` byte; its `src`: 0 `path dir` (+
//! `copy`), 1 `git url rev inputRev? subDir?`. A `Manifest`: `name`, `lakeDir`, `packagesDir?`,
//! `packages` and the `fixedToolchain` byte. A `LoadConfig`: 16 objects and the `reconfigure`,
//! `updateDeps`, `updateToolchain` bytes. An `Env` holds `elan?` (2). A `LakefileConfig` holds
//! `facetDecls` (2), each a `NamedConfigDecl`: `name`, `config`. A `ToolchainVer` stores its
//! computed `toString` first. `Lake.Context` and `PostUpdateHook` are single-field structures
//! (their field), `MonadLog BaseIO` is its `logEntry` closure, and `Opaque` values are the value.
//!
//! `LoggerIO α` (`MonadLogT BaseIO (EIO Unit)`) is compiled as a function of the logger
//! returning an `EST.Out` whose error is `()`: here `Result<_, ()>`, the error already logged.
//! A `LogIO` computation lifted into it (`ELogT.replayLog`) runs with an empty log, whose
//! entries are then replayed to the logger.

#![forbid(unsafe_code)]

use super::moves_on::{Next, still_named};
use crate::config::module::join;
use crate::util::{proc, version};
use std::path::Path;

/// Lake's `/` on paths (`Lake.joinRelative`, the scoped `Div FilePath` instance every Lake
/// module sees): either side `.` gives the other, else `FilePath.join`.
pub(crate) fn join_rel(a: &str, b: &str) -> String {
    if b == "." {
        a.to_string()
    } else if a == "." {
        b.to_string()
    } else {
        join(a, b)
    }
}
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::{ListApi, OptionApi, ProdApi};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io::{SpawnArgs, SpawnArgsApi, StdioConfig, StdioConfigApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorView};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::options::Options;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::names;
use lean_types::{List, Option as LOption, Prod};
use slean_init::system::init::system::io_error;

lean_obj::import! {
    /// `Lake.Manifest.load`
    fn manifest_load(file: FilePath) -> Result<Obj, IoError> = "l_Lake_Manifest_load";
    /// `Lake.Manifest.tryLoadEntries`
    fn manifest_try_load_entries(file: FilePath) -> Result<Obj, IoError> = "l_Lake_Manifest_tryLoadEntries";
    /// `Lake.Manifest.save`
    fn manifest_save(m: Obj, file: &FilePath) -> Result<Obj, IoError> = "l_Lake_Manifest_save";
    /// `Lake.PackageEntry.materialize` (LoggerIO)
    fn entry_materialize(entry: Obj, lake_env: &Obj, ws_dir: FilePath, rel_pkgs_dir: FilePath, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_PackageEntry_materialize";
    /// `Lake.Dependency.materialize` (LoggerIO)
    fn dep_materialize(dep: Obj, inherited: u8, lake_env: Obj, ws_dir: FilePath, rel_pkgs_dir: FilePath, rel_parent_dir: FilePath, logger: &Obj) -> Result<Obj, Obj> = "l_Lake_Dependency_materialize";
    /// `Lake.resolveConfigFile` (LogIO)
    fn resolve_config_file(name: LString, cfg: Obj, log: Obj) -> Obj = "l_Lake_resolveConfigFile";
    /// `Lake.loadConfigFile` (LogIO)
    fn load_config_file(cfg: Obj, h: Obj, log: Obj) -> Obj = "l_Lake_loadConfigFile";
    /// `Lake.mkPackage`
    fn mk_package(load_cfg: &Obj, file_cfg: Obj, ws_idx: Obj) -> Obj = "l_Lake_mkPackage";
    /// `Lake.Workspace.addPackage'`
    fn ws_add_package(pkg: Obj, ws: Obj, h1: Obj, h2: Obj) -> Obj = "l_Lake_Workspace_addPackage_x27";
    /// `Lake.Workspace.addFacetConfig`
    fn ws_add_facet_config(name: Obj, cfg: Obj, ws: Obj) -> Obj = "l_Lake_Workspace_addFacetConfig";
    /// `Lake.Workspace.relPkgsDir`
    fn ws_rel_pkgs_dir(ws: &Obj) -> FilePath = "l_Lake_Workspace_relPkgsDir";
    /// `Lake.Workspace.pkgsDir`
    fn ws_pkgs_dir(ws: &Obj) -> FilePath = "l_Lake_Workspace_pkgsDir";
    /// `Lake.Workspace.manifestFile`
    fn ws_manifest_file(ws: &Obj) -> FilePath = "l_Lake_Workspace_manifestFile";
    /// `Lake.Workspace.packageOverridesFile`
    fn ws_package_overrides_file(ws: &Obj) -> FilePath = "l_Lake_Workspace_packageOverridesFile";
    /// `Lake.Workspace.relLakeDir`
    fn ws_rel_lake_dir(ws: &Obj) -> FilePath = "l_Lake_Workspace_relLakeDir";
    /// `Lake.Package.fixedToolchain`
    fn pkg_fixed_toolchain(pkg: &Obj) -> u8 = "l_Lake_Package_fixedToolchain";
    /// `Lake.Env.noToolchainVars`
    fn env_no_toolchain_vars(env: Obj) -> Obj = "l_Lake_Env_noToolchainVars";
    /// `Lake.ToolchainVer.decLe`
    fn toolchain_dec_le(a: &Obj, b: &Obj) -> u8 = "l_Lake_ToolchainVer_decLe";
    /// `Lake.ToolchainVer.decLt`
    fn toolchain_dec_lt(a: &Obj, b: &Obj) -> u8 = "l_Lake_ToolchainVer_decLt";
    /// `Lake.instDecidableEqToolchainVer`
    fn toolchain_dec_eq(a: Obj, b: Obj) -> u8 = "l_Lake_instDecidableEqToolchainVer";
    /// `Lake.mkRelPathString`
    fn mk_rel_path_string(p: FilePath) -> LString = "l_Lake_mkRelPathString";
    /// `Lake.createParentDirs`
    fn create_parent_dirs(p: FilePath) -> Result<Obj, IoError> = "l_Lake_createParentDirs";
    /// `System.FilePath.normalize`
    fn normalize(p: FilePath) -> FilePath = "l_System_FilePath_normalize";
    /// `System.FilePath.pathExists`
    fn path_exists(p: &FilePath) -> u8 = "l_System_FilePath_pathExists";
    /// `Lean.Name.beq`
    fn name_beq(a: &Name, b: &Name) -> u8 = "lean_name_eq";
    /// `Lean.NameMap.insert`
    fn name_map_insert(e: Obj, m: Obj, k: Name, v: Obj) -> Obj = "l_Lean_NameMap_insert";
    /// `Lean.NameMap.find?`
    fn name_map_find(e: Obj, m: &Obj, k: &Name) -> Obj = "l_Lean_NameMap_find_x3f";
    /// `Lean.NameMap.contains`
    fn name_map_contains(e: Obj, m: &Obj, k: &Name) -> u8 = "l_Lean_NameMap_contains";
    /// `Lean.mkNameMap`
    fn mk_name_map(e: Obj) -> Obj = "l_Lean_mkNameMap";
    /// `Lake.DNameMap.empty`
    fn dname_map_empty(e: Obj) -> Obj = "l_Lake_DNameMap_empty";
    /// `Std.TreeMap.isEmpty`
    fn tree_map_is_empty(e1: Obj, e2: Obj, cmp: &Obj, m: &Obj) -> u8 = "l_Std_TreeMap_isEmpty";
    /// `Std.TreeMap.toList`
    fn tree_map_to_list(e1: Obj, e2: Obj, cmp: &Obj, m: Obj) -> Obj = "l_Std_TreeMap_toList";
    /// `Lean.NameSet.insert`
    fn name_set_insert(s: Obj, k: Name) -> Obj = "l_Lean_NameSet_insert";
    /// `Lean.NameSet.contains`
    fn name_set_contains(s: &Obj, k: &Name) -> u8 = "l_Lean_NameSet_contains";
    /// `Std.TreeSet.isEmpty`
    fn tree_set_is_empty(e: Obj, cmp: &Obj, s: &Obj) -> u8 = "l_Std_TreeSet_isEmpty";
    /// `Std.TreeSet.toList`
    fn tree_set_to_list(e: Obj, cmp: &Obj, s: Obj) -> Obj = "l_Std_TreeSet_toList";
}

// ----- Object access

pub(crate) fn ctor(o: &Obj) -> lean_obj::Ctor<'_> {
    o.ctor().expect("a constructor object")
}

pub(crate) fn field(o: &Obj, i: usize) -> &Obj {
    ctor(o).field(i)
}

fn byte(o: &Obj, i: usize) -> bool {
    ctor(o).u8(i) != 0
}

pub(crate) fn str_of(o: &Obj) -> &str {
    LString::cast_ref(o).as_str()
}

pub(crate) fn path_str(o: &Obj) -> String {
    FilePath::cast_ref(o).to_string().as_str().to_string()
}

pub(crate) fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

pub(crate) fn opt(o: &Obj) -> Option<&Obj> {
    LOption::<Obj>::cast_ref(o).get()
}

pub(crate) fn some(v: Obj) -> Obj {
    LOption::<Obj>::some(v).into_obj()
}

pub(crate) fn none() -> Obj {
    LOption::<Obj>::none().into_obj()
}

pub(crate) fn array(o: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(o)
}

/// `{o with field i := v}`: a copy of a constructor object with field `i` replaced (in place
/// when exclusive).
pub(crate) fn with_field(o: &Obj, i: usize, v: Obj) -> Obj {
    let mut o = o.clone();
    o.make_mut().expect("a constructor object").set(i, v);
    o
}

/// `{o with byte i := v}`.
fn with_byte(o: &Obj, i: usize, v: bool) -> Obj {
    let mut o = o.clone();
    o.make_mut()
        .expect("a constructor object")
        .set_u8(i, v as u8);
    o
}

pub(crate) fn erased() -> Obj {
    Obj::boxed(0)
}

// Names and name maps.

fn name(o: &Obj) -> &Name {
    Name::cast_ref(o)
}

pub(crate) fn name_eq(a: &Obj, b: &Obj) -> bool {
    name_beq(name(a), name(b)) != 0
}

pub(crate) fn map_insert(m: Obj, k: &Obj, v: Obj) -> Obj {
    name_map_insert(erased(), m, name(k).clone(), v)
}

pub(crate) fn map_find(m: &Obj, k: &Obj) -> Option<Obj> {
    let r = name_map_find(erased(), m, name(k));
    opt(&r).cloned()
}

fn map_contains(m: &Obj, k: &Obj) -> bool {
    name_map_contains(erased(), m, name(k)) != 0
}

pub(crate) fn map_is_empty(m: &Obj) -> bool {
    tree_map_is_empty(erased(), erased(), &erased(), m) != 0
}

fn set_is_empty(s: &Obj) -> bool {
    tree_set_is_empty(erased(), &erased(), s) != 0
}

fn set_contains(s: &Obj, k: &Obj) -> bool {
    name_set_contains(s, name(k)) != 0
}

/// The elements of a list, in order.
fn list_items(l: Obj) -> Vec<Obj> {
    let mut out = vec![];
    let mut cur = l;
    while let Some(c) = cur.ctor() {
        if c.tag() != 1 {
            break;
        }
        out.push(c.field(0).clone());
        let next = c.field(1).clone();
        cur = next;
    }
    out
}

// Workspaces and packages.

pub(crate) fn ws_packages(ws: &Obj) -> &LArray<Obj> {
    array(field(ws, 4))
}

pub(crate) fn ws_size(ws: &Obj) -> usize {
    ws_packages(ws).len()
}

pub(crate) fn ws_root(ws: &Obj) -> Obj {
    ws_packages(ws)
        .get(0)
        .expect("a workspace has its root")
        .clone()
}

pub(crate) fn ws_lake_env(ws: &Obj) -> &Obj {
    field(ws, 0)
}

/// `ws.dir`: the root package's directory.
pub(crate) fn ws_dir(ws: &Obj) -> FilePath {
    FilePath::cast_ref(field(&ws_root(ws), 4)).clone()
}

pub(crate) fn pkg_base_name(p: &Obj) -> &Obj {
    field(p, 1)
}

pub(crate) fn pkg_pretty_name(p: &Obj) -> String {
    names::unquoted(name(pkg_base_name(p)))
}

fn pkg_is_root(p: &Obj) -> bool {
    Nat::cast_ref(field(p, 0)).to_u64() == Some(0)
}

pub(crate) fn pkg_dep_configs(p: &Obj) -> &LArray<Obj> {
    array(field(p, 12))
}

// Materialized dependencies.

fn mat_entry(d: &Obj) -> &Obj {
    field(d, 4)
}

fn mat_name(d: &Obj) -> &Obj {
    field(mat_entry(d), 0)
}

fn mat_pretty_name(d: &Obj) -> String {
    names::unquoted(name(mat_name(d)))
}

fn mat_rel_pkg_dir(d: &Obj) -> &Obj {
    field(d, 1)
}

/// `relManifestFile`: the entry's `manifestFile?`, else `lake-manifest.json`.
fn mat_rel_manifest_file(d: &Obj) -> Obj {
    match opt(field(mat_entry(d), 3)) {
        Some(p) => p.clone(),
        None => path("lake-manifest.json").into_obj(),
    }
}

fn mat_manifest_file(d: &Obj) -> FilePath {
    path(&join_rel(
        &path_str(field(d, 0)),
        &path_str(&mat_rel_manifest_file(d)),
    ))
}

/// `fixedToolchain`: the loaded manifest's, else `false`.
fn mat_fixed_toolchain(d: &Obj) -> bool {
    let m = field(d, 3);
    let c = ctor(m);
    // `Except`: 0 `error`, 1 `ok`.
    c.tag() == 1 && byte(c.field(0), 0)
}

// ----- LoggerIO

/// The logger of a running `LoggerIO` port; failures are `Err(())`, the error already logged.
pub(crate) struct Logger<'a>(pub(crate) &'a Obj);

pub(crate) type Lio<T> = Result<T, ()>;

const TRACE: u8 = 0;
const INFO: u8 = 1;
const WARNING: u8 = 2;
const ERROR: u8 = 3;

impl Logger<'_> {
    pub(crate) fn entry(&self, entry: Obj) {
        // `logEntry e : BaseIO PUnit`, applied to the world.
        let f = Closure::from_obj(self.0.clone());
        let _ = f.into_apply2(entry, Obj::boxed(0));
    }

    pub(crate) fn log(&self, level: u8, msg: &str) {
        let entry = Obj::new_ctor(0, [LString::new(msg).into_obj()], 1)
            .u8(0, level)
            .finish();
        self.entry(entry);
    }

    pub(crate) fn verbose(&self, msg: &str) {
        self.log(TRACE, msg);
    }

    pub(crate) fn info(&self, msg: &str) {
        self.log(INFO, msg);
    }

    pub(crate) fn warning(&self, msg: &str) {
        self.log(WARNING, msg);
    }

    /// `error msg`: `logError msg *> failure`.
    pub(crate) fn error<T>(&self, msg: &str) -> Lio<T> {
        self.log(ERROR, msg);
        Err(())
    }

    /// An `IO` action lifted (`MonadError.runIO`): its error is `error (toString e)`.
    pub(crate) fn io<T>(&self, r: Result<T, IoError>) -> Lio<T> {
        match r {
            Ok(v) => Ok(v),
            Err(e) => {
                let msg = io_error::to_string(e);
                self.error(msg.as_str())
            }
        }
    }

    /// A `LoggerIO` result of a compiled call.
    pub(crate) fn ret<T>(&self, r: Result<T, Obj>) -> Lio<T> {
        r.map_err(|_| ())
    }

    /// A `LogIO` result (`EResult`: 0 `ok a log`, 1 `error pos log`) lifted (`ELogT.replayLog`):
    /// its log's entries are replayed, then its value or the failure.
    pub(crate) fn replay(&self, r: Obj) -> Lio<Obj> {
        let c = ctor(&r);
        for e in array(c.field(1)).iter() {
            self.entry(e.clone());
        }
        if c.tag() == 0 {
            Ok(c.field(0).clone())
        } else {
            Err(())
        }
    }
}

// ----- Dependency resolution

/// `Lake.mkDepLoadConfig ws dep lakeOpts leanOpts reconfigure`.
fn mk_dep_load_config(
    ws: &Obj,
    dep: &Obj,
    lake_opts: Obj,
    lean_opts: Obj,
    reconfigure: bool,
) -> Obj {
    let pkg_dir = field(dep, 0).clone();
    let rel_config_file = field(mat_entry(dep), 2).clone();
    let config_file = path(&join_rel(&path_str(&pkg_dir), &path_str(&rel_config_file))).into_obj();
    let fields = [
        ws_lake_env(ws).clone(),
        none(),
        ws_dir(ws).into_obj(),
        Nat::from_u64(ws_size(ws) as u64).into_obj(),
        mat_name(dep).clone(),
        mat_rel_pkg_dir(dep).clone(),
        pkg_dir,
        rel_config_file,
        config_file,
        none(),
        mat_rel_manifest_file(dep),
        LArray::<Obj>::new().into_obj(),
        lake_opts,
        lean_opts,
        LString::new(str_of(field(mat_entry(dep), 1))).into_obj(),
        field(dep, 2).clone(),
    ];
    Obj::new_ctor(0, fields, 3)
        .u8(0, reconfigure as u8)
        .u8(1, 0)
        .u8(2, 1)
        .finish()
}

/// `Lake.Workspace.addFacetDecls decls ws`.
pub(crate) fn add_facet_decls(decls: &LArray<Obj>, ws: Obj) -> Obj {
    let mut ws = ws;
    for d in decls.iter() {
        ws = ws_add_facet_config(field(d, 0).clone(), field(d, 1).clone(), ws);
    }
    ws
}

/// `Lake.Workspace.addDepPackage' ws dep lakeOpts leanOpts reconfigure`, a `LogIO` computation
/// lifted into `LoggerIO`.
fn add_dep_package(
    lg: &Logger,
    ws: Obj,
    dep: &Obj,
    lake_opts: Obj,
    lean_opts: Obj,
    reconfigure: bool,
) -> Lio<Obj> {
    let r = add_dep_package_log(
        ws,
        dep,
        lake_opts,
        lean_opts,
        reconfigure,
        LArray::<Obj>::new().into_obj(),
    );
    lg.replay(r)
}

/// `Lake.Workspace.addDepPackage' ws dep lakeOpts leanOpts reconfigure` as the `LogIO` computation
/// (its `EResult` on the given log).
pub(crate) fn add_dep_package_log(
    ws: Obj,
    dep: &Obj,
    lake_opts: Obj,
    lean_opts: Obj,
    reconfigure: bool,
    log: Obj,
) -> Obj {
    let ws_idx = ws_size(&ws);
    let load_cfg = mk_dep_load_config(&ws, dep, lake_opts, lean_opts, reconfigure);
    let r = (|| {
        let (load_cfg, log) = crate::util::elog::parts(resolve_config_file(
            LString::new(&mat_pretty_name(dep)),
            load_cfg,
            log,
        ))?;
        let (file_cfg, log) =
            crate::util::elog::parts(load_config_file(load_cfg.clone(), erased(), log))?;
        let facet_decls = field(&file_cfg, 2).clone();
        let pkg = mk_package(&load_cfg, file_cfg, Nat::from_u64(ws_idx as u64).into_obj());
        let ws = ws_add_package(pkg, ws, erased(), erased());
        let ws = add_facet_decls(array(&facet_decls), ws);
        Ok(Obj::new_ctor(0, [ws, log], 0).finish())
    })();
    match r {
        Ok(ok) => ok,
        Err(err) => err,
    }
}

/// `Lake.Workspace.setDepIdxs self pkg depIdxs`.
pub(crate) fn set_dep_idxs(ws: Obj, pkg: &Obj, dep_idxs: Vec<usize>) -> Obj {
    let idxs: Vec<Obj> = dep_idxs
        .into_iter()
        .map(|i| Nat::from_u64(i as u64).into_obj())
        .collect();
    let pkg = with_field(pkg, 13, LArray::from_vec(idxs).into_obj());
    let ws_idx = Nat::cast_ref(field(&pkg, 0)).to_u64().unwrap_or(0) as usize;
    let packages = ws_packages(&ws).clone().set(ws_idx, pkg.clone());
    let key = field(&pkg, 2).clone();
    let package_map = map_insert(field(&ws, 5).clone(), &key, pkg);
    let ws = with_field(&ws, 4, packages.into_obj());
    with_field(&ws, 5, package_map)
}

/// `Lake.Workspace.updateDepPkgs self`: each package's `depPkgs`, from the last package to the
/// first (a package's dependencies come after it), and a new package map.
pub(crate) fn update_dep_pkgs(ws: Obj) -> Obj {
    let mut pkgs: Vec<Obj> = ws_packages(&ws).iter().cloned().collect();
    for i in (0..pkgs.len()).rev() {
        let pkg = pkgs[i].clone();
        let dep_pkgs: Vec<Obj> = array(field(&pkg, 13))
            .iter()
            .map(|j| {
                let j = Nat::cast_ref(j).to_u64().unwrap_or(0) as usize;
                pkgs[j].clone()
            })
            .collect();
        pkgs[i] = with_field(&pkg, 14, LArray::from_vec(dep_pkgs).into_obj());
    }
    let mut map = dname_map_empty(erased());
    for p in &pkgs {
        map = map_insert(map, field(p, 2), p.clone());
    }
    let ws = with_field(&ws, 4, LArray::from_vec(pkgs).into_obj());
    with_field(&ws, 5, map)
}

/// The dependency resolver of `resolveDepsCore`: `resolve pkg dep ws`.
type Resolve<'a> = dyn FnMut(&Obj, &Obj, &Obj) -> Lio<Obj> + 'a;

/// `Lake.Workspace.resolveDepsCore ws resolve root next leanOpts reconfigure`: the dependencies
/// of each package from `root` on, breadth first, each package's in reverse order.
fn resolve_deps_core(
    lg: &Logger,
    ws: Obj,
    resolve: &mut Resolve<'_>,
    root: usize,
    next: usize,
    lean_opts: &Obj,
    reconfigure: bool,
) -> Lio<Obj> {
    let mut ws = ws;
    let (mut i, mut next) = (root, next);
    loop {
        let pkg = ws_packages(&ws).get(i).expect("a package index").clone();
        let mut dep_idxs: Vec<usize> = Vec::with_capacity(pkg_dep_configs(&pkg).len());
        let deps: Vec<Obj> = pkg_dep_configs(&pkg).iter().cloned().collect();
        for dep in deps.iter().rev() {
            let dep_name = field(dep, 0);
            if let Some(idx) = ws_packages(&ws)
                .iter()
                .position(|p| name_eq(pkg_base_name(p), dep_name))
            {
                // Already handled in another branch.
                dep_idxs.push(idx);
                continue;
            }
            if name_eq(pkg_base_name(&pkg), dep_name) {
                return lg.error(&format!(
                    "{}: package requires itself (or a package with the same name)",
                    pkg_pretty_name(&pkg)
                ));
            }
            let mat_dep = resolve(&pkg, dep, &ws)?;
            let ws_idx = ws_size(&ws);
            ws = add_dep_package(
                lg,
                ws,
                &mat_dep,
                field(dep, 4).clone(),
                lean_opts.clone(),
                reconfigure,
            )?;
            dep_idxs.push(ws_idx);
        }
        ws = set_dep_idxs(ws, &pkg, dep_idxs);
        if next < ws_size(&ws) {
            i = next;
            next += 1;
        } else {
            return Ok(update_dep_pkgs(ws));
        }
    }
}

// ----- Updating

pub(crate) fn entry_name(e: &Obj) -> &Obj {
    field(e, 0)
}

fn is_no_file_or_directory(e: &IoError) -> bool {
    matches!(e.view(), ErrorView::NoFileOrDirectory { .. })
}

/// `Lake.reuseManifest ws toUpdate`, in `UpdateT LoggerIO` (`entries` is the state).
fn reuse_manifest(lg: &Logger, ws: &Obj, to_update: &Obj, entries: &mut Obj) -> Lio<()> {
    let root = ws_root(ws);
    let root_name = pkg_pretty_name(&root);
    let validate_names = |names: &[Obj]| -> Lio<()> {
        if !set_is_empty(to_update) {
            // An empty name set: the empty tree (`NameSet.empty` is a constant, a global).
            let mut known = mk_name_map(erased());
            for d in pkg_dep_configs(&root).iter() {
                known = name_set_insert(known, name(field(d, 0)).clone());
            }
            for n in names {
                known = name_set_insert(known, name(n).clone());
            }
            for n in list_items(tree_set_to_list(erased(), &erased(), to_update.clone())) {
                if !set_contains(&known, &n) {
                    return lg.error(&format!("unknown package `{}`", names::unquoted(name(&n))));
                }
            }
        }
        Ok(())
    };
    match manifest_load(ws_manifest_file(ws)) {
        Ok(manifest) => {
            let packages: Vec<Obj> = array(field(&manifest, 3)).iter().cloned().collect();
            let names: Vec<Obj> = packages.iter().map(|e| entry_name(e).clone()).collect();
            validate_names(&names)?;
            // Reuse manifest versions.
            if !set_is_empty(to_update) {
                for entry in &packages {
                    if !(byte(entry, 0) || set_contains(to_update, entry_name(entry))) {
                        *entries = map_insert(entries.clone(), entry_name(entry), entry.clone());
                    }
                }
            }
            // Move the packages directory.
            if let Some(old_rel) = opt(field(&manifest, 2)) {
                let old_pkgs_dir = path(&join_rel(
                    &path_str(ws_dir(ws).as_obj()),
                    &path_str(old_rel),
                ));
                let old_norm = normalize(FilePath::cast_ref(old_rel).clone());
                let new_norm = normalize(ws_rel_pkgs_dir(ws));
                if path_str(old_norm.as_obj()) != path_str(new_norm.as_obj())
                    && path_exists(&old_pkgs_dir) != 0
                {
                    let pkgs_dir = ws_pkgs_dir(ws);
                    lg.info(&format!(
                        "workspace packages directory changed; renaming '{}' to '{}'",
                        path_str(old_pkgs_dir.as_obj()),
                        path_str(pkgs_dir.as_obj())
                    ));
                    let rename = create_parent_dirs(pkgs_dir.clone()).and_then(|_| {
                        lean_types::externs::init::system::io::rename(&old_pkgs_dir, &pkgs_dir)
                    });
                    if let Err(e) = rename {
                        return lg.error(&format!(
                            "could not rename workspace packages directory: {}",
                            io_error::to_string(e).as_str()
                        ));
                    }
                }
            }
        }
        Err(e) if is_no_file_or_directory(&e) => {
            validate_names(&[])?;
            lg.info(&format!(
                "{root_name}: no previous manifest, creating one from scratch"
            ));
        }
        Err(e) => {
            if !set_is_empty(to_update) {
                // Only ignore the manifest on a bare `lake update`.
                return lg.io(Err(e));
            }
            lg.warning(&format!(
                "{root_name}: ignoring previous manifest because it failed to load: {}",
                io_error::to_string(e).as_str()
            ));
        }
    }
    Ok(())
}

/// `PackageEntry.inDirectory pkgDir entry`: a path source moves under `pkgDir` (its `copy`
/// flag back to the default, `false`, as the original's `.path (pkgDir / dir)`).
fn entry_in_directory(pkg_dir: &Obj, entry: &Obj) -> Obj {
    let src = field(entry, 4);
    let c = ctor(src);
    if c.tag() != 0 {
        return entry.clone();
    }
    let dir = path(&join_rel(&path_str(pkg_dir), &path_str(c.field(0))));
    let src = Obj::new_ctor(0, [dir.into_obj()], 1).u8(0, 0).finish();
    with_field(entry, 4, src)
}

/// `Lake.addDependencyEntries dep`, in `UpdateT LoggerIO`.
fn add_dependency_entries(lg: &Logger, dep: &Obj, entries: &mut Obj) {
    match manifest_load(mat_manifest_file(dep)) {
        Ok(manifest) => {
            for entry in array(field(&manifest, 3)).iter() {
                if !map_contains(entries, entry_name(entry)) {
                    let e = entry_in_directory(mat_rel_pkg_dir(dep), &with_byte(entry, 0, true));
                    *entries = map_insert(entries.clone(), entry_name(entry), e);
                }
            }
        }
        Err(e) if is_no_file_or_directory(&e) => {
            lg.warning(&format!(
                "{}: ignoring missing manifest:\n  {}",
                mat_pretty_name(dep),
                path_str(mat_manifest_file(dep).as_obj())
            ));
        }
        Err(e) => {
            lg.warning(&format!(
                "{}: ignoring manifest because it failed to load: {}",
                mat_pretty_name(dep),
                io_error::to_string(e).as_str()
            ));
        }
    }
}

/// `Lake.updateAndMaterializeDep ws pkg dep`, in `UpdateT LoggerIO`.
fn update_and_materialize_dep(
    lg: &Logger,
    ws: &Obj,
    pkg: &Obj,
    dep: &Obj,
    entries: &mut Obj,
) -> Lio<Obj> {
    if let Some(entry) = map_find(entries, field(dep, 0)) {
        lg.ret(entry_materialize(
            entry,
            ws_lake_env(ws),
            ws_dir(ws),
            ws_rel_pkgs_dir(ws),
            lg.0,
        ))
    } else {
        let inherited = !pkg_is_root(pkg);
        // A path dependency inherited from another dependency's manifest is `./<relPath>`
        // relative to its workspace: a `.` here makes both forms agree.
        let rel_dir = path_str(field(pkg, 5));
        let rel_pkg_dir = if rel_dir == "." {
            FilePath::cast_ref(field(pkg, 5)).clone()
        } else {
            path(&join_rel(&rel_dir, "."))
        };
        let mat_dep = lg.ret(dep_materialize(
            dep.clone(),
            inherited as u8,
            ws_lake_env(ws).clone(),
            ws_dir(ws),
            ws_rel_pkgs_dir(ws),
            rel_pkg_dir,
            lg.0,
        ))?;
        *entries = map_insert(
            entries.clone(),
            mat_name(&mat_dep),
            mat_entry(&mat_dep).clone(),
        );
        Ok(mat_dep)
    }
}

/// `Lake.restartCode`: Lake needs a manual restart.
const RESTART_CODE: u8 = 4;

/// The computed `toString` of a `ToolchainVer`.
fn tc_string(tc: &Obj) -> String {
    str_of(field(tc, 0)).to_string()
}

fn tc_le(a: &Obj, b: &Obj) -> bool {
    toolchain_dec_le(a, b) != 0
}

fn tc_lt(a: &Obj, b: &Obj) -> bool {
    toolchain_dec_lt(a, b) != 0
}

fn tc_eq(a: &Obj, b: &Obj) -> bool {
    toolchain_dec_eq(a.clone(), b.clone()) != 0
}

/// `Lake.ToolchainState`.
struct ToolchainState {
    src: Obj,
    tc: Option<Obj>,
    clashes: Vec<(Obj, Obj, bool)>,
    fixed: bool,
}

/// `Lake.Workspace.updateToolchain ws rootDeps`. A release of slean's counts as the Lean that it's made for, and whoever runs this with slean goes on with slean
/// (spec 031 FR145, [`Next`]).
fn update_ws_toolchain(lg: &Logger, ws: &Obj, root_deps: &[Obj]) -> Lio<()> {
    let root = ws_root(ws);
    let root_toolchain_file = path(&join_rel(&path_str(field(&root, 4)), "lean-toolchain"));
    let named = lg.io(version::name_in_dir(&ws_dir(ws)))?;
    let root_tc = named.as_deref().map(version::taken_as);
    let mut s = ToolchainState {
        src: pkg_base_name(&root).clone(),
        tc: root_tc.clone(),
        clashes: vec![],
        fixed: pkg_fixed_toolchain(&root) != 0,
    };
    for dep in root_deps {
        let dir = path(&join_rel(
            &path_str(ws_dir(ws).as_obj()),
            &path_str(mat_rel_pkg_dir(dep)),
        ));
        let Some(dep_tc) = lg.io(version::name_in_dir(&dir))? else {
            continue;
        };
        let dep_tc = version::taken_as(&dep_tc);
        let dep_name = mat_name(dep).clone();
        let dep_fixed = mat_fixed_toolchain(dep);
        let Some(tc) = s.tc.clone() else {
            s = ToolchainState {
                src: dep_name,
                tc: Some(dep_tc),
                fixed: dep_fixed,
                ..s
            };
            continue;
        };
        let replace = if dep_fixed {
            if s.fixed {
                if tc_eq(&tc, &dep_tc) {
                    continue;
                }
                false
            } else {
                tc_le(&tc, &dep_tc)
            }
        } else {
            if tc_le(&dep_tc, &tc) {
                continue;
            }
            !s.fixed && tc_lt(&tc, &dep_tc)
        };
        if replace {
            s = ToolchainState {
                src: dep_name,
                tc: Some(dep_tc),
                fixed: dep_fixed,
                ..s
            };
        } else {
            s.clashes.push((dep_name, dep_tc, dep_fixed));
        }
    }
    if !s.clashes.is_empty() {
        let add_entry = |acc: String, tc: &Obj, src: &Obj, fixed: bool| {
            let fixed = if fixed { " (fixed toolchain)" } else { "" };
            format!("{acc}\n  {}\n    from {}{fixed}", tc_string(tc), name(src))
        };
        let mut msg = "toolchain not updated; multiple toolchain candidates:".to_string();
        if let Some(tc) = &s.tc {
            msg = add_entry(msg, tc, &s.src, s.fixed);
        }
        for (src, tc, fixed) in &s.clashes {
            msg = add_entry(msg, tc, src, *fixed);
        }
        lg.warning(&msg);
        Ok(())
    } else if let Some(tc) = &s.tc {
        if root_tc.as_ref().is_some_and(|r| tc_eq(r, tc)) {
            lg.info("toolchain not updated; already up-to-date");
            return Ok(());
        }
        let own = slean_base::releases::own_number();
        let next = Next::of(named.as_deref(), &tc_string(tc), own.as_deref());
        lg.info(&format!("updating toolchain to '{}'", next.file));
        lg.io(slean_init::system::init::system::io::write_file(
            &root_toolchain_file,
            &LString::new(&next.file),
        ))?;
        if let Some(says) = &next.says {
            lg.info(says);
        }
        let Some(runs) = next.runs else {
            return Ok(());
        };
        let Some(lake_args) = opt(field(ws, 3)).cloned() else {
            lg.info("cannot auto-restart; you will need to manually restart Lake");
            return lg
                .io(lean_types::externs::init::system::io::exit::<Obj>(
                    RESTART_CODE,
                ))
                .map(|_| ());
        };
        let lake_env = ws_lake_env(ws).clone();
        let Some(elan_install) = opt(field(&lake_env, 2)).cloned() else {
            lg.info("no Elan detected; you will need to manually restart Lake");
            return lg
                .io(lean_types::externs::init::system::io::exit::<Obj>(
                    RESTART_CODE,
                ))
                .map(|_| ());
        };
        lg.info("restarting Lake via Elan");
        let elan = path_str(field(&elan_install, 1));
        let mut args: Vec<LString> = ["run", "--install", &runs, "lake"]
            .iter()
            .map(|s| LString::new(s))
            .collect();
        args.extend(LArray::<LString>::cast_ref(&lake_args).iter().cloned());
        let started_as = LString::cast_ref(field(&lake_env, 19)).clone();
        let env = env_no_toolchain_vars(lake_env);
        let stdio = stdio_default();
        let spawn = SpawnArgs::mk(
            stdio,
            LString::new(&elan),
            LArray::from_vec(args),
            LOption::none(),
            LArray::from_obj(env),
            true,
            false,
        );
        let child = lg.io(lean_types::externs::init::system::io::spawn(spawn))?;
        let code = lg.io(lean_types::externs::init::system::io::child_wait(
            &stdio_default(),
            &child,
        ))?;
        // (without its answer there's nothing to say of overrides)
        let list = ["override", "list"].map(String::from);
        let overrides = proc::capture_proc_q(proc::spawn_args(&elan, &list, None, vec![]));
        let dir = path_str(ws_dir(ws).as_obj());
        let still = still_named(
            Path::new(&dir),
            overrides.get().map_or("", LString::as_str),
            named.as_deref(),
            started_as.as_str(),
            &runs,
        );
        if let Some(still) = still {
            lg.warning(&still);
        }
        lg.io(lean_types::externs::init::system::io::exit::<Obj>(
            code as u8,
        ))
        .map(|_| ())
    } else {
        lg.info("toolchain not updated; no toolchain information found");
        Ok(())
    }
}

/// `IO.Process.Stdio.inherit`.
fn inherit() -> lean_types::init::system::io::Stdio {
    lean_types::init::system::io::Stdio::Inherit
}

/// `toJson opts` of a `NameMap String`, as `s!` prints it (`Json.compress`).
pub(crate) fn opts_json(opts: &Obj) -> String {
    let pairs = list_items(tree_map_to_list(
        erased(),
        erased(),
        &erased(),
        opts.clone(),
    ));
    let fields: Vec<Prod<LString, Json>> = pairs
        .iter()
        .map(|p| {
            let k = name(field(p, 0)).to_string();
            let v = Obj::new_ctor(3, [field(p, 1).clone()], 0).finish();
            Prod::new(LString::new(&k), Json::from_obj(v))
        })
        .collect();
    let j = slean_lean::data::data::json::mk_obj(&List::from_vec(fields));
    slean_lean::data::data::json::compress(j)
        .as_str()
        .to_string()
}

/// `Lake.Workspace.updateAndMaterializeCore ws toUpdate leanOpts updateToolchain`.
fn update_and_materialize_core(
    lg: &Logger,
    ws: Obj,
    to_update: &Obj,
    lean_opts: &Obj,
    update_toolchain: bool,
) -> Lio<(Obj, Obj)> {
    let mut entries = mk_name_map(erased());
    reuse_manifest(lg, &ws, to_update, &mut entries)?;
    let entries = std::cell::RefCell::new(entries);
    let mut update_and_add_dep = |pkg: &Obj, dep: &Obj, ws: &Obj| -> Lio<Obj> {
        let mut e = entries.borrow_mut();
        let mat_dep = update_and_materialize_dep(lg, ws, pkg, dep, &mut e)?;
        add_dependency_entries(lg, &mat_dep, &mut e);
        Ok(mat_dep)
    };
    let ws = if update_toolchain {
        let root = ws_root(&ws);
        let mut deps: Vec<Obj> = pkg_dep_configs(&root).iter().cloned().collect();
        deps.reverse();
        // Update and materialize the top-level dependencies.
        let mut mat_deps = Vec::with_capacity(deps.len());
        for dep in &deps {
            lg.verbose(&format!(
                "{}: updating '{}' with {}",
                pkg_pretty_name(&root),
                name(field(dep, 0)),
                opts_json(field(dep, 4))
            ));
            let mut e = entries.borrow_mut();
            mat_deps.push(update_and_materialize_dep(lg, &ws, &root, dep, &mut e)?);
        }
        // Update the toolchain based on the top-level dependencies.
        update_ws_toolchain(lg, &ws, &mat_deps)?;
        // Load the top-level dependencies.
        let start = ws_size(&ws);
        let mut ws = ws;
        for (mat_dep, dep) in mat_deps.iter().zip(&deps) {
            add_dependency_entries(lg, mat_dep, &mut entries.borrow_mut());
            ws = add_dep_package(
                lg,
                ws,
                mat_dep,
                field(dep, 4).clone(),
                lean_opts.clone(),
                true,
            )?;
        }
        let stop = ws_size(&ws);
        let root = ws_root(&ws);
        let ws = set_dep_idxs(ws, &root, (start..stop).collect());
        if start != stop {
            // Resolve the top-level dependencies' dependencies.
            resolve_deps_core(
                lg,
                ws,
                &mut update_and_add_dep,
                start,
                start + 1,
                lean_opts,
                true,
            )?
        } else {
            update_dep_pkgs(ws)
        }
    } else {
        let next = ws_size(&ws);
        resolve_deps_core(lg, ws, &mut update_and_add_dep, 0, next, lean_opts, true)?
    };
    Ok((ws, entries.into_inner()))
}

/// `Lake.Workspace.writeManifest ws entries`.
fn write_manifest(ws: &Obj, entries: &Obj) -> Result<(), IoError> {
    let mut manifest_entries: Vec<Obj> = vec![];
    for pkg in ws_packages(ws).iter() {
        // Only the root has no entry.
        if let Some(entry) = map_find(entries, pkg_base_name(pkg)) {
            let entry = with_field(&entry, 3, some(field(pkg, 9).clone()));
            manifest_entries.push(with_field(&entry, 2, field(pkg, 8).clone()));
        }
    }
    let root = ws_root(ws);
    let manifest = Obj::new_ctor(
        0,
        [
            pkg_base_name(&root).clone(),
            ws_rel_lake_dir(ws).into_obj(),
            some(ws_rel_pkgs_dir(ws).into_obj()),
            LArray::from_vec(manifest_entries).into_obj(),
        ],
        1,
    )
    .u8(0, pkg_fixed_toolchain(&root))
    .finish();
    manifest_save(manifest, &ws_manifest_file(ws)).map(|_| ())
}

/// `Lake.Package.runPostUpdateHooks pkg`, in `LakeT LoggerIO` (`ctx` is the `Lake.Context`): each
/// hook runs in `LakeT LogIO`, its log replayed.
fn run_post_update_hooks(lg: &Logger, pkg: &Obj, ctx: &Obj) -> Lio<()> {
    let hooks = array(field(pkg, 20));
    if hooks.is_empty() {
        return Ok(());
    }
    // (what they change isn't changed twice, should a build that they start break)
    slean_rt::runs::targets_run();
    lg.info(&format!(
        "{}: running post-update hooks",
        pkg_pretty_name(pkg)
    ));
    // spec 035 FR53: what they would download may come from slean's channel instead
    crate::cdn::before_hooks(ctx, pkg, || {
        for hook in hooks.iter() {
            // `hook.get.fn pkg : LakeT LogIO PUnit` (`PostUpdateFn`), applied to the context, an
            // empty log and the world, lifted into `LoggerIO` (`ELogT.replayLog`).
            let f = Closure::from_obj(hook.clone());
            let empty_log = LArray::<Obj>::new().into_obj();
            let r = f.into_apply(vec![pkg.clone(), ctx.clone(), empty_log, Obj::boxed(0)]);
            lg.replay(r)?;
        }
        Ok(())
    })
}

/// `Lake.Workspace.updateAndMaterialize ws toUpdate leanOpts updateToolchain`: updates the
/// workspace, writes the new manifest and runs the packages' post-update hooks.
#[lean_obj::lean_export("Lake.Workspace.updateAndMaterialize", io, boxed)]
pub fn update_and_materialize(
    ws: Obj,
    to_update: TreeSet<Name>,
    lean_opts: Options,
    update_toolchain: bool,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let (to_update, lean_opts) = (to_update.into_obj(), lean_opts.into_obj());
    let r = (|| {
        let (ws, entries) =
            update_and_materialize_core(&lg, ws, &to_update, &lean_opts, update_toolchain)?;
        lg.io(write_manifest(&ws, &entries))?;
        // `ws.runLakeT`: the context is the workspace.
        for pkg in ws_packages(&ws).iter() {
            run_post_update_hooks(&lg, pkg, &ws)?;
        }
        Ok(ws)
    })();
    r.map_err(|()| Obj::boxed(0))
}

/// `Lake.validateManifest pkgEntries deps`: warnings for entries out of date.
fn validate_manifest(lg: &Logger, pkg_entries: &Obj, deps: &LArray<Obj>) {
    for dep in deps.iter() {
        let dep_name = name(field(dep, 0)).to_string();
        let warn = |what: &str| {
            lg.warning(&format!(
                "manifest out of date: {what} of dependency '{dep_name}' changed; use `lake update {dep_name}` to update it"
            ))
        };
        let Some(src) = opt(field(dep, 3)) else {
            continue;
        };
        let Some(entry) = map_find(pkg_entries, field(dep, 0)) else {
            continue;
        };
        let (s, e) = (ctor(src), ctor(field(&entry, 4)));
        match (s.tag(), e.tag()) {
            (1, 1) => {
                if str_of(s.field(0)) != str_of(e.field(0)) {
                    warn("git url");
                }
                let rev = opt(s.field(1)).map(str_of);
                let rev2 = opt(e.field(2)).map(str_of);
                if rev != rev2 {
                    warn("git revision");
                }
            }
            (0, 0) => {}
            _ => warn("source kind (git/path)"),
        }
    }
}

/// spec 031 FR63: the repositories of the Git dependencies among `entries` (the manifest's, then
/// the overrides', a later entry of a name replacing an earlier one, as in the map they fill), where
/// `materializeGitRepo` runs git: `wsDir / relPkgsDir / name` (`PackageEntry.materialize`).
pub(crate) fn git_entry_repos(
    entries: &[Obj],
    ws_dir: &str,
    rel_pkgs_dir: &str,
) -> Vec<std::path::PathBuf> {
    let mut by_name: Vec<(String, &Obj)> = Vec::new();
    for e in entries {
        let n = names::unquoted(name(entry_name(e)));
        by_name.retain(|(m, _)| *m != n);
        by_name.push((n, e));
    }
    by_name
        .into_iter()
        // `PackageEntrySrc`: 0 `path`, 1 `git`.
        .filter(|(_, e)| field(e, 4).ctor().is_some_and(|c| c.tag() == 1))
        .map(|(n, _)| join_rel(ws_dir, &join_rel(rel_pkgs_dir, &n)).into())
        .collect()
}

/// `Lake.Workspace.materializeDeps ws manifest leanOpts reconfigure overrides`: the workspace's
/// dependencies, resolved from its manifest, downloaded or updated as needed.
#[lean_obj::lean_export("Lake.Workspace.materializeDeps", io, boxed)]
pub fn materialize_deps(
    ws: Obj,
    manifest: Obj,
    lean_opts: Options,
    reconfigure: bool,
    overrides: &LArray<Obj>,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let (lean_opts, overrides) = (lean_opts.into_obj(), overrides.clone().into_obj());
    let r = (|| {
        let packages = array(field(&manifest, 3));
        let rel_pkgs_dir = ws_rel_pkgs_dir(&ws);
        let expected = mk_rel_path_string(rel_pkgs_dir.clone());
        let packages_dir = opt(field(&manifest, 2));
        if !packages.is_empty() && packages_dir.map(path_str).as_deref() != Some(expected.as_str())
        {
            lg.warning(
                "manifest out of date: packages directory changed; use `lake update` to rebuild the manifest (warning: this will update ALL workspace dependencies)",
            );
        }
        let rel_pkgs_dir = match packages_dir {
            Some(p) => FilePath::cast_ref(p).clone(),
            None => rel_pkgs_dir,
        };
        let mut pkg_entries = mk_name_map(erased());
        // (In the order inserted, for spec 031 FR63.)
        let mut inserted: Vec<Obj> = Vec::new();
        for entry in packages.iter() {
            pkg_entries = map_insert(pkg_entries, entry_name(entry), entry.clone());
            inserted.push(entry.clone());
        }
        let root = ws_root(&ws);
        validate_manifest(&lg, &pkg_entries, pkg_dep_configs(&root));
        let ws_overrides = lg.io(manifest_try_load_entries(ws_package_overrides_file(&ws)))?;
        for entry in array(&ws_overrides).iter() {
            pkg_entries = map_insert(pkg_entries, entry_name(entry), entry.clone());
            inserted.push(entry.clone());
        }
        for entry in array(&overrides).iter() {
            pkg_entries = map_insert(pkg_entries, entry_name(entry), entry.clone());
            inserted.push(entry.clone());
        }
        if map_is_empty(&pkg_entries) && !pkg_dep_configs(&root).is_empty() {
            return lg.error("missing manifest; use `lake update` to generate one");
        }
        // spec 031 FR63: each Git dependency's queries, started at once (`materializeGitRepo` runs
        // them in `wsDir / relPkgsDir / name`).
        crate::util::git_prefetch::start(git_entry_repos(
            &inserted,
            &path_str(ws_dir(&ws).as_obj()),
            &path_str(rel_pkgs_dir.as_obj()),
        ));
        // Materialize all dependencies.
        let mut materialize = |pkg: &Obj, dep: &Obj, ws: &Obj| -> Lio<Obj> {
            if let Some(entry) = map_find(&pkg_entries, field(dep, 0)) {
                lg.ret(entry_materialize(
                    entry,
                    ws_lake_env(ws),
                    ws_dir(ws),
                    rel_pkgs_dir.clone(),
                    lg.0,
                ))
            } else {
                let dep_name = name(field(dep, 0)).to_string();
                if pkg_is_root(pkg) {
                    lg.error(&format!(
                        "dependency '{dep_name}' not in manifest; use `lake update {dep_name}` to add it"
                    ))
                } else {
                    lg.error(&format!(
                        "dependency '{dep_name}' of '{}' not in manifest; this suggests that the manifest is corrupt; use `lake update` to generate a new, complete file (warning: this will update ALL workspace dependencies)",
                        pkg_pretty_name(pkg)
                    ))
                }
            }
        };
        let next = ws_size(&ws);
        resolve_deps_core(&lg, ws, &mut materialize, 0, next, &lean_opts, reconfigure)
    })();
    r.map_err(|()| Obj::boxed(0))
}

/// `IO.Process.StdioConfig`'s default: every stream inherited.
fn stdio_default() -> StdioConfig {
    StdioConfig::mk(inherit(), inherit(), inherit())
}

// ----- The resolution state's helpers, at their compiled types (the Rust resolution above keeps
// its own state).

/// `Lake.ResolveState.init ws size` (private): `{ws, depIdxs := Array.mkEmpty size}`.
#[lean_obj::lean_export("_private.Lake.Load.Resolve.0.Lake.ResolveState.init", boxed)]
pub fn resolve_state_init(ws: Obj, _size: &Nat) -> Obj {
    // `Array.mkEmpty size`: an empty array (the capacity is a hint).
    Obj::new_ctor(0, [ws, LArray::<Obj>::new().into_obj()], 0).finish()
}

/// `Lake.ResolveState.reuseDep s wsIdx` (private): the index pushed to `depIdxs`.
#[lean_obj::lean_export(
    "_private.Lake.Load.Resolve.0.Lake.ResolveState.reuseDep",
    boxed,
    red_arg(x1, x2)
)]
pub fn resolve_state_reuse_dep(
    _start: &Nat,
    s: Obj,
    ws_idx: lean_types::init::prelude::Fin,
) -> Obj {
    let c = s.ctor().expect("a ResolveState");
    let ws = c.field(0).clone();
    let idxs = LArray::<Obj>::cast_ref(c.field(1))
        .clone()
        .push(ws_idx.into_obj());
    Obj::new_ctor(0, [ws, idxs.into_obj()], 0).finish()
}

/// `Lake.UpdateT.run x init` (private): `x.run init` (the state transformer applied).
#[lean_obj::lean_export("_private.Lake.Load.Resolve.0.Lake.UpdateT.run", erased = [0, 1], red_arg(x2, x3))]
pub fn update_t_run(x: Obj, init: Obj) -> Obj {
    lean_obj::closure::Closure::from_obj(x).into_apply(vec![init])
}

/// `Lake.ToolchainState.replace src tc? fixed self` (private): `{self with src, tc?, fixed}`
/// (`src`, `tc?`, `clashes`, then the `fixed` byte).
#[lean_obj::lean_export("_private.Lake.Load.Resolve.0.Lake.ToolchainState.replace", boxed)]
pub fn toolchain_state_replace(src: Name, tc: LOption<Obj>, fixed: bool, s: Obj) -> Obj {
    let clashes = s.ctor().expect("a ToolchainState").field(2).clone();
    Obj::new_ctor(0, [src.into_obj(), tc.into_obj(), clashes], 1)
        .u8(0, fixed as u8)
        .finish()
}

/// `Lake.ToolchainState.addClash src ver fixed self` (private): `{src, ver, fixed}` pushed to
/// `clashes`.
#[lean_obj::lean_export("_private.Lake.Load.Resolve.0.Lake.ToolchainState.addClash", boxed)]
pub fn toolchain_state_add_clash(src: Name, ver: Obj, fixed: bool, s: Obj) -> Obj {
    let c = s.ctor().expect("a ToolchainState");
    let candidate = Obj::new_ctor(0, [src.into_obj(), ver], 1)
        .u8(0, fixed as u8)
        .finish();
    let clashes = LArray::<Obj>::cast_ref(c.field(2)).clone().push(candidate);
    Obj::new_ctor(
        0,
        [c.field(0).clone(), c.field(1).clone(), clashes.into_obj()],
        1,
    )
    .u8(0, c.u8(0))
    .finish()
}

/// `Lake.ResolveState.newDep s dep lakeOpts leanOpts reconfigure` (private): the materialized
/// dependency added to the workspace (`addDepPackage'`) and its index pushed to `depIdxs`.
#[lean_obj::lean_export(
    "_private.Lake.Load.Resolve.0.Lake.ResolveState.newDep",
    world,
    boxed,
    red_arg(x1, x2, x3, x4, x5, x6, void),
    red_arg_boxed
)]
pub fn resolve_state_new_dep(
    _n: &Nat,
    s: Obj,
    dep: Obj,
    lake_opts: Obj,
    lean_opts: lean_types::lean::data::options::Options,
    reconfigure: bool,
    log: Obj,
) -> Obj {
    let lean_opts = lean_opts.into_obj();
    let c = s.ctor().expect("a ResolveState");
    let (ws, idxs) = (
        c.field(0).clone(),
        LArray::<Obj>::cast_ref(c.field(1)).clone(),
    );
    let ws_idx = ws_size(&ws);
    let r = add_dep_package_log(ws, &dep, lake_opts, lean_opts, reconfigure, log);
    let rc = r.ctor().expect("an EResult");
    if rc.tag() != 0 {
        return r.clone();
    }
    let idxs = idxs.push(Nat::from_u64(ws_idx as u64).into_obj());
    let state = Obj::new_ctor(0, [rc.field(0).clone(), idxs.into_obj()], 0).finish();
    Obj::new_ctor(0, [state, rc.field(1).clone()], 0).finish()
}

/// `Lake.guardBySizeImpl as` (private, `guardBySize!`'s implementation): `pure ⟨lcProof⟩`
/// (the proof is erased).
#[lean_obj::lean_export("_private.Lake.Load.Resolve.0.Lake.guardBySizeImpl", erased = [0, 1], boxed, red_arg(x2))]
pub fn guard_by_size_impl(
    pure: lean_types::init::prelude::Pure<Obj>,
    _error: &Obj,
    _as: &LArray<Obj>,
) -> Obj {
    lean_obj::closure::Closure::cast_ref(pure.as_obj()).apply2(Obj::boxed(0), Obj::boxed(0))
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    /// `_private.Lake.Load.Resolve.0.Lake.restartCode`
    #[lean_obj::lean_export(
        "_private.Lake.Load.Resolve.0.Lake.restartCode",
        module = "Lake.Load.Resolve"
    )]
    pub fn c_l_private_lake_load_resolve_0_lake_restartcode() -> u32 {
        4u32
    }
}
