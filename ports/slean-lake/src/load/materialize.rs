//! Port of Lake's `Lake.Load.Materialize` (`src/lake/Lake/Load/Materialize.lean`): materializing
//! a dependency, i.e. cloning a Git dependency at a revision (or updating its clone) or resolving
//! a local path dependency, and the `MaterializedDep` accessors. Git commands, Reservoir lookups
//! and manifest loading are the originals', called through their C symbols. Lake code is not
//! under a heartbeat budget.
//!
//! Layouts (`cargo xtask abi-gen --stats`): a `MaterializedDep` holds `pkgDir`, `relPkgDir`,
//! `remoteUrl`, `manifest?` (an `Except IO.Error Manifest`: 0 `error`, 1 `ok`) and
//! `manifestEntry`. A `PackageEntry`: `name`, `scope`, `configFile`, `manifestFile?`, `src` and
//! the `inherited` byte; its `src`: 0 `path dir` (+ the `copy` byte), 1 `git url rev inputRev?
//! subDir?`. A `Dependency`: `name`, `scope`, `version` (an `InputVer`: 0 `none`, 1 `git rev`, 2
//! `ver range`), `src?`, `opts`; its `src?`: 0 `path dir` (+ `copy`), 1 `git url rev? subDir?`.
//! An `Env` holds `pkgUrlMap` (5). A `RegistryPkg`: `name`, `fullName`, `sources`, `data`; a
//! `RegistrySrc`: 0 `git data url githubUrl? defaultBranch? subDir?`, 1 `other data`. A
//! `RegistryVer`: `version`, `revision`. A `VerRange` stores its `toString` first. A `GitRepo` is
//! its `dir`, a `Manifest` holds the `fixedToolchain` byte.
//!
//! `LoggerIO`, `LogIO` and their lifts are as in [`super::resolve`]: a `LogIO` call runs with an
//! empty log whose entries are replayed to the logger.

#![forbid(unsafe_code)]

use super::resolve::{Lio, Logger};
use crate::config::module::join;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};

lean_obj::import! {
    /// `Lake.GitRepo.gitExists`
    fn git_exists(repo: FilePath) -> u8 = "l_Lake_GitRepo_gitExists";
    /// `Lake.GitRepo.getRemoteUrl?`
    fn get_remote_url(remote: LString, repo: FilePath) -> Obj = "l_Lake_GitRepo_getRemoteUrl_x3f";
    /// `Lake.GitRepo.setRemoteUrl` (LogIO)
    fn set_remote_url(remote: LString, url: LString, repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_setRemoteUrl";
    /// `Lake.GitRepo.addRemote` (LogIO)
    fn add_remote(remote: LString, url: LString, repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_addRemote";
    /// `Lake.GitRepo.getHeadRevision?`
    fn get_head_revision_q(repo: FilePath) -> Obj = "l_Lake_GitRepo_getHeadRevision_x3f";
    /// `Lake.GitRepo.getHeadRevision` (LogIO)
    fn get_head_revision(repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_getHeadRevision";
    /// `Lake.GitRepo.findCommit?`
    fn find_commit(rev: LString, repo: FilePath) -> Obj = "l_Lake_GitRepo_findCommit_x3f";
    /// `Lake.GitRepo.checkoutDetach` (LogIO)
    fn checkout_detach(hash: LString, repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_checkoutDetach";
    /// `Lake.GitRepo.clean` (LogIO)
    fn git_clean(repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_clean";
    /// `Lake.GitRepo.gcAuto` (LogIO)
    fn gc_auto(repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_gcAuto";
    /// `Lake.GitRepo.quietInit` (LogIO)
    fn quiet_init(repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_quietInit";
    /// `Lake.GitRepo.hasDiff`
    fn has_diff(repo: FilePath) -> u8 = "l_Lake_GitRepo_hasDiff";
    /// `Lake.GitRepo.fetchRevision?` (LogIO)
    fn fetch_revision(repo: FilePath, remote: LString, rev: LString, log: Obj) -> Obj = "l_Lake_GitRepo_fetchRevision_x3f";
    /// `Lake.GitRepo.pruneRemote` (LogIO)
    fn prune_remote(remote: LString, repo: FilePath, log: Obj) -> Obj = "l_Lake_GitRepo_pruneRemote";
    /// `Lake.GitRev.isFullSha1`
    fn is_full_sha1(rev: &LString) -> u8 = "l_Lake_GitRev_isFullSha1";
    /// `Lake.resolvePath?`
    fn resolve_path(p: FilePath) -> Obj = "l_Lake_resolvePath_x3f";
    /// `Lake.copyDirAll`
    fn copy_dir_all(src: FilePath, dst: FilePath) -> Result<Obj, IoError> = "l_Lake_copyDirAll";
    /// `Lake.removeDirAllIfExists`
    fn remove_dir_all_if_exists(p: &FilePath) -> Result<Obj, IoError> = "l_Lake_removeDirAllIfExists";
    /// `IO.FS.createDirAll`
    fn create_dir_all(p: FilePath) -> Result<Obj, IoError> = "l_IO_FS_createDirAll";
    /// `Lake.Manifest.load`
    fn manifest_load(file: FilePath) -> Result<Obj, IoError> = "l_Lake_Manifest_load";
    /// `Lake.Reservoir.fetchPkg?` (LogIO)
    fn fetch_pkg(lake_env: Obj, owner: LString, pkg: &LString, log: Obj) -> Obj = "l_Lake_Reservoir_fetchPkg_x3f";
    /// `Lake.Reservoir.fetchPkgVersions` (LogIO)
    fn fetch_pkg_versions(lake_env: Obj, owner: LString, pkg: &LString, log: Obj) -> Obj = "l_Lake_Reservoir_fetchPkgVersions";
    /// `Lake.VerRange.test`
    fn ver_range_test(range: &Obj, ver: &Obj) -> u8 = "l_Lake_VerRange_test";
    /// `Lake.StdVer.toString`
    fn std_ver_to_string(v: Obj) -> LString = "l_Lake_StdVer_toString";
    /// `System.FilePath.pathExists`
    fn path_exists(p: &FilePath) -> u8 = "l_System_FilePath_pathExists";
    /// `Lean.Name.toString`
    fn name_to_string(n: Name, escape: u8) -> LString = "l_Lean_Name_toString";
    /// `Lean.NameMap.find?`
    fn name_map_find(e: Obj, m: &Obj, k: &Name) -> Obj = "l_Lean_NameMap_find_x3f";
}

/// `Lake.Git.defaultRemote`.
const DEFAULT_REMOTE: &str = "origin";
/// `Lake.Git.upstreamBranch`.
const UPSTREAM_BRANCH: &str = "master";
/// `Lake.defaultManifestFile`.
const DEFAULT_MANIFEST_FILE: &str = "lake-manifest.json";
/// `Lake.defaultConfigFile`.
const DEFAULT_CONFIG_FILE: &str = "lakefile";

// ----- Object access

fn ctor(o: &Obj) -> lean_obj::Ctor<'_> {
    o.ctor().expect("a constructor object")
}

fn field(o: &Obj, i: usize) -> &Obj {
    ctor(o).field(i)
}

fn str_of(o: &Obj) -> &str {
    LString::cast_ref(o).as_str()
}

fn path_str(o: &Obj) -> String {
    FilePath::cast_ref(o).to_string().as_str().to_string()
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

fn lstr(s: &str) -> LString {
    LString::new(s)
}

fn opt(o: &Obj) -> Option<&Obj> {
    LOption::<Obj>::cast_ref(o).get()
}

fn some(v: Obj) -> Obj {
    LOption::<Obj>::some(v).into_obj()
}

fn none() -> Obj {
    LOption::<Obj>::none().into_obj()
}

fn empty_log() -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// Lake's `/` on paths (`Lake.joinRelative`): either side `.` gives the other.
fn join_rel(a: &str, b: &str) -> String {
    if b == "." {
        a.to_string()
    } else if a == "." {
        b.to_string()
    } else {
        join(a, b)
    }
}

/// `n.toString (escape := false)`: `prettyName`, `dirName` and `reservoirName`.
fn name_raw(n: &Obj) -> String {
    name_to_string(Name::cast_ref(n).clone(), 0)
        .as_str()
        .to_string()
}

/// `lakeEnv.pkgUrlMap.find? name`.
fn pkg_url(lake_env: &Obj, name: &Obj) -> Option<String> {
    let r = name_map_find(Obj::boxed(0), field(lake_env, 5), Name::cast_ref(name));
    opt(&r).map(|u| str_of(u).to_string())
}

/// `Lake.Git.filterUrl?`: no SSH URLs (`git…`), and no trailing `.git`.
fn filter_url(url: &str) -> Option<String> {
    if url.starts_with("git") {
        None
    } else if let Some(u) = url.strip_suffix(".git") {
        Some(u.to_string())
    } else {
        Some(url.to_string())
    }
}

// ----- Materializing a Git repository

/// `Lake.materializeGitRepo name repo url rev?`: the repository at `repo` on revision `rev?`
/// (the upstream branch by default) from `url`, fetched only when the revision is missing.
fn materialize_git_repo(
    lg: &Logger,
    name: &str,
    repo: &str,
    url: &str,
    rev: Option<&str>,
) -> Lio<()> {
    let rev = rev.unwrap_or(UPSTREAM_BRANCH).to_string();
    let remote = DEFAULT_REMOTE;
    let repo_p = || path(repo);
    // `resolveUrl`: a local path is resolved.
    let url = if path_exists(&path(url)) != 0 {
        match opt(&resolve_path(path(url))) {
            Some(p) => path_str(p),
            None => return lg.error(&format!("{name}: failed to resolve path:\n  {url}")),
        }
    } else {
        url.to_string()
    };
    let check_diff = || {
        if has_diff(repo_p()) != 0 {
            lg.warning(&format!("{name}: repository has local changes:\n  {repo}"));
        }
    };
    let checkout = |rev: &str| -> Lio<()> {
        lg.info(&format!("{name}: checking out revision '{rev}'"));
        lg.replay(checkout_detach(lstr(rev), repo_p(), empty_log()))?;
        // Untracked files in tracked folders are removed: leftovers (e.g. stale `.hash` files)
        // would be trusted.
        lg.replay(git_clean(repo_p(), empty_log()))?;
        check_diff();
        Ok(())
    };
    let head = || opt(&get_head_revision_q(repo_p())).map(|r| str_of(r).to_string());
    if git_exists(repo_p()) != 0 {
        // The URL may change without a `lake update`: the remote follows it.
        match opt(&get_remote_url(lstr(remote), repo_p())) {
            Some(old) => {
                let old = str_of(old);
                if old != url {
                    lg.info(&format!(
                        "{name}: remote URL changed\n  old: {old}\n  new: {url}"
                    ));
                    lg.replay(set_remote_url(
                        lstr(remote),
                        lstr(&url),
                        repo_p(),
                        empty_log(),
                    ))?;
                }
            }
            None => {
                lg.replay(add_remote(lstr(remote), lstr(&url), repo_p(), empty_log()))?;
            }
        }
        // No fetch when already on the revision (works offline).
        if head().as_deref() == Some(rev.as_str()) {
            check_diff();
            return Ok(());
        }
        if is_full_sha1(&lstr(&rev)) != 0 && opt(&find_commit(lstr(&rev), repo_p())).is_some() {
            return checkout(&rev);
        }
    } else {
        lg.info(&format!("{name}: materializing new dependency"));
        lg.io(create_dir_all(repo_p()))?;
        lg.replay(quiet_init(repo_p(), empty_log()))?;
        lg.replay(add_remote(lstr(remote), lstr(&url), repo_p(), empty_log()))?;
    }
    lg.info(&format!("{name}: fetching revision '{rev}' from {url}"));
    let fetched = lg.replay(fetch_revision(
        repo_p(),
        lstr(remote),
        lstr(&rev),
        empty_log(),
    ))?;
    let Some(new_rev) = opt(&fetched).map(|r| str_of(r).to_string()) else {
        return lg.error(&format!(
            "{name}: failed to fetch the package revision\n  {rev}\nfrom the Git repository at\n  {url}"
        ));
    };
    if head().as_deref() == Some(new_rev.as_str()) {
        // E.g. a new tag on the old revision.
        check_diff();
        return Ok(());
    }
    checkout(&new_rev)?;
    // Unreachable references and objects are pruned so the repository does not keep growing.
    lg.replay(prune_remote(lstr(remote), repo_p(), empty_log()))?;
    lg.replay(gc_auto(repo_p(), empty_log()))?;
    Ok(())
}

// ----- MaterializedDep

fn mat_entry(d: &Obj) -> &Obj {
    field(d, 4)
}

/// `Lake.MaterializedDep.name`.
#[lean_obj::lean_export("Lake.MaterializedDep.name", boxed)]
pub fn name(d: &Obj) -> Obj {
    field(mat_entry(d), 0).clone()
}

/// `Lake.MaterializedDep.prettyName`.
#[lean_obj::lean_export("Lake.MaterializedDep.prettyName")]
pub fn pretty_name(d: Obj) -> LString {
    lstr(&name_raw(field(mat_entry(&d), 0)))
}

/// `Lake.MaterializedDep.scope`.
#[lean_obj::lean_export("Lake.MaterializedDep.scope", boxed)]
pub fn scope(d: &Obj) -> LString {
    LString::cast_ref(field(mat_entry(d), 1)).clone()
}

/// `Lake.MaterializedDep.relManifestFile?`.
#[lean_obj::lean_export("Lake.MaterializedDep.relManifestFile?", boxed)]
pub fn rel_manifest_file_q(d: &Obj) -> Obj {
    field(mat_entry(d), 3).clone()
}

/// `Lake.MaterializedDep.relManifestFile`: `relManifestFile?`, else `lake-manifest.json`.
#[lean_obj::lean_export("Lake.MaterializedDep.relManifestFile", boxed)]
pub fn rel_manifest_file(d: &Obj) -> FilePath {
    match opt(field(mat_entry(d), 3)) {
        Some(p) => FilePath::cast_ref(p).clone(),
        None => path(DEFAULT_MANIFEST_FILE),
    }
}

/// `Lake.MaterializedDep.manifestFile`: `pkgDir / relManifestFile`.
#[lean_obj::lean_export("Lake.MaterializedDep.manifestFile")]
pub fn manifest_file(d: Obj) -> FilePath {
    let rel = rel_manifest_file(&d);
    path(&join_rel(&path_str(field(&d, 0)), &path_str(rel.as_obj())))
}

/// `Lake.MaterializedDep.relConfigFile`.
#[lean_obj::lean_export("Lake.MaterializedDep.relConfigFile", boxed)]
pub fn rel_config_file(d: &Obj) -> FilePath {
    FilePath::cast_ref(field(mat_entry(d), 2)).clone()
}

/// `Lake.MaterializedDep.configFile`: `pkgDir / relConfigFile`.
#[lean_obj::lean_export("Lake.MaterializedDep.configFile")]
pub fn config_file(d: Obj) -> FilePath {
    let rel = path_str(field(mat_entry(&d), 2));
    path(&join_rel(&path_str(field(&d, 0)), &rel))
}

/// `Lake.MaterializedDep.fixedToolchain`: the loaded manifest's, else `false`.
#[lean_obj::lean_export("Lake.MaterializedDep.fixedToolchain", boxed)]
pub fn fixed_toolchain(d: &Obj) -> bool {
    let m = ctor(field(d, 3));
    m.tag() == 1 && ctor(m.field(0)).u8(0) != 0
}

/// A `MaterializedDep`.
fn mk_materialized(
    pkg_dir: Obj,
    rel_pkg_dir: &str,
    remote_url: &str,
    manifest: Obj,
    entry: Obj,
) -> Obj {
    Obj::new_ctor(
        0,
        [
            pkg_dir,
            path(rel_pkg_dir).into_obj(),
            lstr(remote_url).into_obj(),
            manifest,
            entry,
        ],
        0,
    )
    .finish()
}

/// `Manifest.load file |>.toBaseIO`: an `Except IO.Error Manifest`.
fn load_manifest_except(file: &str) -> Obj {
    match manifest_load(path(file)) {
        Ok(m) => Obj::new_ctor(1, [m], 0).finish(),
        Err(e) => Obj::new_ctor(0, [e.into_obj()], 0).finish(),
    }
}

/// `Lake.mkPath wsDir relPkgsDir relSrc dirName copy update`: a path dependency's directory, a
/// copy under the packages directory when `copy` (refreshed when `update`).
fn mk_path(
    lg: &Logger,
    ws_dir: &str,
    rel_pkgs_dir: &str,
    rel_src: &str,
    dir_name: &str,
    copy: bool,
    update: bool,
) -> Lio<String> {
    if !copy {
        return Ok(rel_src.to_string());
    }
    let rel_dst = join_rel(rel_pkgs_dir, dir_name);
    let dst = path(&join_rel(ws_dir, &rel_dst));
    if update {
        lg.io(remove_dir_all_if_exists(&dst))?;
    } else if path_exists(&dst) != 0 {
        return Ok(rel_dst);
    }
    let src = path(&join_rel(ws_dir, rel_src));
    lg.io(copy_dir_all(src, dst))?;
    Ok(rel_dst)
}

/// A `PackageEntry` with its defaults (`configFile := defaultConfigFile`, no manifest file).
fn mk_entry(name: &Obj, scope: &Obj, inherited: bool, src: Obj) -> Obj {
    Obj::new_ctor(
        0,
        [
            name.clone(),
            scope.clone(),
            path(DEFAULT_CONFIG_FILE).into_obj(),
            none(),
            src,
        ],
        1,
    )
    .u8(0, inherited as u8)
    .finish()
}

fn path_src(dir: &str, copy: bool) -> Obj {
    Obj::new_ctor(0, [path(dir).into_obj()], 1)
        .u8(0, copy as u8)
        .finish()
}

fn git_src(url: &str, rev: &str, input_rev: Option<&Obj>, sub_dir: Option<&Obj>) -> Obj {
    Obj::new_ctor(
        1,
        [
            lstr(url).into_obj(),
            lstr(rev).into_obj(),
            input_rev.cloned().map(some).unwrap_or_else(none),
            sub_dir.cloned().map(some).unwrap_or_else(none),
        ],
        0,
    )
    .finish()
}

// ----- Dependency.materialize

/// The context of `Dependency.materialize`.
struct DepCtx<'a> {
    lg: &'a Logger<'a>,
    dep: &'a Obj,
    inherited: bool,
    lake_env: &'a Obj,
    ws_dir: String,
}

impl DepCtx<'_> {
    /// `mkDep name relPkgDir remoteUrl src`.
    fn mk_dep(&self, name: &str, rel_pkg_dir: &str, remote_url: &str, src: Obj) -> Lio<Obj> {
        let pkg_dir = join_rel(&self.ws_dir, rel_pkg_dir);
        let Some(pkg_dir) = opt(&resolve_path(path(&pkg_dir))).cloned() else {
            return self
                .lg
                .error(&format!("{name}: package directory not found: {pkg_dir}"));
        };
        let manifest = load_manifest_except(&join_rel(&path_str(&pkg_dir), DEFAULT_MANIFEST_FILE));
        let entry = mk_entry(field(self.dep, 0), field(self.dep, 1), self.inherited, src);
        Ok(mk_materialized(
            pkg_dir,
            rel_pkg_dir,
            remote_url,
            manifest,
            entry,
        ))
    }

    /// `materializeGit name relPkgDir gitUrl remoteUrl inputRev? subDir?`.
    fn materialize_git(
        &self,
        name: &str,
        rel_pkg_dir: &str,
        git_url: &str,
        remote_url: &str,
        input_rev: Option<&Obj>,
        sub_dir: Option<&Obj>,
    ) -> Lio<Obj> {
        let git_dir = join_rel(&self.ws_dir, rel_pkg_dir);
        let git_url =
            pkg_url(self.lake_env, field(self.dep, 0)).unwrap_or_else(|| git_url.to_string());
        materialize_git_repo(self.lg, name, &git_dir, &git_url, input_rev.map(str_of))?;
        let rev = self
            .lg
            .replay(get_head_revision(path(&git_dir), empty_log()))?;
        let rel_pkg_dir = match sub_dir {
            Some(s) => join_rel(rel_pkg_dir, &path_str(s)),
            None => rel_pkg_dir.to_string(),
        };
        let src = git_src(&git_url, str_of(&rev), input_rev, sub_dir);
        self.mk_dep(name, &rel_pkg_dir, remote_url, src)
    }
}

/// `dep.fullName`: `<scope>/<prettyName>`.
fn dep_full_name(dep: &Obj) -> String {
    format!("{}/{}", str_of(field(dep, 1)), name_raw(field(dep, 0)))
}

/// `Lake.pkgNotIndexed dep`.
fn pkg_not_indexed(dep: &Obj) -> String {
    let version = field(dep, 2);
    let (lean_ver, toml_ver) = match version.ctor().map(|c| c.tag()) {
        Some(1) => {
            let rev = quote(str_of(field(version, 0)));
            (format!(" @ {rev}"), format!("\n    rev = {rev}"))
        }
        Some(2) => {
            let ver = quote(str_of(field(field(version, 0), 0)));
            (format!(" @ {ver}"), format!("\n    version = {ver}"))
        }
        _ => (String::new(), String::new()),
    };
    let scope = str_of(field(dep, 1));
    let name = name_raw(field(dep, 0));
    format!(
        "{}: package not found on Reservoir.\n\n  If the package is on GitHub, you can add a Git source. For example:\n\n    require ...\n      from git \"https://github.com/{scope}/{name}\"{lean_ver}\n\n  or, if using TOML:\n\n    [[require]]\n    git = \"https://github.com/{scope}/{name}\"{toml_ver}\n    ...\n",
        dep_full_name(dep)
    )
}

/// `repr` of a string (`String.quote`).
fn quote(s: &str) -> String {
    slean_init::core_data::init::data::repr::string_quote(lstr(s))
        .as_str()
        .to_string()
}

/// A `toLogT`-lifted `LogIO` result: its log replayed, then `Ok(value)` or `Err(())` for a
/// failure (which does not fail the caller).
fn replay_to_log_t(lg: &Logger, r: Obj) -> Result<Obj, ()> {
    let c = ctor(&r);
    for e in LArray::<Obj>::cast_ref(c.field(1)).iter() {
        lg.entry(e.clone());
    }
    if c.tag() == 0 {
        Ok(c.field(0).clone())
    } else {
        Err(())
    }
}

/// `Lake.Dependency.materialize dep inherited lakeEnv wsDir relPkgsDir relParentDir`: a
/// configuration dependency, a Git one updated to its input revision.
#[lean_obj::lean_export("Lake.Dependency.materialize", io, boxed)]
pub fn dependency_materialize(
    dep: Obj,
    inherited: bool,
    lake_env: Obj,
    ws_dir: FilePath,
    rel_pkgs_dir: FilePath,
    rel_parent_dir: FilePath,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let ctx = DepCtx {
        lg: &lg,
        dep: &dep,
        inherited,
        lake_env: &lake_env,
        ws_dir: path_str(ws_dir.as_obj()),
    };
    let rel_pkgs_dir = path_str(rel_pkgs_dir.as_obj());
    let rel_parent_dir = path_str(rel_parent_dir.as_obj());
    let pretty = name_raw(field(&dep, 0));
    let r = (|| -> Lio<Obj> {
        if let Some(src) = opt(field(&dep, 3)) {
            let s = ctor(src);
            if s.tag() == 0 {
                let copy = s.u8(0) != 0;
                let rel_src = join_rel(&rel_parent_dir, &path_str(s.field(0)));
                let rel_path = mk_path(
                    &lg,
                    &ctx.ws_dir,
                    &rel_pkgs_dir,
                    &rel_src,
                    &pretty,
                    copy,
                    true,
                )?;
                return ctx.mk_dep(&pretty, &rel_path, "", path_src(&rel_src, copy));
            }
            let url = str_of(s.field(0));
            let repo_url = filter_url(url).unwrap_or_default();
            return ctx.materialize_git(
                &pretty,
                &join_rel(&rel_pkgs_dir, &pretty),
                url,
                &repo_url,
                opt(s.field(1)),
                opt(s.field(2)),
            );
        }
        let scope = str_of(field(&dep, 1));
        if scope.is_empty() {
            return lg.error(&format!(
                "{pretty}: ill-formed dependency: dependency is missing a source and is missing a scope for Reservoir"
            ));
        }
        let full_name = dep_full_name(&dep);
        let reservoir_name = lstr(&pretty);
        let fetched = replay_to_log_t(
            &lg,
            fetch_pkg(lake_env.clone(), lstr(scope), &reservoir_name, empty_log()),
        );
        let pkg = match fetched.as_ref().map(opt) {
            Ok(Some(pkg)) => (*pkg).clone(),
            Ok(None) => return lg.error(&pkg_not_indexed(&dep)),
            Err(()) => {
                return lg.error(&format!(
                    "{full_name}: could not materialize package: this may be a transient error or a bug in Lake or Reservoir"
                ));
            }
        };
        let rel_pkg_dir = join_rel(&rel_pkgs_dir, str_of(field(&pkg, 0)));
        let pkg_full_name = str_of(field(&pkg, 1)).to_string();
        // `pkg.gitSrc?`: the first Git source.
        let git = LArray::<Obj>::cast_ref(field(&pkg, 2))
            .iter()
            .find(|s| ctor(s).tag() == 0)
            .cloned();
        let Some(git) = git else {
            return lg.error(&format!(
                "{pkg_full_name}: Git source not found on Reservoir"
            ));
        };
        let (url, github_url, default_branch, sub_dir) = (
            str_of(field(&git, 1)).to_string(),
            opt(field(&git, 2)).map(|u| str_of(u).to_string()),
            opt(field(&git, 3)).cloned(),
            opt(field(&git, 4)).cloned(),
        );
        let version = field(&dep, 2);
        let rev: Option<Obj> = match version.ctor().map(|c| c.tag()) {
            Some(1) => Some(field(version, 0).clone()),
            Some(2) => {
                let range = field(version, 0);
                let vers = replay_to_log_t(
                    &lg,
                    fetch_pkg_versions(lake_env.clone(), lstr(scope), &reservoir_name, empty_log()),
                );
                let Ok(vers) = vers else {
                    return lg.error(&format!(
                        "{full_name}: could not fetch package versions: this may be a transient error or a bug in Lake or Reservoir"
                    ));
                };
                let found = LArray::<Obj>::cast_ref(&vers)
                    .iter()
                    .find(|v| ver_range_test(range, field(v, 0)) != 0)
                    .cloned();
                let Some(ver) = found else {
                    return lg.error(&format!(
                        "{full_name}: version `{}` not found on Reservoir",
                        str_of(field(range, 0))
                    ));
                };
                lg.info(&format!(
                    "{full_name}: using version `{}` at revision `{}`",
                    std_ver_to_string(field(&ver, 0).clone()).as_str(),
                    str_of(field(&ver, 1))
                ));
                Some(field(&ver, 1).clone())
            }
            _ => default_branch,
        };
        ctx.materialize_git(
            &pkg_full_name,
            &rel_pkg_dir,
            &url,
            &github_url.unwrap_or_default(),
            rev.as_ref(),
            sub_dir.as_ref(),
        )
    })();
    r.map_err(|()| Obj::boxed(0))
}

// ----- PackageEntry.materialize

/// `Lake.PackageEntry.materialize manifestEntry lakeEnv wsDir relPkgsDir`: a manifest entry,
/// cloned and/or checked out as necessary.
#[lean_obj::lean_export("Lake.PackageEntry.materialize", io, boxed)]
pub fn package_entry_materialize(
    entry: Obj,
    lake_env: &Obj,
    ws_dir: FilePath,
    rel_pkgs_dir: FilePath,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let ws_dir = path_str(ws_dir.as_obj());
    let rel_pkgs_dir = path_str(rel_pkgs_dir.as_obj());
    let pretty = name_raw(field(&entry, 0));
    let mk_dep = |rel_pkg_dir: &str, remote_url: &str| -> Lio<Obj> {
        let pkg_dir = join_rel(&ws_dir, rel_pkg_dir);
        let Some(pkg_dir) = opt(&resolve_path(path(&pkg_dir))).cloned() else {
            return lg.error(&format!("{pretty}: package directory not found: {pkg_dir}"));
        };
        let manifest = match opt(field(&entry, 3)) {
            Some(file) => load_manifest_except(&join_rel(&path_str(&pkg_dir), &path_str(file))),
            None => {
                let e = IoError::no_file_or_directory(lstr(""), 0, lstr(""));
                Obj::new_ctor(0, [e.into_obj()], 0).finish()
            }
        };
        Ok(mk_materialized(
            pkg_dir,
            rel_pkg_dir,
            remote_url,
            manifest,
            entry.clone(),
        ))
    };
    let r = (|| -> Lio<Obj> {
        let src = ctor(field(&entry, 4));
        if src.tag() == 0 {
            let copy = src.u8(0) != 0;
            let rel_src = path_str(src.field(0));
            let rel_path = mk_path(&lg, &ws_dir, &rel_pkgs_dir, &rel_src, &pretty, copy, false)?;
            return mk_dep(&rel_path, "");
        }
        let rel_git_dir = join_rel(&rel_pkgs_dir, &pretty);
        let repo = join_rel(&ws_dir, &rel_git_dir);
        let url =
            pkg_url(lake_env, field(&entry, 0)).unwrap_or_else(|| str_of(src.field(0)).to_string());
        materialize_git_repo(&lg, &pretty, &repo, &url, Some(str_of(src.field(1))))?;
        let rel_pkg_dir = match opt(src.field(3)) {
            Some(s) => join_rel(&rel_git_dir, &path_str(s)),
            None => rel_git_dir,
        };
        mk_dep(&rel_pkg_dir, &filter_url(&url).unwrap_or_default())
    })();
    r.map_err(|()| Obj::boxed(0))
}
