//! spec 031 FR113: a workspace loaded natively, when what Lake's `loadWorkspace` would do for it
//! is to read it: the root package and every package its manifest lists configured by
//! `lakefile.toml` (read by the native TOML reader, `crate::toml::read`), the manifest present and
//! current, every Git dependency checked out at its manifest revision with its `origin` at the
//! manifest's URL. The workspace is built by Lake's own steps (`loadWorkspaceRoot`,
//! `Manifest.load?`, `addDepPackage'`, `setDepIdxs`, `updateDepPkgs`, in `resolveDepsCore`'s
//! order: `src/lake/Lake/Load/Workspace.lean`, `Resolve.lean`, `Materialize.lean`), with the
//! dependencies materialized by reading alone, so it is the `Workspace` and the log Lake's load
//! makes. Anything else falls back to Lake's own load, unchanged ([`Fallback`]): a `lakefile.lean`
//! anywhere, no manifest or a stale one, a command-line option beyond the common ones, a
//! dependency Lake would clone, fetch, check out, copy or re-point, a package override, a load
//! that fails (Lake reports it).
//!
//! Nothing is written: the log is kept until the load succeeds (a fallback leaves none), and the
//! only state set is the one Lake's load sets first too (`Lean.searchPathRef`, by
//! `loadWorkspaceRoot`; spec 031 FR63's git queries).

#![forbid(unsafe_code)]

use super::resolve::{
    add_dep_package_log, array, entry_name, field, git_entry_repos, map_find, map_insert, name_eq,
    opt, path_str, pkg_base_name, pkg_dep_configs, set_dep_idxs, str_of, update_dep_pkgs, ws_dir,
    ws_packages, ws_size,
};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::OptionApi as _;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::lake::config::dependency::{Dependency, DependencyApi as _, DependencySrcView};
use lean_types::lake::load::manifest::{PackageEntry, PackageEntryApi as _, PackageEntrySrcView};
use lean_types::names;
use std::path::PathBuf;

lean_obj::import! {
    /// `Lake.Workspace.relPkgsDir`
    fn ws_rel_pkgs_dir(ws: &Obj) -> FilePath = "l_Lake_Workspace_relPkgsDir";
    /// `Lake.mkRelPathString`
    fn mk_rel_path_string(p: FilePath) -> LString = "l_Lake_mkRelPathString";
    /// `Lean.mkNameMap`
    fn mk_name_map(e: Obj) -> Obj = "l_Lean_mkNameMap";
}

/// Why a workspace is loaded by Lake's own load instead.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fallback {
    /// A load option the native load does not model (`-R`, `-U`, `-K`, `--packages`, ...).
    Option(&'static str),
    /// A package configured by `lakefile.lean` (or with a `lakefile.lean` beside its TOML file).
    LeanConfig(String),
    /// A package without a `lakefile.toml` Lake would read.
    NoTomlConfig(String),
    /// No manifest (Lake resolves the dependencies and writes one).
    NoManifest,
    /// A manifest Lake would not use as it is: unreadable, from another packages directory, out of
    /// date with the root's requirements, missing an entry, with overrides beside it.
    StaleManifest(String),
    /// A dependency Lake would materialize by writing: clone, fetch, check out, re-point, copy.
    Materialize(String),
    /// A step of Lake's load that fails (its error is Lake's to report).
    LoadFailed(String),
}

impl std::fmt::Display for Fallback {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Fallback::Option(o) => write!(f, "option {o}"),
            Fallback::LeanConfig(p) => write!(f, "lakefile.lean: {p}"),
            Fallback::NoTomlConfig(p) => write!(f, "no lakefile.toml: {p}"),
            Fallback::NoManifest => write!(f, "no manifest"),
            Fallback::StaleManifest(why) => write!(f, "manifest: {why}"),
            Fallback::Materialize(why) => write!(f, "materialize: {why}"),
            Fallback::LoadFailed(why) => write!(f, "load failed: {why}"),
        }
    }
}

impl Fallback {
    /// The fallback's kind, for counts (`cargo xtask lake-catalog-check`).
    pub fn kind(&self) -> &'static str {
        match self {
            Fallback::Option(_) => "option",
            Fallback::LeanConfig(_) => "lakefile.lean",
            Fallback::NoTomlConfig(_) => "no lakefile.toml",
            Fallback::NoManifest => "no manifest",
            Fallback::StaleManifest(_) => "stale manifest",
            Fallback::Materialize(_) => "materialize",
            Fallback::LoadFailed(_) => "load failed",
        }
    }
}

/// What a native load read: files (their contents), paths it found absent, directories it
/// resolved, and Git repositories it queried (`HEAD`, `origin`'s URL, `git diff`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Input {
    File(PathBuf),
    Absent(PathBuf),
    Dir(PathBuf),
    Git(PathBuf),
}

impl std::fmt::Display for Input {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Input::File(p) => write!(f, "file {}", p.display()),
            Input::Absent(p) => write!(f, "absent {}", p.display()),
            Input::Dir(p) => write!(f, "dir {}", p.display()),
            Input::Git(p) => write!(f, "git {}", p.display()),
        }
    }
}

/// A workspace loaded natively: Lake's `Workspace`, the log entries Lake's load logs (to replay),
/// and what it read.
pub struct Loaded {
    pub ws: Obj,
    pub log: Vec<Obj>,
    pub inputs: Vec<Input>,
}

/// Whether `p` exists (`System.FilePath.pathExists`), observed (spec 031 FR106). The native load's
/// file-system probes are this and [`resolve`]; its reads are Lake's own (`IO.FS.readFile` of the
/// configuration files, `Manifest.load?`) and the Git queries (`crate::util::git`).
fn exists(p: &str) -> bool {
    crate::plan::obs::exists(p)
}

/// `resolvePath? p`: the canonical path, when it exists.
fn resolve(p: &str) -> Option<String> {
    use lean_types::containers::OptionApi;
    crate::util::io::resolve_path_q(FilePath::mk(LString::new(p)))
        .get()
        .map(|p| p.to_string().as_str().to_string())
}

/// The state of a native load.
struct Native {
    log: Vec<Obj>,
    inputs: Vec<Input>,
}

impl Native {
    /// A `LogIO` result (`EResult`): its value, its log's entries kept; a failure falls back.
    fn step(&mut self, r: Obj, what: impl FnOnce() -> String) -> Result<Obj, Fallback> {
        let c = r.ctor().expect("an EResult");
        if c.tag() != 0 {
            return Err(Fallback::LoadFailed(what()));
        }
        self.log.extend(array(c.field(1)).iter().cloned());
        Ok(c.field(0).clone())
    }

    /// A package directory's configuration: `lakefile.toml` as `resolveConfigFile` finds it for
    /// `relConfigFile` (`lakefile`, or the file itself), with no `lakefile.lean` beside it.
    fn check_config(&mut self, pkg_dir: &str, rel_config: &str) -> Result<(), Fallback> {
        let lean = crate::load::resolve::join_rel(pkg_dir, "lakefile.lean");
        if resolve(&lean).is_some() {
            return Err(Fallback::LeanConfig(lean));
        }
        let toml = match rel_config {
            "lakefile" | "lakefile.toml" => {
                crate::load::resolve::join_rel(pkg_dir, "lakefile.toml")
            }
            "lakefile.lean" => return Err(Fallback::LeanConfig(lean)),
            other => return Err(Fallback::NoTomlConfig(format!("{pkg_dir}: {other}"))),
        };
        if resolve(&toml).is_none() {
            return Err(Fallback::NoTomlConfig(toml));
        }
        self.inputs.push(Input::Absent(lean.into()));
        self.inputs.push(Input::File(toml.into()));
        Ok(())
    }
}

/// The load configuration's options the native load models: the common ones only.
fn check_options(cfg: &lean_obj::Ctor<'_>) -> Result<(), Fallback> {
    let empty_array = |i: usize| array(cfg.field(i)).is_empty();
    // `NameMap`/`Options` (an `RBMap`/`KVMap`'s tree): its leaf when empty.
    let empty_map = |o: &Obj| o.is_scalar() || o.ctor().is_some_and(|c| c.num_objs() == 0);
    let s = |i: usize| str_of(cfg.field(i)).to_string();
    if cfg.u8(0) != 0 {
        return Err(Fallback::Option("-R/--reconfigure"));
    }
    if cfg.u8(1) != 0 {
        return Err(Fallback::Option("-U/--update"));
    }
    if !empty_array(11) {
        return Err(Fallback::Option("--packages (package overrides)"));
    }
    if !empty_map(cfg.field(12)) {
        return Err(Fallback::Option("-K (package configuration options)"));
    }
    // `Options` is a `KVMap`: its list of entries.
    if !empty_list_or_map(cfg.field(13)) {
        return Err(Fallback::Option("Lean options"));
    }
    if !cfg.field(4).is_scalar() {
        return Err(Fallback::Option("a package name"));
    }
    if path_str(cfg.field(5)) != "." {
        return Err(Fallback::Option("a package directory"));
    }
    if !matches!(
        path_str(cfg.field(7)).as_str(),
        "lakefile" | "lakefile.toml"
    ) {
        return Err(Fallback::Option("-f (configuration file)"));
    }
    if opt(cfg.field(9)).is_some() {
        return Err(Fallback::Option("a configuration language"));
    }
    if path_str(cfg.field(10)) != "lake-manifest.json" {
        return Err(Fallback::Option("a manifest file"));
    }
    if !s(14).is_empty() || !s(15).is_empty() {
        return Err(Fallback::Option("a scope or remote URL"));
    }
    // `lakeEnv.pkgUrlMap` (`LAKE_PKG_URL_MAP`): every Git dependency's URL may change.
    if !empty_map({
        use lean_types::lake::config::env::{Env, EnvApi};
        Env::cast_ref(cfg.field(0)).pkg_url_map()
    }) {
        return Err(Fallback::Option("LAKE_PKG_URL_MAP"));
    }
    Ok(())
}

/// Whether an `Options` value (a `KVMap`, the structure of its `NameMap`, or its entries' list)
/// holds no entry.
fn empty_list_or_map(o: &Obj) -> bool {
    match o.ctor() {
        None => true,
        Some(c) if c.num_objs() == 0 => true,
        // `Lean.Options` (`KVMap`): a structure over its map.
        Some(c) if c.num_objs() == 1 => empty_list_or_map(c.field(0)),
        Some(_) => false,
    }
}

/// `Lake.loadWorkspace config`, natively, or why Lake's own load must run.
pub fn load(config: &Obj) -> Result<Loaded, Fallback> {
    let cfg = config.ctor().expect("a LoadConfig");
    check_options(&cfg)?;
    let mut n = Native {
        log: Vec::new(),
        inputs: Vec::new(),
    };
    let ws_dir_s = path_str(cfg.field(2));
    n.check_config(&ws_dir_s, &path_str(cfg.field(7)))?;
    let manifest_file = crate::load::resolve::join_rel(&ws_dir_s, "lake-manifest.json");
    // `loadWorkspaceRoot config`: the root package, its `lakefile.toml` read natively.
    let ws = n.step(
        super::workspace::load_workspace_root(config.clone(), LArray::<Obj>::new().into_obj()),
        || "root package".into(),
    )?;
    if let Some(p) = lake_config_file(cfg.field(0)) {
        n.inputs.push(if exists(&p) {
            Input::File(p.into())
        } else {
            Input::Absent(p.into())
        });
    }
    // `Manifest.load? ws.manifestFile`.
    let manifest =
        match crate::load::manifest::manifest_load_q(FilePath::mk(LString::new(&manifest_file))) {
            Ok(m) => match lean_types::containers::OptionApi::get(&m) {
                Some(m) => m.clone(),
                None => return Err(Fallback::NoManifest),
            },
            Err(e) => {
                let e = slean_init::system::init::system::io_error::to_string(e);
                return Err(Fallback::StaleManifest(format!(
                    "unreadable: {}",
                    e.as_str()
                )));
            }
        };
    n.inputs.push(Input::File(manifest_file.into()));
    let ws = materialize_deps(&mut n, ws, &manifest)?;
    Ok(Loaded {
        ws,
        log: n.log,
        inputs: n.inputs,
    })
}

/// `lakeEnv.lakeConfig?`: the Lake configuration file `loadLakeConfig` reads, when any.
fn lake_config_file(lake_env: &Obj) -> Option<String> {
    use lean_types::containers::OptionApi;
    use lean_types::lake::config::env::{Env, EnvApi};
    Env::cast_ref(lake_env)
        .lake_config_q()
        .get()
        .map(|p| p.to_string().as_str().to_string())
}

/// `Lake.Workspace.materializeDeps ws manifest` when every dependency only needs reading.
fn materialize_deps(n: &mut Native, ws: Obj, manifest: &Obj) -> Result<Obj, Fallback> {
    let packages = array(field(manifest, 3));
    let rel_pkgs_dir = ws_rel_pkgs_dir(&ws);
    let expected = mk_rel_path_string(rel_pkgs_dir.clone());
    let packages_dir = opt(field(manifest, 2));
    if !packages.is_empty() && packages_dir.map(path_str).as_deref() != Some(expected.as_str()) {
        return Err(Fallback::StaleManifest("packages directory changed".into()));
    }
    let rel_pkgs_dir = match packages_dir {
        Some(p) => path_str(p),
        None => path_str(rel_pkgs_dir.as_obj()),
    };
    let ws_dir_s = path_str(ws_dir(&ws).as_obj());
    let mut pkg_entries = mk_name_map(Obj::boxed(0));
    let entries: Vec<Obj> = packages.iter().cloned().collect();
    for entry in &entries {
        pkg_entries = map_insert(pkg_entries, entry_name(entry), entry.clone());
    }
    let root = ws_packages(&ws).get(0).expect("the root").clone();
    validate_manifest(&pkg_entries, pkg_dep_configs(&root))?;
    // `ws.packageOverridesFile`: `.lake/package-overrides.json` (`Manifest.tryLoadEntries`).
    let lake_dir = crate::load::resolve::join_rel(&ws_dir_s, slean_base::layout::LAKE_DIR);
    let overrides = crate::load::resolve::join_rel(&lake_dir, "package-overrides.json");
    if exists(&overrides) {
        return Err(Fallback::StaleManifest("package overrides".into()));
    }
    n.inputs.push(Input::Absent(overrides.into()));
    if entries.is_empty() && !pkg_dep_configs(&root).is_empty() {
        return Err(Fallback::StaleManifest("missing manifest".into()));
    }
    // spec 031 FR63: a package that a `lakefile.lean` configures leaves the load to Lake, which would ask
    // git everything again: looked for first.
    for entry in &entries {
        if let Some(lean) = lean_config(entry, &ws_dir_s, &rel_pkgs_dir) {
            return Err(Fallback::LeanConfig(lean));
        }
    }
    // Each Git dependency's queries, started at once.
    crate::util::git_prefetch::start(git_entry_repos(&entries, &ws_dir_s, &rel_pkgs_dir));
    // `resolveDepsCore`: breadth first from the root, each package's dependencies in reverse.
    let mut ws = ws;
    let (mut i, mut next) = (0, ws_size(&ws));
    loop {
        let pkg = ws_packages(&ws).get(i).expect("a package index").clone();
        let deps: Vec<Obj> = pkg_dep_configs(&pkg).iter().cloned().collect();
        let mut dep_idxs = Vec::with_capacity(deps.len());
        for dep in deps.iter().rev() {
            let dep_name = field(dep, 0);
            if let Some(idx) = ws_packages(&ws)
                .iter()
                .position(|p| name_eq(pkg_base_name(p), dep_name))
            {
                dep_idxs.push(idx);
                continue;
            }
            if name_eq(pkg_base_name(&pkg), dep_name) {
                return Err(Fallback::LoadFailed(format!(
                    "{} requires itself",
                    names::unquoted(Name::cast_ref(dep_name))
                )));
            }
            // `field(dep, 4)`: the `[[require]]`'s `options`, the dependency's `lakeOpts`.
            if !field(dep, 4).is_scalar() {
                return Err(Fallback::Option("a dependency's options"));
            }
            let Some(entry) = map_find(&pkg_entries, dep_name) else {
                return Err(Fallback::StaleManifest(format!(
                    "dependency '{}' not in manifest",
                    names::unquoted(Name::cast_ref(dep_name))
                )));
            };
            let mat = materialize(n, &entry, &ws_dir_s, &rel_pkgs_dir)?;
            let ws_idx = ws_size(&ws);
            let r = add_dep_package_log(
                ws,
                &mat,
                field(dep, 4).clone(),
                empty_options(),
                false,
                LArray::<Obj>::new().into_obj(),
            );
            ws = n.step(r, || {
                format!("package {}", names::unquoted(Name::cast_ref(dep_name)))
            })?;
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

/// `Lean.Options.empty`.
fn empty_options() -> Obj {
    slean_lean::lean_globals::lean::data::options::EMPTY
        .get()
        .clone()
        .into_obj()
}

/// `Lake.validateManifest pkgEntries deps`: Lake warns of each entry out of date with the root's
/// requirement, then loads it as the manifest has it; the native load leaves those to Lake.
fn validate_manifest(pkg_entries: &Obj, deps: &LArray<Obj>) -> Result<(), Fallback> {
    for dep in deps.iter() {
        let dep = Dependency::cast_ref(dep);
        let dep_name = names::unquoted(dep.name());
        let stale = |what: &str| Err(Fallback::StaleManifest(format!("{what} of '{dep_name}'")));
        let Some(src) = dep.src_q().get() else {
            continue;
        };
        let Some(entry) = map_find(pkg_entries, dep.name().as_obj()) else {
            continue;
        };
        let entry = PackageEntry::cast_ref(&entry);
        let revision = |r: Option<&LString>| r.map(|r| r.as_str().to_string());
        match (src.view(), entry.src().view()) {
            (
                DependencySrcView::Git { url, rev, .. },
                PackageEntrySrcView::Git {
                    url: entry_url,
                    input_rev_q,
                    ..
                },
            ) => {
                if url.as_bytes() != entry_url.as_bytes() {
                    return stale("git url");
                }
                if revision(rev.get()) != revision(input_rev_q.get()) {
                    return stale("git revision");
                }
            }
            (DependencySrcView::Path { .. }, PackageEntrySrcView::Path { .. }) => {}
            _ => return stale("source kind"),
        }
    }
    Ok(())
}

/// The `lakefile.lean` of the package of the manifest's `entry`, where [`materialize`] finds the package,
/// when it has one.
fn lean_config(entry: &Obj, ws_dir: &str, rel_pkgs_dir: &str) -> Option<String> {
    use crate::load::resolve::join_rel;
    let rel_pkg_dir = match PackageEntry::cast_ref(entry).src().view() {
        PackageEntrySrcView::Path { dir, .. } => path_str(dir.as_obj()),
        PackageEntrySrcView::Git { sub_dir_q, .. } => {
            let repo = join_rel(
                rel_pkgs_dir,
                &names::unquoted(Name::cast_ref(entry_name(entry))),
            );
            match sub_dir_q.get() {
                Some(sub) => join_rel(&repo, &path_str(sub.as_obj())),
                None => repo,
            }
        }
    };
    let lean = join_rel(&join_rel(ws_dir, &rel_pkg_dir), "lakefile.lean");
    exists(&lean).then_some(lean)
}

/// `Lake.PackageEntry.materialize entry` when it only reads: a path dependency in place, or a Git
/// dependency already checked out at the entry's revision with `origin` at its URL. Lake's
/// `materializeGitRepo` then runs `git diff` and warns of local changes, as here.
fn materialize(
    n: &mut Native,
    entry: &Obj,
    ws_dir: &str,
    rel_pkgs_dir: &str,
) -> Result<Obj, Fallback> {
    use crate::load::resolve::join_rel;
    let pretty = names::unquoted(Name::cast_ref(entry_name(entry)));
    // Read through the typed view, whose layout is Lean's (abi-verify): `path`'s `copy` came with
    // Lean v4.35.0, and a read of it by its offset on an older version's object, which has no such
    // byte, stopped every build of a package with a path requirement once it had a manifest.
    let src = PackageEntry::cast_ref(entry).src();
    let (rel_pkg_dir, remote_url) = match src.view() {
        PackageEntrySrcView::Path { dir, copy } => {
            if copy {
                return Err(Fallback::Materialize(format!(
                    "{pretty}: a copied path dependency"
                )));
            }
            (path_str(dir.as_obj()), String::new())
        }
        PackageEntrySrcView::Git {
            url,
            rev,
            sub_dir_q,
            ..
        } => {
            let rel_git_dir = join_rel(rel_pkgs_dir, &pretty);
            let repo = join_rel(ws_dir, &rel_git_dir);
            let (url, rev) = (url.as_str().to_string(), rev.as_str().to_string());
            // `resolveUrl`: a URL naming a local path is resolved (and would be the remote).
            if exists(&url) {
                return Err(Fallback::Materialize(format!(
                    "{pretty}: a local repository URL"
                )));
            }
            let repo_obj = || FilePath::mk(LString::new(&repo)).into_obj();
            if !crate::util::git::git_exists(repo_obj()) {
                return Err(Fallback::Materialize(format!("{pretty}: not cloned")));
            }
            let origin = crate::util::git::get_remote_url_q(LString::new("origin"), repo_obj());
            match lean_types::containers::OptionApi::get(&origin) {
                Some(u) if u.as_str() == url => {}
                Some(_) => {
                    return Err(Fallback::Materialize(format!(
                        "{pretty}: remote URL changed"
                    )));
                }
                None => return Err(Fallback::Materialize(format!("{pretty}: no origin remote"))),
            }
            let head = crate::util::git::get_head_revision_q(repo_obj());
            if lean_types::containers::OptionApi::get(&head).map(|r| r.as_str())
                != Some(rev.as_str())
            {
                return Err(Fallback::Materialize(format!(
                    "{pretty}: HEAD is not the manifest's revision"
                )));
            }
            // `checkDiff`.
            if crate::util::git::has_diff(repo_obj()) {
                let msg = format!("{pretty}: repository has local changes:\n  {repo}");
                n.log.push(
                    Obj::new_ctor(0, [LString::new(&msg).into_obj()], 1)
                        .u8(0, 2)
                        .finish(),
                );
            }
            n.inputs.push(Input::Git(repo.into()));
            let rel_pkg_dir = match sub_dir_q.get() {
                Some(s) => join_rel(&rel_git_dir, &path_str(s.as_obj())),
                None => rel_git_dir,
            };
            let remote = crate::util::git::filter_url_q(LString::new(&url));
            let remote = lean_types::containers::OptionApi::get(&remote)
                .map(|u| u.as_str().to_string())
                .unwrap_or_default();
            (rel_pkg_dir, remote)
        }
    };
    // `mkDep relPkgDir remoteUrl`.
    let joined = join_rel(ws_dir, &rel_pkg_dir);
    let Some(pkg_dir) = resolve(&joined) else {
        return Err(Fallback::LoadFailed(format!(
            "{pretty}: package directory not found: {joined}"
        )));
    };
    n.inputs.push(Input::Dir(pkg_dir.clone().into()));
    n.check_config(
        &pkg_dir,
        &path_str(PackageEntry::cast_ref(entry).config_file().as_obj()),
    )?;
    // `manifest?` is read by updates only (`MaterializedDep.fixedToolchain`, the inherited
    // entries): what `mkDep` holds without a manifest file.
    let no_manifest = {
        use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
        let e = IoError::no_file_or_directory(LString::new(""), 0, LString::new(""));
        Obj::new_ctor(0, [e.into_obj()], 0).finish()
    };
    Ok(Obj::new_ctor(
        0,
        [
            FilePath::mk(LString::new(&pkg_dir)).into_obj(),
            FilePath::mk(LString::new(&rel_pkg_dir)).into_obj(),
            LString::new(&remote_url).into_obj(),
            no_manifest,
            entry.clone(),
        ],
        0,
    )
    .finish())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR113: a package's path dependency, as its manifest has it, is materialized in
    /// place natively, by reading alone, whatever Lean's version keeps of it (Lean v4.33.1's and
    /// v4.34.1's `PackageEntrySrc.path` has no `copy` flag; read at its offset in the object, it
    /// stopped every `lake build` and `lake env` of such a package but the first, which writes the
    /// manifest).
    #[test]
    fn a_path_dependency_is_materialized_in_place() {
        let ws = std::env::temp_dir().join(format!("slean-path-dep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&ws);
        std::fs::create_dir_all(ws.join("dep")).unwrap();
        // (Windows has another form for a real path, which Lake is never given)
        let ws = if cfg!(windows) {
            ws
        } else {
            std::fs::canonicalize(&ws).unwrap()
        };
        std::fs::write(ws.join("dep/lakefile.toml"), "name = \"dep\"\n").unwrap();
        let manifest = ws.join("lake-manifest.json");
        std::fs::write(
            &manifest,
            "{\"version\": \"1.2.0\", \"packagesDir\": \".lake/packages\", \"packages\": \
             [{\"type\": \"path\", \"scope\": \"\", \"name\": \"dep\", \"manifestFile\": \
             \"lake-manifest.json\", \"inherited\": false, \"dir\": \"dep\", \"configFile\": \
             \"lakefile.toml\"}], \"name\": \"p\", \"lakeDir\": \".lake\"}",
        )
        .unwrap();
        let file = FilePath::mk(LString::new(&manifest.to_string_lossy()));
        let m = crate::load::manifest::manifest_load_q(file).unwrap_or_else(|e| {
            panic!(
                "{}",
                slean_init::system::init::system::io_error::to_string(e).as_str()
            )
        });
        let entry = array(field(m.get().expect("a manifest"), 3))
            .get(0)
            .expect("an entry")
            .clone();
        let mut n = Native {
            log: Vec::new(),
            inputs: Vec::new(),
        };
        let dep = materialize(&mut n, &entry, &ws.to_string_lossy(), ".lake/packages")
            .unwrap_or_else(|why| panic!("left to Lake's load: {why}"));
        // (by its real path, as Lake has it: on Windows a directory may have a short name besides)
        let real = resolve(&ws.join("dep").to_string_lossy()).expect("it's there");
        assert_eq!(path_str(field(&dep, 0)), real);
        assert!(n.log.is_empty() && n.inputs.contains(&Input::Dir(real.into())));
        let _ = std::fs::remove_dir_all(&ws);
    }
}
