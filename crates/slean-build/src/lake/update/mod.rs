//! `lake update` natively (spec 031 FR34): ports of Lake's `Workspace.updateAndMaterialize`
//! (Lake/Load/Resolve.lean: `reuseManifest`, `updateAndMaterializeDep`, `addDependencyEntries`,
//! `resolveDepsCore`, `updateToolchain`, `writeManifest`), `updateManifest`
//! (Lake/Load/Workspace.lean) and `Dependency.materialize`/`PackageEntry.materialize`
//! (Lake/Load/Materialize.lean); Copyright Microsoft Corporation and Mac Malone, Apache 2.0.
//!
//! Each package's configuration is decoded here (`lakefile.toml`) or loaded by Lake's loader in this
//! process (`lakefile.lean`, the root's included, FR35), so the update runs inside Lean's `main`.
//! The packages' `post_update` hooks run through the loader too.

use super::config::{Dependency, DependencySrc, PackageConfig};
use super::hash::Name;
use super::ver_range::InputVer;
mod git;
mod manifest;
mod reservoir;
mod toolchain;
pub(crate) use toolchain::StdVer;

use git::{Failed, Log, Repo, filter_url, materialize_git_repo};
use manifest::{Entry, EntrySrc, Manifest};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use toolchain::ToolchainVer;

/// Lake's `joinRelative`, the `/` of Lake's paths: either side `.` gives the other.
pub fn join_rel(a: &str, b: &str) -> String {
    if b == "." {
        a.to_string()
    } else if a == "." || b.starts_with('/') {
        b.to_string()
    } else {
        format!("{a}/{b}")
    }
}

/// A loaded package of the workspace (`Lake.Package`, what the update reads of it).
pub struct Pkg {
    /// `baseName`: the root's configured name; a dependency's name as required.
    pub name: Name,
    pub dir: PathBuf,
    pub rel_dir: String,
    pub rel_config_file: String,
    pub rel_manifest_file: String,
    pub config: PackageConfig,
    pub post_update_hooks: bool,
}

impl Pkg {
    fn pretty(&self) -> String {
        super::workspace::display_unescaped(&self.name)
    }
}

/// `MaterializedDep`.
pub struct MatDep {
    pub pkg_dir: PathBuf,
    pub rel_pkg_dir: String,
    pub remote_url: String,
    /// `manifest?`: the dependency's manifest, or why it did not load (`None`: missing).
    pub manifest: Result<Option<Manifest>, String>,
    pub entry: Entry,
}

impl MatDep {
    fn pretty(&self) -> String {
        super::workspace::display_unescaped(&self.entry.name)
    }
    fn rel_manifest_file(&self) -> String {
        self.entry
            .manifest_file
            .clone()
            .unwrap_or_else(|| "lake-manifest.json".into())
    }
    fn manifest_file(&self) -> PathBuf {
        self.pkg_dir.join(self.rel_manifest_file())
    }
    fn fixed_toolchain(&self) -> bool {
        matches!(&self.manifest, Ok(Some(m)) if m.fixed_toolchain)
    }
}

/// How a package's configuration is loaded: a `lakefile.toml` decoded here, a `lakefile.lean`
/// through Lake's loader (spec 031 FR35).
pub trait Loader {
    /// The configuration of the package at `pkg_dir` (its file `rel_config_file`, resolved), and
    /// whether it declares `post_update` hooks; `Err` when it failed (its errors logged).
    fn load(
        &self,
        ws_dir: &Path,
        dep: &MatDep,
        rel_config_file: &str,
        opts: &[(String, String)],
        pkg_idx: usize,
    ) -> Result<(PackageConfig, bool), Failed>;
}

/// The workspace being updated.
pub struct Ws<'a> {
    pub dir: PathBuf,
    pub rel_pkgs_dir: String,
    pub packages: Vec<Pkg>,
    /// Each package's dependencies (`depIdxs`), by index.
    pub dep_idxs: Vec<Vec<usize>>,
    /// `UpdateT`'s locked entries.
    pub locked: BTreeMap<Name, Entry>,
    pub log: &'a dyn Log,
    pub loader: &'a dyn Loader,
    /// `LAKE_PKG_URL_MAP` (this port leaves a set map to Lake).
    pub url_map: BTreeMap<String, String>,
}

impl Ws<'_> {
    fn error(&self, msg: &str) -> Failed {
        self.log.log(3, msg);
        Failed
    }

    fn root(&self) -> &Pkg {
        &self.packages[0]
    }

    fn pkgs_dir(&self) -> String {
        join_rel(&self.dir.display().to_string(), &self.rel_pkgs_dir)
    }

    /// `reuseManifest`.
    fn reuse_manifest(
        &mut self,
        to_update: &[Name],
        manifest: Result<Option<Manifest>, String>,
    ) -> Result<(), Failed> {
        let root_name = self.root().pretty();
        let validate = |ws: &Ws, entries: &[Entry]| -> Result<(), Failed> {
            if to_update.is_empty() {
                return Ok(());
            }
            let mut known: Vec<Name> = ws
                .root()
                .config
                .requires
                .iter()
                .map(|d| d.name.clone())
                .collect();
            known.extend(entries.iter().map(|e| e.name.clone()));
            for name in to_update {
                if !known.contains(name) {
                    return Err(ws.error(&format!(
                        "unknown package `{}`",
                        super::workspace::display_unescaped(name)
                    )));
                }
            }
            Ok(())
        };
        match manifest {
            Ok(Some(m)) => {
                validate(self, &m.packages)?;
                if !to_update.is_empty() {
                    for e in &m.packages {
                        if !(e.inherited || to_update.contains(&e.name)) {
                            self.locked.insert(e.name.clone(), e.clone());
                        }
                    }
                }
                if let Some(old) = &m.packages_dir {
                    let old_pkgs_dir = join_rel(&self.dir.display().to_string(), old);
                    let norm = |p: &str| super::workspace::normalize(Path::new(p));
                    if norm(old) != norm(&self.rel_pkgs_dir) && Path::new(&old_pkgs_dir).exists() {
                        let new = self.pkgs_dir();
                        self.log.info(&format!(
                            "workspace packages directory changed; renaming '{old_pkgs_dir}' to '{new}'"
                        ));
                        let renamed = Path::new(&new)
                            .parent()
                            .map_or(Ok(()), std::fs::create_dir_all)
                            .and_then(|()| std::fs::rename(&old_pkgs_dir, &new));
                        if let Err(e) = renamed {
                            return Err(self.error(&format!(
                                "could not rename workspace packages directory: {e}"
                            )));
                        }
                    }
                }
            }
            Ok(None) => {
                validate(self, &[])?;
                self.log.info(&format!(
                    "{root_name}: no previous manifest, creating one from scratch"
                ));
            }
            // spec 031 FR59: only a bare `lake update` goes on without it.
            Err(e) if !to_update.is_empty() => return Err(self.error(&e)),
            Err(e) => self.log.warning(&format!(
                "{root_name}: ignoring previous manifest because it failed to load: {e}"
            )),
        }
        Ok(())
    }

    /// `Dependency.materialize`.
    fn materialize_dep(
        &self,
        dep: &Dependency,
        inherited: bool,
        rel_parent_dir: &str,
    ) -> Result<MatDep, Failed> {
        let pretty = super::workspace::display_unescaped(&dep.name);
        match &dep.src {
            Some(DependencySrc::Path(dir)) => {
                let rel_src = join_rel(rel_parent_dir, &dir.display().to_string());
                let rel_path = self.mk_path(&rel_src, &pretty, dep.copy, true)?;
                self.mk_dep(
                    &pretty,
                    &rel_path,
                    String::new(),
                    Entry {
                        name: dep.name.clone(),
                        scope: dep.scope.clone(),
                        inherited,
                        config_file: "lakefile".into(),
                        manifest_file: None,
                        src: EntrySrc::Path {
                            dir: rel_src.clone(),
                            copy: dep.copy,
                        },
                    },
                    true,
                )
            }
            Some(DependencySrc::Git { url, sub_dir }) => self.materialize_git(
                dep,
                inherited,
                &pretty,
                join_rel(&self.rel_pkgs_dir, &pretty),
                url,
                filter_url(url).unwrap_or_default(),
                dep.rev.clone(),
                sub_dir.clone(),
            ),
            None => self.materialize_reservoir(dep, inherited, &pretty),
        }
    }

    /// spec 031 FR53: `Dependency.materialize` of a requirement with no source: the package
    /// Reservoir knows under the requirement's scope and name, cloned from its Git source into the
    /// packages directory under Reservoir's name, at the requirement's Git revision (`InputVer.git`:
    /// its `rev`, or a `git#<rev>` version), at the revision of the first version Reservoir lists
    /// in its range (`InputVer.ver`), else (`InputVer.none`) at the source's default branch.
    fn materialize_reservoir(
        &self,
        dep: &Dependency,
        inherited: bool,
        pretty: &str,
    ) -> Result<MatDep, Failed> {
        if dep.scope.is_empty() {
            return Err(self.error(&format!(
                "{pretty}: ill-formed dependency: dependency is missing a source and is missing a scope for Reservoir"
            )));
        }
        let full = format!("{}/{pretty}", dep.scope);
        // `dep.version`: the `version`, else the `rev` as a Git revision.
        let version = dep
            .version
            .clone()
            .or_else(|| dep.rev.clone().map(InputVer::Git));
        let pkg = match reservoir::fetch_pkg(&dep.scope, pretty, self.log) {
            Ok(Some(p)) => p,
            Ok(None) => {
                return Err(self.error(&pkg_not_indexed(&full, pretty, version.as_ref())));
            }
            Err(Failed) => {
                return Err(self.error(&format!(
                    "{full}: could not materialize package: this may be a transient error or a bug in Lake or Reservoir"
                )));
            }
        };
        let Some(src) = pkg.git_src.clone() else {
            return Err(self.error(&format!(
                "{}: Git source not found on Reservoir",
                pkg.full_name
            )));
        };
        let rev = match &version {
            None => src.default_branch.clone(),
            Some(InputVer::Git(rev)) => Some(rev.clone()),
            Some(InputVer::Ver(range)) => {
                match reservoir::fetch_pkg_versions(&dep.scope, pretty, self.log) {
                    Ok(vers) => match vers.into_iter().find(|v| range.test(&v.version)) {
                        Some(v) => {
                            self.log.info(&format!(
                                "{full}: using version `{}` at revision `{}`",
                                v.version, v.revision
                            ));
                            Some(v.revision)
                        }
                        None => {
                            return Err(self.error(&format!(
                                "{full}: version `{}` not found on Reservoir",
                                range.text
                            )));
                        }
                    },
                    Err(Failed) => {
                        return Err(self.error(&format!(
                            "{full}: could not fetch package versions: this may be a transient error or a bug in Lake or Reservoir"
                        )));
                    }
                }
            }
        };
        self.materialize_git(
            dep,
            inherited,
            &pkg.full_name,
            join_rel(&self.rel_pkgs_dir, &pkg.name),
            &src.url,
            src.github_url.clone().unwrap_or_default(),
            rev,
            src.sub_dir.clone(),
        )
    }

    /// `materializeGit name relPkgDir gitUrl remoteUrl inputRev? subDir?` (`Dependency.materialize`'s
    /// helper): the repository cloned or updated at the input revision (the URL `LAKE_PKG_URL_MAP`
    /// maps the dependency to, else `git_url`), then its entry at the revision checked out.
    #[allow(clippy::too_many_arguments)]
    fn materialize_git(
        &self,
        dep: &Dependency,
        inherited: bool,
        name: &str,
        rel_git_dir: String,
        git_url: &str,
        remote_url: String,
        input_rev: Option<String>,
        sub_dir: Option<String>,
    ) -> Result<MatDep, Failed> {
        let pretty = super::workspace::display_unescaped(&dep.name);
        let repo = Repo {
            dir: PathBuf::from(join_rel(&self.dir.display().to_string(), &rel_git_dir)),
        };
        let git_url = self
            .url_map
            .get(&pretty)
            .cloned()
            .unwrap_or_else(|| git_url.to_string());
        materialize_git_repo(name, &repo, &git_url, input_rev.as_deref(), self.log)?;
        let Some(rev) = repo.head_revision() else {
            return Err(self.error(&format!(
                "{}: could not resolve 'HEAD' to a commit; the repository may be corrupt, so you may need to remove it and try again",
                repo.dir.display()
            )));
        };
        let rel_pkg_dir = match &sub_dir {
            Some(s) => join_rel(&rel_git_dir, s),
            None => rel_git_dir,
        };
        self.mk_dep(
            name,
            &rel_pkg_dir,
            remote_url,
            Entry {
                name: dep.name.clone(),
                scope: dep.scope.clone(),
                inherited,
                config_file: "lakefile".into(),
                manifest_file: None,
                src: EntrySrc::Git {
                    url: git_url,
                    rev,
                    input_rev,
                    sub_dir,
                },
            },
            true,
        )
    }

    /// `PackageEntry.materialize`.
    fn materialize_entry(&self, entry: &Entry) -> Result<MatDep, Failed> {
        let pretty = super::workspace::display_unescaped(&entry.name);
        match &entry.src {
            EntrySrc::Path { dir, copy } => {
                let rel_path = self.mk_path(dir, &pretty, *copy, false)?;
                self.mk_dep(&pretty, &rel_path, String::new(), entry.clone(), false)
            }
            EntrySrc::Git {
                url, rev, sub_dir, ..
            } => {
                let rel_git_dir = join_rel(&self.rel_pkgs_dir, &pretty);
                let repo = Repo {
                    dir: PathBuf::from(join_rel(&self.dir.display().to_string(), &rel_git_dir)),
                };
                let url = self
                    .url_map
                    .get(&pretty)
                    .cloned()
                    .unwrap_or_else(|| url.clone());
                materialize_git_repo(&pretty, &repo, &url, Some(rev), self.log)?;
                let rel_pkg_dir = match sub_dir {
                    Some(s) => join_rel(&rel_git_dir, s),
                    None => rel_git_dir,
                };
                self.mk_dep(
                    &pretty,
                    &rel_pkg_dir,
                    filter_url(&url).unwrap_or_default(),
                    entry.clone(),
                    false,
                )
            }
        }
    }

    /// `mkPath`: a path dependency's directory, or with `copy` its copy in the packages
    /// directory (made again on an update, kept otherwise).
    fn mk_path(
        &self,
        rel_src: &str,
        dir_name: &str,
        copy: bool,
        update: bool,
    ) -> Result<String, Failed> {
        if !copy {
            return Ok(rel_src.to_string());
        }
        let rel_dst = join_rel(&self.rel_pkgs_dir, dir_name);
        let ws = self.dir.display().to_string();
        let dst = PathBuf::from(join_rel(&ws, &rel_dst));
        if update {
            if let Err(e) = remove_dir_all_if_exists(&dst) {
                return Err(self.error(&e.to_string()));
            }
        } else if dst.exists() {
            return Ok(rel_dst);
        }
        let src = PathBuf::from(join_rel(&ws, rel_src));
        copy_dir_all(&src, &dst).map_err(|e| self.error(&e.to_string()))?;
        Ok(rel_dst)
    }

    /// `mkDep`: the package directory resolved, its manifest read (a fresh dependency's always,
    /// an entry's when it names one).
    fn mk_dep(
        &self,
        name: &str,
        rel_pkg_dir: &str,
        remote_url: String,
        entry: Entry,
        fresh: bool,
    ) -> Result<MatDep, Failed> {
        let pkg_dir = join_rel(&self.dir.display().to_string(), rel_pkg_dir);
        let Ok(pkg_dir) = std::fs::canonicalize(&pkg_dir) else {
            return Err(self.error(&format!("{name}: package directory not found: {pkg_dir}")));
        };
        let file = if fresh {
            Some("lake-manifest.json".to_string())
        } else {
            entry.manifest_file.clone()
        };
        let manifest = match file {
            Some(f) => manifest::load(&pkg_dir.join(f)).map_err(|e| e.msg),
            None => Ok(None),
        };
        Ok(MatDep {
            pkg_dir,
            rel_pkg_dir: rel_pkg_dir.to_string(),
            remote_url,
            manifest,
            entry,
        })
    }

    /// `updateAndMaterializeDep`.
    fn update_and_materialize_dep(
        &mut self,
        pkg_idx: usize,
        dep: &Dependency,
    ) -> Result<MatDep, Failed> {
        if let Some(entry) = self.locked.get(&dep.name).cloned() {
            return self.materialize_entry(&entry);
        }
        let inherited = pkg_idx != 0;
        let rel_pkg_dir = self.packages[pkg_idx].rel_dir.clone();
        let mat = self.materialize_dep(dep, inherited, &rel_pkg_dir)?;
        self.locked
            .insert(mat.entry.name.clone(), mat.entry.clone());
        Ok(mat)
    }

    /// `addDependencyEntries`.
    fn add_dependency_entries(&mut self, dep: &MatDep) {
        match &dep.manifest {
            Ok(Some(m)) => {
                for e in &m.packages {
                    if !self.locked.contains_key(&e.name) {
                        let mut e = e.clone();
                        e.inherited = true;
                        if let EntrySrc::Path { dir, .. } = &mut e.src {
                            *dir = join_rel(&dep.rel_pkg_dir, dir);
                        }
                        self.locked.insert(e.name.clone(), e);
                    }
                }
            }
            Ok(None) => self.log.warning(&format!(
                "{}: ignoring missing manifest:\n  {}",
                dep.pretty(),
                dep.manifest_file().display()
            )),
            Err(e) => self.log.warning(&format!(
                "{}: ignoring manifest because it failed to load: {e}",
                dep.pretty()
            )),
        }
    }

    /// `Workspace.addDepPackage'`: the dependency's configuration file resolved
    /// (`resolveConfigFile`) and loaded, the package added.
    fn add_dep_package(
        &mut self,
        dep: &MatDep,
        opts: &[(String, String)],
    ) -> Result<usize, Failed> {
        let name = dep.pretty();
        let rel = dep.entry.config_file.clone();
        let ext = Path::new(&rel)
            .extension()
            .and_then(|e| e.to_str())
            .map(str::to_string);
        let rel_config_file = match ext.as_deref() {
            Some("lean") | Some("toml") => {
                if !dep.pkg_dir.join(&rel).exists() {
                    return Err(self.error(&format!(
                        "{name}: configuration file not found: {}",
                        dep.pkg_dir.join(&rel).display()
                    )));
                }
                rel
            }
            Some(_) => {
                return Err(self.error(&format!(
                    "{name}: configuration has unsupported file extension: {}",
                    dep.pkg_dir.join(&rel).display()
                )));
            }
            None => {
                let (lean, toml) = (format!("{rel}.lean"), format!("{rel}.toml"));
                let (lean_file, toml_file) = (dep.pkg_dir.join(&lean), dep.pkg_dir.join(&toml));
                if lean_file.exists() {
                    if toml_file.exists() {
                        self.log.info(&format!(
                            "{name}: {lean} and {toml} are both present; using {lean}"
                        ));
                    }
                    lean
                } else if toml_file.exists() {
                    toml
                } else {
                    return Err(self.error(&format!(
                        "{name}: no configuration file with a supported extension:\n{}\n{}",
                        lean_file.display(),
                        toml_file.display()
                    )));
                }
            }
        };
        let idx = self.packages.len();
        let (config, hooks) = self
            .loader
            .load(&self.dir, dep, &rel_config_file, opts, idx)?;
        self.packages.push(Pkg {
            name: dep.entry.name.clone(),
            dir: dep.pkg_dir.clone(),
            rel_dir: dep.rel_pkg_dir.clone(),
            rel_config_file,
            rel_manifest_file: dep.rel_manifest_file(),
            config,
            post_update_hooks: hooks,
        });
        self.dep_idxs.push(Vec::new());
        Ok(idx)
    }

    /// `Workspace.resolveDepsCore` with `updateAndAddDep` (`pinned: None`) or `materializeDeps`'s
    /// `materialize` (`pinned`: the manifest's entries, overrides included): breadth-first from
    /// package `i`, each package's requirements in reverse order.
    fn resolve_deps(
        &mut self,
        mut i: usize,
        mut next: usize,
        pinned: Option<&BTreeMap<Name, Entry>>,
    ) -> Result<(), Failed> {
        loop {
            let requires = self.packages[i].config.requires.clone();
            let mut idxs = Vec::new();
            for dep in requires.iter().rev() {
                if let Some(j) = self.packages.iter().position(|p| p.name == dep.name) {
                    idxs.push(j);
                    continue;
                }
                if self.packages[i].name == dep.name {
                    return Err(self.error(&format!(
                        "{}: package requires itself (or a package with the same name)",
                        self.packages[i].pretty()
                    )));
                }
                let mat = match pinned {
                    None => {
                        let mat = self.update_and_materialize_dep(i, dep)?;
                        self.add_dependency_entries(&mat);
                        mat
                    }
                    Some(entries) => match entries.get(&dep.name) {
                        Some(e) => self.materialize_entry(e)?,
                        None => {
                            let name = super::workspace::display_unescaped(&dep.name);
                            return Err(self.error(&if i == 0 {
                                format!(
                                    "dependency '{name}' not in manifest; use `lake update {name}` to add it"
                                )
                            } else {
                                format!(
                                    "dependency '{name}' of '{}' not in manifest; this suggests that the manifest is corrupt; use `lake update` to generate a new, complete file (warning: this will update ALL workspace dependencies)",
                                    self.packages[i].pretty()
                                )
                            }));
                        }
                    },
                };
                idxs.push(self.add_dep_package(&mat, &dep.opts)?);
            }
            self.dep_idxs[i] = idxs;
            if next < self.packages.len() {
                i = next;
                next += 1;
            } else {
                return Ok(());
            }
        }
    }

    /// `validateManifest`: warnings for the root's requirements whose source changed.
    fn validate_manifest(&self, entries: &BTreeMap<Name, Entry>) {
        for dep in &self.root().config.requires {
            let name = super::workspace::display_unescaped(&dep.name);
            let warn = |what: &str| {
                self.log.warning(&format!(
                    "manifest out of date: {what} of dependency '{name}' changed; use `lake update {name}` to update it"
                ))
            };
            let (Some(src), Some(entry)) = (&dep.src, entries.get(&dep.name)) else {
                continue;
            };
            match (src, &entry.src) {
                (
                    DependencySrc::Git { url, .. },
                    EntrySrc::Git {
                        url: url2,
                        input_rev,
                        ..
                    },
                ) => {
                    if url != url2 {
                        warn("git url");
                    }
                    if &dep.rev != input_rev {
                        warn("git revision");
                    }
                }
                (DependencySrc::Path(_), EntrySrc::Path { .. }) => {}
                _ => warn("source kind (git/path)"),
            }
        }
    }

    /// `Workspace.materializeDeps ws manifest`: the dependencies as the manifest locks them (and
    /// the workspace's `.lake/package-overrides.json`), cloned or checked out as needed.
    pub fn materialize_deps(
        &mut self,
        manifest: Manifest,
        overrides: Vec<Entry>,
    ) -> Result<(), Failed> {
        if !manifest.packages.is_empty()
            && manifest.packages_dir.as_deref() != Some(self.rel_pkgs_dir.as_str())
        {
            self.log.warning(
                "manifest out of date: packages directory changed; use `lake update` to rebuild the manifest (warning: this will update ALL workspace dependencies)",
            );
        }
        if let Some(d) = &manifest.packages_dir {
            self.rel_pkgs_dir = d.clone();
        }
        let mut entries: BTreeMap<Name, Entry> = manifest
            .packages
            .iter()
            .map(|e| (e.name.clone(), e.clone()))
            .collect();
        self.validate_manifest(&entries);
        for e in overrides {
            entries.insert(e.name.clone(), e);
        }
        if entries.is_empty() && !self.root().config.requires.is_empty() {
            return Err(self.error("missing manifest; use `lake update` to generate one"));
        }
        let n = self.packages.len();
        self.resolve_deps(0, n, Some(&entries))
    }

    /// `Workspace.updateToolchain`: `Ok(Some(code))` when the command must exit (a restart).
    fn update_toolchain(
        &self,
        root_deps: &[MatDep],
        restart: &dyn Fn(&ToolchainVer) -> i32,
    ) -> Result<Option<i32>, Failed> {
        let read = |dir: &Path| ToolchainVer::of_dir(dir).map_err(|e| self.error(&e));
        let root_tc = read(&self.dir)?;
        let mut src = self.root().pretty();
        let mut tc = root_tc.clone();
        let mut fixed = self.root().config.fixed_toolchain;
        let mut clashes: Vec<(String, ToolchainVer, bool)> = Vec::new();
        for dep in root_deps {
            let Some(dep_tc) = read(&self.dir.join(&dep.rel_pkg_dir))? else {
                continue;
            };
            let dep_fixed = dep.fixed_toolchain();
            let Some(cur) = tc.clone() else {
                (src, tc, fixed) = (dep.pretty(), Some(dep_tc), dep_fixed);
                continue;
            };
            if dep_fixed {
                if fixed {
                    if cur != dep_tc {
                        clashes.push((dep.pretty(), dep_tc, dep_fixed));
                    }
                } else if cur.le(&dep_tc) {
                    (src, tc, fixed) = (dep.pretty(), Some(dep_tc), dep_fixed);
                } else {
                    clashes.push((dep.pretty(), dep_tc, dep_fixed));
                }
            } else if dep_tc.le(&cur) {
            } else if !fixed && cur.lt(&dep_tc) {
                (src, tc, fixed) = (dep.pretty(), Some(dep_tc), dep_fixed);
            } else {
                clashes.push((dep.pretty(), dep_tc, dep_fixed));
            }
        }
        if !clashes.is_empty() {
            let mut s = "toolchain not updated; multiple toolchain candidates:".to_string();
            let entry = |s: &mut String, tc: &ToolchainVer, src: &str, fixed: bool| {
                let f = if fixed { " (fixed toolchain)" } else { "" };
                s.push_str(&format!("\n  {tc}\n    from {src}{f}"));
            };
            if let Some(tc) = &tc {
                entry(&mut s, tc, &src, fixed);
            }
            for (src, tc, fixed) in &clashes {
                entry(&mut s, tc, src, *fixed);
            }
            self.log.warning(&s);
        } else if let Some(tc) = tc {
            if root_tc.as_ref() == Some(&tc) {
                self.log.info("toolchain not updated; already up-to-date");
                return Ok(None);
            }
            self.log.info(&format!("updating toolchain to '{tc}'"));
            if std::fs::write(self.dir.join("lean-toolchain"), tc.to_string()).is_err() {
                return Err(self.error("could not write lean-toolchain"));
            }
            return Ok(Some(restart(&tc)));
        } else {
            self.log
                .info("toolchain not updated; no toolchain information found");
        }
        Ok(None)
    }

    /// `Workspace.writeManifest`.
    fn write_manifest(&self) -> Result<(), Failed> {
        let root = self.root();
        let packages = self
            .packages
            .iter()
            .filter_map(|p| {
                self.locked.get(&p.name).map(|e| {
                    let mut e = e.clone();
                    e.manifest_file = Some(p.rel_manifest_file.clone());
                    e.config_file = p.rel_config_file.clone();
                    e
                })
            })
            .collect();
        let m = Manifest {
            name: root.name.clone(),
            lake_dir: ".lake".into(),
            packages_dir: Some(self.rel_pkgs_dir.clone()),
            packages,
            fixed_toolchain: root.config.fixed_toolchain,
        };
        std::fs::write(self.dir.join("lake-manifest.json"), m.to_text()).map_err(|e| {
            self.error(&format!(
                "{}: {e}",
                self.dir.join("lake-manifest.json").display()
            ))
        })
    }

    /// `Workspace.updateAndMaterialize`: `Ok(Some(code))` when a toolchain update restarts.
    pub fn update(
        &mut self,
        to_update: &[Name],
        manifest: Result<Option<Manifest>, String>,
        update_toolchain: bool,
        restart: &dyn Fn(&ToolchainVer) -> i32,
    ) -> Result<Option<i32>, Failed> {
        self.reuse_manifest(to_update, manifest)?;
        if update_toolchain {
            let deps: Vec<Dependency> = self.root().config.requires.iter().rev().cloned().collect();
            let mut mat_deps = Vec::new();
            for dep in &deps {
                let opts: serde_json::Map<String, serde_json::Value> = dep
                    .opts
                    .iter()
                    .map(|(k, v)| (k.clone(), serde_json::Value::String(v.clone())))
                    .collect();
                self.log.trace(&format!(
                    "{}: updating '{}' with {}",
                    self.root().pretty(),
                    super::workspace::display_unescaped(&dep.name),
                    super::lean_json::compress(&serde_json::Value::Object(opts))
                ));
                mat_deps.push(self.update_and_materialize_dep(0, dep)?);
            }
            if let Some(code) = self.update_toolchain(&mat_deps, restart)? {
                return Ok(Some(code));
            }
            let start = self.packages.len();
            for (mat, dep) in mat_deps.iter().zip(&deps) {
                self.add_dependency_entries(mat);
                self.add_dep_package(mat, &dep.opts)?;
            }
            let stop = self.packages.len();
            self.dep_idxs[0] = (start..stop).collect();
            if start != stop {
                self.resolve_deps(start, start + 1, None)?;
            }
        } else {
            let n = self.packages.len();
            self.resolve_deps(0, n, None)?;
        }
        self.write_manifest()?;
        Ok(None)
    }
}

/// The `lakefile.toml` loader, and Lake's (spec 031 FR35) for a `lakefile.lean`.
pub struct Configs<'a> {
    pub log: &'a dyn Log,
    pub lean: &'a dyn super::offer::InProcess,
    pub out_lv: u8,
    pub ansi: u8,
    /// Whether a dependency's `lakefile.lean` is elaborated again: in an update always
    /// (`updateAndMaterialize`), when materializing as `-R` says (`materializeDeps`).
    pub reconfigure: bool,
}

impl Loader for Configs<'_> {
    fn load(
        &self,
        ws_dir: &Path,
        dep: &MatDep,
        rel_config_file: &str,
        opts: &[(String, String)],
        pkg_idx: usize,
    ) -> Result<(PackageConfig, bool), Failed> {
        let file = dep.pkg_dir.join(rel_config_file);
        if rel_config_file.ends_with(".toml") {
            let text = std::fs::read_to_string(&file).map_err(|e| {
                self.log.log(3, &format!("{}: {e}", file.display()));
                Failed
            })?;
            return match super::toml::decode::load_toml_config(&text, rel_config_file) {
                Ok(c) => Ok((c, false)),
                Err(msgs) => {
                    for m in msgs {
                        self.log.log(3, &m);
                    }
                    Err(Failed)
                }
            };
        }
        let load = super::offer::PackageLoad {
            ws_dir: ws_dir.to_path_buf(),
            pkg_dir: dep.pkg_dir.clone(),
            rel_pkg_dir: dep.rel_pkg_dir.clone(),
            rel_config_file: rel_config_file.to_string(),
            rel_manifest_file: dep.rel_manifest_file(),
            name: dep.entry.name.to_string(),
            scope: dep.entry.scope.clone(),
            remote_url: dep.remote_url.clone(),
            opts: opts.to_vec(),
            pkg_idx,
            out_lv: self.out_lv,
            ansi: self.ansi,
            reconfigure: self.reconfigure,
        };
        let (toml, hooks) = self.lean.load_package(&load).map_err(|()| Failed)?;
        match super::toml::decode::load_toml_config(&toml, rel_config_file) {
            Ok(c) => Ok((c, hooks)),
            Err(msgs) => {
                for m in msgs {
                    self.log.log(3, &m);
                }
                Err(Failed)
            }
        }
    }
}

/// `lake update [<package>...]` (and `lake upgrade`; Lake/CLI/Main.lean's `lake.update`, then
/// `updateManifest`), or with `resolve` `lake resolve-deps` (`lake.resolveDeps`: `loadWorkspace`,
/// spec 031 FR38: the manifest's dependencies materialized, or an update without a manifest or
/// with `--update`), natively: the exit code, or why it goes to Lake.
pub(super) fn run(
    inv: &mut super::cli_args::Invocation,
    args: &[String],
    resolve: bool,
) -> Result<i32, super::native::Delegated> {
    use super::native::Delegated;
    inv.process_options()?;
    // `--keep-toolchain`, `-R`, `-K key[=value]` (the root's `lakeOpts`), `--update` (`-U`,
    // deprecated) and `--packages <file>` (spec 031 FR53: the package overrides, in order) are
    // read.
    let (mut keep_toolchain, mut reconfigure, mut lake_opts) = (false, false, Vec::new());
    let mut override_files: Vec<String> = Vec::new();
    let (mut update_deps, mut deprecated_u) = (false, false);
    let mut other = inv.opts.other.iter();
    while let Some(o) = other.next() {
        match o.as_str() {
            "--keep-toolchain" => keep_toolchain = true,
            "-R" | "--reconfigure" => reconfigure = true,
            "--update" => update_deps = true,
            "-U" => (update_deps, deprecated_u) = (true, true),
            "--packages" => override_files.push(other.next().ok_or("option --packages")?.clone()),
            "-K" => {
                let kv = other.next().ok_or("option -K")?;
                let (k, v) = kv.split_once('=').unwrap_or((kv.as_str(), ""));
                lake_opts.retain(|(k2, _): &(String, String)| k2 != k);
                lake_opts.push((k.to_string(), v.to_string()));
            }
            // Lake ignores every other option for `update` and `resolve-deps` (their arguments
            // skipped).
            o if super::cli_args::takes_arg(o) => {
                other.next();
            }
            _ => {}
        }
    }
    // spec 031 FR53: `Lake.Env.pkgUrlMap` (`computePkgUrlMap`): the Git URLs `LAKE_PKG_URL_MAP`
    // maps packages to.
    let url_map = pkg_url_map()?;
    // `opts.packageOverrides` (`Manifest.loadEntries`, as each option is processed).
    let mut overrides: Vec<Entry> = Vec::new();
    for f in &override_files {
        match manifest::load_entries(Path::new(f)) {
            Ok(Some(es)) => overrides.extend(es),
            Ok(None) | Err(_) => return Err(format!("package overrides {f}").into()),
        }
    }
    // `mkLoadConfig` and `resolveConfigFile` (Lake's errors for the workspace directory and the
    // configuration file: spec 031 FR45, FR53), then the root's configuration file: `-f`'s (its
    // extension its language), else `lakefile.lean` before `lakefile.toml` (both: Lake says which it
    // uses, as the load starts).
    let root_dir = inv.opts.root_dir.as_deref().unwrap_or(".");
    let Ok(dir) = std::fs::canonicalize(root_dir) else {
        return Err(Delegated::cli(format!(
            "workspace directory not found: {root_dir}"
        )));
    };
    let rel = inv
        .opts
        .config_file
        .clone()
        .unwrap_or_else(|| "lakefile".into());
    let (rel_root_config, lean_root, both) =
        match Path::new(&rel).extension().and_then(|e| e.to_str()) {
            Some(e) => (rel.clone(), e == "lean", None),
            None => {
                let (l, t) = (format!("{rel}.lean"), format!("{rel}.toml"));
                if dir.join(&l).exists() {
                    let both = dir
                        .join(&t)
                        .exists()
                        .then(|| format!("[root]: {l} and {t} are both present; using {l}"));
                    (l, true, both)
                } else {
                    (t, false, None)
                }
            }
        };
    // spec 031 FR59: Lake's own error reading the manifest is reported where Lake loads it, once
    // the root is loaded.
    let manifest: Result<Option<Manifest>, String> =
        match manifest::load(&dir.join("lake-manifest.json")) {
            Ok(m) => Ok(m),
            Err(e) if e.lake => Err(e.msg),
            Err(e) => return Err(Delegated::from(format!("manifest: {}", e.msg))),
        };
    // spec 031 FR53: `materializeDeps` reads the workspace's package overrides
    // (`Manifest.tryLoadEntries`), then the options'.
    let ws_overrides =
        match manifest::load_entries(&dir.join(".lake").join("package-overrides.json")) {
            Ok(es) => es.unwrap_or_default(),
            Err(_) => return Err("package overrides".into()),
        };
    let overrides: Vec<Entry> = ws_overrides.into_iter().chain(overrides).collect();
    // Lake's loader is needed for a `lakefile.lean` package, and runs inside Lean's `main`.
    let Some(lean) = super::offer::loader() else {
        return Err(Delegated::in_lean());
    };
    let log = super::init::Logger::new(inv);
    // As Lake's options are processed: `-U`'s deprecation, then `resolve-deps`' `noArgsRem`.
    if deprecated_u {
        log.warning("the '-U' shorthand for '--update' is deprecated");
    }
    if resolve && !inv.args.is_empty() {
        log.log(3, &format!("unexpected arguments: {}", inv.args.join(" ")));
        return Ok(1);
    }
    super::native::check_root_config(inv)?;
    // `loadWorkspaceRoot`: a `lakefile.toml` root decoded (its errors Lake's, each logged), a
    // `lakefile.lean` root through Lake's loader (its log printed; `-R` elaborates it again).
    if let Some(info) = &both {
        log.info(info);
    }
    let (config, root_hooks) = match lean_root {
        false => {
            let file = dir.join(&rel_root_config);
            let text = std::fs::read_to_string(&file).map_err(|_| "root configuration file")?;
            match super::toml::decode::load_toml_config(&text, &rel_root_config) {
                Ok(c) => (c, false),
                Err(msgs) => {
                    for m in msgs {
                        log.log(3, &m);
                    }
                    return Ok(1);
                }
            }
        }
        true => {
            let load = super::offer::PackageLoad {
                ws_dir: dir.clone(),
                pkg_dir: dir.clone(),
                rel_pkg_dir: ".".into(),
                rel_config_file: rel_root_config.clone(),
                rel_manifest_file: "lake-manifest.json".into(),
                name: String::new(),
                scope: String::new(),
                remote_url: String::new(),
                opts: lake_opts.clone(),
                pkg_idx: 0,
                out_lv: log.out_rank(),
                ansi: log.ansi_mode(),
                reconfigure,
            };
            let Ok((toml, hooks)) = lean.load_package(&load) else {
                return Ok(1);
            };
            let Ok(c) = super::toml::decode::load_toml_config(&toml, &rel_root_config) else {
                return Err("the root's description".into());
            };
            (c, hooks)
        }
    };
    let materialize = resolve && !update_deps && matches!(manifest, Ok(Some(_)));
    let configs = Configs {
        log: &log,
        lean,
        out_lv: log.out_rank(),
        ansi: log.ansi_mode(),
        reconfigure: !materialize || reconfigure,
    };
    let rel_pkgs_dir = config.packages_dir.clone();
    let root = Pkg {
        name: config.orig_name.clone(),
        dir: dir.clone(),
        rel_dir: ".".into(),
        rel_config_file: rel_root_config.clone(),
        rel_manifest_file: "lake-manifest.json".into(),
        config,
        post_update_hooks: root_hooks,
    };
    let mut ws = Ws {
        dir: dir.clone(),
        rel_pkgs_dir,
        packages: vec![root],
        dep_idxs: vec![Vec::new()],
        locked: BTreeMap::new(),
        log: &log,
        loader: &configs,
        url_map,
    };
    let to_update: Vec<Name> = inv
        .args
        .iter()
        .map(|a| super::config::legal_or_simple_name(a))
        .collect();
    let restart = |tc: &ToolchainVer| -> i32 {
        // `lakeArgs?` is always set from the command line; Elan restarts Lake on the new toolchain.
        match super::native::elan_binary() {
            None => {
                log.info("no Elan detected; you will need to manually restart Lake");
                4
            }
            Some(elan) => {
                log.info("restarting Lake via Elan");
                let mut cmd = std::process::Command::new(elan);
                cmd.args(["run", "--install", &tc.to_string(), "lake"])
                    .args(args.iter().cloned());
                // `Env.noToolchainVars` (`LAKE_CACHE_DIR` as it is).
                for k in [
                    "ELAN_TOOLCHAIN",
                    "LAKE",
                    "LAKE_OVERRIDE_LEAN",
                    "LAKE_HOME",
                    "LEAN",
                    "LEAN_GITHASH",
                    "LEAN_SYSROOT",
                    "LEAN_AR",
                ] {
                    cmd.env_remove(k);
                }
                cmd.status().ok().and_then(|s| s.code()).unwrap_or(1)
            }
        }
    };
    // `resolve-deps`: `loadWorkspace` materializes the manifest's dependencies, or updates the
    // workspace without a manifest or with `--update`.
    // (`Manifest.load?`'s error ends the load.)
    let manifest = match manifest {
        Ok(Some(m)) if resolve && !update_deps => {
            return Ok(match ws.materialize_deps(m, overrides) {
                Ok(()) => 0,
                Err(Failed) => 1,
            });
        }
        Err(e) if resolve && !update_deps => {
            log.log(3, &e);
            return Ok(1);
        }
        other => other,
    };
    let code = match ws.update(&to_update, manifest, !keep_toolchain, &restart) {
        Ok(Some(code)) => code,
        Ok(None) => {
            let hooks: Vec<String> = ws
                .packages
                .iter()
                .filter(|p| p.post_update_hooks)
                .map(|p| p.dir.display().to_string())
                .collect();
            if hooks.is_empty() {
                0
            } else {
                lean.post_update_hooks(args)
            }
        }
        Err(Failed) => 1,
    };
    Ok(code)
}

impl Log for super::init::Logger {
    fn log(&self, rank: u8, msg: &str) {
        super::init::Logger::log(self, rank, msg)
    }
}

/// `removeDirAllIfExists` (Lake/Util/IO.lean): symbolic links removed, not followed.
fn remove_dir_all_if_exists(path: &Path) -> std::io::Result<()> {
    match std::fs::symlink_metadata(path) {
        Ok(m) if m.is_dir() => std::fs::remove_dir_all(path),
        Ok(_) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e),
    }
}

/// `copyDirAll` (Lake/Util/IO.lean): directories recursively, everything else copied as a file.
fn copy_dir_all(src: &Path, dst: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dst)?;
    for ent in std::fs::read_dir(src)? {
        let ent = ent?;
        let (s, d) = (src.join(ent.file_name()), dst.join(ent.file_name()));
        if s.is_dir() {
            copy_dir_all(&s, &d)?;
        } else {
            std::fs::copy(&s, &d)?;
        }
    }
    Ok(())
}

/// `pkgNotIndexed dep` (Lake/Load/Materialize.lean): a requirement Reservoir does not know, with
/// the Git source to add instead (its `rev`, an `InputVer.git`, kept).
fn pkg_not_indexed(full: &str, pretty: &str, version: Option<&InputVer>) -> String {
    let scope = full
        .strip_suffix(pretty)
        .and_then(|s| s.strip_suffix('/'))
        .unwrap_or(full);
    let (lean_ver, toml_ver) = match version {
        None => (String::new(), String::new()),
        Some(InputVer::Git(r)) => {
            let q = super::lean_json_parse::quote(r);
            (format!(" @ {q}"), format!("\n    rev = {q}"))
        }
        Some(InputVer::Ver(v)) => {
            let q = super::lean_json_parse::quote(&v.text);
            (format!(" @ {q}"), format!("\n    version = {q}"))
        }
    };
    format!(
        "{full}: package not found on Reservoir.\n\n  If the package is on GitHub, you can add a Git source. For example:\n\n    require ...\n      from git \"https://github.com/{scope}/{pretty}\"{lean_ver}\n\n  or, if using TOML:\n\n    [[require]]\n    git = \"https://github.com/{scope}/{pretty}\"{toml_ver}\n    ...\n"
    )
}

/// `computePkgUrlMap` (Lake/Config/Env.lean): `LAKE_PKG_URL_MAP`'s object of package names to Git
/// URLs (`NameMap String`), keyed here by the name as printed; Lake's error for one it cannot read
/// (`CliError.invalidEnv`).
fn pkg_url_map() -> Result<BTreeMap<String, String>, super::native::Delegated> {
    let map = super::native::lake_pkg_url_map().map_err(super::native::Delegated::cli)?;
    Ok(map
        .into_iter()
        .map(|(n, url)| (super::workspace::display_unescaped(&n), url))
        .collect())
}
