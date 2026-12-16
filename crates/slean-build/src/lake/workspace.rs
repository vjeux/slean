//! Lake workspaces: the root package, its dependencies from `lake-manifest.json`, in Lake's
//! order (`Workspace.resolveDepsCore` in `lake/Lake/Load/Resolve.lean`), and module lookup
//! (`Workspace.findModule?`).
//!
//! Dependencies are taken as materialized in the manifest's packages directory; slean does not
//! clone or update them (`lake update` does).

use super::config::{self, ConfigError, DependencySrc, LeanLibConfig, LeanOptions, PackageConfig};
use super::hash::Name;
use std::path::{Component, Path, PathBuf};

/// Joins `rel` onto `base`, dropping `.` components so paths print as Lake prints them.
pub fn join(base: &Path, rel: &Path) -> PathBuf {
    let mut p = base.to_path_buf();
    for c in rel.components() {
        match c {
            Component::CurDir => {}
            c => p.push(c.as_os_str()),
        }
    }
    p
}

/// Lexically normalizes `a/b/../c` to `a/c` (for `path` dependencies such as `../bar`).
pub fn normalize(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push("..");
                }
            }
            c => out.push(c.as_os_str()),
        }
    }
    out
}

/// A loaded package (`Lake.Package`).
#[derive(Clone, Debug)]
pub struct Package {
    pub ws_idx: usize,
    pub dir: PathBuf,
    pub config_file: PathBuf,
    pub base_name: Name,
    pub config: PackageConfig,
    /// `Package.scope`: the scope of the `require` that brought the package in (empty for the
    /// root), which decides whether Lake fetches its Reservoir build.
    pub scope: String,
    /// `Package.remoteUrl`: the URL a git dependency was cloned from (its manifest entry's; empty
    /// otherwise), where its GitHub release is unless `releaseRepo` says.
    pub remote_url: String,
    /// spec 031 FR29: the build cache the native path fetched for it (as Lake's `extraDep` job
    /// would), when it had no build directory.
    pub build_cache: Option<super::build_cache::Fetched>,
}

impl Package {
    /// `Package.prettyName`: its base name, unescaped (`Name.toString (escape := false)`).
    pub fn pretty_name(&self) -> String {
        display_unescaped(&self.base_name)
    }

    /// spec 031 FR56: `Package.discriminant`: its name, with its version unless that is 0.0.0.
    pub fn discriminant(&self) -> String {
        let v = self.config.version.as_str();
        if v.is_empty() || v == "0.0.0" {
            self.pretty_name()
        } else {
            format!("{}", self.pretty_name())
        }
    }

    /// `Package.id?`.
    pub fn id(&self) -> Option<String> {
        if self.config.bootstrap {
            None
        } else {
            Some(display_unescaped(&self.config.orig_name))
        }
    }

    pub fn src_dir(&self) -> PathBuf {
        join(&self.dir, &self.config.src_dir)
    }

    pub fn build_dir(&self) -> PathBuf {
        join(&self.dir, &self.config.build_dir)
    }

    pub fn lean_lib_dir(&self) -> PathBuf {
        join(&self.build_dir(), &self.config.lean_lib_dir)
    }

    pub fn ir_dir(&self) -> PathBuf {
        join(&self.build_dir(), &self.config.ir_dir)
    }

    /// `Package.binDir`.
    pub fn bin_dir(&self) -> PathBuf {
        join(&self.build_dir(), &self.config.bin_dir)
    }

    pub fn lib_src_dir(&self, lib: &LeanLibConfig) -> PathBuf {
        join(&self.src_dir(), &lib.src_dir)
    }

    /// `Package.findModule?`: the last library that can build the module wins (`findSomeRev?`).
    pub fn find_module(&self, m: &Name) -> Option<usize> {
        self.config
            .lean_libs
            .iter()
            .rposition(|l| l.is_buildable_module(m))
    }

    /// `LeanLib.leanOptions`: build type, then package, then library options.
    pub fn lib_lean_options(&self, lib: &LeanLibConfig) -> LeanOptions {
        self.lib_build_type(lib)
            .lean_options()
            .append(&self.config.lean.lean_options)
            .append(&lib.lean.lean_options)
    }

    /// `LeanLib.buildType`: the lower of the package's and the library's.
    pub fn lib_build_type(&self, lib: &LeanLibConfig) -> config::BuildType {
        std::cmp::min_by_key(self.config.lean.build_type, lib.lean.build_type, |b| {
            *b as u8
        })
    }

    /// `Package.moreServerOptions`: the package's `leanOptions`, then its `moreServerOptions`.
    pub fn server_options(&self) -> LeanOptions {
        self.config
            .lean
            .lean_options
            .append(&self.config.lean.more_server_options)
    }

    /// `LeanLib.serverOptions`, the options of a module opened in the editor.
    pub fn lib_server_options(&self, lib: &LeanLibConfig) -> LeanOptions {
        self.lib_build_type(lib)
            .lean_options()
            .append(&self.server_options())
            .append(&lib.lean.lean_options)
            .append(&lib.lean.more_server_options)
    }

    /// `LeanLib.leanArgs` (the build type adds none).
    pub fn lib_lean_args(&self, lib: &LeanLibConfig) -> Vec<String> {
        let mut v = self.config.lean.more_lean_args.clone();
        v.extend(lib.lean.more_lean_args.iter().cloned());
        v
    }

    /// `LeanLib.weakLeanArgs`.
    pub fn lib_weak_lean_args(&self, lib: &LeanLibConfig) -> Vec<String> {
        let mut v = self.config.lean.weak_lean_args.clone();
        v.extend(lib.lean.weak_lean_args.iter().cloned());
        v
    }

    /// `LeanLib.platformIndependent`.
    pub fn lib_platform_independent(&self, lib: &LeanLibConfig) -> Option<bool> {
        lib.lean
            .platform_independent
            .or(self.config.lean.platform_independent)
    }
}

/// `Name.toString (escape := false)`.
pub fn display_unescaped(n: &Name) -> String {
    n.0.iter()
        .map(|p| match p {
            super::hash::NamePart::Str(s) => s.clone(),
            super::hash::NamePart::Num(k) => k.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// An entry of `lake-manifest.json` (`Lake.PackageEntry`).
#[derive(Clone, Debug)]
pub struct ManifestEntry {
    pub name: Name,
    pub dir: PathBuf,
    pub config_file: Option<PathBuf>,
    /// A git entry's `url` (empty for a path entry).
    pub url: String,
}

/// `lake-manifest.json`.
#[derive(Clone, Debug, Default)]
pub struct Manifest {
    pub packages_dir: PathBuf,
    pub entries: Vec<ManifestEntry>,
}

impl Manifest {
    /// Reads the manifest of the workspace rooted at `root` (absent: no dependencies).
    pub fn load(root: &Path) -> Result<Manifest, ConfigError> {
        let path = root.join("lake-manifest.json");
        let text = match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Ok(Manifest {
                    packages_dir: PathBuf::from(".lake").join("packages"),
                    entries: Vec::new(),
                });
            }
            Err(e) => return Err(ConfigError(format!("{}: {e}", path.display()))),
        };
        let json: serde_json::Value = serde_json::from_str(&text)
            .map_err(|e| ConfigError(format!("{}: {e}", path.display())))?;
        let packages_dir = json
            .get("packagesDir")
            .and_then(|v| v.as_str())
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(".lake").join("packages"));
        let mut entries = Vec::new();
        for e in json
            .get("packages")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let Some(name) = e.get("name").and_then(|v| v.as_str()) else {
                continue;
            };
            let name = config::legal_or_simple_name(name);
            let config_file = e
                .get("configFile")
                .and_then(|v| v.as_str())
                .map(PathBuf::from);
            let copied = e.get("copy").and_then(|v| v.as_bool()) == Some(true);
            let dir = match e.get("type").and_then(|v| v.as_str()) {
                // A copied path dependency (`require foo from copy "foo"`) is materialized in the
                // packages directory under its name (`mkPath`: `relPkgsDir / dirName`).
                Some("path") if copied => join(
                    &join(root, &packages_dir),
                    Path::new(&display_unescaped(&name)),
                ),
                Some("path") => normalize(&join(
                    root,
                    Path::new(e.get("dir").and_then(|v| v.as_str()).unwrap_or(".")),
                )),
                _ => {
                    let mut d = join(
                        &join(root, &packages_dir),
                        Path::new(&display_unescaped(&name)),
                    );
                    if let Some(sub) = e.get("subDir").and_then(|v| v.as_str()) {
                        d = join(&d, Path::new(sub));
                    }
                    d
                }
            };
            let url = match e.get("type").and_then(|v| v.as_str()) {
                Some("git") => e
                    .get("url")
                    .and_then(|v| v.as_str())
                    .unwrap_or("")
                    .to_string(),
                _ => String::new(),
            };
            entries.push(ManifestEntry {
                name,
                dir,
                config_file,
                url,
            });
        }
        Ok(Manifest {
            packages_dir,
            entries,
        })
    }
}

/// A workspace (`Lake.Workspace`): packages in Lake's order, root first.
#[derive(Clone, Debug)]
pub struct Workspace {
    pub root_dir: PathBuf,
    pub packages: Vec<Package>,
    pub lake: PathBuf,
}

impl Workspace {
    /// Loads the workspace rooted at `root_dir`.
    pub fn load(root_dir: &Path, lake: &Path) -> Result<Workspace, ConfigError> {
        Workspace::load_rooted(root_dir, None, lake)
    }

    /// [`Workspace::load`] with the root's configuration file `root_config` (relative to
    /// `root_dir`, as `-f` names it) when given.
    pub fn load_rooted(
        root_dir: &Path,
        root_config: Option<&Path>,
        lake: &Path,
    ) -> Result<Workspace, ConfigError> {
        Workspace::load_with(
            root_dir,
            root_config,
            &|file: &Path| config::load_config(file, lake),
            lake,
        )
    }

    /// Loads the workspace rooted at `root_dir` with the configurations Lake loaded: each
    /// `lakefile.lean` package's configuration is the TOML `described` holds for its directory
    /// (what `translate-config` writes for it), and `lakefile.toml` files are decoded as usual.
    pub fn load_described(
        root_dir: &Path,
        d: &super::offer::Description,
        lake: &Path,
    ) -> Result<Workspace, ConfigError> {
        Workspace::load_described_rooted(root_dir, None, d, lake)
    }

    /// [`Workspace::load_described`] with the root's configuration file `root_config` (relative
    /// to `root_dir`, as `-f` names it) when given.
    pub fn load_described_rooted(
        root_dir: &Path,
        root_config: Option<&Path>,
        d: &super::offer::Description,
        lake: &Path,
    ) -> Result<Workspace, ConfigError> {
        let config_of = |file: &Path| {
            if file.extension().and_then(|e| e.to_str()) == Some("toml") {
                return config::load_config(file, lake);
            }
            let dir = file
                .parent()
                .and_then(|d| std::fs::canonicalize(d).ok())
                .unwrap_or_default();
            match d.configs.get(&dir) {
                Some(toml) => {
                    described_config(toml, d.facets.get(&dir), d.targets.get(&dir)).map(|mut c| {
                        c.scripts = d.scripts.get(&dir).cloned().unwrap_or_default();
                        c
                    })
                }
                None => Err(ConfigError(format!(
                    "{}: not in Lake's description of the workspace",
                    file.display()
                ))),
            }
        };
        Workspace::load_with(root_dir, root_config, &config_of, lake)
    }

    fn load_with(
        root_dir: &Path,
        root_config: Option<&Path>,
        config_of: &dyn Fn(&Path) -> Result<PackageConfig, ConfigError>,
        lake: &Path,
    ) -> Result<Workspace, ConfigError> {
        let root_dir = std::fs::canonicalize(root_dir)
            .map_err(|e| ConfigError(format!("{}: {e}", root_dir.display())))?;
        let manifest = Manifest::load(&root_dir)?;
        let root_cfg_file = config::find_config_file(&root_dir, root_config).ok_or_else(|| {
            ConfigError(format!(
                "{}: no lakefile.lean or lakefile.toml",
                root_dir.display()
            ))
        })?;
        let root_cfg = config_of(&root_cfg_file)?;
        let mut packages = vec![Package {
            ws_idx: 0,
            dir: root_dir.clone(),
            config_file: root_cfg_file,
            base_name: root_cfg.orig_name.clone(),
            config: root_cfg,
            scope: String::new(),
            remote_url: String::new(),
            build_cache: None,
        }];
        // Breadth-first, each package's requirements in reverse order, as in `resolveDepsCore`.
        let mut i = 0;
        while i < packages.len() {
            let requires = packages[i].config.requires.clone();
            let requirer_dir = packages[i].dir.clone();
            for dep in requires.iter().rev() {
                if packages.iter().any(|p| p.base_name == dep.name) {
                    continue;
                }
                let entry = manifest.entries.iter().find(|e| e.name == dep.name);
                let dir = match (entry, &dep.src) {
                    (Some(e), _) => e.dir.clone(),
                    (None, Some(DependencySrc::Path(p))) => normalize(&join(&requirer_dir, p)),
                    (None, _) => {
                        return Err(ConfigError(format!(
                            "dependency '{}' of '{}' is not in lake-manifest.json; run `lake update`",
                            dep.name,
                            packages[i].pretty_name()
                        )));
                    }
                };
                let cfg_file =
                    config::find_config_file(&dir, entry.and_then(|e| e.config_file.as_deref()))
                        .ok_or_else(|| {
                            ConfigError(format!(
                                "dependency '{}': no configuration file in {}; run `lake update`",
                                dep.name,
                                dir.display()
                            ))
                        })?;
                let cfg = config_of(&cfg_file)?;
                packages.push(Package {
                    ws_idx: packages.len(),
                    dir,
                    config_file: cfg_file,
                    base_name: dep.name.clone(),
                    config: cfg,
                    scope: dep.scope.clone(),
                    remote_url: entry.map(|e| e.url.clone()).unwrap_or_default(),
                    build_cache: None,
                });
            }
            i += 1;
        }
        Ok(Workspace {
            root_dir,
            packages,
            lake: lake.to_path_buf(),
        })
    }

    /// `Workspace.findModules`: every package that can build `m`, in workspace order.
    pub fn find_modules(&self, m: &Name) -> Vec<(usize, usize)> {
        self.packages
            .iter()
            .filter_map(|p| p.find_module(m).map(|l| (p.ws_idx, l)))
            .collect()
    }

    /// `Workspace.leanPath`: library directories, last package first.
    pub fn lean_path(&self) -> Vec<PathBuf> {
        self.packages
            .iter()
            .rev()
            .map(|p| p.lean_lib_dir())
            .collect()
    }

    pub fn root(&self) -> &Package {
        &self.packages[0]
    }
}

/// spec 031 FR25: a described package's configuration: its TOML (Lake's `mkTomlConfig`), with each
/// library's default facets from the description when it gives them (full names: `lean_lib.static`
/// is `static`, as the TOML would say; the TOML's own `defaultFacets` lines are left out, since
/// Lake's `encodeFacets` writes an unqualified facet as `[anonymous]`), and the declarations the
/// TOML cannot express.
pub fn described_config(
    toml: &str,
    facets: Option<&std::collections::HashMap<String, Vec<String>>>,
    targets: Option<&Vec<config::DescribedTarget>>,
) -> Result<PackageConfig, ConfigError> {
    let mut cfg = match facets {
        Some(_) => {
            let text: String = toml
                .split_inclusive('\n')
                .filter(|l| !l.trim_start().starts_with("defaultFacets ="))
                .collect();
            config::parse_toml_config(&text)?
        }
        None => config::parse_toml_config(toml)?,
    };
    if let Some(facets) = facets {
        for lib in cfg.lean_libs.iter_mut() {
            let name = display_unescaped(&lib.name);
            // A name without the `lean_lib.` kind is not one of Lake's library facets
            // (`LeanLib.recBuildDefaultFacets` fetches it as written): kept apart, as `` `x``.
            lib.default_facets = facets.get(&name).map(|names| {
                names
                    .iter()
                    .map(|n| match n.strip_prefix("lean_lib.") {
                        Some(facet) => Name::from_dotted(facet),
                        None => Name::from_dotted(&format!("`{n}")),
                    })
                    .collect()
            });
        }
    }
    if let Some(targets) = targets {
        cfg.described_targets = targets.clone();
    }
    Ok(cfg)
}
