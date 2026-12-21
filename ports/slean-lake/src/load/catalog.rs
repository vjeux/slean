//! spec 031 FR114: a workspace's catalog, the projection of a `Lake.Workspace` that the native
//! load (spec 031 FR113, `super::native`) and Lake's own load are compared on
//! (`SLEAN_DEBUG=lake-catalog-check`, `cargo xtask lake-catalog-check`), and that a build plan reads:
//! - the packages: names, directories, configuration files, scopes, remote URLs, versions and
//!   every configuration field;
//! - their targets in order, each library's and executable's configuration field by field (roots,
//!   globs, source directories, `leanOptions`, `moreLeanArgs`, `weakLeanArgs`,
//!   `moreServerOptions`, the native settings), and every other target's configuration;
//! - their default targets, scripts and hooks;
//! - their dependencies as required (`depConfigs`) and as resolved (`depIdxs`, `depPkgs`);
//! - the module graph: each library's modules (its globs under its source directory, as Lake's
//!   `Glob.forEachModuleIn` finds them, sorted) and each module's imports, from the header parser
//!   Lake's builds use (`Lean.parseImports'`).
//!
//! The catalog is a list of lines, compared line by line. A configuration's scalar fields are read
//! through its typed view: a constructor's scalar area is padded to 8 bytes, and the padding is
//! not initialized, so no generic dump reads it. The generic dump (`dump`) of the other values
//! writes their objects (constructors, arrays, strings, numbers), a closure as `<fn>`.

#![forbid(unsafe_code)]

use super::resolve::{array, field, join_rel, name_str, opt, path_str, str_of, ws_dir};
use lean_obj::{LArray, LString, Obj, Value};

use lean_types::init::prelude::Name;
use lean_types::lake::config::lean_config::{LeanConfig, LeanConfigApi};
use lean_types::lake::config::lean_exe_config::{LeanExeConfig, LeanExeConfigApi};
use lean_types::lake::config::lean_lib_config::{LeanLibConfig, LeanLibConfigApi};
use lean_types::lake::config::package_config::{PackageConfig, PackageConfigApi};
use lean_types::lean::util::lean_options::{LeanOption, LeanOptionApi, LeanOptionValueView};
use std::fmt::Write as _;

/// A workspace's catalog: its lines, in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkspaceCatalog {
    pub lines: Vec<String>,
}

impl WorkspaceCatalog {
    /// The packages' count.
    pub fn packages(&self) -> usize {
        self.lines
            .iter()
            .filter(|l| l.starts_with("pkg ") && l.contains(" ws-idx="))
            .count()
    }

    /// The modules' count.
    pub fn modules(&self) -> usize {
        self.lines
            .iter()
            .filter(|l| l.starts_with("module "))
            .count()
    }

    /// The first line where `self` and `other` differ, both sides shown.
    pub fn first_difference(&self, other: &WorkspaceCatalog) -> Option<String> {
        let n = self.lines.len().max(other.lines.len());
        (0..n).find_map(|i| {
            let (a, b) = (self.lines.get(i), other.lines.get(i));
            (a != b).then(|| {
                format!(
                    "line {}:\n  native: {}\n  lake:   {}",
                    i + 1,
                    a.map_or("(none)", |s| s.as_str()),
                    b.map_or("(none)", |s| s.as_str())
                )
            })
        })
    }
}

/// The generic dump of `o`: constructors (`c<tag>(fields…)`, their scalar area as its size),
/// arrays, strings, numbers; a closure as `<fn>` and other runtime objects by kind.
pub fn dump(o: &Obj) -> String {
    let mut out = String::new();
    dump_into(o, &mut out, 0);
    out
}

fn dump_into(o: &Obj, out: &mut String, depth: usize) {
    if depth > 200 || out.len() > 1 << 22 {
        out.push('…');
        return;
    }
    if let Some(n) = o.unbox() {
        let _ = write!(out, "{n}");
        return;
    }
    if let Some(c) = o.ctor() {
        let _ = write!(out, "c{}(", c.tag());
        for (i, f) in c.fields().iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            dump_into(f, out, depth + 1);
        }
        if c.scalar_size() > 0 {
            let _ = write!(out, ";s{}", c.scalar_size());
        }
        out.push(')');
        return;
    }
    if o.is_string() {
        let _ = write!(out, "{:?}", LString::cast_ref(o).as_str());
        return;
    }
    if o.is_array() {
        out.push('[');
        for (i, e) in LArray::<Obj>::cast_ref(o).iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            dump_into(e, out, depth + 1);
        }
        out.push(']');
        return;
    }
    // Lean's runtime object tags: 245 closure, 248 scalar array, 250 big number, 251 thunk,
    // 252 task, 253 reference, 254 external.
    match o.tag() {
        Some(245) => out.push_str("<fn>"),
        Some(250) => {
            let _ = write!(out, "{}", lean_obj::Int::cast_ref(o));
        }
        Some(t) => {
            let _ = write!(out, "<obj{t}>");
        }
        None => {}
    }
}

fn strs(a: &LArray<LString>) -> String {
    let v: Vec<String> = a.iter().map(|s| format!("{:?}", s.as_str())).collect();
    format!("[{}]", v.join(","))
}

fn names(a: &LArray<Name>) -> String {
    let v: Vec<String> = a.iter().map(|n| name_str(n.as_obj())).collect();
    format!("[{}]", v.join(","))
}

fn options(a: &LArray<LeanOption>) -> String {
    let v: Vec<String> = a
        .iter()
        .map(|o| {
            let value = match o.value().view() {
                LeanOptionValueView::OfString { s } => format!("{:?}", s.as_str()),
                LeanOptionValueView::OfBool { b } => b.to_string(),
                LeanOptionValueView::OfNat { n } => n.to_string(),
            };
            format!("{}={value}", name_str(o.name().as_obj()))
        })
        .collect();
    format!("[{}]", v.join(","))
}

fn bool_opt(o: &Obj) -> String {
    match opt(o) {
        // `Option (Boxed Bool)`: the Bool boxed.
        Some(b) => format!("{}", b.unbox().unwrap_or(0) != 0),
        None => "none".into(),
    }
}

/// A `LeanConfig`'s fields.
fn lean_config(c: &LeanConfig) -> String {
    format!(
        "build-type={} backend={} lean-options={} more-lean-args={} weak-lean-args={} more-leanc-args={} weak-leanc-args={} more-link-objs={} more-link-libs={} more-link-args={} weak-link-args={} more-server-options={} platform-independent={} precompile-imports={} dynlibs={} plugins={} requires-module-system={} allow-non-modules={}",
        c.build_type() as u8,
        c.backend() as u8,
        options(c.lean_options()),
        strs(c.more_lean_args()),
        strs(c.weak_lean_args()),
        strs(c.more_leanc_args()),
        strs(c.weak_leanc_args()),
        dump(c.more_link_objs()),
        dump(c.more_link_libs()),
        strs(c.more_link_args()),
        strs(c.weak_link_args()),
        options(c.more_server_options()),
        bool_opt(c.platform_independent().as_obj()),
        c.precompile_imports(),
        dump(c.dynlibs()),
        dump(c.plugins()),
        c.requires_module_system(),
        c.allow_non_modules(),
    )
}

/// A `PackageConfig`'s fields.
fn package_config(i: usize, c: &PackageConfig, out: &mut Vec<String>) {
    let p = |o: &lean_types::init::system::file_path::FilePath| path_str(o.as_obj());
    out.push(format!(
        "pkg {i} config packages-dir={} src-dir={} build-dir={} lean-lib-dir={} native-lib-dir={} bin-dir={} ir-dir={}",
        dump(c.to_workspace_config().as_obj()),
        p(c.src_dir()),
        p(c.build_dir()),
        p(c.lean_lib_dir()),
        p(c.native_lib_dir()),
        p(c.bin_dir()),
        p(c.ir_dir()),
    ));
    out.push(format!("pkg {i} lean {}", lean_config(c.to_lean_config())));
    out.push(format!(
        "pkg {i} config bootstrap={} extra-dep-targets={} precompile-modules={} more-global-server-args={} release-repo={} build-archive={} prefer-release-build={} test-driver={:?} test-driver-args={} lint-driver={:?} lint-driver-args={}",
        c.bootstrap(),
        names(c.extra_dep_targets()),
        c.precompile_modules(),
        strs(c.more_global_server_args()),
        dump(c.release_repo().as_obj()),
        dump(c.build_archive().as_obj()),
        c.prefer_release_build(),
        c.test_driver().as_str(),
        strs(c.test_driver_args()),
        c.lint_driver().as_str(),
        strs(c.lint_driver_args()),
    ));
    out.push(format!(
        "pkg {i} config version={} version-tags={} description={:?} keywords={} homepage={:?} license={:?} license-files={} readme-file={} reservoir={} enable-artifact-cache={} restore-all-artifacts={} lib-prefix-on-windows={} allow-import-all={} builtin-lint={} checks={} fixed-toolchain={}",
        dump(c.version().as_obj()),
        dump(c.version_tags().as_obj()),
        c.description().as_str(),
        strs(c.keywords()),
        c.homepage().as_str(),
        c.license().as_str(),
        dump(c.license_files().as_obj()),
        p(c.readme_file()),
        c.reservoir(),
        bool_opt(c.enable_artifact_cache_q().as_obj()),
        bool_opt(c.restore_all_artifacts_q().as_obj()),
        c.lib_prefix_on_windows(),
        c.allow_import_all(),
        bool_opt(c.builtin_lint_q().as_obj()),
        names(c.checks()),
        c.fixed_toolchain(),
    ));
}

/// A `Dependency` (`[[require]]`): `name`, `scope`, `version`, `src?` (0 `path dir` with the
/// `copy` scalar, 1 `git url rev? subDir?`), `opts`.
fn dependency(d: &Obj) -> String {
    let src = match opt(field(d, 3)) {
        None => "none".to_string(),
        Some(s) => {
            use lean_types::lake::config::dependency::{DependencySrc, DependencySrcView};
            match DependencySrc::cast_ref(s).view() {
                DependencySrcView::Path { dir, copy } => {
                    format!("path {} copy={copy}", path_str(dir.as_obj()))
                }
                DependencySrcView::Git { url, rev, sub_dir } => format!(
                    "git {:?} rev={} sub-dir={}",
                    url.as_str(),
                    dump(rev.as_obj()),
                    dump(sub_dir.as_obj())
                ),
            }
        }
    };
    format!(
        "name={} scope={:?} version={} src={src} opts={}",
        name_str(field(d, 0)),
        str_of(field(d, 1)),
        dump(field(d, 2)),
        dump(field(d, 4))
    )
}

/// Lake's `modToFilePath dir mod ext`.
fn mod_path(dir: &str, m: &Name) -> String {
    let parts: Vec<String> = name_components(m);
    let mut p = dir.to_string();
    for c in parts {
        p = join_rel(&p, &c);
    }
    p
}

/// A name's string components, from the root.
fn name_components(m: &Name) -> Vec<String> {
    use lean_types::init::prelude::NameView;
    let mut out = Vec::new();
    let mut cur = m.clone();
    loop {
        match cur.view() {
            NameView::Str { pre, str } => {
                out.push(str.as_str().to_string());
                cur = pre.clone();
            }
            NameView::Num { pre, i } => {
                out.push(i.to_string());
                cur = pre.clone();
            }
            NameView::Anonymous => break,
        }
    }
    out.reverse();
    out
}

/// `n ++ .mkSimple s`.
fn name_append(n: &Name, s: &str) -> Name {
    use lean_types::init::prelude::NameApi;
    Name::str(n.clone(), LString::new(s))
}

/// `Lean.forEachModuleInDir dir (f <| pre ++ ·)`: the modules under `dir`, sorted (Lake's order
/// is the directory's).
fn modules_in_dir(dir: &str, pre: &Name, out: &mut Vec<Name>) -> Result<(), String> {
    let mut entries: Vec<std::fs::DirEntry> = std::fs::read_dir(dir)
        .map_err(|e| format!("{dir}: {e}"))?
        .filter_map(Result::ok)
        .collect();
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let name = e.file_name().to_string_lossy().to_string();
        let path = e.path();
        if path.is_dir() {
            modules_in_dir(&path.to_string_lossy(), &name_append(pre, &name), out)?;
        } else if let Some(stem) = name.strip_suffix(".lean") {
            out.push(name_append(pre, stem));
        }
    }
    Ok(())
}

/// A library's modules: its globs under its source directory (`LeanLib.getModuleArray`).
fn library_modules(src_dir: &str, cfg: &LeanLibConfig) -> Result<Vec<Name>, String> {
    use lean_types::lake::config::glob::GlobView;
    let mut out = Vec::new();
    for g in cfg.globs().iter() {
        match g.view() {
            GlobView::One { a0: n } => out.push(n.clone()),
            GlobView::Submodules { a0: n } => modules_in_dir(&mod_path(src_dir, n), n, &mut out)?,
            GlobView::AndSubmodules { a0: n } => {
                out.push(n.clone());
                modules_in_dir(&mod_path(src_dir, n), n, &mut out)?
            }
        }
    }
    Ok(out)
}

/// A library of the workspace, for the module graph.
struct Lib {
    pkg: usize,
    label: String,
    src: String,
    roots: Vec<Vec<String>>,
    globs: Vec<(u8, Vec<String>)>,
    cfg: LeanLibConfig,
}

/// A glob: 0 `one`, 1 `submodules`, 2 `andSubmodules`, and its name's components.
fn glob(g: &lean_types::lake::config::glob::Glob) -> (u8, Vec<String>) {
    use lean_types::lake::config::glob::GlobView;
    match g.view() {
        GlobView::One { a0 } => (0, name_components(a0)),
        GlobView::Submodules { a0 } => (1, name_components(a0)),
        GlobView::AndSubmodules { a0 } => (2, name_components(a0)),
    }
}

/// `Glob.matches m`.
fn glob_matches((kind, n): &(u8, Vec<String>), m: &[String]) -> bool {
    match kind {
        0 => n.as_slice() == m,
        1 => m.starts_with(n) && n.len() != m.len(),
        _ => m.starts_with(n),
    }
}

/// `LeanLibConfig.isBuildableModule m`.
fn buildable(lib: &Lib, m: &[String]) -> bool {
    lib.globs.iter().any(|g| glob_matches(g, m))
        || lib
            .roots
            .iter()
            .any(|r| m.starts_with(r) && lib.globs.iter().any(|g| glob_matches(g, r)))
}

/// `Workspace.findModule? m`: the first package's (`findSome?`) last library (`findSomeRev?`)
/// that builds it.
fn find_module(libs: &[Lib], m: &[String]) -> Option<usize> {
    let mut pkgs: Vec<usize> = libs.iter().map(|l| l.pkg).collect();
    pkgs.dedup();
    pkgs.into_iter().find_map(|p| {
        (0..libs.len())
            .rev()
            .find(|&i| libs[i].pkg == p && buildable(&libs[i], m))
    })
}

/// A module's source, when it can be read (`IO.FS.readFile`).
fn read_source(file: &str) -> Option<String> {
    std::fs::read_to_string(file).ok()
}

/// The module graph: from each library's modules on, each module's imports (`Lean.parseImports'`:
/// `all`, `public`, `meta` when set, and `@<package>.<library>` when the workspace builds it,
/// `Workspace.findModule?`), the imported modules the workspace builds followed in turn; one line
/// per module, sorted, with its library and its file.
fn module_graph(libs: &[Lib], out: &mut Vec<String>) {
    use lean_types::lean::setup::{ImportApi, ModuleHeaderApi};
    let mut seen: std::collections::BTreeMap<Vec<String>, String> = Default::default();
    let mut queue: std::collections::VecDeque<(Vec<String>, usize)> = Default::default();
    for (li, lib) in libs.iter().enumerate() {
        match library_modules(&lib.src, &lib.cfg) {
            Ok(mods) => queue.extend(mods.iter().map(|m| (name_components(m), li))),
            Err(e) => out.push(format!("lib {} modules error {e}", lib.label)),
        }
    }
    while let Some((m, li)) = queue.pop_front() {
        if seen.contains_key(&m) {
            continue;
        }
        let lib = &libs[li];
        let mut file = lib.src.clone();
        for c in &m {
            file = join_rel(&file, c);
        }
        file.push_str(".lean");
        let line = match read_source(&file) {
            None => "missing".to_string(),
            Some(text) => match slean_lean::elab::parse_imports_fast::parse_imports_prime(
                LString::new(&text),
                LString::new(&file),
            ) {
                Err(e) => format!(
                    "error {}",
                    slean_init::system::init::system::io_error::to_string(e).as_str()
                ),
                Ok(h) => {
                    let mut imports = Vec::new();
                    for i in h.imports().iter() {
                        let n = name_components(i.module());
                        let mut s = name_str(i.module().as_obj());
                        for (set, flag) in [
                            (i.import_all(), " all"),
                            (i.is_exported(), " public"),
                            (i.is_meta(), " meta"),
                        ] {
                            if set {
                                s.push_str(flag);
                            }
                        }
                        if let Some(oi) = find_module(libs, &n) {
                            s.push_str(&format!(" @{}", libs[oi].label));
                            queue.push_back((n, oi));
                        }
                        imports.push(s);
                    }
                    format!("module={} imports=[{}]", h.is_module(), imports.join(","))
                }
            },
        };
        seen.insert(m, format!("lib={} file={file} {line}", lib.label));
    }
    for (m, line) in seen {
        out.push(format!("module {} {line}", slean_base::modname::join(&m)));
    }
}

/// The catalog of workspace `ws`.
pub fn project(ws: &Obj) -> WorkspaceCatalog {
    let mut out = Vec::new();
    let mut libs: Vec<Lib> = Vec::new();
    let packages = array(field(ws, 4));
    out.push(format!(
        "ws dir={} packages={} lake-args={}",
        path_str(ws_dir(ws).as_obj()),
        packages.len(),
        dump(field(ws, 3))
    ));
    out.push(format!("ws lake-config {}", dump(field(ws, 1))));
    out.push(format!("ws lake-cache {}", dump(field(ws, 2))));
    out.push(format!("ws facet-configs {}", dump(field(ws, 6))));
    for (i, pkg) in packages.iter().enumerate() {
        out.push(format!(
            "pkg {i} ws-idx={} name={} key={} orig={} dir={} rel-dir={} config-file={} rel-config-file={} rel-manifest-file={} scope={:?} remote-url={:?} build-archive={:?} test-driver={:?} lint-driver={:?}",
            dump(field(pkg, 0)),
            name_str(field(pkg, 1)),
            name_str(field(pkg, 2)),
            name_str(field(pkg, 3)),
            path_str(field(pkg, 4)),
            path_str(field(pkg, 5)),
            path_str(field(pkg, 7)),
            path_str(field(pkg, 8)),
            path_str(field(pkg, 9)),
            str_of(field(pkg, 10)),
            str_of(field(pkg, 11)),
            str_of(field(pkg, 21)),
            str_of(field(pkg, 22)),
            str_of(field(pkg, 23)),
        ));
        let config = PackageConfig::cast_ref(field(pkg, 6));
        package_config(i, config, &mut out);
        for (j, d) in array(field(pkg, 12)).iter().enumerate() {
            out.push(format!("pkg {i} require {j} {}", dependency(d)));
        }
        let dep_pkgs: Vec<String> = array(field(pkg, 14))
            .iter()
            .map(|p| name_str(field(p, 2)))
            .collect();
        out.push(format!(
            "pkg {i} deps idxs={} pkgs=[{}]",
            dump(field(pkg, 13)),
            dep_pkgs.join(",")
        ));
        out.push(format!(
            "pkg {i} default-targets={} scripts={} default-scripts={} post-update-hooks={}",
            dump(field(pkg, 17)),
            dump(field(pkg, 18)),
            dump(field(pkg, 19)),
            array(field(pkg, 20)).len()
        ));
        let pkg_src = join_rel(
            &path_str(field(pkg, 4)),
            &path_str(config.src_dir().as_obj()),
        );
        for d in array(field(pkg, 15)).iter() {
            // A `ConfigDecl`: `pkg`, `name`, `kind`, `config`.
            let (tname, kind, cfg) = (name_str(field(d, 1)), name_str(field(d, 2)), field(d, 3));
            let head = format!(
                "pkg {i} target {tname} kind={kind} pkg={}",
                name_str(field(d, 0))
            );
            match kind.as_str() {
                "lean_lib" => {
                    let c = LeanLibConfig::cast_ref(cfg);
                    out.push(format!(
                        "{head} src-dir={} roots={} globs={} lib-name={:?} lib-prefix-on-windows={} needs={} extra-dep-targets={} precompile-library={} precompile-modules={} default-facets={} native-facets={} allow-import-all={}",
                        path_str(c.src_dir().as_obj()),
                        names(c.roots()),
                        dump(c.globs().as_obj()),
                        c.lib_name().as_str(),
                        c.lib_prefix_on_windows(),
                        dump(c.needs().as_obj()),
                        names(c.extra_dep_targets()),
                        c.precompile_library(),
                        c.precompile_modules(),
                        names(c.default_facets()),
                        dump(c.native_facets()),
                        c.allow_import_all(),
                    ));
                    out.push(format!("{head} lean {}", lean_config(c.to_lean_config())));
                    let src = join_rel(&pkg_src, &path_str(c.src_dir().as_obj()));
                    libs.push(Lib {
                        pkg: i,
                        label: format!("{i}.{tname}"),
                        src,
                        roots: c.roots().iter().map(name_components).collect(),
                        globs: c.globs().iter().map(glob).collect(),
                        cfg: c.clone(),
                    });
                }
                "lean_exe" => {
                    let c = LeanExeConfig::cast_ref(cfg);
                    out.push(format!(
                        "{head} src-dir={} root={} exe-name={:?} needs={} extra-dep-targets={} support-interpreter={} native-facets={}",
                        path_str(c.src_dir().as_obj()),
                        name_str(c.root().as_obj()),
                        c.exe_name().as_str(),
                        dump(c.needs().as_obj()),
                        names(c.extra_dep_targets()),
                        c.support_interpreter(),
                        dump(c.native_facets()),
                    ));
                    out.push(format!("{head} lean {}", lean_config(c.to_lean_config())));
                }
                _ => out.push(format!("{head} config {}", dump(cfg))),
            }
        }
    }
    module_graph(&libs, &mut out);
    WorkspaceCatalog { lines: out }
}
