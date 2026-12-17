//! `cargo xtask consolidate crates`: the crate collapse plan (`xtask/src/consolidate/plans/crates.toml`)
//! checked against the workspace as `cargo metadata` describes it, and the moves and rewrites it
//! implies.
//!
//! The checks: every workspace crate is covered exactly once (the root or a member of one new
//! crate, or deleted); the collapsed dependency graph (normal and build dependencies; dev
//! dependencies may form cycles, as Cargo allows) has no cycle; each new crate holds crates of one
//! class (`engine`, `port`, `tool`: sync-engines' lists, spec 036 FR8 — a crate edited per Lean
//! version can't share a crate with one propagated verbatim); proc-macro crates only merge with
//! proc-macro crates; at most one build script and no staticlib member per new crate; a merged
//! member's `lib.rs` has no crate-level attribute a module can't carry.
//!
//! A merged member becomes the module `<module>` of the new crate (its `lib.rs` its `mod.rs`): its
//! users' `old::x` paths become `new::<module>::x`, its own `crate::x` and `$crate::x` paths
//! `crate::<module>::x` and `$crate::<module>::x` (`#[macro_export]` macros stay at the root). The
//! root member keeps its paths: its users' `old::x` become `new::x`.

use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The plan file.
#[derive(Deserialize, Debug, Clone, Default)]
#[serde(deny_unknown_fields)]
pub struct Plan {
    /// Crates deleted before the collapse runs (the overnight deletions): left out of the graph.
    #[serde(default)]
    pub delete: Vec<String>,
    #[serde(default)]
    pub target: Vec<Target>,
    /// Extra path rewrites applied before the generated ones (re-export paths that change shape,
    /// e.g. `slean_rt::slean_rt_std::` → `slean_rt::` once slean-rt-std is slean-rt's root).
    #[serde(default)]
    pub rewrite: Vec<Rewrite>,
    /// Text replacements in the moved files (repository path prefix), after the moves.
    #[serde(default)]
    pub text: Vec<TextRule>,
    /// Files deleted after the moves (build scripts a text rule made redundant).
    #[serde(default)]
    pub remove: Vec<String>,
    /// A crate's new class (`engine`, `port`, `tool`) where sync-engines' list is out of date
    /// (written to sync-engines' lists by `--apply`).
    #[serde(default)]
    pub reclassify: BTreeMap<String, String>,
    /// A crate's normal dependencies only its tests use: moved to `[dev-dependencies]` by `--apply`
    /// (and left out of the dependency graph the check proves acyclic).
    #[serde(default)]
    pub dev_only: BTreeMap<String, Vec<String>>,
}

/// One text replacement.
#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct TextRule {
    pub path: String,
    pub find: String,
    pub replace: String,
}

/// One extra path rewrite.
#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct Rewrite {
    pub from: String,
    pub to: String,
}

/// One crate of the collapsed workspace.
#[derive(Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct Target {
    pub name: String,
    /// Its directory, relative to the repository root (`engines/slean-rt`, `ports/slean-lean`).
    pub dir: String,
    /// `engine`, `port` or `tool`.
    pub class: String,
    /// The crate whose manifest, `lib.rs` and paths the new crate keeps.
    pub root: String,
    /// Merged crate → the module it becomes (`""`: absorbed into the root, its `lib.rs` items
    /// appended to the root's and its paths mapped to the new crate's root).
    #[serde(default)]
    pub members: BTreeMap<String, String>,
    /// Why (for the reviewer).
    #[serde(default)]
    pub why: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DepKind {
    Normal,
    Build,
    Dev,
}

/// A workspace crate, as `cargo metadata` describes it.
#[derive(Debug, Clone, Default)]
pub struct Krate {
    pub name: String,
    pub dir: PathBuf,
    /// Workspace (path) dependencies.
    pub deps: Vec<(String, DepKind)>,
    pub proc_macro: bool,
    pub crate_types: Vec<String>,
    pub bins: Vec<String>,
    pub build_rs: bool,
    pub features: BTreeMap<String, Vec<String>>,
}

/// The workspace crates (`cargo metadata --no-deps`), by name.
pub fn workspace(root: &Path) -> Result<BTreeMap<String, Krate>, String> {
    parse_metadata(&metadata(root)?)
}

/// `cargo metadata --no-deps` of the workspace at `root`.
pub fn metadata(root: &Path) -> Result<serde_json::Value, String> {
    let out = std::process::Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()))
        .args([
            "metadata",
            "--no-deps",
            "--format-version",
            "1",
            "--offline",
        ])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())
}

/// [`workspace`] from the metadata JSON.
pub fn parse_metadata(v: &serde_json::Value) -> Result<BTreeMap<String, Krate>, String> {
    let mut out = BTreeMap::new();
    let pkgs = v["packages"]
        .as_array()
        .ok_or("cargo metadata: no packages")?;
    let names: BTreeSet<String> = pkgs
        .iter()
        .filter_map(|p| p["name"].as_str().map(String::from))
        .collect();
    for p in pkgs {
        let name = p["name"].as_str().unwrap_or_default().to_string();
        let manifest = PathBuf::from(p["manifest_path"].as_str().unwrap_or_default());
        let mut k = Krate {
            name: name.clone(),
            dir: manifest.parent().map(Path::to_path_buf).unwrap_or_default(),
            ..Default::default()
        };
        for t in p["targets"].as_array().into_iter().flatten() {
            let kinds: Vec<&str> = t["kind"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|x| x.as_str())
                .collect();
            if kinds.contains(&"proc-macro") {
                k.proc_macro = true;
            }
            if kinds.contains(&"custom-build") {
                k.build_rs = true;
            }
            if kinds.contains(&"bin") {
                k.bins
                    .push(t["name"].as_str().unwrap_or_default().to_string());
            }
            if kinds.contains(&"lib")
                || kinds.contains(&"staticlib")
                || kinds.contains(&"cdylib")
                || kinds.contains(&"rlib")
            {
                for c in t["crate_types"].as_array().into_iter().flatten() {
                    if let Some(c) = c.as_str() {
                        k.crate_types.push(c.to_string());
                    }
                }
            }
        }
        for d in p["dependencies"].as_array().into_iter().flatten() {
            let dn = d["name"].as_str().unwrap_or_default().to_string();
            if d["path"].is_null() || !names.contains(&dn) {
                continue;
            }
            let kind = match d["kind"].as_str() {
                Some("dev") => DepKind::Dev,
                Some("build") => DepKind::Build,
                _ => DepKind::Normal,
            };
            k.deps.push((dn, kind));
        }
        k.deps.sort();
        k.deps.dedup();
        if let Some(f) = p["features"].as_object() {
            for (fname, list) in f {
                let items = list
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|x| x.as_str().map(String::from))
                    .collect();
                k.features.insert(fname.clone(), items);
            }
        }
        out.insert(name, k);
    }
    Ok(out)
}

/// The classes of sync-engines' lists (`ENGINE_CRATES`, `PORT_CRATES`, `TOOL_CRATES` in
/// xtask/src/sync_engines.rs), by crate.
pub fn classes(sync_engines_rs: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (konst, class) in [
        ("ENGINE_CRATES", "engine"),
        ("PORT_CRATES", "port"),
        ("TOOL_CRATES", "tool"),
    ] {
        let Some(i) = sync_engines_rs.find(&format!("pub const {konst}")) else {
            continue;
        };
        let body = &sync_engines_rs[i..];
        let Some(open) = body.find("&[") else {
            continue;
        };
        let Some(close) = body[open..].find("];") else {
            continue;
        };
        for part in body[open + 2..open + close].split('"').skip(1).step_by(2) {
            out.insert(part.to_string(), class.to_string());
        }
    }
    out
}

/// What the check found.
#[derive(Debug, Default)]
pub struct Report {
    /// The plan can't be executed as written.
    pub errors: Vec<String>,
    /// Steps `--apply` leaves to a person (build scripts to merge, crate-level attributes, …).
    pub manual: Vec<String>,
    pub notes: Vec<String>,
    /// The new crates in dependency order (dependencies first), when the graph is acyclic.
    pub order: Vec<String>,
    /// Each cycle of the collapsed graph, as the original crate edges that make it.
    pub cycles: Vec<Vec<(String, String)>>,
    /// The collapsed graph: new crate → the new crates it depends on (normal and build).
    pub graph: BTreeMap<String, BTreeSet<String>>,
}

/// Crate → the new crate it lands in (`None`: deleted).
pub fn assignment(plan: &Plan) -> BTreeMap<String, Option<String>> {
    let mut out = BTreeMap::new();
    for d in &plan.delete {
        out.insert(d.clone(), None);
    }
    for t in &plan.target {
        out.insert(t.root.clone(), Some(t.name.clone()));
        for m in t.members.keys() {
            out.insert(m.clone(), Some(t.name.clone()));
        }
    }
    out
}

/// Checks `plan` against the workspace `ws` (with `classes` from sync-engines and `lib_rs` giving a
/// crate's `src/lib.rs` text).
pub fn check(
    plan: &Plan,
    ws: &BTreeMap<String, Krate>,
    classes: &BTreeMap<String, String>,
    lib_rs: &dyn Fn(&str) -> Option<String>,
) -> Report {
    let mut r = Report::default();
    // Coverage: each crate once.
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for d in &plan.delete {
        *seen.entry(d.clone()).or_default() += 1;
    }
    let mut names = BTreeSet::new();
    for t in &plan.target {
        if !names.insert(t.name.clone()) {
            r.errors
                .push(format!("new crate `{}` is listed twice", t.name));
        }
        *seen.entry(t.root.clone()).or_default() += 1;
        for m in t.members.keys() {
            *seen.entry(m.clone()).or_default() += 1;
        }
        let mut modules = BTreeSet::new();
        for (m, module) in &t.members {
            if module.is_empty() {
                r.manual.push(format!(
                    "`{}`: `{m}` is absorbed: its lib.rs items (re-exports) join the root's lib.rs",
                    t.name
                ));
                continue;
            }
            if !modules.insert(module.clone()) {
                r.errors.push(format!(
                    "`{}`: two members become the module `{module}`",
                    t.name
                ));
            }
            if module.is_empty()
                || !module
                    .chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
            {
                r.errors.push(format!(
                    "`{}`: `{m}`'s module name `{module}` is not a Rust identifier",
                    t.name
                ));
            }
        }
        if !["engine", "port", "tool"].contains(&t.class.as_str()) {
            r.errors.push(format!(
                "`{}`: class `{}` is not engine, port or tool",
                t.name, t.class
            ));
        }
        let top = t.dir.split('/').next().unwrap_or_default();
        let want = match t.class.as_str() {
            "port" => "ports",
            _ => "engines",
        };
        if top != want {
            r.notes.push(format!(
                "`{}` ({}) is placed under `{}/`, not `{want}/`",
                t.name, t.class, top
            ));
        }
    }
    let roots: BTreeSet<&str> = plan.target.iter().map(|t| t.root.as_str()).collect();
    for (c, n) in &seen {
        if *n > 1 {
            r.errors.push(format!("crate `{c}` is listed {n} times"));
        }
        if !ws.contains_key(c) {
            if roots.contains(c.as_str()) {
                r.errors.push(format!(
                    "crate `{c}` is not a workspace crate (a target's root)"
                ));
            } else {
                // A deleted crate, or a member main already deleted: nothing to move.
                r.notes
                    .push(format!("crate `{c}` is gone from the workspace already"));
            }
        }
    }
    for c in ws.keys() {
        if !seen.contains_key(c) && c != "xtask" {
            r.errors.push(format!(
                "crate `{c}` is not in the plan (a target root or member, or `delete`)"
            ));
        }
    }
    let assign = assignment(plan);
    let new_of = |c: &str| -> Option<String> {
        if c == "xtask" {
            return Some("xtask".into());
        }
        assign.get(c).cloned().flatten()
    };
    // Per new crate: class, proc-macro, build scripts, crate types, attributes, macros.
    for t in &plan.target {
        let all: Vec<&String> = std::iter::once(&t.root).chain(t.members.keys()).collect();
        for c in &all {
            let cls = plan
                .reclassify
                .get(c.as_str())
                .or_else(|| classes.get(c.as_str()));
            match cls {
                Some(cl) if cl != &t.class => r.errors.push(format!(
                    "`{}` ({}) takes `{c}`, a {cl} crate (sync-engines, spec 036 FR8): a crate is either propagated verbatim across lean-<minor> branches or edited on each",
                    t.name, t.class
                )),
                None => r.notes.push(format!("`{c}` is in none of sync-engines' lists")),
                _ => {}
            }
        }
        let pm: BTreeSet<bool> = all
            .iter()
            .filter_map(|c| ws.get(c.as_str()))
            .map(|k| k.proc_macro)
            .collect();
        if pm.len() > 1 {
            r.errors
                .push(format!("`{}` mixes proc-macro and other crates", t.name));
        }
        let builds: Vec<&String> = all
            .iter()
            .copied()
            .filter(|c| ws.get(c.as_str()).is_some_and(|k| k.build_rs))
            .collect();
        if builds.len() > 1 {
            let texts: BTreeSet<String> = builds
                .iter()
                .filter_map(|c| ws.get(c.as_str()))
                .filter_map(|k| std::fs::read_to_string(k.dir.join("build.rs")).ok())
                .collect();
            let list = builds
                .iter()
                .map(|s| format!("`{s}`"))
                .collect::<Vec<_>>()
                .join(", ");
            if texts.len() == 1 {
                r.notes.push(format!(
                    "`{}`: the build scripts of {list} are identical: one is kept",
                    t.name
                ));
            } else {
                r.manual.push(format!(
                    "`{}`: build scripts of {list} to merge into one",
                    t.name
                ));
            }
        }
        for c in &all {
            let Some(k) = ws.get(c.as_str()) else {
                continue;
            };
            if k.crate_types
                .iter()
                .any(|x| x == "staticlib" || x == "cdylib")
                && all.len() > 1
            {
                r.errors.push(format!(
                    "`{}`: `{c}` is a {} crate; merging it changes what it links",
                    t.name,
                    k.crate_types.join("/")
                ));
            }
            if k.proc_macro && *c != &t.root {
                r.manual.push(format!(
                    "`{}`: `{c}`'s `#[proc_macro*]` entry points move into the root `lib.rs` (a proc-macro crate exports from its root only), as wrappers of its module",
                    t.name
                ));
            }
            if !k.bins.is_empty() && *c != &t.root {
                r.manual.push(format!(
                    "`{}`: `{c}`'s binaries {:?} become `[[bin]]` targets of `{}`",
                    t.name, k.bins, t.name
                ));
            }
        }
        for (m, module) in &t.members {
            let Some(text) = lib_rs(m) else { continue };
            // `#![forbid(unsafe_code)]` at the new crate's root can't be relaxed for a module.
            let forbids = |s: &str| {
                s.lines()
                    .any(|l| l.trim_start().starts_with("#![forbid(") && l.contains("unsafe_code"))
            };
            if lib_rs(&t.root).is_some_and(|r| forbids(&r)) && !forbids(&text) {
                r.errors.push(format!(
                    "`{}`: `{m}` uses `unsafe` (no `#![forbid(unsafe_code)]`), and the root `{}` forbids it (SAFETY.md: a module can't relax the crate's forbid)",
                    t.name, t.root
                ));
            }
            for line in text.lines() {
                let l = line.trim_start();
                if let Some(attr) = l.strip_prefix("#![") {
                    let crate_only = [
                        "no_std",
                        "no_main",
                        "feature",
                        "recursion_limit",
                        "type_length_limit",
                        "crate_type",
                        "crate_name",
                        "windows_subsystem",
                        "doc(html",
                    ];
                    if crate_only.iter().any(|a| attr.starts_with(a))
                        || (attr.starts_with("cfg_attr") && attr.contains("feature("))
                    {
                        r.manual.push(format!(
                            "`{}`: `{m}`'s lib.rs has the crate-level `{}`, which the module `{module}` can't carry",
                            t.name,
                            l.trim_end()
                        ));
                    }
                }
            }
            let dollar = text.matches("$crate::").count();
            if dollar > 0 {
                r.notes.push(format!(
                    "`{}`: `{m}` has macros using `$crate::` ({dollar} in lib.rs): rewritten to `$crate::{module}::` except for `#[macro_export]` macros",
                    t.name
                ));
            }
        }
        // Features: each name's lists united, references to crates merged into this one made
        // local (and dropped when they name the feature itself).
        let inside: BTreeSet<&str> = all.iter().map(|s| s.as_str()).collect();
        let mut merged: BTreeMap<String, (BTreeSet<String>, Vec<String>)> = BTreeMap::new();
        for c in &all {
            let Some(k) = ws.get(c.as_str()) else {
                continue;
            };
            for (f, items) in &k.features {
                let e = merged.entry(f.clone()).or_default();
                e.1.push(c.to_string());
                for it in items {
                    let local = it
                        .split_once('/')
                        .filter(|(dep, _)| inside.contains(dep.trim_end_matches('?')))
                        .map(|(_, feat)| feat.to_string());
                    match local {
                        Some(feat) if &feat == f => {}
                        Some(feat) => {
                            e.0.insert(feat);
                        }
                        None => {
                            e.0.insert(it.clone());
                        }
                    }
                }
            }
        }
        for (f, (items, from)) in &merged {
            if from.len() > 1 {
                r.notes.push(format!(
                    "`{}`: feature `{f}` = {:?} (from {})",
                    t.name,
                    items,
                    from.join(", ")
                ));
            }
        }
    }
    // The collapsed graph, with the original edges behind each collapsed one.
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut witness: BTreeMap<(String, String), (String, String)> = BTreeMap::new();
    for t in &plan.target {
        graph.entry(t.name.clone()).or_default();
    }
    for (c, k) in ws {
        let Some(from) = new_of(c) else { continue };
        for (d, kind) in &k.deps {
            if *kind == DepKind::Dev {
                continue;
            }
            if plan.dev_only.get(c).is_some_and(|l| l.contains(d)) {
                continue;
            }
            if assign.get(d).is_some_and(|x| x.is_none()) {
                r.notes.push(format!(
                    "`{c}` depends on `{d}`, which is deleted first: that edge must be gone by then"
                ));
                continue;
            }
            let Some(to) = new_of(d) else { continue };
            if to == from {
                continue;
            }
            graph.entry(from.clone()).or_default().insert(to.clone());
            witness
                .entry((from.clone(), to.clone()))
                .or_insert((c.clone(), d.clone()));
        }
    }
    r.graph = graph.clone();
    // Tarjan's strongly connected components; a component of more than one crate is a cycle.
    let nodes: Vec<String> = graph.keys().cloned().collect();
    let idx: BTreeMap<&str, usize> = nodes
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_str(), i))
        .collect();
    let adj: Vec<Vec<usize>> = nodes
        .iter()
        .map(|n| {
            graph[n]
                .iter()
                .filter_map(|m| idx.get(m.as_str()).copied())
                .collect()
        })
        .collect();
    let comps = tarjan(&adj);
    for comp in &comps {
        if comp.len() < 2 {
            continue;
        }
        let set: BTreeSet<usize> = comp.iter().copied().collect();
        let cyc = find_cycle(&adj, comp[0], &set);
        let edges = cyc
            .windows(2)
            .map(|w| {
                let (a, b) = (&nodes[w[0]], &nodes[w[1]]);
                witness
                    .get(&(a.clone(), b.clone()))
                    .cloned()
                    .unwrap_or((a.clone(), b.clone()))
            })
            .collect::<Vec<_>>();
        r.errors.push(format!(
            "cycle between {}: {}",
            comp.iter()
                .map(|i| format!("`{}`", nodes[*i]))
                .collect::<Vec<_>>()
                .join(", "),
            edges
                .iter()
                .map(|(a, b)| format!("{a} → {b}"))
                .collect::<Vec<_>>()
                .join(", ")
        ));
        r.cycles.push(edges);
    }
    if r.cycles.is_empty() {
        // Tarjan emits components in reverse topological order: dependencies first.
        r.order = comps.iter().flatten().map(|i| nodes[*i].clone()).collect();
    }
    r.errors.sort();
    r.errors.dedup();
    r.notes.sort();
    r.notes.dedup();
    r
}

/// Tarjan's algorithm: the strongly connected components of `adj`, each component's members, in
/// reverse topological order of the condensation (a component after every one it reaches).
pub fn tarjan(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct St<'a> {
        adj: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(s: &mut St<'_>, v: usize) {
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.stack.push(v);
        s.on[v] = true;
        for &w in &s.adj[v].clone() {
            match s.index[w] {
                None => {
                    visit(s, w);
                    s.low[v] = s.low[v].min(s.low[w]);
                }
                Some(iw) if s.on[w] => s.low[v] = s.low[v].min(iw),
                _ => {}
            }
        }
        if Some(s.low[v]) == s.index[v] {
            let mut comp = vec![];
            while let Some(w) = s.stack.pop() {
                s.on[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort();
            s.out.push(comp);
        }
    }
    let n = adj.len();
    let mut s = St {
        adj,
        index: vec![None; n],
        low: vec![0; n],
        on: vec![false; n],
        stack: vec![],
        next: 0,
        out: vec![],
    };
    for v in 0..n {
        if s.index[v].is_none() {
            visit(&mut s, v);
        }
    }
    s.out
}

/// A cycle through `start` inside the component `set`, as the node path (first = last).
fn find_cycle(adj: &[Vec<usize>], start: usize, set: &BTreeSet<usize>) -> Vec<usize> {
    // Breadth-first from start's successors back to start: the shortest cycle through start.
    let mut prev: BTreeMap<usize, usize> = BTreeMap::new();
    let mut queue = std::collections::VecDeque::new();
    for &w in &adj[start] {
        if set.contains(&w) && !prev.contains_key(&w) {
            prev.insert(w, start);
            queue.push_back(w);
        }
    }
    while let Some(v) = queue.pop_front() {
        if v == start {
            break;
        }
        for &w in &adj[v] {
            if set.contains(&w) && !prev.contains_key(&w) {
                prev.insert(w, v);
                queue.push_back(w);
            }
        }
    }
    let mut path = vec![start];
    let mut cur = start;
    for _ in 0..set.len() + 1 {
        let Some(&p) = prev.get(&cur) else { break };
        path.push(p);
        cur = p;
        if cur == start {
            break;
        }
    }
    path.reverse();
    path
}

/// The Rust identifier of a crate name.
pub fn ident(krate: &str) -> String {
    krate.replace('-', "_")
}

/// The path rewrites the plan implies, as `(from, to)` prefixes over Rust source tokens. A
/// proc-macro crate exports its macros from its root only, so a merged proc-macro member's paths
/// map to the new crate's root (its entry points move into the root `lib.rs`).
pub fn path_rewrites(plan: &Plan, ws: &BTreeMap<String, Krate>) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = plan
        .rewrite
        .iter()
        .map(|r| (r.from.clone(), r.to.clone()))
        .collect();
    for t in &plan.target {
        if t.root != t.name {
            out.push((
                format!("{}::", ident(&t.root)),
                format!("{}::", ident(&t.name)),
            ));
        }
        let proc_macro = ws.get(&t.root).is_some_and(|k| k.proc_macro);
        for (m, module) in &t.members {
            if m == &t.name {
                continue;
            }
            let to = if proc_macro || module.is_empty() {
                format!("{}::", ident(&t.name))
            } else {
                format!("{}::{module}::", ident(&t.name))
            };
            out.push((format!("{}::", ident(m)), to));
        }
    }
    out
}

/// Every `.rs` file of the workspace's crates and xtask (no build output).
fn rust_files(root: &Path) -> Vec<PathBuf> {
    let mut out = vec![];
    for top in ["crates", "engines", "ports", "xtask", "fuzz", "tests"] {
        let mut files = vec![];
        crate::util::walk(&root.join(top), &mut files);
        out.extend(files.into_iter().filter(|p| {
            p.extension().is_some_and(|e| e == "rs")
                && !p.components().any(|c| c.as_os_str() == "target")
        }));
    }
    out.sort();
    out
}

/// Occurrences of `pat` in `text` starting at an identifier boundary.
pub fn count_ident_prefix(text: &str, pat: &str) -> usize {
    let mut n = 0;
    let mut start = 0;
    while let Some(i) = text[start..].find(pat) {
        let at = start + i;
        let before = text[..at].chars().last();
        if !before.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_') {
            n += 1;
        }
        start = at + pat.len();
    }
    n
}

pub fn run(root: &Path, plan_path: &Path, apply: bool) -> Result<(), String> {
    let text =
        std::fs::read_to_string(plan_path).map_err(|e| format!("{}: {e}", plan_path.display()))?;
    let plan: Plan = toml::from_str(&text).map_err(|e| format!("{}: {e}", plan_path.display()))?;
    let meta = metadata(root)?;
    let ws = parse_metadata(&meta)?;
    let classes = classes(
        &std::fs::read_to_string(root.join("xtask/src/sync_engines.rs")).unwrap_or_default(),
    );
    let lib_rs = |c: &str| -> Option<String> {
        ws.get(c)
            .and_then(|k| std::fs::read_to_string(k.dir.join("src/lib.rs")).ok())
    };
    let r = check(&plan, &ws, &classes, &lib_rs);
    let before = ws.len();
    let after = plan.target.len();
    println!(
        "consolidate crates: {before} workspace crates (xtask included) → {after} crates ({} deleted first)",
        plan.delete.len()
    );
    println!();
    println!("| crate | class | dir | root | merged members (module) | Rust lines |");
    println!("|---|---|---|---|---|---|");
    for t in &plan.target {
        let lines: usize = std::iter::once(&t.root)
            .chain(t.members.keys())
            .filter_map(|c| ws.get(c.as_str()))
            .map(|k| {
                let mut files = vec![];
                crate::util::walk(&k.dir.join("src"), &mut files);
                files
                    .iter()
                    .filter(|p| p.extension().is_some_and(|e| e == "rs"))
                    .filter_map(|p| std::fs::read_to_string(p).ok())
                    .map(|s| s.lines().count())
                    .sum::<usize>()
            })
            .sum();
        println!(
            "| {} | {} | {} | {} | {} | {lines} |",
            t.name,
            t.class,
            t.dir,
            t.root,
            if t.members.is_empty() {
                "–".to_string()
            } else {
                t.members
                    .iter()
                    .map(|(m, module)| format!("{m} ({module})"))
                    .collect::<Vec<_>>()
                    .join(", ")
            }
        );
    }
    println!();
    if r.order.is_empty() {
        println!("collapsed graph: NOT acyclic");
    } else {
        println!("collapsed graph: acyclic; dependency order:");
        for c in &r.order {
            let deps: Vec<&String> = r.graph.get(c).into_iter().flatten().collect();
            println!(
                "  {c} ← {}",
                if deps.is_empty() {
                    "–".to_string()
                } else {
                    deps.iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                }
            );
        }
    }
    // Rewrite counts.
    let rewrites = path_rewrites(&plan, &ws);
    let files = rust_files(root);
    let mut counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for f in &files {
        let Ok(s) = std::fs::read_to_string(f) else {
            continue;
        };
        for (from, _) in &rewrites {
            let n = count_ident_prefix(&s, from);
            if n > 0 {
                let e = counts.entry(from.clone()).or_default();
                e.0 += n;
                e.1 += 1;
            }
        }
    }
    println!();
    println!("path rewrites ({} rules):", rewrites.len());
    for (from, to) in &rewrites {
        let (n, f) = counts.get(from).copied().unwrap_or_default();
        println!("  {from} → {to}  ({n} sites in {f} files)");
    }
    for (label, list) in [("manual steps", &r.manual), ("notes", &r.notes)] {
        if !list.is_empty() {
            println!();
            println!("{label}:");
            for m in list {
                println!("  - {m}");
            }
        }
    }
    if !r.errors.is_empty() {
        println!();
        println!("errors:");
        for e in &r.errors {
            println!("  - {e}");
        }
        return Err(format!("the plan has {} error(s)", r.errors.len()));
    }
    if apply {
        let o = super::crates_apply::apply(root, &plan, &ws, &meta)?;
        println!();
        println!(
            "applied: {} directories moved, {} Rust files rewritten ({} paths), {} manifests, {} other files",
            o.moved, o.rust_files, o.path_sites, o.manifests, o.text_files
        );
        if !o.manual.is_empty() {
            println!("left to do by hand:");
            for m in &o.manual {
                println!("  - {m}");
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn krate(name: &str, deps: &[&str]) -> Krate {
        Krate {
            name: name.into(),
            deps: deps
                .iter()
                .map(|d| (d.to_string(), DepKind::Normal))
                .collect(),
            ..Default::default()
        }
    }

    fn ws(list: &[(&str, &[&str])]) -> BTreeMap<String, Krate> {
        list.iter()
            .map(|(n, d)| (n.to_string(), krate(n, d)))
            .collect()
    }

    fn target(name: &str, root: &str, members: &[(&str, &str)]) -> Target {
        Target {
            name: name.into(),
            dir: format!("engines/{name}"),
            class: "engine".into(),
            root: root.into(),
            members: members
                .iter()
                .map(|(a, b)| (a.to_string(), b.to_string()))
                .collect(),
            why: String::new(),
        }
    }

    /// spec 002 FR33: a collapse that merges a crate with one that depends on it through a third
    /// crate is a cycle, reported with the original edges that make it.
    #[test]
    fn collapse_cycles_are_reported_with_their_edges() {
        // rt-std → lean-obj → rt-core: merging rt-core and rt-std makes slean-rt ⇄ lean-obj.
        let w = ws(&[
            ("rt-core", &[]),
            ("lean-obj", &["rt-core"]),
            ("rt-std", &["lean-obj", "rt-core"]),
        ]);
        let plan = Plan {
            rewrite: vec![],
            text: vec![],
            reclassify: BTreeMap::new(),
            dev_only: BTreeMap::new(),
            remove: vec![],
            delete: vec![],
            target: vec![
                target("slean-rt", "rt-core", &[("rt-std", "std")]),
                target("lean-obj", "lean-obj", &[]),
            ],
        };
        let classes = BTreeMap::new();
        let r = check(&plan, &w, &classes, &|_| None);
        assert_eq!(r.cycles.len(), 1, "{:?}", r.errors);
        let edges = &r.cycles[0];
        assert!(
            edges.contains(&("lean-obj".into(), "rt-core".into())),
            "{edges:?}"
        );
        assert!(
            edges.contains(&("rt-std".into(), "lean-obj".into())),
            "{edges:?}"
        );
        // Keeping rt-std apart (with the facade above it) is acyclic, in dependency order.
        let plan = Plan {
            rewrite: vec![],
            text: vec![],
            reclassify: BTreeMap::new(),
            dev_only: BTreeMap::new(),
            remove: vec![],
            delete: vec![],
            target: vec![
                target("slean-rt-core", "rt-core", &[]),
                target("lean-obj", "lean-obj", &[]),
                target("slean-rt", "rt-std", &[]),
            ],
        };
        let r = check(&plan, &w, &classes, &|_| None);
        assert!(r.errors.is_empty(), "{:?}", r.errors);
        assert_eq!(r.order, ["slean-rt-core", "lean-obj", "slean-rt"]);
    }

    /// spec 002 FR33: every crate is covered once; a new crate of mixed classes, or of proc-macro
    /// and other crates, is refused.
    #[test]
    fn collapse_coverage_and_class_rules() {
        let mut w = ws(&[("a", &[]), ("b", &[]), ("m", &[]), ("p", &[])]);
        w.get_mut("m").unwrap().proc_macro = true;
        let classes: BTreeMap<String, String> = [("a", "engine"), ("b", "port"), ("m", "engine")]
            .iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect();
        let plan = Plan {
            rewrite: vec![],
            text: vec![],
            reclassify: BTreeMap::new(),
            dev_only: BTreeMap::new(),
            remove: vec![],
            delete: vec![],
            target: vec![target("x", "a", &[("b", "b"), ("m", "m")])],
        };
        let r = check(&plan, &w, &classes, &|_| None);
        let all = r.errors.join("\n");
        assert!(all.contains("takes `b`, a port crate"), "{all}");
        assert!(all.contains("mixes proc-macro"), "{all}");
        assert!(all.contains("crate `p` is not in the plan"), "{all}");
    }

    /// spec 002 FR33: sync-engines' lists give each crate its class.
    #[test]
    fn collapse_reads_sync_engines_classes() {
        let src = "pub const ENGINE_CRATES: &[&str] = &[\n    \"lean-obj\",\n];\npub const PORT_CRATES: &[&str] = &[\"slean-lean\"];\n";
        let c = classes(src);
        assert_eq!(c["lean-obj"], "engine");
        assert_eq!(c["slean-lean"], "port");
        assert_eq!(
            count_ident_prefix("x lean_obj::A, my_lean_obj::B", "lean_obj::"),
            1
        );
    }
}
