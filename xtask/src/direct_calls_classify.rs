//! `cargo xtask direct-calls --classify [--crate NAME]` (spec 016 FR58): what each counted
//! lean-calls reference into Lean and Lake needs before it can become a direct Rust call or read.
//!
//! A reference is a call of a lean-calls function or a read of a lean-calls static, written out or
//! through a name a `use` binds, exactly as the ratchet ([`crate::direct_calls::crossings_in`])
//! counts it. A function's Lean declaration is ported (ports.txt, or a `native fn` for an
//! `@[extern]` one) by some crate, or by none; a static is the storage of a global that some
//! crate's generated glue defines (`global`, an init step's `constant`, `globals`,
//! `scalar_globals`, `aliases`), or that no crate defines. Each reference is then classed by how
//! the crate making it reaches that crate: itself or a direct dependency (rewritable now), a
//! dependency of a dependency (a direct dependency adds no build edge), a crate it does not reach
//! (a new build edge), or a crate that depends on it (a cycle: the port has to move down).

use crate::direct_calls::{MARKER, PREFIXES, all_targets, lc_uses, lean_calls_decls, name_uses};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// How a counted reference can become direct.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    /// A function whose port the crate or a direct dependency has.
    FnReachable,
    /// A function ported by a dependency of a dependency.
    FnTransitive,
    /// A function ported by a crate the crate does not reach.
    FnNewEdge,
    /// A function ported by a crate that depends on the crate.
    FnCycle,
    /// A function no crate ports.
    FnUnported,
    /// A static whose storage the crate or a direct dependency defines.
    StaticReachable,
    /// A static defined by a dependency of a dependency.
    StaticTransitive,
    /// A static defined by a crate the crate does not reach.
    StaticNewEdge,
    /// A static defined by a crate that depends on the crate.
    StaticCycle,
    /// A static no crate's glue defines.
    StaticUndefined,
    /// A path that is no lean-calls function or static.
    Unknown,
}

impl Class {
    pub const ALL: [Class; 11] = [
        Class::FnReachable,
        Class::FnTransitive,
        Class::FnNewEdge,
        Class::FnCycle,
        Class::FnUnported,
        Class::StaticReachable,
        Class::StaticTransitive,
        Class::StaticNewEdge,
        Class::StaticCycle,
        Class::StaticUndefined,
        Class::Unknown,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Class::FnReachable => "fn, port in the crate or a direct dependency",
            Class::FnTransitive => "fn, port in a dependency's dependency",
            Class::FnNewEdge => "fn, port in a crate it does not reach",
            Class::FnCycle => "fn, port in a crate that depends on it",
            Class::FnUnported => "fn, no port",
            Class::StaticReachable => "static, defined by the crate or a direct dependency",
            Class::StaticTransitive => "static, defined by a dependency's dependency",
            Class::StaticNewEdge => "static, defined by a crate it does not reach",
            Class::StaticCycle => "static, defined by a crate that depends on it",
            Class::StaticUndefined => "static, defined by no crate",
            Class::Unknown => "not a lean-calls function or static",
        }
    }

    pub fn short(self) -> &'static str {
        match self {
            Class::FnReachable => "fn-dep",
            Class::FnTransitive => "fn-trans",
            Class::FnNewEdge => "fn-edge",
            Class::FnCycle => "fn-cycle",
            Class::FnUnported => "fn-none",
            Class::StaticReachable => "st-dep",
            Class::StaticTransitive => "st-trans",
            Class::StaticNewEdge => "st-edge",
            Class::StaticCycle => "st-cycle",
            Class::StaticUndefined => "st-none",
            Class::Unknown => "other",
        }
    }
}

/// The counted lean-calls references of one source text, as
/// [`crate::direct_calls::crossings_in`] counts them: each one's 1-based line and the path it
/// stands for under `lean_calls::` (a `use`d name resolved), cut where the item's name ends (no
/// turbofish, no `.get()`).
pub fn references_in(text: &str) -> Vec<(usize, String)> {
    let item = |s: &str| -> String { crate::direct_calls::path_text(s).replace("r#", "") };
    let uses = lc_uses(text);
    let mut out = vec![];
    let mut at = 0;
    for (i, l) in text.split_inclusive('\n').enumerate() {
        let start = at;
        at += l.len();
        if uses.iter().any(|u| u.start <= start && start < u.end)
            || l.trim_start().starts_with("//")
            || l.contains(MARKER)
        {
            continue;
        }
        for p in PREFIXES {
            for (j, _) in l.match_indices(p) {
                out.push((i + 1, item(&l[j + "lean_calls::".len()..])));
            }
        }
        for (name, full) in uses
            .iter()
            .filter(|u| u.scope.0 <= start && start < u.scope.1)
            .flat_map(|u| &u.names)
        {
            for k in name_uses(l, name) {
                let tail = &l[k + name.len()..];
                let rest = match tail.strip_prefix("::") {
                    Some(t) if !item(t).is_empty() => format!("::{}", item(t)),
                    _ => String::new(),
                };
                let path = format!("{full}{rest}").replace("r#", "");
                let path = path.strip_prefix("lean_calls::").unwrap_or(&path);
                out.push((i + 1, path.to_string()));
            }
        }
    }
    out
}

/// The lean-calls statics: `<module path>::<NAME>` → (the Lean declaration its doc line names,
/// the C symbol it reads).
pub fn lean_calls_statics(root: &Path) -> BTreeMap<String, (String, String)> {
    let src = root.join("crates/lean-calls/src");
    let mut files = vec![];
    crate::util::walk(&src, &mut files);
    let mut out = BTreeMap::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
    {
        let Ok(rel) = f.strip_prefix(&src) else {
            continue;
        };
        let module = rel
            .with_extension("")
            .components()
            .map(|c| c.as_os_str().to_string_lossy().to_string())
            .filter(|c| c != "mod" && c != "lib")
            .collect::<Vec<_>>()
            .join("::");
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (name, decl, sym) in statics_of(&text) {
            let key = if module.is_empty() {
                name
            } else {
                format!("{module}::{name}")
            };
            out.insert(key, (decl, sym));
        }
    }
    out
}

/// One lean-calls file's statics: (name, the declaration its doc line names, the symbol).
pub fn statics_of(text: &str) -> Vec<(String, String, String)> {
    let mut out = vec![];
    let mut doc: Option<String> = None;
    for line in text.lines() {
        let t = line.trim();
        if let Some(d) = t.strip_prefix("/// `").and_then(|r| r.strip_suffix('`')) {
            doc = Some(d.to_string());
            continue;
        }
        if t.starts_with("#[") {
            continue;
        }
        if let Some(rest) = t.strip_prefix("pub static ") {
            let name: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            let sym = rest
                .rsplit_once("= \"")
                .and_then(|(_, s)| s.strip_suffix("\";"))
                .unwrap_or_default()
                .to_string();
            out.push((name, doc.take().unwrap_or_default(), sym));
            continue;
        }
        doc = None;
    }
    out
}

/// The global symbols a crate's generated glue (`src/gen/exports.rs`) defines storage for: its
/// `global <sym> = ..;` lines, its init steps' `constant <sym> "..."`, and its `globals`,
/// `scalar_globals` and `aliases` lists.
pub fn glue_globals(text: &str) -> BTreeSet<String> {
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut out = BTreeSet::new();
    for line in text.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("global ") {
            let sym: String = rest.chars().take_while(|&c| ident(c)).collect();
            out.insert(sym);
        } else if t.starts_with("init_steps ") {
            for (i, _) in t.match_indices("constant ") {
                let sym: String = t[i + "constant ".len()..]
                    .chars()
                    .take_while(|&c| ident(c))
                    .collect();
                out.insert(sym);
            }
        } else if let Some(rest) = ["globals [", "scalar_globals [", "aliases ["]
            .iter()
            .find_map(|p| t.strip_prefix(p))
        {
            for tok in rest.split(|c: char| !ident(c)) {
                if tok.starts_with("l_") {
                    out.insert(tok.to_string());
                }
            }
        }
    }
    out.remove("");
    out
}

/// The workspace's crates: directory → the workspace crates it depends on.
fn dependency_graph(root: &Path) -> BTreeMap<String, BTreeSet<String>> {
    let mut deps = BTreeMap::new();
    for e in std::fs::read_dir(root.join("crates"))
        .into_iter()
        .flatten()
        .flatten()
    {
        if let Ok(t) = std::fs::read_to_string(e.path().join("Cargo.toml")) {
            deps.insert(
                e.file_name().to_string_lossy().to_string(),
                crate::direct_calls::workspace_deps(&t)
                    .into_keys()
                    .collect(),
            );
        }
    }
    deps
}

/// Every crate's transitive dependencies.
fn closures(deps: &BTreeMap<String, BTreeSet<String>>) -> BTreeMap<String, BTreeSet<String>> {
    deps.keys()
        .map(|k| {
            let mut seen = BTreeSet::new();
            let mut todo: Vec<String> = deps.get(k).into_iter().flatten().cloned().collect();
            while let Some(c) = todo.pop() {
                if seen.insert(c.clone()) {
                    todo.extend(deps.get(&c).into_iter().flatten().cloned());
                }
            }
            (k.clone(), seen)
        })
        .collect()
}

/// The class of a reference from crate `krate` to something `owner` holds, for a function or a
/// static.
fn relation(
    krate: &str,
    owner: &str,
    deps: &BTreeMap<String, BTreeSet<String>>,
    reach: &BTreeMap<String, BTreeSet<String>>,
    is_static: bool,
) -> Class {
    let pick = |f: Class, s: Class| if is_static { s } else { f };
    if owner == krate || deps.get(krate).is_some_and(|d| d.contains(owner)) {
        pick(Class::FnReachable, Class::StaticReachable)
    } else if reach.get(krate).is_some_and(|d| d.contains(owner)) {
        pick(Class::FnTransitive, Class::StaticTransitive)
    } else if reach.get(owner).is_some_and(|d| d.contains(krate)) {
        pick(Class::FnCycle, Class::StaticCycle)
    } else {
        pick(Class::FnNewEdge, Class::StaticNewEdge)
    }
}

/// One classed reference: the crate making it, the class, the Lean declaration (or the path when
/// unknown) and the crate holding its port or storage.
pub struct Classed {
    pub krate: String,
    pub class: Class,
    pub decl: String,
    pub owner: String,
    /// The Rust path of the port (a function's), or "".
    pub port: String,
    /// Where the reference is: `crates/<crate>/src/…:<line>`.
    pub site: String,
}

/// Every counted reference of every crate (or of `only`), classed.
pub fn classify(root: &Path, only: Option<&str>) -> Vec<Classed> {
    let fns = lean_calls_decls(root);
    let statics = lean_calls_statics(root);
    let ports = all_targets(root);
    let mut defined: BTreeMap<String, String> = BTreeMap::new();
    let deps = dependency_graph(root);
    for krate in deps.keys() {
        let path = root.join("crates").join(krate).join("src/gen/exports.rs");
        if let Ok(text) = std::fs::read_to_string(path) {
            for sym in glue_globals(&text) {
                defined.entry(sym).or_insert_with(|| krate.clone());
            }
        }
    }
    let reach = closures(&deps);
    let mut out = vec![];
    for krate in deps.keys() {
        if only.is_some_and(|o| o != krate) {
            continue;
        }
        let mut files = vec![];
        crate::util::walk(&root.join("crates").join(krate).join("src"), &mut files);
        for f in files {
            let Ok(rel) = f.strip_prefix(root) else {
                continue;
            };
            if crate::direct_calls::counted(&rel.to_string_lossy()).is_none() {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            for (line, path) in references_in(&text) {
                let mut port = String::new();
                let (class, decl, owner) = if let Some(decl) = fns.get(&path) {
                    match ports.get(decl) {
                        Some((owner, p)) => {
                            port = p.clone();
                            (
                                relation(krate, owner, &deps, &reach, false),
                                decl.clone(),
                                owner.clone(),
                            )
                        }
                        None => (Class::FnUnported, decl.clone(), String::new()),
                    }
                } else if let Some((decl, sym)) = statics.get(&path) {
                    match defined.get(sym) {
                        Some(owner) => (
                            relation(krate, owner, &deps, &reach, true),
                            decl.clone(),
                            owner.clone(),
                        ),
                        None => (Class::StaticUndefined, decl.clone(), String::new()),
                    }
                } else {
                    (Class::Unknown, path, String::new())
                };
                out.push(Classed {
                    krate: krate.clone(),
                    class,
                    decl,
                    owner,
                    port,
                    site: format!("{}:{line}", rel.display()),
                });
            }
        }
    }
    out
}

/// The `--classify` report: totals per class, per crate, the dependency edges each class needs,
/// and the declarations referenced most in each class.
pub fn report(root: &Path, only: Option<&str>) -> String {
    use std::fmt::Write as _;
    let all = classify(root, only);
    let mut s = String::new();
    let count = |pred: &dyn Fn(&Classed) -> bool| all.iter().filter(|c| pred(c)).count();
    let _ = writeln!(
        s,
        "direct-calls --classify: {} counted references into Lean and Lake",
        all.len()
    );
    for class in Class::ALL {
        let n = count(&|c| c.class == class);
        if n > 0 {
            let _ = writeln!(s, "{n:>7}  {:<9} {}", class.short(), class.label());
        }
    }
    // Per crate, a column per class.
    let mut crates: BTreeMap<&str, BTreeMap<Class, usize>> = BTreeMap::new();
    for c in &all {
        *crates
            .entry(&c.krate)
            .or_default()
            .entry(c.class)
            .or_default() += 1;
    }
    let mut rows: Vec<(&str, &BTreeMap<Class, usize>)> =
        crates.iter().map(|(k, v)| (*k, v)).collect();
    rows.sort_by_key(|(k, v)| (std::cmp::Reverse(v.values().sum::<usize>()), *k));
    let used: Vec<Class> = Class::ALL
        .into_iter()
        .filter(|cl| all.iter().any(|c| c.class == *cl))
        .collect();
    let _ = write!(s, "\n{:<20} {:>6}", "crate", "total");
    for cl in &used {
        let _ = write!(s, " {:>8}", cl.short());
    }
    let _ = writeln!(s);
    for (k, v) in &rows {
        let _ = write!(s, "{k:<20} {:>6}", v.values().sum::<usize>());
        for cl in &used {
            let _ = write!(s, " {:>8}", v.get(cl).copied().unwrap_or(0));
        }
        let _ = writeln!(s);
    }
    // The dependency edges of the classes that need one.
    for class in [
        Class::FnTransitive,
        Class::StaticTransitive,
        Class::FnNewEdge,
        Class::StaticNewEdge,
        Class::FnCycle,
        Class::StaticCycle,
    ] {
        let mut edges: BTreeMap<(&str, &str), usize> = BTreeMap::new();
        for c in all.iter().filter(|c| c.class == class) {
            *edges.entry((&c.krate, &c.owner)).or_default() += 1;
        }
        if edges.is_empty() {
            continue;
        }
        let mut edges: Vec<_> = edges.into_iter().collect();
        edges.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let _ = writeln!(
            s,
            "\n{} ({}): crate -> owner, references",
            class.label(),
            class.short()
        );
        for ((k, o), n) in edges.iter().take(40) {
            let _ = writeln!(s, "  {k} -> {o} {n}");
        }
        if edges.len() > 40 {
            let _ = writeln!(s, "  ... {} more edges", edges.len() - 40);
        }
    }
    // The declarations referenced most in each class.
    for class in Class::ALL {
        let mut by: BTreeMap<&str, usize> = BTreeMap::new();
        for c in all.iter().filter(|c| c.class == class) {
            *by.entry(&c.decl).or_default() += 1;
        }
        if by.is_empty() {
            continue;
        }
        let mut by: Vec<_> = by.into_iter().collect();
        by.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        let top: Vec<String> = by
            .iter()
            .take(12)
            .map(|(d, n)| format!("{d} {n}"))
            .collect();
        let _ = writeln!(
            s,
            "\n{} ({}): {} declarations; most referenced: {}",
            class.label(),
            class.short(),
            by.len(),
            top.join(", ")
        );
    }
    s
}

/// The longest chain of dependencies ending at each crate, crates weighted by `weight`: when it
/// could finish building with unlimited parallelism, in weight units.
pub fn finish_times(
    deps: &BTreeMap<String, BTreeSet<String>>,
    weight: &BTreeMap<String, u64>,
) -> BTreeMap<String, u64> {
    fn fin(
        k: &str,
        deps: &BTreeMap<String, BTreeSet<String>>,
        weight: &BTreeMap<String, u64>,
        memo: &mut BTreeMap<String, u64>,
    ) -> u64 {
        if let Some(&t) = memo.get(k) {
            return t;
        }
        // A cycle (not in a cargo workspace) ends the chain.
        memo.insert(k.to_string(), 0);
        let before = deps
            .get(k)
            .into_iter()
            .flatten()
            .map(|d| fin(d, deps, weight, memo))
            .max()
            .unwrap_or(0);
        let t = before + weight.get(k).copied().unwrap_or(0);
        memo.insert(k.to_string(), t);
        t
    }
    let mut memo = BTreeMap::new();
    for k in deps.keys() {
        fin(k, deps, weight, &mut memo);
    }
    memo
}

/// spec 016 FR58: what each dependency the `fn-edge` and `st-edge` references need would cost the
/// build: the longest dependency chain (crates weighted by their Rust source bytes) with it added,
/// against without, for the whole workspace and for the crate itself, with the references it
/// would let `--write` make direct, and those wanted the other way (only one of the two can be).
pub fn edges_report(root: &Path) -> String {
    let deps = dependency_graph(root);
    let weight: BTreeMap<String, u64> = deps
        .keys()
        .map(|k| {
            let mut files = vec![];
            crate::util::walk(&root.join("crates").join(k).join("src"), &mut files);
            let bytes = files
                .iter()
                .filter(|f| f.extension().is_some_and(|e| e == "rs"))
                .filter_map(|f| f.metadata().ok())
                .map(|m| m.len())
                .sum();
            (k.clone(), bytes)
        })
        .collect();
    let base = finish_times(&deps, &weight);
    let longest = |f: &BTreeMap<String, u64>| f.values().copied().max().unwrap_or(0).max(1);
    let base_max = longest(&base);
    let mut pairs: BTreeMap<(String, String), usize> = BTreeMap::new();
    for c in classify(root, None) {
        if matches!(c.class, Class::FnNewEdge | Class::StaticNewEdge) {
            *pairs.entry((c.krate, c.owner)).or_default() += 1;
        }
    }
    let mut rows: Vec<(usize, String)> = vec![];
    for ((a, b), n) in &pairs {
        let mut with = deps.clone();
        with.entry(a.clone()).or_default().insert(b.clone());
        let f = finish_times(&with, &weight);
        let pct = |new: u64, old: u64| (new as f64 / old.max(1) as f64 - 1.0) * 100.0;
        let other = pairs.get(&(b.clone(), a.clone())).copied().unwrap_or(0);
        rows.push((
            *n,
            format!(
                "  {a} -> {b}: {n} references; longest chain {:+.1}%, {a} finishes {:+.1}%{}",
                pct(longest(&f), base_max),
                pct(f[a], base[a]),
                if other > 0 {
                    format!(" (wanted the other way: {other})")
                } else {
                    String::new()
                }
            ),
        ));
    }
    rows.sort_by(|x, y| y.0.cmp(&x.0).then(x.1.cmp(&y.1)));
    let mut out = format!(
        "direct-calls --edges: {} new dependencies the fn-edge and st-edge references need (crates weighted by Rust source bytes)\n",
        rows.len()
    );
    for (_, r) in rows {
        out.push_str(&r);
        out.push('\n');
    }
    out
}

/// spec 016 FR58: the new dependencies the `fn-edge` and `st-edge` references need that cost the build
/// nothing: with each added in turn (most references first), neither the longest dependency chain
/// nor the depending crate's own chain grows (crates weighted by Rust source bytes), and no cycle
/// forms. slean-ir gains none (xtask builds it). Added to the crates' Cargo.toml when `write`. With
/// `own_chain_may_grow`, also those that only lengthen the depending crate's own chain.
pub fn add_free_edges(
    root: &Path,
    write: bool,
    own_chain_may_grow: bool,
) -> Result<Vec<(String, String, usize)>, String> {
    let mut deps = dependency_graph(root);
    let weight: BTreeMap<String, u64> = deps
        .keys()
        .map(|k| {
            let mut files = vec![];
            crate::util::walk(&root.join("crates").join(k).join("src"), &mut files);
            let bytes = files
                .iter()
                .filter(|f| f.extension().is_some_and(|e| e == "rs"))
                .filter_map(|f| f.metadata().ok())
                .map(|m| m.len())
                .sum();
            (k.clone(), bytes)
        })
        .collect();
    let mut pairs: BTreeMap<(String, String), usize> = BTreeMap::new();
    for c in classify(root, None) {
        if matches!(c.class, Class::FnNewEdge | Class::StaticNewEdge) && c.krate != "slean-ir" {
            *pairs.entry((c.krate, c.owner)).or_default() += 1;
        }
    }
    let mut order: Vec<_> = pairs.into_iter().collect();
    order.sort_by(|x, y| y.1.cmp(&x.1).then(x.0.cmp(&y.0)));
    let mut added = vec![];
    for ((a, b), n) in order {
        let reach = closures(&deps);
        if reach.get(&b).is_some_and(|r| r.contains(&a)) {
            continue;
        }
        let before = finish_times(&deps, &weight);
        let mut with = deps.clone();
        with.entry(a.clone()).or_default().insert(b.clone());
        let after = finish_times(&with, &weight);
        let max = |f: &BTreeMap<String, u64>| f.values().copied().max().unwrap_or(0);
        // With `own_chain_may_grow`, the depending crate may finish later, so long as the longest
        // chain (the cold build's critical path, given enough cores) stays as it is.
        if (!own_chain_may_grow && after[&a] > before[&a]) || max(&after) > max(&before) {
            continue;
        }
        deps = with;
        added.push((a, b, n));
    }
    if write {
        let mut by_crate: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (a, b, _) in &added {
            by_crate.entry(a.clone()).or_default().insert(b.clone());
        }
        for (a, bs) in by_crate {
            let path = root.join("crates").join(&a).join("Cargo.toml");
            let text =
                std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            std::fs::write(&path, with_deps(&text, &bs)).map_err(|e| e.to_string())?;
        }
    }
    Ok(added)
}

/// spec 016 FR58: the dependencies crate `krate` reaches only through other dependencies and whose
/// ports or storage its references need (`fn-trans`, `st-trans`): a direct dependency on each adds no
/// build edge. Returns them, after adding them to its Cargo.toml when `write`.
pub fn add_transitive_deps(root: &Path, krate: &str, write: bool) -> Result<Vec<String>, String> {
    let owners: BTreeSet<String> = classify(root, Some(krate))
        .into_iter()
        .filter(|c| matches!(c.class, Class::FnTransitive | Class::StaticTransitive))
        .map(|c| c.owner)
        .collect();
    let path = root.join("crates").join(krate).join("Cargo.toml");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    if write && !owners.is_empty() {
        std::fs::write(&path, with_deps(&text, &owners)).map_err(|e| e.to_string())?;
    }
    Ok(owners.into_iter().collect())
}

/// A Cargo.toml with a `<dep> = { path = "../<dep>" }` line for each of `deps` at the end of its
/// `[dependencies]` table (after its last entry).
pub fn with_deps(text: &str, deps: &BTreeSet<String>) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let Some(start) = lines.iter().position(|l| l.trim() == "[dependencies]") else {
        return text.to_string();
    };
    let end = lines[start + 1..]
        .iter()
        .position(|l| l.trim_start().starts_with('['))
        .map_or(lines.len(), |i| start + 1 + i);
    let last = (start + 1..end)
        .rev()
        .find(|&i| !lines[i].trim().is_empty())
        .unwrap_or(start);
    let mut out: Vec<String> = lines[..=last].iter().map(|l| l.to_string()).collect();
    for d in deps {
        out.push(format!("{d} = {{ path = \"../{d}\" }}"));
    }
    out.extend(lines[last + 1..].iter().map(|l| l.to_string()));
    let mut s = out.join("\n");
    if text.ends_with('\n') {
        s.push('\n');
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR58: the classifier sees exactly the references the ratchet counts (written out,
    /// through a `use`d name, a static included; never a `use` line, a comment or a marked line).
    #[test]
    fn references_match_the_count() {
        let text = "use lean_calls::lean::meta::basic as mb;\n\
                    use lean_calls::lean::parser::types::MAX_PREC;\n\
                    fn f() {\n\
                    let a = lean_calls::lean::meta::infer_type::<Expr>(m, e)?;\n\
                    let b = mb::whnf(m, a)?; // a comment after code counts\n\
                    let p = MAX_PREC.get().clone();\n\
                    // lean_calls::lean::meta::f(x) in a comment\n\
                    let c = lean_calls::lake::util::g(x); // lean-calls: kept on purpose\n\
                    let d = lean_calls::init::prelude::h(x);\n\
                    }\n";
        let refs = references_in(text);
        assert_eq!(refs.len(), crate::direct_calls::crossings_in(text));
        let paths: Vec<&str> = refs.iter().map(|(_, p)| p.as_str()).collect();
        assert_eq!(
            paths,
            [
                "lean::meta::infer_type",
                "lean::meta::basic::whnf",
                "lean::parser::types::MAX_PREC",
                "init::prelude::h"
            ]
        );
    }

    /// spec 016 FR58: a crate finishes after its longest chain of dependencies.
    #[test]
    fn finish_times_follow_the_longest_chain() {
        let deps: BTreeMap<String, BTreeSet<String>> = [
            ("a".to_string(), BTreeSet::new()),
            ("b".to_string(), ["a".to_string()].into()),
            ("c".to_string(), ["a".to_string(), "b".to_string()].into()),
            ("d".to_string(), BTreeSet::new()),
        ]
        .into();
        let weight: BTreeMap<String, u64> = [("a", 1), ("b", 5), ("c", 2), ("d", 7)]
            .map(|(k, w)| (k.to_string(), w))
            .into();
        let f = finish_times(&deps, &weight);
        assert_eq!((f["a"], f["b"], f["c"], f["d"]), (1, 6, 8, 7));
    }

    /// spec 016 FR58: the transitive dependencies go at the end of `[dependencies]`.
    #[test]
    fn dependencies_are_added_at_the_end_of_the_table() {
        let toml = "[package]\nname = \"x\"\n\n[dependencies]\na = { path = \"../a\" }\nb = { path = \"../b\" }\n\n[dev-dependencies]\nc = { path = \"../c\" }\n";
        let deps: BTreeSet<String> = ["slean-lean".to_string()].into();
        assert_eq!(
            with_deps(toml, &deps),
            "[package]\nname = \"x\"\n\n[dependencies]\na = { path = \"../a\" }\nb = { path = \"../b\" }\nslean-lean = { path = \"../slean-lean\" }\n\n[dev-dependencies]\nc = { path = \"../c\" }\n"
        );
    }

    /// spec 016 FR58: the globals a crate's glue defines storage for.
    #[test]
    fn glue_globals_are_read() {
        let text = "lean_obj::export! {\n\
                    \x20   module m = \"M\";\n\
                    \x20   aliases [l_M_a];\n\
                    \x20   globals [l_M_g, l_M_h];\n\
                    \x20   scalar_globals [l_M_s: u8];\n\
                    \x20   init_steps runtime [init l_M_f -> l_M_i, constant l_M_c \"M.c\" u8, constant l_M_o \"M.o\"] meta [];\n\
                    \x20   global l_M_p = crate::m::p;\n\
                    \x20   port \"M.q\" = crate::m::q {\n\
                    \x20       fn l_M_q(x0: lean_obj::Obj) -> lean_obj::Obj;\n\
                    \x20   }\n\
                    }\n";
        let g = glue_globals(text);
        let want: BTreeSet<String> = [
            "l_M_a", "l_M_g", "l_M_h", "l_M_s", "l_M_c", "l_M_o", "l_M_p",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        assert_eq!(g, want);
    }
}

/// `--classify --list`: every counted reference, one per line: its class, the crate making it, the
/// crate owning its port or storage, its Lean declaration, the port's Rust path and its site,
/// tab-separated (spec 016 FR58: what to move or connect, declaration by declaration).
pub fn list(root: &Path, only: Option<&str>) -> String {
    let mut out = String::new();
    for c in classify(root, only) {
        out.push_str(&format!(
            "{}\t{}\t{}\t{}\t{}\t{}\n",
            c.class.short(),
            c.krate,
            c.owner,
            c.decl,
            c.port,
            c.site
        ));
    }
    out
}

/// spec 016 FR58: what moving the modules `mods` (Rust paths under `from`'s `src`) to the crate
/// `to` would do, before any code moves: the longest dependency chain (crates weighted by their
/// Rust source bytes, as `--edges` weighs them) before and after, `from`'s and `to`'s own finish,
/// and the counted references into those modules that `to` would let their callers make direct.
/// A `to` that is no crate yet is a new one depending on `new_deps`, `from` and the callers that
/// need it depending on it (a caller it would put in a cycle keeps its reference).
pub fn move_report(
    root: &Path,
    from: &str,
    mods: &[String],
    to: &str,
    new_deps: &[String],
) -> Result<String, String> {
    let mut deps = dependency_graph(root);
    if !deps.contains_key(from) {
        return Err(format!("direct-calls --move: no crate {from}"));
    }
    let mut weight: BTreeMap<String, u64> = deps
        .keys()
        .map(|k| {
            let mut files = vec![];
            crate::util::walk(&root.join("crates").join(k).join("src"), &mut files);
            let bytes = files
                .iter()
                .filter(|f| f.extension().is_some_and(|e| e == "rs"))
                .filter_map(|f| f.metadata().ok())
                .map(|m| m.len())
                .sum();
            (k.clone(), bytes)
        })
        .collect();
    let src = root.join("crates").join(from).join("src");
    let mut moved = 0u64;
    for m in mods {
        let rel = m.replace("::", "/");
        let file = src.join(format!("{rel}.rs"));
        let mut files = vec![];
        crate::util::walk(&src.join(&rel), &mut files);
        let n: u64 = std::iter::once(file)
            .chain(files)
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
            .filter_map(|f| f.metadata().ok())
            .map(|m| m.len())
            .sum();
        if n == 0 {
            return Err(format!("direct-calls --move: no module {m} in {from}"));
        }
        moved += n;
    }
    let base = finish_times(&deps, &weight);
    let longest = |f: &BTreeMap<String, u64>| f.values().copied().max().unwrap_or(0).max(1);
    let base_max = longest(&base);
    let new_crate = !deps.contains_key(to);
    if new_crate {
        deps.insert(to.to_string(), new_deps.iter().cloned().collect());
        deps.entry(from.to_string())
            .or_default()
            .insert(to.to_string());
        weight.insert(to.to_string(), 0);
    }
    *weight.get_mut(from).expect("from") -= moved.min(weight[from]);
    *weight.entry(to.to_string()).or_default() += moved;
    let in_moved = |port: &str| {
        mods.iter().any(|m| {
            port.strip_prefix(m.as_str())
                .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
        })
    };
    let all = classify(root, None);
    let refs: Vec<&Classed> = all
        .iter()
        .filter(|c| c.owner == from && in_moved(&c.port))
        .collect();
    // The moved modules' own references (their sites move with them).
    let dirs: Vec<String> = mods
        .iter()
        .map(|m| format!("crates/{from}/src/{}", m.replace("::", "/")))
        .collect();
    let own: Vec<&Classed> = all
        .iter()
        .filter(|c| {
            c.krate == from
                && dirs.iter().any(|d| {
                    c.site.starts_with(&format!("{d}.rs:")) || c.site.starts_with(&format!("{d}/"))
                })
        })
        .collect();
    let mut resolved: BTreeMap<String, usize> = BTreeMap::new();
    let mut kept: BTreeMap<String, usize> = BTreeMap::new();
    for c in &refs {
        let reach = closures(&deps);
        let reaches = |a: &str, b: &str| reach.get(a).is_some_and(|s| s.contains(b));
        let ok = if c.krate == to || reaches(&c.krate, to) {
            true
        } else if !reaches(to, &c.krate) && c.krate != from {
            // The caller gains the dependency (the new crate's, or one the move makes free).
            deps.entry(c.krate.clone())
                .or_default()
                .insert(to.to_string());
            true
        } else {
            false
        };
        *if ok { &mut resolved } else { &mut kept }
            .entry(c.krate.clone())
            .or_default() += 1;
    }
    let reach = closures(&deps);
    let mut own_direct: BTreeMap<String, usize> = BTreeMap::new();
    let mut own_kept = 0usize;
    for c in &own {
        if c.owner == to || reach.get(to).is_some_and(|s| s.contains(&c.owner)) {
            *own_direct.entry(c.owner.clone()).or_default() += 1;
        } else {
            own_kept += 1;
        }
    }
    let after = finish_times(&deps, &weight);
    let pct = |new: u64, old: u64| (new as f64 / old.max(1) as f64 - 1.0) * 100.0;
    let list = |m: &BTreeMap<String, usize>| {
        m.iter()
            .map(|(k, n)| format!("{k} {n}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    Ok(format!(
        "direct-calls --move: {} module(s), {} KB of {from} to {to}{}\n  longest chain {:+.1}% ({} -> {} KB)\n  {from} finishes {:+.1}%, {to} finishes {}\n  references made direct: {} ({})\n  references kept (the caller is {to}'s dependency): {} ({})\n  the modules' own references made direct: {} ({}), kept: {}\n",
        mods.len(),
        moved / 1024,
        if new_crate {
            format!(" (a new crate on {})", new_deps.join(", "))
        } else {
            String::new()
        },
        pct(longest(&after), base_max),
        base_max / 1024,
        longest(&after) / 1024,
        pct(after[from], base[from]),
        match base.get(to) {
            Some(&b) => format!("{:+.1}%", pct(after[to], b)),
            None => format!("at {} KB", after[to] / 1024),
        },
        resolved.values().sum::<usize>(),
        list(&resolved),
        kept.values().sum::<usize>(),
        list(&kept),
        own_direct.values().sum::<usize>(),
        list(&own_direct),
        own_kept,
    ))
}

/// spec 016 FR58: what merging the crates `group` into one (named after the first) would do, before
/// any code moves: the longest dependency chain (crates weighted by their Rust source bytes, as
/// `--edges` weighs them) before and after, the crates the merge would put in a cycle (a crate
/// that depends on one of them and that one of them depends on: it must merge too), the counted
/// references made direct (between the merged crates, and from or to the others that the merged
/// crate reaches), and the ports-compat.txt rules of the crates that merge.
pub fn merge_report(root: &Path, group: &[String]) -> Result<String, String> {
    let deps = dependency_graph(root);
    for g in group {
        if !deps.contains_key(g) {
            return Err(format!("direct-calls --merge: no crate {g}"));
        }
    }
    let weight: BTreeMap<String, u64> = deps
        .keys()
        .map(|k| {
            let mut files = vec![];
            crate::util::walk(&root.join("crates").join(k).join("src"), &mut files);
            let bytes = files
                .iter()
                .filter(|f| f.extension().is_some_and(|e| e == "rs"))
                .filter_map(|f| f.metadata().ok())
                .map(|m| m.len())
                .sum();
            (k.clone(), bytes)
        })
        .collect();
    let into = group[0].clone();
    let set: BTreeSet<String> = group.iter().cloned().collect();
    let rename = |k: &String| {
        if set.contains(k) {
            into.clone()
        } else {
            k.clone()
        }
    };
    let mut merged: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut mweight: BTreeMap<String, u64> = BTreeMap::new();
    for (k, ds) in &deps {
        let e = merged.entry(rename(k)).or_default();
        for d in ds {
            let d = rename(d);
            if d != rename(k) {
                e.insert(d);
            }
        }
        *mweight.entry(rename(k)).or_default() += weight.get(k).copied().unwrap_or(0);
    }
    // A crate both reachable from the merged crate and reaching it would close a cycle.
    let reach = closures(&merged);
    let cycle: Vec<String> = merged
        .keys()
        .filter(|k| {
            **k != into
                && reach.get(*k).is_some_and(|s| s.contains(&into))
                && reach.get(&into).is_some_and(|s| s.contains(*k))
        })
        .cloned()
        .collect();
    let base = finish_times(&deps, &weight);
    let longest = |f: &BTreeMap<String, u64>| f.values().copied().max().unwrap_or(0).max(1);
    let base_max = longest(&base);
    let after = finish_times(&merged, &mweight);
    let pct = |new: u64, old: u64| (new as f64 / old.max(1) as f64 - 1.0) * 100.0;
    let mut inside = 0usize;
    let mut outside: BTreeMap<String, usize> = BTreeMap::new();
    let mut kept = 0usize;
    for c in classify(root, None) {
        let (a, b) = (rename(&c.krate), rename(&c.owner));
        let was_direct_possible = matches!(
            c.class,
            Class::FnReachable
                | Class::FnTransitive
                | Class::StaticReachable
                | Class::StaticTransitive
        );
        if a == into && b == into {
            inside += 1;
        } else if (a == into || b == into) && !was_direct_possible {
            if reach.get(&a).is_some_and(|s| s.contains(&b)) {
                *outside.entry(if a == into { b } else { a }).or_default() += 1;
            } else {
                kept += 1;
            }
        }
    }
    let compat: usize = group
        .iter()
        .filter_map(|g| {
            std::fs::read_to_string(root.join("crates").join(g).join("ports-compat.txt")).ok()
        })
        .map(|t| {
            t.lines()
                .filter(|l| l.starts_with("<=") || l.starts_with(">=") || l.starts_with("=="))
                .count()
        })
        .sum();
    let list = |m: &BTreeMap<String, usize>| {
        m.iter()
            .map(|(k, n)| format!("{k} {n}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    Ok(format!(
        "direct-calls --merge {}: {} KB\n  longest chain {:+.1}% ({} -> {} KB); {into} finishes {}\n  cycle: {}\n  references made direct: {} between them, {} with other crates ({})\n  references still crossing: {kept}\n  ports-compat.txt rules to merge: {compat}\n",
        group.join(" + "),
        mweight[&into] / 1024,
        pct(longest(&after), base_max),
        base_max / 1024,
        longest(&after) / 1024,
        group
            .iter()
            .map(|g| format!("{:+.1}% for {g}", pct(after[&into], base[g])))
            .collect::<Vec<_>>()
            .join(", "),
        if cycle.is_empty() {
            "none".to_string()
        } else {
            format!("{} (must merge too)", cycle.join(", "))
        },
        inside,
        outside.values().sum::<usize>(),
        list(&outside),
    ))
}
