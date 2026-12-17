//! `cargo xtask consolidate crates --apply`: performs the crate collapse that
//! [`super::crates`] checks. Each new crate is its root crate's directory moved to
//! `engines/<name>` or `ports/<name>`, with each merged member's `src/` as the module `src/<m>/`
//! (its `lib.rs` the module's `mod.rs`), its tests, examples and other files beside the root's, its
//! manifest united with the root's. Every manifest's path dependencies and every Rust path follow:
//! a crate's dependency key `k` on a merged member becomes `k`'s new crate (`k::x` →
//! `new::m::x`, `crate::m::x` inside the new crate itself), a merged member's own `crate::x` and
//! `$crate::x` become `crate::m::x` and `$crate::m::x`, `#[macro_export]` macros stay at the root.
//! Repository paths (`crates/<name>/…`), `-p <name>` and sync-engines' lists follow too.
//! What it can't do is listed as manual steps.

use super::crates::{Krate, Plan, Target, ident};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// A dependency as `cargo metadata` declares it.
#[derive(Debug, Clone)]
pub struct Dep {
    /// The key code uses (the rename, else the package).
    pub key: String,
    pub package: String,
    /// `None` (normal), `"dev"`, `"build"`.
    pub kind: Option<String>,
    pub target: Option<String>,
    pub path: bool,
}

/// Every workspace crate's dependencies, from the metadata JSON.
pub fn deps(meta: &serde_json::Value) -> BTreeMap<String, Vec<Dep>> {
    let mut out = BTreeMap::new();
    for p in meta["packages"].as_array().into_iter().flatten() {
        let name = p["name"].as_str().unwrap_or_default().to_string();
        let mut list = vec![];
        for d in p["dependencies"].as_array().into_iter().flatten() {
            let package = d["name"].as_str().unwrap_or_default().to_string();
            list.push(Dep {
                key: d["rename"]
                    .as_str()
                    .map(String::from)
                    .unwrap_or_else(|| package.clone()),
                package,
                kind: d["kind"].as_str().map(String::from),
                target: d["target"].as_str().map(String::from),
                path: !d["path"].is_null(),
            });
        }
        out.insert(name, list);
    }
    out
}

/// Where each old crate goes.
#[derive(Debug, Clone)]
pub struct Place {
    pub target: String,
    /// `None`: the root; `Some("")`: absorbed into the root; `Some(m)`: the module `m`.
    pub module: Option<String>,
}

pub fn places(plan: &Plan) -> BTreeMap<String, Place> {
    let mut out = BTreeMap::new();
    for t in &plan.target {
        out.insert(
            t.root.clone(),
            Place {
                target: t.name.clone(),
                module: None,
            },
        );
        for (m, module) in &t.members {
            out.insert(
                m.clone(),
                Place {
                    target: t.name.clone(),
                    module: Some(module.clone()),
                },
            );
        }
    }
    out
}

/// The `#[macro_export]` macros a crate's sources define.
pub fn exported_macros(dir: &Path) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut files = vec![];
    crate::util::walk(&dir.join("src"), &mut files);
    for f in files {
        let Ok(s) = std::fs::read_to_string(&f) else {
            continue;
        };
        let mut armed = false;
        for line in s.lines() {
            let l = line.trim();
            if l.starts_with("#[macro_export") {
                armed = true;
                continue;
            }
            if armed {
                if let Some(rest) = l.strip_prefix("macro_rules!") {
                    let name: String = rest
                        .trim()
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect();
                    out.insert(name);
                    armed = false;
                } else if !l.starts_with("#[") && !l.starts_with("//") && !l.is_empty() {
                    armed = false;
                }
            }
        }
    }
    out
}

/// One path rewrite rule over Rust tokens: `from::` (an identifier at a boundary followed by
/// `::`) → `to` (a path prefix ending in `::`), with `to_macro` for the crate's exported macros.
#[derive(Debug, Clone)]
pub struct Rule {
    pub from: String,
    pub to: String,
    pub to_macro: String,
    pub macros: BTreeSet<String>,
}

/// Applies the rules in one pass. Returns the text and the number of sites rewritten.
pub fn rewrite_paths(text: &str, rules: &[Rule]) -> (String, usize) {
    if rules.is_empty() {
        return (text.to_string(), 0);
    }
    let mut out = String::with_capacity(text.len() + 64);
    let mut n = 0;
    let bytes = text.as_bytes();
    let mut i = 0;
    'outer: while i < bytes.len() {
        let c = bytes[i];
        let at_boundary = i == 0
            || {
                let p = bytes[i - 1];
                !(p.is_ascii_alphanumeric() || p == b'_')
            }
            // After an escape sequence in a string literal (`\n`, `\t`).
            || (i >= 2 && bytes[i - 2] == b'\\' && matches!(bytes[i - 1], b'n' | b't' | b'r'));
        // An absolute path `::x` starts after a non-identifier character (not `a::x`).
        let abs_start = c == b':'
            && bytes[i..].starts_with(b"::")
            && (i == 0 || {
                let p = bytes[i - 1];
                !(p.is_ascii_alphanumeric() || p == b'_' || p == b':' || p == b'>')
            });
        if (at_boundary && (c.is_ascii_alphabetic() || c == b'_' || c == b'$')) || abs_start {
            for r in rules {
                if r.from.starts_with("::") != (c == b':') {
                    continue;
                }
                let f = r.from.as_bytes();
                if bytes[i..].starts_with(f) && bytes[i + f.len()..].starts_with(b"::") {
                    let after = &text[i + f.len() + 2..];
                    let next: String = after
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect();
                    let is_macro = r.macros.contains(&next)
                        && (after[next.len()..].starts_with('!')
                            || after[next.len()..].starts_with([';', ',', '}', ' ', '\n', ')']));
                    out.push_str(if is_macro { &r.to_macro } else { &r.to });
                    i += f.len() + 2;
                    n += 1;
                    continue 'outer;
                }
            }
        }
        // Copy one UTF-8 character.
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    (out, n)
}

/// The relative path from directory `from` to `to` (both relative to the repository root).
pub fn rel(from: &str, to: &str) -> String {
    let a: Vec<&str> = from.split('/').filter(|s| !s.is_empty()).collect();
    let b: Vec<&str> = to.split('/').filter(|s| !s.is_empty()).collect();
    let common = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut parts: Vec<String> = vec!["..".into(); a.len() - common];
    parts.extend(b[common..].iter().map(|s| s.to_string()));
    if parts.is_empty() {
        ".".into()
    } else {
        parts.join("/")
    }
}

/// A parsed inline-table dependency (`key = { path = "…", features = […], … }` or `key = "1"`).
#[derive(Debug, Clone, Default, PartialEq)]
pub struct DepSpec {
    pub fields: Vec<(String, String)>,
}

impl DepSpec {
    pub fn parse(value: &str) -> Option<DepSpec> {
        let v = value.trim();
        if v.starts_with('"') {
            return Some(DepSpec {
                fields: vec![("version".into(), v.to_string())],
            });
        }
        let inner = v.strip_prefix('{')?.strip_suffix('}')?;
        let mut fields = vec![];
        let mut depth = 0;
        let mut cur = String::new();
        let mut in_str = false;
        for ch in inner.chars() {
            match ch {
                '"' => in_str = !in_str,
                '[' if !in_str => depth += 1,
                ']' if !in_str => depth -= 1,
                ',' if !in_str && depth == 0 => {
                    if !cur.trim().is_empty() {
                        let (k, v) = cur.split_once('=')?;
                        fields.push((k.trim().to_string(), v.trim().to_string()));
                    }
                    cur.clear();
                    continue;
                }
                _ => {}
            }
            cur.push(ch);
        }
        if !cur.trim().is_empty() {
            let (k, v) = cur.split_once('=')?;
            fields.push((k.trim().to_string(), v.trim().to_string()));
        }
        Some(DepSpec { fields })
    }

    pub fn get(&self, k: &str) -> Option<&str> {
        self.fields
            .iter()
            .find(|(a, _)| a == k)
            .map(|(_, v)| v.as_str())
    }

    pub fn set(&mut self, k: &str, v: Option<String>) {
        match (self.fields.iter().position(|(a, _)| a == k), v) {
            (Some(i), Some(v)) => self.fields[i].1 = v,
            (Some(i), None) => {
                self.fields.remove(i);
            }
            (None, Some(v)) => {
                // `package` and `path` first, as the repository writes them.
                let at = if k == "package" {
                    0
                } else if k == "path" {
                    self.fields
                        .iter()
                        .take_while(|(a, _)| a == "package")
                        .count()
                } else {
                    self.fields.len()
                };
                self.fields.insert(at, (k.to_string(), v));
            }
            (None, None) => {}
        }
    }

    pub fn features(&self) -> Vec<String> {
        self.get("features")
            .map(|v| {
                v.trim_start_matches('[')
                    .trim_end_matches(']')
                    .split(',')
                    .map(|s| s.trim().trim_matches('"').to_string())
                    .filter(|s| !s.is_empty())
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn render(&self) -> String {
        if self.fields.len() == 1 && self.fields[0].0 == "version" {
            return self.fields[0].1.clone();
        }
        format!(
            "{{ {} }}",
            self.fields
                .iter()
                .map(|(k, v)| format!("{k} = {v}"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }

    /// Unites another declaration of the same dependency into this one: features united, optional
    /// only if both are.
    pub fn unite(&mut self, other: &DepSpec) {
        let mut f = self.features();
        for x in other.features() {
            if !f.contains(&x) {
                f.push(x);
            }
        }
        if !f.is_empty() {
            self.set(
                "features",
                Some(format!(
                    "[{}]",
                    f.iter()
                        .map(|s| format!("\"{s}\""))
                        .collect::<Vec<_>>()
                        .join(", ")
                )),
            );
        }
        if self.get("optional") == Some("true") && other.get("optional") != Some("true") {
            self.set("optional", None);
        }
    }
}

/// A manifest as sections of lines; an entry keeps the comment lines above it.
#[derive(Debug, Clone, Default)]
pub struct Manifest {
    /// (header, preamble lines before the first entry, entries).
    pub sections: Vec<Section>,
}

#[derive(Debug, Clone, Default)]
pub struct Section {
    /// `""` for the lines before the first header.
    pub header: String,
    pub entries: Vec<Item>,
    /// Comment and blank lines after the last entry.
    pub trailer: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct Item {
    pub comments: Vec<String>,
    pub key: String,
    pub value: String,
}

impl Manifest {
    pub fn parse(text: &str) -> Manifest {
        let mut m = Manifest::default();
        let mut cur = Section::default();
        let mut pending: Vec<String> = vec![];
        let mut lines = text.lines().peekable();
        while let Some(line) = lines.next() {
            let t = line.trim();
            if t.starts_with('[') && !t.starts_with("[[") || t.starts_with("[[") {
                if t.starts_with('[')
                    && (t.ends_with(']'))
                    && !line.starts_with(' ')
                    && !t.contains('=')
                {
                    cur.trailer = std::mem::take(&mut pending);
                    m.sections.push(std::mem::take(&mut cur));
                    cur.header = t.to_string();
                    continue;
                }
            }
            if t.is_empty() || t.starts_with('#') {
                pending.push(line.to_string());
                continue;
            }
            if let Some((k, v)) = line.split_once('=') {
                if !line.starts_with(' ') && !line.starts_with('\t') {
                    let mut value = v.trim().to_string();
                    // A multi-line array or inline table: up to its balanced close.
                    let open = |s: &str| {
                        s.matches('[').count() as i64 - s.matches(']').count() as i64
                            + s.matches('{').count() as i64
                            - s.matches('}').count() as i64
                    };
                    let mut depth = open(&value);
                    while depth > 0 {
                        let Some(next) = lines.next() else { break };
                        value.push('\n');
                        value.push_str(next);
                        depth += open(next);
                    }
                    cur.entries.push(Item {
                        comments: std::mem::take(&mut pending),
                        key: k.trim().to_string(),
                        value,
                    });
                    continue;
                }
            }
            // A continuation line we don't understand: keep it as a comment-like line.
            pending.push(line.to_string());
        }
        cur.trailer = pending;
        m.sections.push(cur);
        m
    }

    pub fn render(&self) -> String {
        let mut out = String::new();
        for s in &self.sections {
            if !s.header.is_empty() {
                out.push_str(&s.header);
                out.push('\n');
            }
            for e in &s.entries {
                for c in &e.comments {
                    out.push_str(c);
                    out.push('\n');
                }
                out.push_str(&format!("{} = {}\n", e.key, e.value));
            }
            for c in &s.trailer {
                out.push_str(c);
                out.push('\n');
            }
        }
        // One blank line between sections at most, a newline at the end.
        let mut s = out.replace("\n\n\n", "\n\n");
        while s.contains("\n\n\n") {
            s = s.replace("\n\n\n", "\n\n");
        }
        s.trim_end().to_string() + "\n"
    }

    pub fn section_mut(&mut self, header: &str) -> &mut Section {
        if let Some(i) = self.sections.iter().position(|s| s.header == header) {
            return &mut self.sections[i];
        }
        self.sections.push(Section {
            header: header.to_string(),
            entries: vec![],
            trailer: vec![String::new()],
        });
        self.sections.last_mut().unwrap()
    }
}

/// Whether a section header holds dependencies.
fn is_dep_section(h: &str) -> bool {
    h == "[dependencies]"
        || h == "[dev-dependencies]"
        || h == "[build-dependencies]"
        || (h.starts_with("[target.") && h.ends_with("dependencies]"))
}

/// The collapse's decisions for one consuming crate's dependency keys.
#[derive(Debug, Default)]
pub struct KeyMap {
    /// (consumer's new crate, old key) → the new key (`None`: the consumer's own crate).
    pub keys: BTreeMap<(String, String), Option<String>>,
}

/// What `--apply` did and left.
#[derive(Debug, Default)]
pub struct Outcome {
    pub moved: usize,
    pub rust_files: usize,
    pub path_sites: usize,
    pub manifests: usize,
    pub text_files: usize,
    pub manual: Vec<String>,
}

/// Runs `git` in `root`.
fn git(root: &Path, args: &[&str]) -> Result<(), String> {
    let st = std::process::Command::new("git")
        .args(args)
        .current_dir(root)
        .status()
        .map_err(|e| format!("git {args:?}: {e}"))?;
    if st.success() {
        Ok(())
    } else {
        Err(format!("git {args:?} failed"))
    }
}

/// Moves `from` to `to` (relative to `root`), creating parents.
fn mv(log: &mut Vec<(String, String)>, root: &Path, from: &str, to: &str) -> Result<(), String> {
    log.push((from.to_string(), to.to_string()));
    if let Some(parent) = Path::new(to).parent() {
        std::fs::create_dir_all(root.join(parent)).map_err(|e| format!("{to}: {e}"))?;
    }
    std::fs::rename(root.join(from), root.join(to)).map_err(|e| format!("mv {from} {to}: {e}"))
}

/// The files under `dir` (relative paths), sorted.
fn files_under(root: &Path, dir: &str) -> Vec<String> {
    let mut v = vec![];
    crate::util::walk(&root.join(dir), &mut v);
    let mut out: Vec<String> = v
        .into_iter()
        .filter_map(|p| {
            p.strip_prefix(root)
                .ok()
                .map(|p| p.to_string_lossy().to_string())
        })
        .collect();
    out.sort();
    out
}

/// Performs the collapse in `root`.
pub fn apply(
    root: &Path,
    plan: &Plan,
    ws: &BTreeMap<String, Krate>,
    meta: &serde_json::Value,
) -> Result<Outcome, String> {
    let mut o = Outcome::default();
    let all_deps = deps(meta);
    let place = places(plan);
    let targets: BTreeMap<String, &Target> =
        plan.target.iter().map(|t| (t.name.clone(), t)).collect();
    let rel_dir = |k: &Krate| -> String {
        k.dir
            .strip_prefix(root)
            .map(|p| p.to_string_lossy().to_string())
            .unwrap_or_default()
    };
    let deleted: BTreeSet<&str> = plan.delete.iter().map(|s| s.as_str()).collect();
    // Deleted crates still present (a trial before the deletions land) stay where they are.
    let lingering: BTreeMap<String, String> = plan
        .delete
        .iter()
        .filter_map(|d| ws.get(d).map(|k| (d.clone(), rel_dir(k))))
        .collect();
    let new_dir = |c: &str| -> Option<String> {
        if let Some(p) = place.get(c) {
            return targets.get(&p.target).map(|t| t.dir.clone());
        }
        if c == "xtask" {
            return Some("xtask".into());
        }
        lingering.get(c).cloned()
    };
    let new_crate_of = |c: &str| -> String {
        place
            .get(c)
            .map(|p| p.target.clone())
            .unwrap_or_else(|| c.to_string())
    };
    let macros: BTreeMap<String, BTreeSet<String>> = ws
        .iter()
        .map(|(n, k)| (n.clone(), exported_macros(&k.dir)))
        .collect();

    // 1. Each consuming crate's keys: per new crate, (old key) → new key.
    let mut keymap = KeyMap::default();
    for (c, list) in &all_deps {
        let consumer = new_crate_of(c);
        for d in list
            .iter()
            .filter(|d| d.path && ws.contains_key(&d.package))
        {
            if deleted.contains(d.package.as_str()) {
                continue;
            }
            let p = new_crate_of(&d.package);
            let k = if p == consumer {
                None
            } else if d.key == d.package {
                Some(p.clone())
            } else {
                Some(d.key.clone())
            };
            keymap.keys.insert((consumer.clone(), d.key.clone()), k);
        }
    }
    // Two keys on one new crate: one key for all. A deliberate rename of the new crate's root
    // (`slean-rt = { package = "slean-rt-core" }`) stays, since code and proc-macro output use it;
    // otherwise the crate's own name.
    let mut by_pkg: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
    let mut root_rename: BTreeMap<(String, String), String> = BTreeMap::new();
    for (c, list) in &all_deps {
        let consumer = new_crate_of(c);
        for d in list
            .iter()
            .filter(|d| d.path && ws.contains_key(&d.package))
        {
            if let Some(Some(k)) = keymap.keys.get(&(consumer.clone(), d.key.clone())) {
                let p = new_crate_of(&d.package);
                by_pkg
                    .entry((consumer.clone(), p.clone()))
                    .or_default()
                    .insert(k.clone());
                let is_root = targets.get(&p).is_some_and(|t| t.root == d.package);
                if is_root && d.key != d.package {
                    root_rename.insert((consumer.clone(), p), d.key.clone());
                }
            }
        }
    }
    for ((consumer, p), ks) in &by_pkg {
        if ks.len() > 1 {
            let chosen = root_rename
                .get(&(consumer.clone(), p.clone()))
                .cloned()
                .filter(|k| k != consumer)
                .unwrap_or_else(|| p.clone());
            for (key, v) in keymap.keys.iter_mut() {
                if &key.0 == consumer && v.as_ref().is_some_and(|k| ks.contains(k)) {
                    *v = Some(chosen.clone());
                }
            }
        }
    }
    // A key named like the crate that holds it (a rename such as `slean-rt = { package =
    // "slean-rt-core" }` inside the new slean-rt) would shadow the crate's own library in its
    // tests: the package's name instead.
    // Its library keeps the old key as an alias (`extern crate slean_rt_core as slean_rt;`), since
    // macro output (`::slean_rt::…` from lean-obj's `export!`) names it.
    let mut aliases: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
    for (c, list) in &all_deps {
        let consumer = new_crate_of(c);
        for d in list
            .iter()
            .filter(|d| d.path && ws.contains_key(&d.package))
        {
            let p = new_crate_of(&d.package);
            if p == consumer {
                continue;
            }
            if let Some(v) = keymap.keys.get_mut(&(consumer.clone(), d.key.clone())) {
                if v.as_deref() == Some(consumer.as_str()) {
                    *v = Some(p.clone());
                }
                // The old key named like the new crate (renamed away above or by the conflict
                // rule): the library keeps it as an alias.
                if d.key == consumer {
                    let fin = v.clone().unwrap_or(p.clone());
                    aliases
                        .entry(consumer.clone())
                        .or_default()
                        .insert((ident(&fin), ident(&consumer)));
                }
            }
        }
    }

    // 2. Rust path rules per old crate (for the files that crate owned).
    // Whether a new crate is a proc-macro crate (its macros all at its root).
    let pm_target = |target: &str| -> bool {
        targets
            .get(target)
            .and_then(|t| ws.get(&t.root))
            .is_some_and(|k| k.proc_macro)
    };
    // `lib`: rules for the crate's library sources (its own crate is `crate::`); otherwise for
    // its binaries, tests, examples and benches (its own crate is its library's name).
    let rules_for = |c: &str, lib: bool| -> Vec<Rule> {
        let consumer = new_crate_of(c);
        let mut rules = vec![];
        let mut seen = BTreeSet::new();
        for d in all_deps.get(c).into_iter().flatten() {
            if !d.path || !ws.contains_key(&d.package) || deleted.contains(d.package.as_str()) {
                continue;
            }
            if !seen.insert(d.key.clone()) {
                continue;
            }
            let Some(newkey) = keymap.keys.get(&(consumer.clone(), d.key.clone())) else {
                continue;
            };
            let base = match newkey {
                None if lib => "crate".to_string(),
                None => ident(&consumer),
                Some(k) => ident(k),
            };
            // A proc-macro crate's macros are all at its root.
            let pm = place
                .get(&d.package)
                .and_then(|p| targets.get(&p.target))
                .and_then(|t| ws.get(&t.root))
                .is_some_and(|k| k.proc_macro);
            let module = if pm {
                None
            } else {
                place.get(&d.package).and_then(|p| p.module.clone())
            };
            let to = match module.as_deref() {
                None | Some("") => format!("{base}::"),
                Some(m) => format!("{base}::{m}::"),
            };
            let to_macro = if base == "crate" {
                "crate::".to_string()
            } else {
                format!("{base}::")
            };
            let from = ident(&d.key);
            if format!("{from}::") != to || to_macro != to {
                rules.push(Rule {
                    from,
                    to,
                    to_macro,
                    macros: macros.get(&d.package).cloned().unwrap_or_default(),
                });
            }
        }
        // The crate's own name, as its tests, examples and benches use it.
        if let Some(p) = place.get(c) {
            let to = match p.module.as_deref() {
                _ if pm_target(&p.target) => format!("{}::", ident(&p.target)),
                None | Some("") => format!("{}::", ident(&p.target)),
                Some(m) => format!("{}::{m}::", ident(&p.target)),
            };
            let from = ident(c);
            if format!("{from}::") != to {
                rules.push(Rule {
                    from,
                    to,
                    to_macro: format!("{}::", ident(&p.target)),
                    macros: macros.get(c).cloned().unwrap_or_default(),
                });
            }
        }
        // The plan's own rewrites (re-export paths that change shape).
        for r in &plan.rewrite {
            rules.push(Rule {
                from: r.from.trim_end_matches("::").to_string(),
                to: r.to.clone(),
                to_macro: r.to.clone(),
                macros: BTreeSet::new(),
            });
        }
        // Longest first, so `slean_rt_core` wins over `slean_rt`.
        rules.sort_by(|a, b| b.from.len().cmp(&a.from.len()));
        rules
    };
    // A merged member's own `crate::` and `$crate::`, for its src files.
    let own_rules = |c: &str| -> Vec<Rule> {
        // A proc-macro crate's `crate::` paths are its output's (the user's crate), not its own.
        if ws.get(c).is_some_and(|k| k.proc_macro) {
            return vec![];
        }
        match place.get(c).and_then(|p| p.module.clone()) {
            Some(m) if !m.is_empty() => {
                let mac = macros.get(c).cloned().unwrap_or_default();
                vec![
                    Rule {
                        from: "$crate".into(),
                        to: format!("$crate::{m}::"),
                        to_macro: "$crate::".into(),
                        macros: mac.clone(),
                    },
                    Rule {
                        from: "crate".into(),
                        to: format!("crate::{m}::"),
                        to_macro: "crate::".into(),
                        macros: mac,
                    },
                ]
            }
            _ => vec![],
        }
    };
    // Proc-macro crates emit absolute paths to the crates their output's users depend on.
    let mut emitted: Vec<Rule> = vec![];
    for (c, p) in &place {
        let to = match p.module.as_deref() {
            _ if pm_target(&p.target) => format!("::{}::", ident(&p.target)),
            None | Some("") => format!("::{}::", ident(&p.target)),
            Some(m) => format!("::{}::{m}::", ident(&p.target)),
        };
        let from = format!("::{}", ident(c));
        if format!("{from}::") != to {
            emitted.push(Rule {
                // Absolute paths only (`::old::x`): a local module may share the name.
                from,
                to,
                to_macro: format!("::{}::", ident(&p.target)),
                macros: macros.get(c).cloned().unwrap_or_default(),
            });
        }
    }
    emitted.sort_by(|a, b| b.from.len().cmp(&a.from.len()));

    // 3. Rewrite every Rust file of every crate in place (before anything moves).
    for (c, k) in ws {
        if deleted.contains(c.as_str()) {
            continue;
        }
        let with_emitted = |mut rules: Vec<Rule>| -> Vec<Rule> {
            if k.proc_macro {
                for r in &emitted {
                    if !rules.iter().any(|x| x.from == r.from) {
                        rules.push(r.clone());
                    }
                }
                rules.sort_by(|a, b| b.from.len().cmp(&a.from.len()));
            }
            rules
        };
        let lib_rules = with_emitted(rules_for(c, true));
        let ext_rules = with_emitted(rules_for(c, false));
        let own = own_rules(c);
        for f in files_under(root, &rel_dir(k)) {
            if !f.ends_with(".rs")
                || f.contains("/target/")
                || f.starts_with("xtask/src/consolidate/")
            {
                continue;
            }
            let path = root.join(&f);
            let Ok(text) = std::fs::read_to_string(&path) else {
                continue;
            };
            // A binary root (src/main.rs, src/bin/), a test, an example or a bench is a crate of
            // its own: its `crate::` stays, and it names the library by its name.
            let src = format!("{}/src/", rel_dir(k));
            let in_src = f.starts_with(&src)
                && f != format!("{src}main.rs")
                && !f.starts_with(&format!("{src}bin/"));
            let mut all = if in_src {
                lib_rules.clone()
            } else {
                ext_rules.clone()
            };
            if in_src {
                all.extend(own.iter().cloned());
            }
            // Bare uses of a dependency key (`use slean_frontend as _;`, `extern crate k;`): gone
            // when the key is now the crate itself, renamed when its key changed.
            let consumer = new_crate_of(c);
            let original = text.clone();
            let mut text = text;
            for d in all_deps.get(c).into_iter().flatten().filter(|d| d.path) {
                let Some(newkey) = keymap.keys.get(&(consumer.clone(), d.key.clone())) else {
                    continue;
                };
                let k = ident(&d.key);
                let pats = [format!("use {k} as _;"), format!("extern crate {k};")];
                if !pats.iter().any(|p| text.contains(p.as_str())) {
                    continue;
                }
                let mut out = String::with_capacity(text.len());
                for line in text.split_inclusive('\n') {
                    let t = line.trim();
                    let t = t.strip_prefix("pub ").unwrap_or(t);
                    if pats.iter().any(|p| t == p.as_str()) {
                        match newkey {
                            None => continue,
                            Some(nk) => {
                                out.push_str(&line.replace(&k, &ident(nk)));
                                continue;
                            }
                        }
                    }
                    out.push_str(line);
                }
                text = out;
            }
            let (new, n) = rewrite_paths(&text, &all);
            if n > 0 || new != original {
                std::fs::write(&path, new).map_err(|e| format!("{f}: {e}"))?;
                o.rust_files += 1;
                o.path_sites += n;
            }
        }
    }

    // 4. Manifests: each new crate's united from its members', path dependencies re-pointed.
    let mut merged_manifests: BTreeMap<String, Manifest> = BTreeMap::new();
    for t in &plan.target {
        let all: Vec<&String> = std::iter::once(&t.root).chain(t.members.keys()).collect();
        let mut out: Option<Manifest> = None;
        for c in &all {
            let Some(k) = ws.get(c.as_str()) else {
                continue;
            };
            let text =
                std::fs::read_to_string(k.dir.join("Cargo.toml")).map_err(|e| e.to_string())?;
            let mut m = Manifest::parse(&text);
            if let Some(keys) = plan.dev_only.get(c.as_str()) {
                move_to_dev(&mut m, keys);
            }
            rewrite_manifest(
                &mut m,
                c,
                &t.name,
                &t.dir,
                &keymap,
                ws,
                &new_crate_of,
                &new_dir,
                &mut o.manual,
            );
            match &mut out {
                None => {
                    if t.root != t.name {
                        // The package's new name.
                        if let Some(s) = m.sections.iter_mut().find(|s| s.header == "[package]") {
                            for e in &mut s.entries {
                                if e.key == "name" {
                                    e.value = format!("\"{}\"", t.name);
                                }
                            }
                        }
                    }
                    out = Some(m);
                }
                Some(acc) => unite_manifest(acc, &m, c, t, &mut o.manual),
            }
        }
        if let Some(m) = out {
            merged_manifests.insert(t.name.clone(), m);
        }
    }
    // xtask and lingering crates: path dependencies re-pointed in place.
    let mut others: Vec<(String, String)> = vec![("xtask".into(), "xtask".into())];
    others.extend(lingering.iter().map(|(c, d)| (c.clone(), d.clone())));
    for (c, dir) in &others {
        let p = root.join(dir).join("Cargo.toml");
        let Ok(text) = std::fs::read_to_string(&p) else {
            continue;
        };
        let mut m = Manifest::parse(&text);
        rewrite_manifest(
            &mut m,
            c,
            c,
            dir,
            &keymap,
            ws,
            &new_crate_of,
            &new_dir,
            &mut o.manual,
        );
        fix_optional_features(&mut m);
        std::fs::write(&p, m.render()).map_err(|e| e.to_string())?;
        o.manifests += 1;
    }

    // 5. Moves (logged, so that every file's old and new paths are known after).
    let mut moves: Vec<(String, String)> = vec![];
    let mut origin: Vec<(String, String)> = vec![];
    for k in ws.values() {
        for f in files_under(root, &rel_dir(k)) {
            if !f.contains("/target/") {
                origin.push((f.clone(), f));
            }
        }
    }
    for t in &plan.target {
        let Some(rk) = ws.get(&t.root) else { continue };
        let from = rel_dir(rk);
        if from.is_empty() {
            return Err(format!("`{}` is not under {}", t.root, root.display()));
        }
        if from != t.dir {
            mv(&mut moves, root, &from, &t.dir)?;
            o.moved += 1;
        }
        let mut lib_mods: Vec<String> = vec![];
        for (m, module) in &t.members {
            let Some(k) = ws.get(m) else { continue };
            let dir = rel_dir(k);
            if module.is_empty() {
                // Its `pub use` re-exports join the root's lib.rs; those of crates now merged into
                // this one are dropped (their items are the crate's own).
                let lib =
                    std::fs::read_to_string(root.join(&dir).join("src/lib.rs")).unwrap_or_default();
                let mut kept: Vec<String> = vec![];
                for l in lib.lines() {
                    let t2 = l.trim();
                    if t2.starts_with("//") || t2.is_empty() || t2.starts_with("#![") {
                        continue;
                    }
                    let first: String = t2
                        .trim_start_matches("pub use ")
                        .trim_start_matches("::")
                        .chars()
                        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                        .collect();
                    let to_self = all_deps.get(m).into_iter().flatten().any(|d| {
                        ident(&d.key) == first
                            && keymap.keys.get(&(t.name.clone(), d.key.clone())) == Some(&None)
                    });
                    if t2.starts_with("pub use ") && !to_self {
                        kept.push(t2.to_string());
                    } else if !t2.starts_with("pub use ") {
                        o.manual.push(format!(
                            "`{}`: absorbed `{m}`'s line `{t2}` needs a home in its lib.rs",
                            t.name
                        ));
                    }
                }
                if !kept.is_empty() {
                    let lib_rs = root.join(&t.dir).join("src/lib.rs");
                    let mut text = std::fs::read_to_string(&lib_rs).map_err(|e| e.to_string())?;
                    if !text.ends_with('\n') {
                        text.push('\n');
                    }
                    text.push_str(&format!("\n// The re-exports of the former `{m}` crate.\n"));
                    for k in &kept {
                        text.push_str(k);
                        text.push('\n');
                    }
                    std::fs::write(&lib_rs, text).map_err(|e| e.to_string())?;
                }
                std::fs::remove_dir_all(root.join(&dir).join("src")).map_err(|e| e.to_string())?;
                // Its tests and extra files move like a module's.
            } else {
                let src_to = format!("{}/src/{module}", t.dir);
                if root.join(&src_to).exists() {
                    return Err(format!(
                        "{src_to} exists: `{m}` can't become the module `{module}`"
                    ));
                }
                mv(&mut moves, root, &format!("{dir}/src"), &src_to)?;
                if root.join(&src_to).join("lib.rs").exists() {
                    mv(
                        &mut moves,
                        root,
                        &format!("{src_to}/lib.rs"),
                        &format!("{src_to}/mod.rs"),
                    )?;
                }
                // `#[path]` and include paths one level deeper.

                lib_mods.push(module.clone());
                if ws.get(&t.root).is_some_and(|k| k.proc_macro) {
                    hoist_proc_macro_entries(root, &t.dir, module, &mut o.manual)?;
                }
                o.moved += 1;
            }
            // Everything else in the member's directory.
            let rest = std::fs::read_dir(root.join(&dir))
                .map_err(|e| format!("{dir}: {e}"))?
                .flatten()
                .map(|e| e.file_name().to_string_lossy().to_string())
                .collect::<Vec<_>>();
            for name in rest {
                let from = format!("{dir}/{name}");
                match name.as_str() {
                    "Cargo.toml" | "src" => {}
                    "build.rs" => {
                        let mine = std::fs::read_to_string(root.join(&from)).unwrap_or_default();
                        let theirs =
                            std::fs::read_to_string(root.join(&t.dir).join("build.rs")).ok();
                        match theirs {
                            // Identical, or every line of it already in the root's: one script.
                            Some(x)
                                if x == mine
                                    || mine
                                        .lines()
                                        .filter(|l| !l.trim().is_empty())
                                        .all(|l| x.contains(l.trim())) =>
                            {
                                std::fs::remove_file(root.join(&from))
                                    .map_err(|e| e.to_string())?;
                            }
                            None => mv(&mut moves, root, &from, &format!("{}/build.rs", t.dir))?,
                            Some(_) => {
                                let to = format!("{}/build_{module}.rs", t.dir);
                                mv(&mut moves, root, &from, &to)?;
                                o.manual.push(format!(
                                    "`{}`: `{m}`'s build script is {to}: merge it into build.rs",
                                    t.name
                                ));
                            }
                        }
                    }
                    "tests" | "examples" | "benches" => {
                        for f in files_under(root, &from) {
                            let relp = f
                                .strip_prefix(&format!("{from}/"))
                                .unwrap_or(&f)
                                .to_string();
                            let mut to = format!("{}/{name}/{relp}", t.dir);
                            if root.join(&to).exists() {
                                to = format!("{}/{name}/{module}_{relp}", t.dir);
                            }
                            mv(&mut moves, root, &f, &to)?;
                        }
                    }
                    "ports.txt" | "direct-calls.txt" => {
                        let to = format!("{}/{name}", t.dir);
                        if root.join(&to).exists() {
                            let mut a = std::fs::read_to_string(root.join(&to)).unwrap_or_default();
                            a.push_str(
                                &std::fs::read_to_string(root.join(&from)).unwrap_or_default(),
                            );
                            std::fs::write(root.join(&to), a).map_err(|e| e.to_string())?;
                            std::fs::remove_file(root.join(&from)).map_err(|e| e.to_string())?;
                        } else {
                            mv(&mut moves, root, &from, &to)?;
                        }
                    }
                    "README.md" => {
                        let to = if module.is_empty() {
                            format!("{}/README-{m}.md", t.dir)
                        } else {
                            format!("{}/src/{module}/README.md", t.dir)
                        };
                        mv(&mut moves, root, &from, &to)?;
                    }
                    _ => {
                        let to = format!("{}/{name}", t.dir);
                        if root.join(&to).exists() {
                            let to2 = format!("{}/{module}-{name}", t.dir);
                            mv(&mut moves, root, &from, &to2)?;
                            o.manual.push(format!(
                                "`{}`: `{m}`'s `{name}` is {to2} (the root has its own): check what reads it",
                                t.name
                            ));
                        } else {
                            mv(&mut moves, root, &from, &to)?;
                        }
                    }
                }
            }
            std::fs::remove_file(root.join(&dir).join("Cargo.toml")).ok();
            remove_empty_dirs(&root.join(&dir));
            if root.join(&dir).exists() {
                o.manual.push(format!(
                    "`{}`: {dir} still holds files after the move",
                    t.name
                ));
            }
        }
        if let Some(list) = aliases.get(&t.name) {
            let lib = root.join(&t.dir).join("src/lib.rs");
            let text = std::fs::read_to_string(&lib).map_err(|e| e.to_string())?;
            let mut head = String::new();
            let mut rest = text.as_str();
            while let Some(line) = rest.split_inclusive('\n').next() {
                let l = line.trim_start();
                // The header: inner docs and attributes, with the blank lines and comments between.
                if l.starts_with("//") || l.starts_with("#![") || l.trim().is_empty() {
                    head.push_str(line);
                    rest = &rest[line.len()..];
                } else {
                    break;
                }
            }
            let mut add =
                String::from("\n// Macro output names the runtime core by its old key.\n");
            for (pkg, alias) in list {
                add.push_str(&format!("extern crate {pkg} as {alias};\n"));
            }
            std::fs::write(&lib, format!("{head}{add}{rest}")).map_err(|e| e.to_string())?;
        }
        if !lib_mods.is_empty() {
            add_modules(
                &root.join(&t.dir).join("src/lib.rs"),
                &lib_mods,
                ws.get(&t.root).is_some_and(|k| k.proc_macro),
            )?;
        }
        if let Some(m) = merged_manifests.get_mut(&t.name) {
            fix_optional_features(m);
            std::fs::write(root.join(&t.dir).join("Cargo.toml"), m.render())
                .map_err(|e| e.to_string())?;
            o.manifests += 1;
        }
    }

    // Each file's final place, then the relative paths in moved Rust files.
    for (from, to) in &moves {
        for (_, cur) in origin.iter_mut() {
            if cur == from {
                *cur = to.clone();
            } else if let Some(rest) = cur.strip_prefix(&format!("{from}/")) {
                *cur = format!("{to}/{rest}");
            }
        }
    }
    {
        let old_crate_dir: BTreeMap<String, String> =
            ws.iter().map(|(c, k)| (c.clone(), rel_dir(k))).collect();
        let crate_of_file = |f: &str| -> Option<String> {
            old_crate_dir
                .iter()
                .filter(|(_, d)| f.starts_with(&format!("{d}/")))
                .max_by_key(|(_, d)| d.len())
                .map(|(c, _)| c.clone())
        };
        let moved: BTreeMap<String, String> = origin.iter().cloned().collect();
        for (old, new) in &origin {
            if old == new || !new.ends_with(".rs") {
                continue;
            }
            let Some(c) = crate_of_file(old) else {
                continue;
            };
            let old_dir = old_crate_dir[&c].clone();
            let new_dir_c = new_dir(&c).unwrap_or_else(|| old_dir.clone());
            fix_relative_paths(root, old, new, &old_dir, &new_dir_c, &moved, &mut o.manual)?;
        }
    }

    // Plan text rules and removals.
    for r in &plan.text {
        for f in files_under(root, r.path.trim_end_matches('/')) {
            let p = root.join(&f);
            let Ok(s) = std::fs::read_to_string(&p) else {
                continue;
            };
            if s.contains(&r.find) {
                std::fs::write(&p, s.replace(&r.find, &r.replace)).map_err(|e| e.to_string())?;
            }
        }
    }
    for f in &plan.remove {
        if root.join(f).exists() {
            std::fs::remove_file(root.join(f)).map_err(|e| format!("{f}: {e}"))?;
            o.manual.retain(|m| !m.contains(f.as_str()));
        }
    }

    // 6. The workspace members.
    let ws_toml = root.join("Cargo.toml");
    let text = std::fs::read_to_string(&ws_toml).map_err(|e| e.to_string())?;
    let mut members: Vec<String> = vec!["\"engines/*\"".into(), "\"ports/*\"".into()];
    members.extend(lingering.values().map(|d| format!("\"{d}\"")));
    members.push("\"xtask\"".into());
    let new = text.replace(
        "members = [\"crates/*\", \"xtask\"]",
        &format!("members = [{}]", members.join(", ")),
    );
    if new == text {
        o.manual.push("the workspace's `members` line wasn't `[\"crates/*\", \"xtask\"]`: set it to engines/*, ports/*, xtask".into());
    }
    std::fs::write(&ws_toml, new).map_err(|e| e.to_string())?;

    // 7. Repository paths, `-p` arguments and documentation paths in every text file.
    let path_map: Vec<(String, String)> = {
        let mut v = vec![];
        for (c, k) in ws {
            let old = rel_dir(k);
            let Some(p) = place.get(c) else { continue };
            let t = targets[&p.target];
            match p.module.as_deref() {
                None => {
                    if old != t.dir {
                        v.push((format!("{old}/"), format!("{}/", t.dir)));
                        v.push((old.clone(), t.dir.clone()));
                    }
                }
                Some("") => {
                    v.push((format!("{old}/src/lib.rs"), format!("{}/src/lib.rs", t.dir)));
                    v.push((format!("{old}/"), format!("{}/", t.dir)));
                    v.push((old.clone(), t.dir.clone()));
                }
                Some(m) => {
                    v.push((
                        format!("{old}/src/lib.rs"),
                        format!("{}/src/{m}/mod.rs", t.dir),
                    ));
                    v.push((format!("{old}/src/"), format!("{}/src/{m}/", t.dir)));
                    v.push((format!("{old}/Cargo.toml"), format!("{}/Cargo.toml", t.dir)));
                    v.push((format!("{old}/"), format!("{}/", t.dir)));
                    v.push((old.clone(), format!("{}/src/{m}", t.dir)));
                }
            }
        }
        v.sort_by(|a, b| b.0.len().cmp(&a.0.len()));
        v
    };
    // Crate names in prose (Markdown): a merged member is `new::module`, a renamed root `new`.
    let prose_map: Vec<(String, String)> = {
        let mut v: Vec<(String, String)> = place
            .iter()
            .filter(|(c, p)| *c != &p.target)
            .map(|(c, p)| {
                let to = match p.module.as_deref() {
                    Some(m) if !m.is_empty() && !pm_target(&p.target) => {
                        format!("{}::{m}", p.target)
                    }
                    _ => p.target.clone(),
                };
                (c.clone(), to)
            })
            .collect();
        v.sort_by(|a, b| b.0.len().cmp(&a.0.len()));
        v
    };
    let pkg_map: Vec<(String, String)> = {
        let mut v: Vec<(String, String)> = place
            .iter()
            .filter(|(c, p)| *c != &p.target)
            .map(|(c, p)| (c.clone(), p.target.clone()))
            .collect();
        v.sort_by(|a, b| b.0.len().cmp(&a.0.len()));
        v
    };
    let out = std::process::Command::new("git")
        .args(["ls-files", "--cached", "--others", "--exclude-standard"])
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    let exts = [
        "rs", "md", "toml", "tsv", "txt", "yml", "yaml", "json", "lean",
    ];
    for f in String::from_utf8_lossy(&out.stdout).lines() {
        if f.starts_with("xtask/src/consolidate/plans/") || f.starts_with("xtask/src/consolidate/")
        {
            continue;
        }
        if !Path::new(f)
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| exts.contains(&e))
        {
            continue;
        }
        let p = root.join(f);
        let Ok(text) = std::fs::read_to_string(&p) else {
            continue;
        };
        let mut new = replace_paths(&text, &path_map);
        new = replace_package_args(&new, &pkg_map);
        if f.ends_with(".md") {
            new = replace_names(&new, &prose_map);
        }
        if f.ends_with(".rs") {
            // unsafe-report's lists give each crate its tier: a merged member's entries go (its
            // code now has its new crate's tier), before the renames below would duplicate them.
            if f == "xtask/src/unsafe_report.rs" {
                let members: Vec<&String> = place
                    .iter()
                    .filter(|(c, p)| {
                        p.module.is_some() && targets.get(&p.target).is_some_and(|t| &t.root != *c)
                    })
                    .map(|(c, _)| c)
                    .collect();
                new = new
                    .split_inclusive('\n')
                    .filter(|l| {
                        let t = l.trim();
                        !members.iter().any(|m| {
                            t == format!("\"{m}\",")
                                || t.starts_with(&format!("\"{m}\", //"))
                                || (t.starts_with(&format!("(\"{m}\", ")) && t.ends_with("),"))
                        })
                    })
                    .collect();
            }
            // A crate's name as a string literal (`"slean-kcheck"` in a package list) names its
            // new crate.
            for (from, to) in &pkg_map {
                new = new.replace(&format!("\"{from}\""), &format!("\"{to}\""));
            }
        }
        if new != text {
            std::fs::write(&p, new).map_err(|e| e.to_string())?;
            o.text_files += 1;
        }
    }

    // 8. sync-engines' lists: the new crates by class.
    let se = root.join("xtask/src/sync_engines.rs");
    if let Ok(text) = std::fs::read_to_string(&se) {
        let mut new = text.clone();
        let current = super::crates::classes(&text);
        for (konst, class) in [
            ("ENGINE_CRATES", "engine"),
            ("PORT_CRATES", "port"),
            ("TOOL_CRATES", "tool"),
        ] {
            let mut names: Vec<String> = plan
                .target
                .iter()
                .filter(|t| t.class == class)
                .map(|t| format!("    \"{}\",", t.name))
                .collect();
            // Deleted crates still present keep their class until they go.
            names.extend(
                lingering
                    .keys()
                    .filter(|c| current.get(c.as_str()).map(String::as_str) == Some(class))
                    .map(|c| format!("    \"{c}\",")),
            );
            new = replace_const_list(&new, konst, &names);
        }
        if new != text {
            std::fs::write(&se, new).map_err(|e| e.to_string())?;
        }
    }
    let _ = git(root, &["add", "-A", "."]);
    Ok(o)
}

/// Features naming dependencies that are no longer optional (a merge made them part of a
/// non-optional dependency): `dep:k` dropped, `k?/f` becoming `k/f`.
pub fn fix_optional_features(m: &mut Manifest) {
    let mut optional: BTreeSet<String> = BTreeSet::new();
    let mut all: BTreeSet<String> = BTreeSet::new();
    for s in &m.sections {
        if !is_dep_section(&s.header) {
            continue;
        }
        for e in &s.entries {
            all.insert(e.key.clone());
            if DepSpec::parse(&e.value).is_some_and(|d| d.get("optional") == Some("true")) {
                optional.insert(e.key.clone());
            }
        }
    }
    // A key optional in one section and not in another (e.g. normal vs target-specific) stays.
    for s in &mut m.sections {
        if s.header != "[features]" {
            continue;
        }
        for e in &mut s.entries {
            let items: Vec<String> = e
                .value
                .trim()
                .trim_matches(['[', ']'])
                .split(',')
                .map(|x| x.trim().trim_matches('"').to_string())
                .filter(|x| !x.is_empty())
                .collect();
            let mut out: Vec<String> = vec![];
            for it in items {
                if let Some(k) = it.strip_prefix("dep:") {
                    if all.contains(k) && !optional.contains(k) {
                        continue;
                    }
                } else if let Some((k, f)) = it.split_once("?/") {
                    if all.contains(k) && !optional.contains(k) {
                        out.push(format!("{k}/{f}"));
                        continue;
                    }
                }
                if !out.contains(&it) {
                    out.push(it);
                }
            }
            e.value = format!(
                "[{}]",
                out.iter()
                    .map(|x| format!("\"{x}\""))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
    }
}

/// The `&[...]` list of `pub const NAME` replaced with `items`.
fn replace_const_list(text: &str, konst: &str, items: &[String]) -> String {
    let Some(i) = text.find(&format!("pub const {konst}")) else {
        return text.to_string();
    };
    let Some(open) = text[i..].find("= &[").map(|x| i + x + 2) else {
        return text.to_string();
    };
    let Some(close) = text[open..].find("];").map(|x| open + x) else {
        return text.to_string();
    };
    format!(
        "{}&[\n{}\n{}",
        &text[..open],
        items.join("\n"),
        &text[close..]
    )
}

/// Repository paths (`crates/x/…`) replaced, longest first, at path boundaries.
pub fn replace_paths(text: &str, map: &[(String, String)]) -> String {
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    let b = text.as_bytes();
    'outer: while i < b.len() {
        let boundary =
            i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_' || b[i - 1] == b'-');
        if boundary && map.iter().any(|(f, _)| f.as_bytes().first() == Some(&b[i])) {
            for (from, to) in map {
                if text[i..].starts_with(from.as_str()) {
                    let end = i + from.len();
                    let next = text[end..].chars().next();
                    let ok = from.ends_with('/')
                        || !next.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-');
                    if ok {
                        out.push_str(to);
                        i = end;
                        continue 'outer;
                    }
                }
            }
        }
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Whole-word crate names (not inside a longer name or a path) replaced.
pub fn replace_names(text: &str, map: &[(String, String)]) -> String {
    let mut out = String::with_capacity(text.len());
    let b = text.as_bytes();
    let mut i = 0;
    'outer: while i < b.len() {
        let ok_before = i == 0
            || !(b[i - 1].is_ascii_alphanumeric()
                || b[i - 1] == b'-'
                || b[i - 1] == b'_'
                || b[i - 1] == b'/');
        if ok_before {
            for (from, to) in map {
                if text[i..].starts_with(from.as_str()) {
                    let next = text[i + from.len()..].chars().next();
                    if !next.is_some_and(|c| {
                        c.is_ascii_alphanumeric() || c == '-' || c == '_' || c == '/'
                    }) {
                        out.push_str(to);
                        i += from.len();
                        continue 'outer;
                    }
                }
            }
        }
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// `-p <crate>` and `--package <crate>` (also `"-p", "<crate>"` in Rust argument lists) renamed.
pub fn replace_package_args(text: &str, map: &[(String, String)]) -> String {
    let mut s = text.to_string();
    for (from, to) in map {
        for (pre, post) in [
            ("-p ", ""),
            ("--package ", ""),
            ("\"-p\", \"", "\""),
            ("\"--package\", \"", "\""),
            ("\"-p=", "\""),
            ("-p=", ""),
        ] {
            let pat = format!("{pre}{from}{post}");
            let rep = format!("{pre}{to}{post}");
            let mut out = String::with_capacity(s.len());
            let mut rest = s.as_str();
            while let Some(i) = rest.find(&pat) {
                let after = &rest[i + pat.len()..];
                let ends = post.ends_with('"')
                    || !after
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-');
                out.push_str(&rest[..i]);
                out.push_str(if ends { &rep } else { &pat });
                rest = after;
            }
            out.push_str(rest);
            s = out;
        }
    }
    s
}

/// The `[dependencies]` entries named in `keys` moved to `[dev-dependencies]` (where an entry of
/// the same key there already covers it, the normal one just goes).
pub fn move_to_dev(m: &mut Manifest, keys: &[String]) {
    let mut moved: Vec<Item> = vec![];
    if let Some(s) = m.sections.iter_mut().find(|s| s.header == "[dependencies]") {
        let (go, stay): (Vec<Item>, Vec<Item>) = std::mem::take(&mut s.entries)
            .into_iter()
            .partition(|e| keys.contains(&e.key));
        s.entries = stay;
        moved = go;
    }
    if moved.is_empty() {
        return;
    }
    let dev = m.section_mut("[dev-dependencies]");
    for e in moved {
        if !dev.entries.iter().any(|x| x.key == e.key) {
            dev.entries.push(e);
        }
    }
}

/// A manifest's path dependencies on workspace crates re-pointed for its crate's new place.
#[allow(clippy::too_many_arguments)]
fn rewrite_manifest(
    m: &mut Manifest,
    old: &str,
    consumer: &str,
    consumer_dir: &str,
    keymap: &KeyMap,
    ws: &BTreeMap<String, Krate>,
    new_crate_of: &dyn Fn(&str) -> String,
    new_dir: &dyn Fn(&str) -> Option<String>,
    manual: &mut Vec<String>,
) {
    let mut renamed: BTreeMap<String, Option<String>> = BTreeMap::new();
    for s in &mut m.sections {
        if !is_dep_section(&s.header) {
            continue;
        }
        let mut keep = vec![];
        for mut e in std::mem::take(&mut s.entries) {
            let Some(mut spec) = DepSpec::parse(&e.value) else {
                keep.push(e);
                continue;
            };
            if spec.get("path").is_none() {
                keep.push(e);
                continue;
            }
            let package = spec
                .get("package")
                .map(|p| p.trim_matches('"').to_string())
                .unwrap_or_else(|| e.key.clone());
            if !ws.contains_key(&package) {
                keep.push(e);
                continue;
            }
            let p = new_crate_of(&package);
            let Some(dir) = new_dir(&package) else {
                manual.push(format!(
                    "`{old}` depends on `{package}`, which is deleted: drop that dependency"
                ));
                continue;
            };
            match keymap.keys.get(&(consumer.to_string(), e.key.clone())) {
                Some(None) => {
                    renamed.insert(e.key.clone(), None);
                    continue; // its own crate now
                }
                Some(Some(k)) => {
                    if k != &e.key {
                        renamed.insert(e.key.clone(), Some(k.clone()));
                    }
                    e.key = k.clone();
                }
                None => {}
            }
            spec.set("path", Some(format!("\"{}\"", rel(consumer_dir, &dir))));
            spec.set(
                "package",
                if e.key == p {
                    None
                } else {
                    Some(format!("\"{p}\""))
                },
            );
            e.value = spec.render();
            // Two old keys now on one crate: unite them.
            if let Some(prev) = keep.iter_mut().find(|x: &&mut Item| x.key == e.key) {
                if let (Some(mut a), Some(b)) =
                    (DepSpec::parse(&prev.value), DepSpec::parse(&e.value))
                {
                    a.unite(&b);
                    prev.value = a.render();
                    prev.comments.extend(e.comments);
                    continue;
                }
            }
            keep.push(e);
        }
        s.entries = keep;
    }
    // Features naming renamed or now-local keys.
    for s in &mut m.sections {
        if s.header != "[features]" {
            continue;
        }
        for e in &mut s.entries {
            let fname = e.key.clone();
            let items: Vec<String> = e
                .value
                .trim()
                .trim_start_matches('[')
                .trim_end_matches(']')
                .split(',')
                .map(|x| x.trim().trim_matches('"').to_string())
                .filter(|x| !x.is_empty())
                .collect();
            let mut out: Vec<String> = vec![];
            for it in items {
                let (dep_prefix, dep, rest) = if let Some(d) = it.strip_prefix("dep:") {
                    ("dep:", d.to_string(), String::new())
                } else if let Some((d, f)) = it.split_once('/') {
                    let (d, q) = match d.strip_suffix('?') {
                        Some(d) => (d, "?"),
                        None => (d, ""),
                    };
                    ("", d.to_string(), format!("{q}/{f}"))
                } else {
                    out.push(it);
                    continue;
                };
                match renamed.get(&dep) {
                    Some(None) => {
                        // Now this crate's own: `dep/feat` is the local `feat`.
                        if let Some(f) = rest.trim_start_matches('?').strip_prefix('/') {
                            if f != fname {
                                out.push(f.to_string());
                            }
                        } else {
                            manual.push(format!("`{old}`: feature `{fname}` enabled the optional dependency `{dep}`, now part of the same crate"));
                        }
                    }
                    Some(Some(k)) => out.push(format!("{dep_prefix}{k}{rest}")),
                    None => out.push(it),
                }
            }
            out.dedup();
            e.value = format!(
                "[{}]",
                out.iter()
                    .map(|x| format!("\"{x}\""))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
    }
}

/// A member's manifest united into the new crate's.
fn unite_manifest(
    acc: &mut Manifest,
    m: &Manifest,
    member: &str,
    t: &Target,
    manual: &mut Vec<String>,
) {
    for s in &m.sections {
        match s.header.as_str() {
            "" | "[package]" => {}
            h if is_dep_section(h) || h == "[features]" => {
                let dst = acc.section_mut(h);
                for e in &s.entries {
                    if let Some(prev) = dst.entries.iter_mut().find(|x| x.key == e.key) {
                        if h == "[features]" {
                            let mut items: Vec<String> = prev
                                .value
                                .trim_matches(['[', ']'])
                                .split(',')
                                .map(|x| x.trim().to_string())
                                .filter(|x| !x.is_empty())
                                .collect();
                            for x in e
                                .value
                                .trim_matches(['[', ']'])
                                .split(',')
                                .map(|x| x.trim().to_string())
                            {
                                if !x.is_empty() && !items.contains(&x) {
                                    items.push(x);
                                }
                            }
                            prev.value = format!("[{}]", items.join(", "));
                        } else if let (Some(mut a), Some(b)) =
                            (DepSpec::parse(&prev.value), DepSpec::parse(&e.value))
                        {
                            a.unite(&b);
                            prev.value = a.render();
                        }
                    } else {
                        let mut e = e.clone();
                        if e.comments.is_empty() {
                            e.comments.push(format!("# {member}"));
                        }
                        dst.entries.push(e);
                    }
                }
            }
            "[lib]" => {
                let norm = |v: Vec<(&String, &String)>| -> Vec<(String, String)> {
                    v.into_iter()
                        .filter(|(k, v)| {
                            !(k.as_str() == "path" && v.trim_matches('"') == "src/lib.rs")
                        })
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect()
                };
                let mine = norm(s.entries.iter().map(|e| (&e.key, &e.value)).collect());
                let theirs = acc
                    .sections
                    .iter()
                    .find(|x| x.header == "[lib]")
                    .map(|x| norm(x.entries.iter().map(|e| (&e.key, &e.value)).collect()))
                    .unwrap_or_default();
                if !mine.is_empty() && mine != theirs {
                    manual.push(format!(
                        "`{}`: `{member}`'s [lib] ({}) differs from the root's",
                        t.name,
                        mine.iter()
                            .map(|(k, v)| format!("{k} = {v}"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ));
                }
            }
            h if h.starts_with("[lints") => {
                if !acc.sections.iter().any(|x| x.header == h) {
                    acc.sections.push(s.clone());
                } else {
                    let dst = acc.section_mut(h);
                    for e in &s.entries {
                        match dst.entries.iter().find(|x| x.key == e.key) {
                            None => dst.entries.push(e.clone()),
                            Some(x) if x.value == e.value => {}
                            Some(x) => manual.push(format!(
                                "`{}`: lint `{}` is {} in the root and {} in `{member}`",
                                t.name, e.key, x.value, e.value
                            )),
                        }
                    }
                }
            }
            h @ ("[[bin]]" | "[[test]]" | "[[bench]]" | "[[example]]") => {
                // A target of the member: its paths under the module's directory.
                let mut s2 = s.clone();
                for e in &mut s2.entries {
                    if e.key == "path" {
                        let p = e.value.trim_matches('"').to_string();
                        let module = t.members.get(member).cloned().unwrap_or_default();
                        let np = match p.strip_prefix("src/") {
                            Some(rest) if !module.is_empty() => format!("src/{module}/{rest}"),
                            _ => p.clone(),
                        };
                        e.value = format!("\"{np}\"");
                    }
                }
                if !s2.entries.iter().any(|e| e.key == "path") {
                    manual.push(format!(
                        "`{}`: `{member}`'s {h} has no `path`: give it its file under the module",
                        t.name
                    ));
                }
                if s2.trailer.is_empty() {
                    s2.trailer.push(String::new());
                }
                acc.sections.push(s2);
            }
            other => manual.push(format!(
                "`{}`: `{member}`'s manifest section {other} needs a manual merge",
                t.name
            )),
        }
    }
}

/// `a/b/../c` → `a/c`.
fn normalize(p: &str) -> String {
    let mut out: Vec<&str> = vec![];
    for part in p.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                out.pop();
            }
            x => out.push(x),
        }
    }
    out.join("/")
}

fn parent(p: &str) -> String {
    p.rsplit_once('/')
        .map(|(a, _)| a.to_string())
        .unwrap_or_default()
}

/// The relative paths in a moved Rust file made to reach what they reached before: a path in an
/// `include_str!`, `include_bytes!` or `#[path]` is relative to the file, one joined to
/// `CARGO_MANIFEST_DIR` (or a `manifest` directory) to its crate. The target's own move is
/// followed (`moved`: old → new repository paths of every moved file).
fn fix_relative_paths(
    root: &Path,
    old_file: &str,
    new_file: &str,
    old_crate: &str,
    new_crate: &str,
    moved: &BTreeMap<String, String>,
    manual: &mut Vec<String>,
) -> Result<(), String> {
    let p = root.join(new_file);
    let Ok(text) = std::fs::read_to_string(&p) else {
        return Ok(());
    };
    let map_target = |old: &str| -> String {
        if let Some(n) = moved.get(old) {
            return n.clone();
        }
        // A directory: from any moved file under it.
        let prefix = format!("{old}/");
        for (o, n) in moved {
            if let Some(rest) = o.strip_prefix(&prefix) {
                if let Some(d) = n.strip_suffix(&format!("/{rest}")) {
                    return d.to_string();
                }
            }
        }
        old.to_string()
    };
    let mut out = String::with_capacity(text.len());
    let mut changed = false;
    for line in text.split_inclusive('\n') {
        let file_rel = line.contains("include_str!")
            || line.contains("include_bytes!")
            || line.contains("#[path");
        let crate_rel = line.contains("CARGO_MANIFEST_DIR") || line.contains("manifest");
        if !(file_rel || crate_rel) || !line.contains("../") {
            out.push_str(line);
            continue;
        }
        let (base_old, base_new) = if file_rel {
            (parent(old_file), parent(new_file))
        } else {
            (old_crate.to_string(), new_crate.to_string())
        };
        let mut l = String::new();
        let mut rest = line;
        while let Some(i) = rest.find('"') {
            l.push_str(&rest[..=i]);
            rest = &rest[i + 1..];
            let Some(j) = rest.find('"') else { break };
            let lit = &rest[..j];
            let lead = if lit.starts_with("/../") { "/" } else { "" };
            let body = &lit[lead.len()..];
            if body.starts_with("../") {
                let resolved = normalize(&format!("{base_old}/{body}"));
                let target = map_target(&resolved);
                let new_lit = rel(&base_new, &target);
                let trailing = if body.ends_with('/') && !new_lit.ends_with('/') {
                    "/"
                } else {
                    ""
                };
                let new_lit = format!("{lead}{new_lit}{trailing}");
                if new_lit != lit {
                    changed = true;
                    l.push_str(&new_lit);
                } else {
                    l.push_str(lit);
                }
            } else {
                l.push_str(lit);
            }
            l.push('"');
            rest = &rest[j + 1..];
        }
        l.push_str(rest);
        out.push_str(&l);
    }
    if changed {
        std::fs::write(&p, out).map_err(|e| format!("{new_file}: {e}"))?;
        if !moved.contains_key(old_file) {
            manual.push(format!("{new_file}: relative paths rewritten; check them"));
        }
    }
    Ok(())
}

/// A proc-macro crate exports its macros from its root only: a merged proc-macro member's
/// `#[proc_macro*]` functions (in its `mod.rs`) lose the attribute, and the root `lib.rs` gets a
/// wrapper carrying it that calls them.
fn hoist_proc_macro_entries(
    root: &Path,
    dir: &str,
    module: &str,
    manual: &mut Vec<String>,
) -> Result<(), String> {
    let modrs = root.join(dir).join("src").join(module).join("mod.rs");
    let Ok(text) = std::fs::read_to_string(&modrs) else {
        return Ok(());
    };
    let lib = root.join(dir).join("src/lib.rs");
    let lib_text = std::fs::read_to_string(&lib).map_err(|e| e.to_string())?;
    let lines: Vec<&str> = text.lines().collect();
    let mut out: Vec<String> = vec![];
    let mut wrappers = String::new();
    let mut i = 0;
    while i < lines.len() {
        let t = lines[i].trim_start();
        if t.starts_with("#[proc_macro") {
            // The attribute, possibly over several lines.
            let mut attr = String::new();
            let mut depth = 0i64;
            loop {
                let l = lines[i];
                depth += l.matches('[').count() as i64 - l.matches(']').count() as i64;
                attr.push_str(l.trim());
                i += 1;
                if depth <= 0 || i >= lines.len() {
                    break;
                }
                attr.push(' ');
            }
            // The function's signature, up to its `{`.
            let mut sig = String::new();
            let mut j = i;
            while j < lines.len() && !sig.contains('{') {
                if !lines[j].trim_start().starts_with("#[")
                    && !lines[j].trim_start().starts_with("///")
                {
                    sig.push_str(lines[j].trim());
                    sig.push(' ');
                }
                j += 1;
            }
            let sig = sig.split('{').next().unwrap_or_default().trim().to_string();
            let name: String = sig
                .split("fn ")
                .nth(1)
                .unwrap_or_default()
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            let params: Vec<String> = sig
                .split_once('(')
                .and_then(|(_, r)| r.rsplit_once(')').map(|(p, _)| p.to_string()))
                .unwrap_or_default()
                .split(',')
                .filter_map(|p| p.split(':').next().map(|s| s.trim().to_string()))
                .filter(|s| !s.is_empty())
                .collect();
            if name.is_empty() || lib_text.contains(&format!("fn {name}(")) {
                manual.push(format!(
                    "{dir}/src/{module}/mod.rs: move `{attr}` ({name}) to the root by hand"
                ));
                out.push(attr);
                continue;
            }
            let qualified = sig
                .replace("TokenStream", "::proc_macro::TokenStream")
                .replace("::proc_macro::::proc_macro::", "::proc_macro::")
                .replace("proc_macro::::proc_macro::", "proc_macro::");
            wrappers.push_str(&format!(
                "\n{attr}\n{qualified} {{\n    {module}::{name}({})\n}}\n",
                params.join(", ")
            ));
            continue;
        }
        out.push(lines[i].to_string());
        i += 1;
    }
    if !wrappers.is_empty() {
        std::fs::write(&modrs, out.join("\n") + "\n").map_err(|e| e.to_string())?;
        let mut l = lib_text;
        l.push_str(&format!("\n// The entry points of the `{module}` module (a proc-macro crate exports from its root).{wrappers}"));
        std::fs::write(&lib, l).map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// `pub mod m;` for each merged module, after the root's last `mod` line (or at the end). A
/// proc-macro crate's modules are private (only its macros are public).
fn add_modules(lib_rs: &Path, mods: &[String], proc_macro: bool) -> Result<(), String> {
    let text = std::fs::read_to_string(lib_rs).map_err(|e| format!("{}: {e}", lib_rs.display()))?;
    let vis = if proc_macro { "" } else { "pub " };
    let decl: String = mods.iter().map(|m| format!("{vis}mod {m};\n")).collect();
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let last_mod = lines.iter().rposition(|l| {
        let t = l.trim_start();
        (t.starts_with("mod ") || t.starts_with("pub mod ") || t.starts_with("pub(crate) mod "))
            && t.trim_end().ends_with(';')
    });
    let new = match last_mod {
        Some(i) => {
            let mut s: String = lines[..=i].concat();
            s.push_str(&decl);
            s.push_str(&lines[i + 1..].concat());
            s
        }
        None => {
            let mut s = text.clone();
            if !s.ends_with('\n') {
                s.push('\n');
            }
            s.push('\n');
            s.push_str(&decl);
            s
        }
    };
    std::fs::write(lib_rs, new).map_err(|e| e.to_string())
}

fn remove_empty_dirs(dir: &Path) {
    if let Ok(rd) = std::fs::read_dir(dir) {
        for e in rd.flatten() {
            if e.path().is_dir() {
                remove_empty_dirs(&e.path());
            }
        }
    }
    let _ = std::fs::remove_dir(dir);
}

#[allow(dead_code)]
fn _unused(_: PathBuf) {}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 002 FR33: a merged crate's users' paths gain its module, its exported macros stay at
    /// the root, and a longer crate name is never cut by a shorter one's rule.
    #[test]
    fn collapse_rewrites_paths_through_modules() {
        let rules = vec![
            Rule {
                from: "slean_rt_core".into(),
                to: "slean_rt_core::".into(),
                to_macro: "slean_rt_core::".into(),
                macros: BTreeSet::new(),
            },
            Rule {
                from: "slean_config".into(),
                to: "slean_base::config::".into(),
                to_macro: "slean_base::".into(),
                macros: ["logln".to_string()].into_iter().collect(),
            },
        ];
        let (t, n) = rewrite_paths(
            "use slean_config::{env, Config}; slean_config::logln!(x); my_slean_config::a; slean_rt_core::b",
            &rules,
        );
        assert_eq!(
            t,
            "use slean_base::config::{env, Config}; slean_base::logln!(x); my_slean_config::a; slean_rt_core::b"
        );
        assert_eq!(n, 3);
        assert_eq!(
            rel("ports/slean-lean", "engines/slean-rt"),
            "../../engines/slean-rt"
        );
        assert_eq!(
            rel("engines/slean-db", "engines/slean-base"),
            "../slean-base"
        );
    }

    /// spec 002 FR33: path dependencies re-pointed and united in a manifest, comments kept.
    #[test]
    fn collapse_parses_and_unites_dependencies() {
        let mut a = DepSpec::parse("{ path = \"../slean-config\", features = [\"x\"] }").unwrap();
        let b = DepSpec::parse("{ path = \"../slean-hash\", features = [\"y\"], optional = true }")
            .unwrap();
        a.unite(&b);
        assert_eq!(
            a.render(),
            "{ path = \"../slean-config\", features = [\"x\", \"y\"] }"
        );
        let m = Manifest::parse(
            "[package]\nname = \"a\"\n\n[dependencies]\n# why\nb = { path = \"../b\" }\nc = { workspace = true }\n",
        );
        assert_eq!(m.sections[2].entries[0].comments, vec!["# why".to_string()]);
        assert_eq!(
            m.render(),
            "[package]\nname = \"a\"\n\n[dependencies]\n# why\nb = { path = \"../b\" }\nc = { workspace = true }\n"
        );
        assert_eq!(
            replace_paths(
                "see crates/slean-cdn/src/lib.rs and crates/slean-cdn-x",
                &[
                    (
                        "crates/slean-cdn/src/lib.rs".into(),
                        "engines/slean-db/src/cdn/mod.rs".into()
                    ),
                    ("crates/slean-cdn".into(), "engines/slean-db/src/cdn".into())
                ]
            ),
            "see engines/slean-db/src/cdn/mod.rs and crates/slean-cdn-x"
        );
        assert_eq!(
            replace_package_args(
                "cargo test -p slean-cdn -p slean-cdn-x",
                &[("slean-cdn".into(), "slean-db".into())]
            ),
            "cargo test -p slean-db -p slean-cdn-x"
        );
    }
}
