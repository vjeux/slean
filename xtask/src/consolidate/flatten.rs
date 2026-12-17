//! `cargo xtask consolidate flatten`: slean-lean's `src/` laid out as upstream's `src/Lean/`, one
//! directory per Lean directory (`Lean/Meta/Tactic/Simp/Rewrite.lean`'s port in
//! `src/meta/tactic/simp/`), from the Lean source every ported file names in its header (AGENTS.md:
//! "Ported code names its Lean source file in a comment"). `xtask/src/consolidate/plans/flatten.toml`
//! places what the headers don't decide (Rust-only infrastructure, files of several modules).
//!
//! The plan is the table `old path → new path` (written to `xtask/src/consolidate/plans/flatten.tsv`);
//! `--apply` moves the files, regenerates the `mod` declarations of every directory (each module
//! keeping its attributes and at least `pub(crate)` visibility), and rewrites every module path:
//! `crate::a::b` and `slean_lean::a::b` (longest moved prefix), `super::` chains (resolved against
//! the file's old module, written as `crate::` paths), and the Rust paths of ports.txt files.

use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

#[derive(Deserialize, Debug, Clone, Default)]
#[serde(deny_unknown_fields)]
pub struct FlattenPlan {
    /// The crate (its package name).
    #[serde(default = "default_crate")]
    pub krate: String,
    /// Directories (relative to `src/`) left out: deleted before the flatten runs.
    #[serde(default)]
    pub skip: Vec<String>,
    /// Old directory (relative to `src/`) → new directory, for files whose header names no Lean
    /// source; longest prefix wins. A file matching none stays where it is.
    #[serde(default)]
    pub dirs: BTreeMap<String, String>,
    /// Old file → new file, overriding everything.
    #[serde(default)]
    pub place: BTreeMap<String, String>,
    /// Directories (relative to `src/`) left where they are: a second port of a Lean directory
    /// another tree already ports (two `pre_definition`s), to reconcile by hand first.
    #[serde(default)]
    pub keep: Vec<String>,
}

fn default_crate() -> String {
    "slean-lean".into()
}

/// The first Lean source path a file's header names (`src/Lean/Meta/Basic.lean` → `Meta/Basic.lean`,
/// `Lean/Data` → `Data`), from its first 40 lines.
pub fn lean_source(text: &str) -> Option<String> {
    for line in text.lines().take(40) {
        let t = line.trim_start();
        if !(t.starts_with("//") || t.starts_with("/*") || t.starts_with('*')) {
            continue;
        }
        let mut rest = t;
        while let Some(i) = rest.find("Lean/") {
            let before = rest[..i].chars().last();
            let ok_before = !before.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
                || rest[..i].ends_with("src/");
            let tail = &rest[i + 5..];
            let path: String = tail
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '/' || *c == '_' || *c == '.')
                .collect();
            let path = path.trim_end_matches('.').trim_end_matches('/').to_string();
            // `Lean/…` as a module path of upstream's src/Lean (not `Init/…`, not `lean4/…`).
            let prev_word = rest[..i].trim_end_matches("src/");
            let is_lean4 = prev_word.ends_with("lean4/") || prev_word.ends_with("Lake/");
            if ok_before
                && !is_lean4
                && !path.is_empty()
                && path.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            {
                return Some(path);
            }
            rest = &rest[i + 5..];
        }
    }
    None
}

const KEYWORDS: &[&str] = &[
    "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for",
    "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return",
    "self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where",
    "while", "async", "await", "dyn", "abstract", "become", "box", "do", "final", "macro",
    "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen",
];

/// Whether a module name needs a raw identifier (`r#match`).
pub fn is_keyword(name: &str) -> bool {
    KEYWORDS.contains(&name)
}

/// A Lean module name component as a Rust module name: `PrettyPrinter` → `pretty_printer`,
/// `BVDecide` → `bv_decide`, `RingM` → `ring_m`, `LCNF` → `lcnf`, `Match` → `match_`.
pub fn snake(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    for (i, &c) in chars.iter().enumerate() {
        if c.is_ascii_uppercase() {
            let prev = if i > 0 { Some(chars[i - 1]) } else { None };
            let next = chars.get(i + 1).copied();
            let boundary = match prev {
                None => false,
                Some(p) if p.is_ascii_lowercase() || p.is_ascii_digit() => true,
                Some(p) if p.is_ascii_uppercase() => next.is_some_and(|n| n.is_ascii_lowercase()),
                _ => false,
            };
            if boundary && !out.ends_with('_') {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else if c == '.' || c == '-' {
            out.push('_');
        } else {
            out.push(c);
        }
    }
    if KEYWORDS.contains(&out.as_str()) {
        out.push('_');
    }
    out
}

/// Where a file goes: `(new path, how it was decided)`.
pub fn place_of(rel: &str, text: &str, plan: &FlattenPlan) -> (String, &'static str) {
    if let Some(p) = plan.place.get(rel) {
        return (p.clone(), "place");
    }
    if plan
        .keep
        .iter()
        .any(|k| rel.starts_with(&format!("{}/", k.trim_end_matches('/'))))
    {
        return (rel.to_string(), "kept");
    }
    let file = rel.rsplit('/').next().unwrap_or(rel);
    if let Some(src) = lean_source(text) {
        let is_module_file = src.ends_with(".lean");
        let parts: Vec<&str> = src
            .trim_end_matches(".lean")
            .split('/')
            .filter(|s| !s.is_empty())
            .collect();
        let snaked: Vec<String> = parts.iter().map(|p| snake(p)).collect();
        if file == "mod.rs" {
            // A directory's module goes where its Lean directory is only when it is that
            // directory (same name): a container of several ports names its first one.
            let old_dir = rel.rsplit('/').nth(1).unwrap_or("");
            if snaked.last().map(String::as_str) == Some(old_dir) {
                return (format!("{}/mod.rs", snaked.join("/")), "header");
            }
        } else {
            let dir: Vec<String> = if is_module_file {
                snaked[..snaked.len().saturating_sub(1)].to_vec()
            } else {
                snaked.clone()
            };
            let d = dir.join("/");
            return (
                if d.is_empty() {
                    file.to_string()
                } else {
                    format!("{d}/{file}")
                },
                "header",
            );
        }
    }
    // A directory rule, longest prefix first.
    let mut best: Option<(&String, &String)> = None;
    for (from, to) in &plan.dirs {
        let pre = format!("{}/", from.trim_end_matches('/'));
        if (rel.starts_with(&pre) || rel == from) && best.is_none_or(|(b, _)| from.len() > b.len())
        {
            best = Some((from, to));
        }
    }
    if let Some((from, to)) = best {
        let rest = rel
            .strip_prefix(&format!("{}/", from.trim_end_matches('/')))
            .unwrap_or(file);
        let to = to.trim_end_matches('/');
        return (
            if to.is_empty() {
                rest.to_string()
            } else {
                format!("{to}/{rest}")
            },
            "dirs",
        );
    }
    (rel.to_string(), "stays")
}

/// The module path of a file under `src/` (`meta/tactic/simp/rewrite.rs` → `meta::tactic::simp::rewrite`,
/// `a/mod.rs` → `a`, `lib.rs` → ``).
pub fn module_path(rel: &str) -> String {
    let p = rel.trim_end_matches(".rs");
    let p = p.strip_suffix("/mod").unwrap_or(p);
    if p == "lib" || p == "mod" {
        return String::new();
    }
    p.replace('/', "::")
}

pub struct Mapping {
    /// old → (new, how).
    pub moves: BTreeMap<String, (String, &'static str)>,
    pub conflicts: Vec<String>,
}

/// The files a file pins to itself: those its `#[path]` attributes name and those its inline
/// `mod a { mod b; }` blocks declare (with their subdirectories), as paths relative to `src/`
/// (a trailing `/` for a directory). They move with it, keeping their place relative to it.
fn pinned_by(rel: &str, text: &str) -> Vec<String> {
    let dir = rel
        .rsplit_once('/')
        .map(|(d, _)| d.to_string())
        .unwrap_or_default();
    let join = |a: &str, b: &str| {
        if a.is_empty() {
            b.to_string()
        } else {
            format!("{a}/{b}")
        }
    };
    let mut out = vec![];
    let mut stack: Vec<(String, i64)> = vec![];
    let mut depth: i64 = 0;
    let mut pending_path: Option<String> = None;
    for line in text.lines() {
        let code = line.split("//").next().unwrap_or(line);
        let t = code.trim_start();
        if let Some(p) = t
            .strip_prefix("#[path = \"")
            .and_then(|r| r.split('"').next())
        {
            pending_path = Some(p.to_string());
        }
        let rest = t
            .strip_prefix("pub(crate) ")
            .or_else(|| t.strip_prefix("pub(super) "))
            .or_else(|| t.strip_prefix("pub "))
            .unwrap_or(t);
        if let Some(r) = rest.strip_prefix("mod ") {
            let name: String = r
                .trim_start_matches("r#")
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            let after = r.trim_start_matches("r#")[name.len()..].trim_start();
            let inline: Vec<&str> = stack.iter().map(|(n, _)| n.as_str()).collect();
            let base = join(&dir, &inline.join("/"));
            if after.starts_with(';') {
                if let Some(p) = pending_path.take() {
                    out.push(join(&base, &p));
                    out.push(join(&dir, &p));
                } else if !stack.is_empty() {
                    out.push(join(&base, &format!("{name}.rs")));
                    out.push(join(&base, &format!("{name}/")));
                }
            } else if after.starts_with('{') {
                stack.push((name, depth + 1));
            }
        }
        if !t.starts_with("#[") {
            pending_path = None;
        }
        for ch in code.chars() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    while stack.last().is_some_and(|(_, d)| depth < *d) {
                        stack.pop();
                    }
                }
                _ => {}
            }
        }
    }
    out
}

pub fn mapping(src: &Path, plan: &FlattenPlan) -> Mapping {
    let mut files = vec![];
    crate::util::walk(src, &mut files);
    files.sort();
    let mut texts: BTreeMap<String, String> = BTreeMap::new();
    for f in files {
        let Ok(rel) = f.strip_prefix(src).map(|p| p.to_string_lossy().to_string()) else {
            continue;
        };
        if !rel.ends_with(".rs") || rel == "lib.rs" {
            continue;
        }
        if plan
            .skip
            .iter()
            .any(|s| rel.starts_with(&format!("{}/", s.trim_end_matches('/'))))
        {
            continue;
        }
        texts.insert(rel, std::fs::read_to_string(&f).unwrap_or_default());
    }
    // Pins: file → the file it moves with.
    let mut pin: BTreeMap<String, String> = BTreeMap::new();
    for (rel, text) in &texts {
        for p in pinned_by(rel, text) {
            for other in texts.keys() {
                if other != rel && (other == &p || (p.ends_with('/') && other.starts_with(&p))) {
                    pin.entry(other.clone()).or_insert(rel.clone());
                }
            }
        }
    }
    // First placement.
    let mut moves: BTreeMap<String, (String, &'static str)> = BTreeMap::new();
    for (rel, text) in &texts {
        if !pin.contains_key(rel) {
            moves.insert(rel.clone(), place_of(rel, text, plan));
        }
    }
    // A directory module whose header didn't place it follows the majority of its files (a
    // container moves with what it contains, its shared items and macros too).
    let dir_of_ = |p: &str| {
        p.rsplit_once('/')
            .map(|(d, _)| d.to_string())
            .unwrap_or_default()
    };
    let snapshot = moves.clone();
    for (old, (_, how)) in &snapshot {
        if !old.ends_with("/mod.rs") || *how != "stays" {
            continue;
        }
        let d = dir_of_(old);
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut total = 0;
        for (o, (n, h)) in &snapshot {
            if o != old && dir_of_(o) == d {
                total += 1;
                if *h == "header" {
                    *counts.entry(dir_of_(n)).or_default() += 1;
                }
            }
        }
        if let Some((best, c)) = counts.iter().max_by_key(|(_, c)| **c) {
            if c * 2 > total {
                let to = if best.is_empty() {
                    "mod.rs".to_string()
                } else {
                    format!("{best}/mod.rs")
                };
                if to != "mod.rs" {
                    moves.insert(old.clone(), (to, "follows its files"));
                }
            }
        }
    }
    // Directories whose module moved: a file staying under them follows.
    let dir_of = |p: &str| {
        p.rsplit_once('/')
            .map(|(d, _)| d.to_string())
            .unwrap_or_default()
    };
    let mut dir_moves: BTreeMap<String, String> = BTreeMap::new();
    for (old, (new, _)) in &moves {
        if old.ends_with("/mod.rs") && new.ends_with("/mod.rs") && dir_of(old) != dir_of(new) {
            dir_moves.insert(dir_of(old), dir_of(new));
        }
    }
    let follow = |old: &str| -> Option<String> {
        let mut d = dir_of(old);
        loop {
            if let Some(nd) = dir_moves.get(&d) {
                let rest = old.strip_prefix(&format!("{d}/")).unwrap_or(old);
                return Some(format!("{nd}/{rest}"));
            }
            if d.is_empty() {
                return None;
            }
            d = dir_of(&d);
        }
    };
    let stays: Vec<String> = moves
        .iter()
        .filter(|(_, (_, h))| *h == "stays")
        .map(|(o, _)| o.clone())
        .collect();
    for old in stays {
        if let Some(n) = follow(&old) {
            moves.insert(old, (n, "follows its directory"));
        }
    }
    // Pinned files keep their place relative to their file (chains resolved in order).
    for _ in 0..4 {
        for (old, by) in &pin {
            let Some((by_new, _)) = moves.get(by).cloned() else {
                continue;
            };
            let (d_old, d_new) = (dir_of(by), dir_of(&by_new));
            let rest = if d_old.is_empty() {
                old.clone()
            } else {
                old.strip_prefix(&format!("{d_old}/"))
                    .unwrap_or(old)
                    .to_string()
            };
            let n = if d_new.is_empty() {
                rest
            } else {
                format!("{d_new}/{rest}")
            };
            moves.insert(old.clone(), (n, "pinned"));
        }
    }
    // Two files on one place: the one already there (or the first) keeps it, the others take
    // their old directory's name as a prefix. A module file and a directory of the same module
    // are united into the directory's mod.rs.
    let mut by_target: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (o, (n, _)) in &moves {
        by_target.entry(n.clone()).or_default().push(o.clone());
    }
    for (t, olds) in by_target.clone() {
        if olds.len() < 2 || t.ends_with("mod.rs") {
            continue;
        }
        let keeper = olds
            .iter()
            .find(|o| **o == t)
            .cloned()
            .unwrap_or(olds[0].clone());
        for o in olds.iter().filter(|o| **o != keeper) {
            let parent = dir_of(o).rsplit('/').next().unwrap_or("").to_string();
            let file = t.rsplit('/').next().unwrap_or(&t);
            let d = dir_of(&t);
            let renamed = format!(
                "{}{}_{file}",
                if d.is_empty() {
                    String::new()
                } else {
                    format!("{d}/")
                },
                if parent.is_empty() {
                    "root".to_string()
                } else {
                    parent
                }
            );
            moves.insert(o.clone(), (renamed, "renamed"));
        }
    }
    let mut by_target: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (o, (n, _)) in &moves {
        by_target.entry(n.clone()).or_default().push(o.clone());
    }
    let mut conflicts = vec![];
    for (t, olds) in &by_target {
        if olds.len() > 1 && t.ends_with("mod.rs") {
            // Two directory modules on one place (a nesting like `data/data/` flattened): united.
            for o in olds {
                moves.insert(o.clone(), (t.clone(), "united"));
            }
        } else if olds.len() > 1 {
            conflicts.push(format!("{t} ← {}", olds.join(", ")));
        }
    }
    let unite: Vec<String> = by_target
        .keys()
        .filter_map(|t| {
            t.strip_suffix(".rs")
                .map(|s| (t.clone(), format!("{s}/mod.rs")))
        })
        .filter(|(_, m)| by_target.contains_key(m))
        .map(|(t, _)| t)
        .collect();
    for t in unite {
        let m = format!("{}/mod.rs", t.trim_end_matches(".rs"));
        for o in by_target[&t].clone() {
            moves.insert(o, (m.clone(), "united"));
        }
    }
    Mapping { moves, conflicts }
}

pub fn run(root: &Path, plan_path: &Path, apply: bool) -> Result<(), String> {
    let plan: FlattenPlan = match std::fs::read_to_string(plan_path) {
        Ok(t) => toml::from_str(&t).map_err(|e| format!("{}: {e}", plan_path.display()))?,
        Err(_) => FlattenPlan {
            krate: default_crate(),
            ..Default::default()
        },
    };
    let ws = super::crates::workspace(root)?;
    let k = ws
        .get(&plan.krate)
        .ok_or_else(|| format!("no crate `{}`", plan.krate))?;
    let src = k.dir.join("src");
    let m = mapping(&src, &plan);
    let moved: Vec<(&String, &(String, &str))> =
        m.moves.iter().filter(|(o, (n, _))| *o != n).collect();
    let mut how: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, (_, h)) in &m.moves {
        *how.entry(h).or_default() += 1;
    }
    println!(
        "consolidate flatten: {} files in {}/src, {} move ({}), {} conflicts",
        m.moves.len(),
        k.dir.strip_prefix(root).unwrap_or(&k.dir).display(),
        moved.len(),
        how.iter()
            .map(|(h, n)| format!("{n} by {h}"))
            .collect::<Vec<_>>()
            .join(", "),
        m.conflicts.len()
    );
    // The new top-level directories and their sizes.
    let mut tops: BTreeMap<String, usize> = BTreeMap::new();
    for (_, (n, _)) in &m.moves {
        let top = n.split('/').next().unwrap_or(n);
        let top = if n.contains('/') {
            format!("{top}/")
        } else {
            "(root)".to_string()
        };
        *tops.entry(top).or_default() += 1;
    }
    println!();
    println!("new layout (files per top-level directory):");
    for (t, n) in &tops {
        println!("  {n:5}  {t}");
    }
    let stays: Vec<&String> = m
        .moves
        .iter()
        .filter(|(_, (_, h))| *h == "stays")
        .map(|(o, _)| o)
        .collect();
    if !stays.is_empty() {
        let mut dirs: BTreeMap<String, usize> = BTreeMap::new();
        for s in &stays {
            *dirs
                .entry(
                    s.rsplit_once('/')
                        .map(|(d, _)| d.to_string())
                        .unwrap_or_default(),
                )
                .or_default() += 1;
        }
        println!();
        println!(
            "files naming no Lean source and matching no `dirs` rule (they stay), by directory:"
        );
        for (d, n) in &dirs {
            println!("  {n:5}  {}/", if d.is_empty() { "(root)" } else { d });
        }
    }
    if !m.conflicts.is_empty() {
        println!();
        println!("conflicts (give each a `place`):");
        for c in m.conflicts.iter().take(60) {
            println!("  - {c}");
        }
        if m.conflicts.len() > 60 {
            println!("  … {} more", m.conflicts.len() - 60);
        }
    }
    let mut tsv = String::from("# old (under src/)\tnew\thow\n");
    for (o, (n, h)) in &m.moves {
        tsv.push_str(&format!("{o}\t{n}\t{h}\n"));
    }
    let tsv_path = root.join("xtask/src/consolidate/plans/flatten.tsv");
    std::fs::write(&tsv_path, tsv).map_err(|e| e.to_string())?;
    println!();
    println!(
        "the whole table: {}",
        tsv_path.strip_prefix(root).unwrap_or(&tsv_path).display()
    );
    if apply {
        if !m.conflicts.is_empty() {
            return Err(format!("{} conflicts: nothing moved", m.conflicts.len()));
        }
        let moves: BTreeMap<String, String> = m
            .moves
            .iter()
            .map(|(o, (n, _))| (o.clone(), n.clone()))
            .collect();
        let crate_dir = k
            .dir
            .strip_prefix(root)
            .map(|p| p.to_string_lossy().to_string())
            .map_err(|_| "the crate is outside the root".to_string())?;
        // Every other crate's Rust files (their `slean_lean::` paths).
        let mut other_rust: Vec<PathBuf> = vec![];
        for (name, kk) in &ws {
            if name == &plan.krate {
                continue;
            }
            let mut v = vec![];
            crate::util::walk(&kk.dir, &mut v);
            other_rust.extend(v.into_iter().filter(|p| {
                p.extension().is_some_and(|e| e == "rs")
                    && !p.components().any(|c| c.as_os_str() == "target")
            }));
        }
        // The crate's own tests, examples and benches name it `slean_lean::`.
        for sub in ["tests", "examples", "benches"] {
            let mut v = vec![];
            crate::util::walk(&k.dir.join(sub), &mut v);
            other_rust.extend(
                v.into_iter()
                    .filter(|p| p.extension().is_some_and(|e| e == "rs")),
            );
        }
        let mut manual = vec![];
        let (n_files, sites) = super::flatten_apply::apply(
            root,
            &crate_dir,
            &moves,
            &other_rust,
            &plan.skip,
            &mut manual,
        )?;
        // Repository paths of the moved files in every text file.
        let mut path_map: Vec<(String, String)> = moves
            .iter()
            .filter(|(o, n)| o != n)
            .map(|(o, n)| {
                (
                    format!("{crate_dir}/src/{o}"),
                    format!("{crate_dir}/src/{n}"),
                )
            })
            .collect();
        path_map.sort_by(|a, b| b.0.len().cmp(&a.0.len()));
        let out = std::process::Command::new("git")
            .args(["ls-files", "--cached", "--others", "--exclude-standard"])
            .current_dir(root)
            .output()
            .map_err(|e| e.to_string())?;
        let mut text_files = 0;
        let modmap: BTreeMap<String, String> = moves
            .iter()
            .map(|(o, n)| (module_path(o), module_path(n)))
            .collect();
        for f in String::from_utf8_lossy(&out.stdout).lines() {
            let ext = Path::new(f)
                .extension()
                .and_then(|e| e.to_str())
                .unwrap_or("");
            if f.starts_with("xtask/src/consolidate/plans/")
                || f.starts_with("xtask/src/consolidate/")
            {
                continue;
            }
            if !["md", "txt", "toml", "tsv", "yml", "json"].contains(&ext) {
                continue;
            }
            let p = root.join(f);
            let Ok(t) = std::fs::read_to_string(&p) else {
                continue;
            };
            let mut nt = super::crates_apply::replace_paths(&t, &path_map);
            // `slean_lean::a::b` in ports.txt and documentation.
            nt =
                super::flatten_apply::rewrite_file(&nt, None, None, &modmap, &["slean_lean"], None)
                    .0;
            if nt != t {
                std::fs::write(&p, nt).map_err(|e| e.to_string())?;
                text_files += 1;
            }
        }
        println!();
        println!(
            "applied: {n_files} files written, {sites} module paths rewritten, {text_files} other files"
        );
        for x in &manual {
            println!("  - {x}");
        }
    }
    Ok(())
}

#[allow(dead_code)]
fn _unused(_: PathBuf, _: BTreeSet<String>) {}

#[cfg(test)]
mod tests {
    use super::*;

    /// Lean module names become Rust module names; the header's Lean source decides the place.
    #[test]
    fn flatten_places_files_by_their_lean_source() {
        assert_eq!(snake("PrettyPrinter"), "pretty_printer");
        assert_eq!(snake("BVDecide"), "bv_decide");
        assert_eq!(snake("RingM"), "ring_m");
        assert_eq!(snake("LCNF"), "lcnf");
        assert_eq!(snake("Match"), "match_");
        assert_eq!(snake("CommRing"), "comm_ring");
        assert_eq!(
            lean_source(
                "//! Lean's `simp` rewriting (`src/Lean/Meta/Tactic/Simp/Rewrite.lean`), ported."
            ),
            Some("Meta/Tactic/Simp/Rewrite.lean".into())
        );
        let plan = FlattenPlan::default();
        assert_eq!(
            place_of(
                "simp/rewrite.rs",
                "//! Port of src/Lean/Meta/Tactic/Simp/Rewrite.lean",
                &plan
            )
            .0,
            "meta/tactic/simp/rewrite.rs"
        );
        assert_eq!(
            place_of(
                "grind/mod.rs",
                "//! `grind` (`src/Lean/Meta/Tactic/Grind`)",
                &plan
            )
            .0,
            "meta/tactic/grind/mod.rs"
        );
        assert_eq!(
            place_of("session.rs", "//! The session.", &plan).0,
            "session.rs"
        );
        assert_eq!(module_path("meta/tactic/simp/mod.rs"), "meta::tactic::simp");
    }
}
