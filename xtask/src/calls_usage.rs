//! spec 016 FR47: which lean-calls items the workspace's Rust reaches, so `abi-gen --calls`
//! generates only those. Every `.rs` file outside crates/lean-calls is read as text. Its `use`
//! trees (braces, `self`, `as` renames, globs, `pub use` re-exports) bind local names; a crate's
//! bindings close over each other (`use lc::meta::basic as mb;` after `use lean_calls::lean as
//! lc;`, a module reaching its parent's through `use super::*`), and every path of the crate's
//! files (`lean_calls::a::b::f`, or one starting with a bound name, `mb::infer_type`) resolves
//! through them. A path names an item when it ends at one. A module a file globs, or binds by a
//! name it builds macro paths on (`o::$name`), also takes every identifier of that file as a
//! candidate, for the paths the macro builds; otherwise a bare call of a same-named function of
//! the file is no path to it. Over-approximate by design (a name in a comment or a string
//! counts): a missing item is a compile error, an extra one only a few lines.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// What the workspace reaches in lean-calls.
#[derive(Default, Debug)]
pub struct Usage {
    /// Full paths below the crate root (`lean::meta::basic::infer_type`).
    pub paths: BTreeSet<String>,
    /// Modules (`lean::meta::basic`) with the identifiers of the files binding or globbing them.
    pub globs: BTreeMap<String, BTreeSet<String>>,
}

impl Usage {
    /// Whether item `name` of lean-calls module `module` (`lean::meta::basic`) is reached.
    pub fn reaches(&self, module: &str, name: &str) -> bool {
        self.paths.contains(&format!("{module}::{name}"))
            || self.globs.get(module).is_some_and(|ids| ids.contains(name))
    }
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_ident(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// The identifier at `i` (a raw one, `r#match`, keeps its prefix), and the index after it.
fn ident_at(s: &[char], i: usize) -> Option<(String, usize)> {
    let mut j = i;
    if s.get(j) == Some(&'r')
        && s.get(j + 1) == Some(&'#')
        && s.get(j + 2).is_some_and(|c| is_ident_start(*c))
    {
        j += 2;
    }
    if !s.get(j).is_some_and(|c| is_ident_start(*c)) {
        return None;
    }
    while s.get(j).is_some_and(|c| is_ident(*c)) {
        j += 1;
    }
    Some((s[i..j].iter().collect(), j))
}

fn skip_ws(s: &[char], mut i: usize) -> usize {
    while s.get(i).is_some_and(|c| c.is_whitespace()) {
        i += 1;
    }
    i
}

/// One binding of a `use` tree: the path, the local name (`*` for a glob), and whether it is a
/// re-export.
#[derive(Debug, Clone)]
struct Leaf {
    path: Vec<String>,
    local: String,
    public: bool,
}

/// The leaves of the use tree at `i`, below `prefix`; the index after the tree.
fn use_tree(
    s: &[char],
    mut i: usize,
    prefix: &[String],
    public: bool,
    out: &mut Vec<Leaf>,
) -> usize {
    let mut path: Vec<String> = prefix.to_vec();
    loop {
        i = skip_ws(s, i);
        match s.get(i) {
            Some('{') => {
                i += 1;
                loop {
                    i = skip_ws(s, i);
                    if s.get(i) == Some(&'}') {
                        return i + 1;
                    }
                    i = use_tree(s, i, &path, public, out);
                    i = skip_ws(s, i);
                    match s.get(i) {
                        Some(',') => i += 1,
                        Some('}') => return i + 1,
                        _ => return i,
                    }
                }
            }
            Some('*') => {
                out.push(Leaf {
                    path,
                    local: "*".into(),
                    public,
                });
                return i + 1;
            }
            _ => {}
        }
        let Some((seg, j)) = ident_at(s, i) else {
            return i;
        };
        i = skip_ws(s, j);
        if s.get(i) == Some(&':') && s.get(i + 1) == Some(&':') {
            path.push(seg);
            i += 2;
            continue;
        }
        // A leaf: `self` binds its parent; `as` renames.
        let (full, mut local) = if seg == "self" {
            let local = path.last().cloned().unwrap_or_default();
            (path.clone(), local)
        } else {
            let mut full = path.clone();
            full.push(seg.clone());
            (full, seg)
        };
        if let Some((kw, k)) = ident_at(s, i)
            && kw == "as"
        {
            let k = skip_ws(s, k);
            if let Some((alias, k2)) = ident_at(s, k) {
                local = alias;
                i = k2;
            }
        }
        out.push(Leaf {
            path: full,
            local,
            public,
        });
        return i;
    }
}

/// Whether the `use` at `i` is a re-export (`pub use`, `pub(crate) use`, …).
fn text_before_is_pub(s: &[char], i: usize) -> bool {
    let mut j = i;
    while j > 0 && s[j - 1].is_whitespace() {
        j -= 1;
    }
    if j > 0 && s[j - 1] == ')' {
        while j > 0 && s[j - 1] != '(' {
            j -= 1;
        }
        j = j.saturating_sub(1);
    }
    j >= 3 && s[j - 3..j].iter().collect::<String>() == "pub"
}

/// Every leaf of every `use` tree of the file.
fn leaves(text: &str) -> Vec<Leaf> {
    let s: Vec<char> = text.chars().collect();
    let mut out = vec![];
    let mut i = 0;
    while i < s.len() {
        if (i == 0 || !is_ident(s[i - 1]))
            && let Some((w, j)) = ident_at(&s, i)
        {
            if w == "use" {
                let public = text_before_is_pub(&s, i);
                i = use_tree(&s, j, &[], public, &mut out).max(j);
            } else {
                i = j;
            }
            continue;
        }
        i += 1;
    }
    out
}

/// Local name -> the lean-calls paths it binds (below its root).
type Bindings = BTreeMap<String, BTreeSet<Vec<String>>>;

/// `path` with its first segment replaced by each lean-calls path it is bound to.
fn expand(path: &[String], b: &Bindings) -> Vec<Vec<String>> {
    let Some(first) = path.first() else {
        return vec![];
    };
    b.get(first)
        .into_iter()
        .flatten()
        .map(|base| {
            let mut full = base.clone();
            full.extend(path[1..].iter().cloned());
            full
        })
        .collect()
}

/// A crate's bindings: its files' leaves closed over each other, from the `roots` themselves
/// (`lean_calls`; for the crates' `lean_globals` modules, every crate's name and `crate`).
fn close(files: &[Vec<Leaf>], usage: &mut Usage, roots: &[String]) -> (Bindings, BTreeSet<String>) {
    let mut b: Bindings = BTreeMap::new();
    for r in roots {
        b.entry(r.clone()).or_default().insert(vec![]);
    }
    let mut globs = BTreeSet::new();
    loop {
        let mut changed = false;
        for leaf in files.iter().flatten() {
            for full in expand(&leaf.path, &b) {
                if leaf.local == "*" {
                    changed |= globs.insert(full.join("::"));
                    continue;
                }
                if leaf.public && !full.is_empty() {
                    usage.paths.insert(full.join("::"));
                }
                changed |= b.entry(leaf.local.clone()).or_default().insert(full);
            }
        }
        if !changed {
            return (b, globs);
        }
    }
}

/// Every path of the file starting with a bound name, resolved into `usage`; the modules the
/// file binds itself (`own`) get its identifiers as candidates.
fn resolve(text: &str, b: &Bindings, own: &BTreeSet<String>, usage: &mut Usage) {
    let s: Vec<char> = text.chars().collect();
    let mut idents: BTreeSet<String> = BTreeSet::new();
    let mut i = 0;
    while i < s.len() {
        if (i == 0 || !is_ident(s[i - 1]))
            && let Some((first, mut j)) = ident_at(&s, i)
        {
            idents.insert(first.clone());
            let mut segs = vec![first];
            while s.get(j) == Some(&':') && s.get(j + 1) == Some(&':') {
                match ident_at(&s, j + 2) {
                    Some((seg, k)) => {
                        idents.insert(seg.clone());
                        segs.push(seg);
                        j = k;
                    }
                    None => break,
                }
            }
            for full in expand(&segs, b) {
                if !full.is_empty() {
                    usage.paths.insert(full.join("::"));
                }
            }
            i = j;
            continue;
        }
        i += 1;
    }
    for m in own {
        usage
            .globs
            .entry(m.clone())
            .or_default()
            .extend(idents.iter().cloned());
    }
}

/// The usage of one crate's files (their texts), from `roots`.
fn crate_usage(texts: &[String], usage: &mut Usage, roots: &[String]) {
    let files: Vec<Vec<Leaf>> = texts.iter().map(|t| leaves(t)).collect();
    let (b, globs) = close(&files, usage, roots);
    for (text, fl) in texts.iter().zip(&files) {
        // The modules (or items) the file binds itself, and the crate's globs. A module bound by
        // name reaches only the paths through that name (`mb::infer_type`, which `resolve`
        // follows), unless the file builds paths on it in a macro (`mb::$name`): then every
        // identifier of the file is a candidate.
        let mut own: BTreeSet<String> = globs.clone();
        for leaf in fl.iter().filter(|l| l.local != "*") {
            if text.contains(&format!("{}::$", leaf.local)) {
                own.extend(expand(&leaf.path, &b).iter().map(|p| p.join("::")));
            }
        }
        resolve(text, &b, &own, usage);
    }
}

/// The usage of one file, as a crate of its own.
#[cfg(test)]
fn scan(text: &str, usage: &mut Usage) {
    crate_usage(&[text.to_string()], usage, &["lean_calls".to_string()]);
}

/// The usage of the workspace at `root`: every `.rs` file under crates/ (lean-calls itself aside)
/// and xtask/, by crate.
pub fn workspace(root: &Path) -> Usage {
    let mut usage = Usage::default();
    for texts in crate_texts(root).values() {
        if texts.iter().any(|t| t.contains("lean_calls")) {
            crate_usage(texts, &mut usage, &["lean_calls".to_string()]);
        }
    }
    usage
}

/// The texts of the workspace's `.rs` files by crate (lean-calls itself aside; xtask as one).
fn crate_texts(root: &Path) -> BTreeMap<std::path::PathBuf, Vec<String>> {
    let mut files = vec![];
    for dir in ["crates", "xtask"] {
        crate::util::walk(&root.join(dir), &mut files);
    }
    let skip = root.join("crates").join("lean-calls");
    let mut crates: BTreeMap<std::path::PathBuf, Vec<String>> = BTreeMap::new();
    for f in files {
        if f.starts_with(&skip) || f.extension().is_none_or(|e| e != "rs") {
            continue;
        }
        let Ok(rel) = f.strip_prefix(root) else {
            continue;
        };
        let mut comps = rel.components();
        let krate = match comps.next().and_then(|c| c.as_os_str().to_str()) {
            Some("crates") => root
                .join("crates")
                .join(comps.next().map(|c| c.as_os_str()).unwrap_or_default()),
            _ => root.join("xtask"),
        };
        if let Ok(text) = std::fs::read_to_string(&f) {
            crates.entry(krate).or_default().push(text);
        }
    }
    crates
}

/// spec 016 FR59: the globals readers the workspace reaches through the crates' own `lean_globals`
/// modules (`slean_lean::lean_globals::lean::parser::types::MAX_PREC`, `crate::lean_globals::..` inside
/// the crate, through `use`s too), as item paths below `lean_globals` (`lean::parser::types::MAX_PREC`).
/// A crate's own generated `lean_globals` file is not a reader of itself.
pub fn globals_workspace(root: &Path) -> BTreeSet<String> {
    let mut roots: Vec<String> = std::fs::read_dir(root.join("crates"))
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().replace('-', "_"))
        .collect();
    roots.push("crate".into());
    let mut usage = Usage::default();
    for texts in crate_texts(root).values() {
        let texts: Vec<String> = texts
            .iter()
            .filter(|t| {
                !t.starts_with(
                    "//! Generated by `cargo xtask abi-gen --calls`; do not edit (spec 016 FR59)",
                )
            })
            .cloned()
            .collect();
        if texts.iter().any(|t| t.contains("lean_globals")) {
            crate_usage(&texts, &mut usage, &roots);
        }
    }
    globals_items(&usage)
}

/// The item paths below `lean_globals` of a usage resolved from crate roots.
fn globals_items(usage: &Usage) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = usage
        .paths
        .iter()
        .filter_map(|p| p.strip_prefix("lean_globals::").map(String::from))
        .collect();
    for (m, ids) in &usage.globs {
        if let Some(m) = m.strip_prefix("lean_globals::") {
            out.extend(ids.iter().map(|i| format!("{m}::{i}")));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR59: the readers a crate reaches through any crate's `lean_globals` module (written
    /// out, through a `use`d name, `crate::globals` inside it), as item paths below `lean_globals`; a
    /// path through a crate's other modules is none.
    #[test]
    fn globals_readers_are_found() {
        let roots: Vec<String> = ["slean_parser", "slean_meta", "crate"]
            .map(String::from)
            .into();
        let text = "use slean_lean::lean_globals::lean::parser as gp;\nfn f() {\n    let a = slean_lean::lean_globals::lean::parser::types::MAX_PREC.get();\n    let b = gp::basic::SKIP.get();\n    let c = crate::lean_globals::lean::x::Y.get();\n    let d = slean_lean::meta::other::Z.get();\n}\n";
        let mut u = Usage::default();
        crate_usage(&[text.to_string()], &mut u, &roots);
        let got = globals_items(&u);
        for want in [
            "lean::parser::types::MAX_PREC",
            "lean::parser::basic::SKIP",
            "lean::x::Y",
        ] {
            assert!(got.contains(want), "{want}: {got:?}");
        }
        assert!(!got.iter().any(|p| p.contains("other")), "{got:?}");
    }

    /// spec 016 FR47: aliases, braces, `self`, renames, aliases of aliases, globs, re-exports
    /// and macro-built paths resolve to the lean-calls items a file reaches; a same-named
    /// function elsewhere does not count.
    #[test]
    fn paths_resolve_through_use_trees() {
        let text = r#"
use lean_calls::lean as lc;
use lean_calls::lean::meta::{basic::{self as mb, whnf}, app_builder::mk_app as app};
pub use lean_calls::lean::expr::head_beta;
use lean_calls::lean::message::*;
use lean_calls::lean::pretty_printer::delaborator::options as o;
macro_rules! opt { ($n:ident) => { o::$n.get() } }
fn infer_type() {}
fn f() {
    use lc::meta::int_inst_testers as t;
    lc::meta::basic::infer_type(m, e);
    mb::is_prop(m, e);
    whnf(m, e);
    app(m, n);
    t::is_inst_add_int(m, e);
    lean_calls::init::prelude::hash(x);
    lc::meta::r#match::match_eqs::get_equations_for(m, n);
    let t = lc::expr::NAT_MK_INST_ADD.get();
    to_string(x);
    opt!(NOTATION);
    is_def_eq(a, b);
}
"#;
        let mut u = Usage::default();
        scan(text, &mut u);
        for (m, n) in [
            ("lean::meta::basic", "infer_type"),
            ("lean::meta::basic", "is_prop"),
            ("lean::meta::basic", "whnf"),
            ("lean::meta::app_builder", "mk_app"),
            ("lean::meta::int_inst_testers", "is_inst_add_int"),
            ("lean::expr", "head_beta"),
            ("init::prelude", "hash"),
            ("lean::meta::r#match::match_eqs", "get_equations_for"),
            ("lean::expr", "NAT_MK_INST_ADD"),
            ("lean::message", "to_string"),
            ("lean::pretty_printer::delaborator::options", "NOTATION"),
        ] {
            assert!(u.reaches(m, n), "{m}::{n} in {u:?}");
        }
        assert!(!u.reaches("lean::meta::infer_type", "infer_type"));
        assert!(!u.reaches("lean::expr", "infer_type"));
        assert!(!u.reaches("lean::meta", "whnf"));
        // A bare call of the file's own function named like an item of a module it binds by name
        // (`mb`) is no path to it.
        assert!(!u.reaches("lean::meta::basic", "is_def_eq"));
    }
}
