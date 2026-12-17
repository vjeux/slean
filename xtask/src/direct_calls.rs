//! `cargo xtask direct-calls` (direct Rust-to-Rust calls): a crate's calls
//! through lean-calls to declarations the crate ports itself become direct calls of the Rust
//! functions its ports.txt names. A lean-calls function is Lean's ABI: an exported entry and its
//! glue per call (the swap and check machinery included), for a function defined in this crate.

use crate::util;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  direct-calls --crate NAME [--own-only] [--write [--record]] | --check [--base REV] | --counts | --crate NAME --tidy-uses | --missing-deps [--crate NAME] | --classify [--crate NAME] | --edges | --add-free-edges | --add-edges-off-critical-path | --unwrap-args CALLEES [--crate NAME] | --crate NAME --record-existing
      --natives: with --crate, consider only @[extern] declarations' calls (their native fn).
      --record-existing: records the calls of ports the crate already makes directly (for its
      generators, as --write --record does for the calls it rewrites).
      --only DECL[,DECL...]: with --crate, consider only these declarations' calls.
      --crate all: each crate with counted references in turn (as its own run, most first).
      --add-deps: with --crate, a direct dependency on each crate it reaches only through others
      whose ports or storage its references need (no new build edge; spec 016 FR58).
      --edges: each new dependency the fn-edge and st-edge references need, with what it adds to the
      longest dependency chain (crates weighted by their Rust source bytes; spec 016 FR58).
      --add-free-edges: adds those of them that lengthen no chain and form no cycle, most references
      first (slean-ir gains none).
      --move FROM:MODULE,MODULE… --to CRATE[:DEP,DEP…]: what moving those modules (Rust paths under
      FROM's src) to CRATE would do: the longest chain before and after (crates weighted by their
      Rust source bytes), and the references the move makes direct; a CRATE not in the workspace is a
      new crate on the DEPs (spec 016 FR58).
      --merge CRATE,CRATE…: what merging the crates into the first would do: the longest chain before and
      after, the crates a merge would put in a cycle, the references made direct (spec 016 FR58).
      --add-edges-off-critical-path: also those that only lengthen their crate's own chain, the
      longest one (the cold build's critical path) unchanged.
  direct-calls --unwrap-args <callee>[,<callee>...] [--crate <crate>|all]
      drops the view conversions (`lean_obj::retype`, `retype_ref`, `Value::from_obj(Value::into_obj(…))`,
      `Value::cast_ref(Value::as_obj(…))`) around the arguments of every call of the callees (the end
      of their paths), once those ports are generic over their arguments' views.
      --classify: what each counted reference needs to become direct (spec 016 FR58): its port or
      storage in the crate or a direct dependency, a dependency's dependency, a crate it does not
      reach, a crate depending on it, or none; totals, per crate, the edges and the top declarations.
      --list: with --classify, every counted reference on its own line (class, crate, owner,
      declaration, the port's Rust path, site), tab-separated.
      --missing-deps: per crate, the calls whose declaration a crate it does not depend on ports,
      by that crate (`(cycle)`: it depends on this one), so the dependencies to add for --write.
      The crate's fully qualified calls `lean_calls::<module>::<fn>` whose Lean declaration (the
      lean-calls function's doc line) a ports.txt ports (an active line, not a generated
      constant's) are listed with the Rust function they would call: the crate's own ports as
      `crate::<path>`, a workspace dependency's as `<dependency>::<path>` (not with
      --own-only). --write rewrites them, then runs `cargo check -p NAME`: an argument a
      rewritten call rejects as a lean-types enum passed as its index (or the enum where the index
      was used) is converted, and every
      rewrite the compiler still rejects (a signature that differs, a private function) is
      reverted, until it builds; then it formats the crate and reports what stayed.
      --record also merges the kept calls (declaration = Rust path) into crates/NAME/direct-calls.txt,
      which the crate's generators read (grammar-gen for slean-grammar), so regenerating keeps them.
      --check (pre-push, spec 016 FR55): no crate holds more lean-calls references into Lean and
      Lake than at --base (default origin/main); a line marked `// lean-calls: <why>` is not counted.
      A call through a name a `use` binds (`lc::f` after `use lean_calls::lean::meta as lc;`) counts
      as the path written out, and --write rewrites it too. --counts prints each crate's count.
      --tidy-uses removes the names of lean-calls `use` statements rustc reports unused (--write
      does it after its rewrites).";

/// The lean-calls functions: (`<module path>::<fn>` under `lean_calls::`) → Lean declaration.
pub fn lean_calls_decls(root: &Path) -> BTreeMap<String, String> {
    let src = root.join("crates/lean-calls/src");
    let mut files = vec![];
    util::walk(&src, &mut files);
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
        out.extend(decls_of(&module, &text));
    }
    out
}

/// One lean-calls file's functions: `<module>::<fn>` → the Lean declaration its doc line names.
pub fn decls_of(module: &str, text: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut doc: Option<String> = None;
    for line in text.lines() {
        let t = line.trim();
        if let Some(d) = doc_decl(t) {
            doc = Some(d.to_string());
            continue;
        }
        if t.starts_with("#[") {
            continue;
        }
        if let Some(rest) = t.strip_prefix("pub fn ")
            && let Some(d) = doc.take()
        {
            let rest = rest.strip_prefix("r#").unwrap_or(rest);
            let name: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            let key = if module.is_empty() {
                name
            } else {
                format!("{module}::{name}")
            };
            out.push((key, d));
            continue;
        }
        doc = None;
    }
    out
}

/// The declaration a lean-calls item's doc line names: `/// `<decl>``, or `/// `<decl>` (<note>)` (a
/// calls-aux.txt specialization); not a wrapper's line (`/// `<decl>` over a `MacroM` handle: ..`).
pub(crate) fn doc_decl(t: &str) -> Option<&str> {
    let (d, rest) = t.strip_prefix("/// `")?.split_once('`')?;
    (rest.is_empty() || rest.starts_with(" (")).then_some(d)
}

/// Each lean-calls function's Lean declaration → the C symbol it calls (the `= "<symbol>"` its
/// item ends with).
pub fn lean_calls_symbols(root: &Path) -> BTreeMap<String, String> {
    let mut files = vec![];
    util::walk(&root.join("crates/lean-calls/src"), &mut files);
    let mut out = BTreeMap::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
    {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        out.extend(symbols_of(&text));
    }
    out
}

/// One lean-calls file's declarations and their C symbols.
pub fn symbols_of(text: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut doc: Option<String> = None;
    let mut item: Option<(String, String)> = None;
    for line in text.lines() {
        let t = line.trim();
        if let Some((d, mut acc)) = item.take() {
            acc.push_str(t);
            if let Some(sym) = item_symbol(&acc) {
                out.push((d, sym));
            } else {
                item = Some((d, acc));
            }
            continue;
        }
        if let Some(d) = t.strip_prefix("/// `").and_then(|r| r.strip_suffix('`')) {
            doc = Some(d.to_string());
            continue;
        }
        if t.starts_with("#[") {
            continue;
        }
        if t.starts_with("pub fn ")
            && let Some(d) = doc.take()
        {
            match item_symbol(t) {
                Some(sym) => out.push((d, sym)),
                None => item = Some((d, t.to_string())),
            }
            continue;
        }
        doc = None;
    }
    out
}

/// The symbol a lean-calls item `... = "<symbol>";` names, once its text is complete; a monadic
/// item's symbol is followed by its C argument list (`= "lean_infer_type"(a0, m..4 owned(0, 1, 2, 3));`).
fn item_symbol(text: &str) -> Option<String> {
    let body = text.strip_suffix(';')?;
    let (_, rest) = body.rsplit_once("= \"")?;
    let (sym, tail) = rest.split_once('"')?;
    let tail = tail.trim();
    (tail.is_empty() || (tail.starts_with('(') && tail.ends_with(')'))).then(|| sym.to_string())
}

/// Every crate's `native fn <symbol>(..) = <path>;` (the Rust function a C symbol is): symbol →
/// (the crate directory the function is in, its path there).
pub fn native_impls(root: &Path) -> BTreeMap<String, (String, String)> {
    let mut out = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    let crates: BTreeSet<String> = dirs
        .flatten()
        .map(|e| e.file_name().to_string_lossy().to_string())
        .collect();
    for krate in &crates {
        let mut files = vec![];
        util::walk(&root.join("crates").join(krate).join("src"), &mut files);
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        {
            let Ok(text) = std::fs::read_to_string(f) else {
                continue;
            };
            for (sym, path) in natives_of(&text) {
                let (owner, rest) = match path.split_once("::") {
                    Some(("crate", rest)) => (krate.clone(), rest.to_string()),
                    Some((first, rest)) if crates.contains(&first.replace('_', "-")) => {
                        (first.replace('_', "-"), rest.to_string())
                    }
                    _ => continue,
                };
                out.insert(sym, (owner, rest));
            }
        }
    }
    out
}

/// One source text's `native fn <symbol>(..) [-> T] = <path>;` items (possibly over several lines).
pub fn natives_of(text: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut at = 0;
    while let Some(p) = text[at..].find("native fn ") {
        let start = at + p + "native fn ".len();
        let name: String = text[start..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        let Some(end) = text[start..].find(';').map(|e| start + e) else {
            break;
        };
        let item = &text[start..end];
        at = end;
        // The path after the last `=` (not part of `->`).
        let Some(eq) = item.rfind('=').filter(|i| !item[*i..].starts_with("=>")) else {
            continue;
        };
        // The Rust path, without the generated glue's `boxed <symbol>` suffix.
        let path = item[eq + 1..].split_whitespace().next().unwrap_or("");
        if !name.is_empty()
            && !path.is_empty()
            && path
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == ':')
        {
            out.push((name, path.to_string()));
        }
    }
    out
}

/// [`all_port_paths`] plus the declarations whose lean-calls function calls a C symbol a `native fn`
/// implements (an `@[extern]` declaration has no ports.txt line): every Rust function a
/// lean-calls call can become.
pub fn all_targets(root: &Path) -> BTreeMap<String, (String, String)> {
    let mut all = all_port_paths(root);
    for (decl, target) in native_targets(root) {
        all.entry(decl).or_insert(target);
    }
    // An `@[extern]` declaration whose C symbol a port exports (`@[extern 6 "lean_infer_type"]
    // opaque inferType`, implemented by `@[export lean_infer_type] def inferTypeImp`): that port.
    let exported = exported_symbols(root);
    let ported = all.clone();
    for (decl, sym) in lean_calls_symbols(root) {
        if all.contains_key(&decl) {
            continue;
        }
        if let Some(t) = exported.get(&sym).and_then(|d| ported.get(d)) {
            all.insert(decl, t.clone());
        }
    }
    all
}

/// The C symbol each port's generated glue defines its entry under (its `fn <symbol>(..)` line):
/// symbol → the ported declaration, over every crate's `src/gen/exports.rs`.
pub fn exported_symbols(root: &Path) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for e in std::fs::read_dir(root.join("crates"))
        .into_iter()
        .flatten()
        .flatten()
    {
        if let Ok(text) = std::fs::read_to_string(e.path().join("src/gen/exports.rs")) {
            out.extend(exported_symbols_of(&text));
        }
        // spec 016 FR67: an attributed crate's ports define their entries next to their functions.
        if crate::lean_export::is_attributed(&e.path())
            && let Ok(src) = crate::lean_export::scan(&e.path())
        {
            out.extend(
                src.exports()
                    .filter(|f| crate::lean_export::is_function_port(f))
                    .map(|f| (f.args().symbol(), f.args().lean.clone())),
            );
        }
    }
    out
}

/// One glue file's ports: the symbol of each `port "<decl>" = .. {` block's first `fn` line → the
/// declaration.
pub fn exported_symbols_of(text: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let mut decl: Option<String> = None;
    for line in text.lines() {
        let t = line.trim_start();
        if let Some(rest) = t.strip_prefix("port \"") {
            decl = rest.split('"').next().map(str::to_string);
            continue;
        }
        if let Some(rest) = t.strip_prefix("fn ")
            && let Some(d) = decl.take()
        {
            let sym: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            out.push((sym, d));
        }
    }
    out
}

/// The `@[extern]` declarations a `native fn` implements: each lean-calls function's declaration
/// whose C symbol has one → (its crate, its path).
pub fn native_targets(root: &Path) -> BTreeMap<String, (String, String)> {
    let natives = native_impls(root);
    lean_calls_symbols(root)
        .into_iter()
        .filter_map(|(decl, sym)| natives.get(&sym).map(|t| (decl, t.clone())))
        .collect()
}

/// A crate's active ports.txt entries: Lean declaration → Rust path (relative to the crate),
/// without its notes (` (via …)`, ` (unchecked)`, ` (value-only)`: the port check's, the entry is
/// as active as any).
pub fn port_paths(text: &str) -> BTreeMap<String, String> {
    text.lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .filter_map(|l| l.split_once(" = "))
        .map(|(d, p)| {
            let p = p.split(" (").next().unwrap_or(p).trim();
            (d.trim().to_string(), p.to_string())
        })
        .filter(|(_, p)| !p.is_empty() && !p.contains("lean_consts::") && !p.contains(' '))
        .collect()
}

/// A crate's dependencies on workspace crates: the crate directory each `path = "../<dir>"`
/// names → the identifier the crate uses for it (the dependency key, `-` as `_`).
pub fn workspace_deps(cargo_toml: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut in_deps = false;
    for line in cargo_toml.lines() {
        let t = line.trim();
        if t.starts_with('[') {
            in_deps = t == "[dependencies]";
            continue;
        }
        if !in_deps || t.starts_with('#') {
            continue;
        }
        let Some((key, rest)) = t.split_once('=') else {
            continue;
        };
        let Some(p) = rest.split("path = \"../").nth(1) else {
            continue;
        };
        let dir: String = p.chars().take_while(|c| *c != '"').collect();
        out.insert(dir, key.trim().replace('-', "_"));
    }
    out
}

/// Every crate's active ports: Lean declaration → (crate directory, Rust path). A declaration two
/// crates claim is left out.
pub fn all_port_paths(root: &Path) -> BTreeMap<String, (String, String)> {
    let mut out: BTreeMap<String, (String, String)> = BTreeMap::new();
    let mut twice = BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    let mut dirs: Vec<_> = dirs.flatten().map(|e| e.path()).collect();
    dirs.sort();
    for d in dirs {
        let Ok(text) = crate::lean_export::ports_text(&d) else {
            continue;
        };
        let name = d
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .to_string();
        for (decl, path) in port_paths(&text) {
            // An absolute path (`::slean_lean::pp::formatter::f`) names another crate's function: its
            // crate is that one, the path relative to it.
            let (name, path) = match path.strip_prefix("::").and_then(|p| p.split_once("::")) {
                Some((ident, rest)) if d.with_file_name(ident.replace('_', "-")).is_dir() => {
                    (ident.replace('_', "-"), rest.to_string())
                }
                _ => (name.clone(), path),
            };
            if out.insert(decl.clone(), (name.clone(), path)).is_some() {
                twice.insert(decl);
            }
        }
    }
    for d in twice {
        out.remove(&d);
    }
    // spec 006 FR11: a declaration with no Rust port whose symbol the runtime defines has a typed
    // import in lean-types' `externs`: a crossing of it goes there.
    for (decl, path) in externs(root) {
        out.entry(decl)
            .or_insert_with(|| ("lean-types".to_string(), path));
    }
    out
}

/// lean-types' `externs` (spec 006 FR11): Lean declaration → `externs::<module>::<fn>`, a module
/// named by a keyword raw (`r#match`).
pub fn externs(root: &Path) -> BTreeMap<String, String> {
    const KEYWORDS: [&str; 8] = ["match", "mod", "type", "fn", "impl", "macro", "use", "do"];
    let src = root.join("crates/lean-types/src/externs");
    let mut files = vec![];
    util::walk(&src, &mut files);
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
            .filter(|c| c != "mod")
            .map(|c| {
                if KEYWORDS.contains(&c.as_str()) {
                    format!("r#{c}")
                } else {
                    c
                }
            })
            .collect::<Vec<_>>()
            .join("::");
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (path, decl) in decls_of(&module, &text) {
            out.insert(decl, format!("externs::{path}"));
        }
    }
    out
}

/// The Rust paths `krate` can call each ported declaration by): its own ports as `crate::<path>`,
/// a workspace dependency's as `<ident>::<path>`.
pub fn callable_ports(
    krate: &str,
    all: &BTreeMap<String, (String, String)>,
    deps: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    all.iter()
        .filter_map(|(decl, (c, p))| {
            let base = if c == krate {
                "crate".to_string()
            } else {
                deps.get(c)?.clone()
            };
            Some((decl.clone(), format!("{base}::{p}")))
        })
        .collect()
}

/// Per crate (`only`, or every crate with a ports.txt or sources), the lean-calls calls whose
/// declaration a crate it does not depend on ports, counted by that crate: the dependencies to add
/// for `--write` to consider them. A crate that already depends on it (a cycle) is marked `true`.
pub fn missing_deps(root: &Path, only: Option<&str>) -> Vec<(String, Vec<(String, usize, bool)>)> {
    let all = all_targets(root);
    let calls = lean_calls_decls(root);
    let mut deps: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    for e in std::fs::read_dir(root.join("crates"))
        .into_iter()
        .flatten()
        .flatten()
    {
        if let Ok(t) = std::fs::read_to_string(e.path().join("Cargo.toml")) {
            deps.insert(
                e.file_name().to_string_lossy().to_string(),
                workspace_deps(&t),
            );
        }
    }
    // Whether `a` depends on `b`, directly or not.
    let reaches = |a: &str, b: &str| -> bool {
        let mut seen = BTreeSet::new();
        let mut todo = vec![a.to_string()];
        while let Some(c) = todo.pop() {
            for d in deps
                .get(&c)
                .map(|m| m.keys().cloned().collect::<Vec<_>>())
                .unwrap_or_default()
            {
                if d == b {
                    return true;
                }
                if seen.insert(d.clone()) {
                    todo.push(d);
                }
            }
        }
        false
    };
    let mut out = vec![];
    for krate in deps.keys() {
        if only.is_some_and(|o| o != krate) {
            continue;
        }
        let mut files = vec![];
        util::walk(&root.join("crates").join(krate).join("src"), &mut files);
        let sources: Vec<(PathBuf, String)> = files
            .into_iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
            .filter(|f| !f.components().any(|c| c.as_os_str() == "gen"))
            .filter_map(|f| std::fs::read_to_string(&f).ok().map(|t| (f, t)))
            .collect();
        let v = missing_deps_of(krate, &sources, &calls, &all, &deps, &reaches);
        if !v.is_empty() {
            out.push((krate.clone(), v));
        }
    }
    out.sort_by_key(|(_, v)| {
        std::cmp::Reverse(v.iter().filter(|x| !x.2).map(|x| x.1).sum::<usize>())
    });
    out
}

/// [`missing_deps`] for one crate's `sources`: its calls whose declaration a crate outside its
/// dependencies (`deps`) ports, counted by that crate, with whether that crate depends on it.
pub fn missing_deps_of(
    krate: &str,
    sources: &[(PathBuf, String)],
    calls: &BTreeMap<String, String>,
    all: &BTreeMap<String, (String, String)>,
    deps: &BTreeMap<String, BTreeMap<String, String>>,
    reaches: &dyn Fn(&str, &str) -> bool,
) -> Vec<(String, usize, bool)> {
    let kdeps = deps.get(krate).cloned().unwrap_or_default();
    let foreign: BTreeMap<String, String> = all
        .iter()
        .filter(|(_, (c, _))| c != krate && !kdeps.contains_key(c))
        .map(|(d, (c, p))| (d.clone(), format!("{c}::{p}")))
        .collect();
    let mut by: BTreeMap<String, usize> = BTreeMap::new();
    for (f, text) in sources {
        for r in rewrites_of(f, text, calls, &foreign, &|_| false) {
            let c = r.to.split("::").next().unwrap_or_default().to_string();
            *by.entry(c).or_default() += 1;
        }
    }
    let mut v: Vec<(String, usize, bool)> = by
        .into_iter()
        .map(|(c, n)| {
            let cycle = reaches(&c, krate);
            (c, n, cycle)
        })
        .collect();
    v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    v
}

/// One rewrite: the file, its 1-based line, the lean-calls path and the Rust path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub file: PathBuf,
    pub line: usize,
    pub from: String,
    pub to: String,
    /// The Lean declaration called.
    pub decl: String,
}

/// The rewrites of one source text: fully qualified `lean_calls::<key>` call sites (followed by
/// `(` or `::<`) whose declaration `ports` maps (to a full Rust path).
/// The functions the `.rs` files under `src` define, each with whether any definition of that name
/// takes generic parameters (`fn f<T>(`).
fn generic_fns(src: &Path) -> BTreeMap<String, bool> {
    let mut files = vec![];
    util::walk(src, &mut files);
    let mut out: BTreeMap<String, bool> = BTreeMap::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
    {
        let Ok(text) = std::fs::read_to_string(f) else {
            continue;
        };
        for (at, _) in text.match_indices("fn ") {
            if text[..at].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_') {
                continue;
            }
            let rest = &text[at + 3..];
            let name: String = rest
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if name.is_empty() {
                continue;
            }
            let generic = rest[name.len()..].starts_with('<');
            *out.entry(name).or_insert(false) |= generic;
        }
    }
    out
}

/// The turbofish `::<…>` that `after` starts with (its angle brackets balanced, a `->` inside a
/// function type skipped), or "".
pub fn turbofish(after: &str) -> &str {
    let Some(rest) = after.strip_prefix("::<") else {
        return "";
    };
    let mut depth = 1usize;
    let mut prev = ' ';
    for (i, c) in rest.char_indices() {
        match c {
            '<' => depth += 1,
            '>' if prev != '-' => {
                depth -= 1;
                if depth == 0 {
                    return &after[..3 + i + 1];
                }
            }
            _ => {}
        }
        prev = c;
    }
    ""
}

/// The path written at the start of `s`: identifiers joined by `::`, a segment possibly a raw
/// identifier (`r#match`), without the `::<` of a turbofish or anything after the last segment.
pub(crate) fn path_text(s: &str) -> &str {
    let b = s.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let (mut i, mut end) = (0, 0);
    loop {
        let raw = if b[i..].starts_with(b"r#") { 2 } else { 0 };
        let mut j = i + raw;
        while j < b.len() && ident(b[j]) {
            j += 1;
        }
        if j == i + raw {
            break;
        }
        end = j;
        if b[j..].starts_with(b"::") && b.get(j + 2).is_some_and(|&c| ident(c)) {
            i = j + 2;
        } else {
            break;
        }
    }
    &s[..end]
}

/// The rewrites of `text`'s lean-calls calls whose declaration a port has. A lean-calls function is
/// generic over its result view, so a call's turbofish (`f::<T>(..)`) goes with the rewrite unless
/// `generic` says the port takes generic parameters too.
/// The byte ranges of `text` that only another Lean version compiles (spec 036 FR1): the arguments
/// of `slean_version` version macros (`if_ge_4_37! { … }`, `if_else_ge_4_36!({ … } else { … })`,
/// both branches), and the items under a `#[cfg(…)]` naming a version feature (`lean_4_3x`).
/// `cargo check` of the default version verifies no rewrite there.
fn gated_regions(text: &str) -> Vec<(usize, usize)> {
    let b = text.as_bytes();
    let mut out = vec![];
    // Version macros: `if_<...>4_3<digit>!` then a delimiter.
    let mut from = 0;
    while let Some(at) = text[from..].find("if_") {
        let s = from + at;
        from = s + 3;
        if text[..s].ends_with(|c: char| c.is_alphanumeric() || c == '_') {
            continue;
        }
        let name_end = s + text[s..]
            .find(|c: char| !(c.is_alphanumeric() || c == '_'))
            .unwrap_or(text.len() - s);
        let name = &text[s..name_end];
        if !name.contains("4_3") || !text[name_end..].starts_with('!') {
            continue;
        }
        let open = name_end
            + 1
            + text[name_end + 1..]
                .find(|c: char| !c.is_whitespace())
                .unwrap_or(0);
        if matches!(b.get(open), Some(b'(' | b'{' | b'['))
            && let Some(close) = crate::direct_calls_unwrap::close_of(text, open)
        {
            out.push((open, close));
        }
    }
    // `#[cfg(...)]` attributes naming a version feature: the item after them.
    let mut from = 0;
    while let Some(at) = text[from..].find("#[cfg(") {
        let s = from + at;
        from = s + 6;
        let Some(attr_end) = crate::direct_calls_unwrap::close_of(text, s + 1) else {
            continue;
        };
        if !text[s..attr_end].contains("lean_4_3") {
            continue;
        }
        let rest = &text[attr_end..];
        let brace = rest.find('{');
        let semi = rest.find(';');
        let end = match (brace, semi) {
            (Some(o), Some(sc)) if sc < o => attr_end + sc + 1,
            (Some(o), _) => {
                crate::direct_calls_unwrap::close_of(text, attr_end + o).unwrap_or(text.len())
            }
            (None, Some(sc)) => attr_end + sc + 1,
            (None, None) => text.len(),
        };
        out.push((s, end));
    }
    out
}

pub fn rewrites_of(
    file: &Path,
    text: &str,
    calls: &BTreeMap<String, String>,
    ports: &BTreeMap<String, String>,
    generic: &dyn Fn(&str) -> bool,
) -> Vec<Rewrite> {
    rewrites_with(file, text, calls, ports, &BTreeMap::new(), generic)
}

/// [`rewrites_of`], with the reads of lean-calls statics too (spec 016 FR59): `statics` maps each
/// static's path (no `r#`) to the crate path whose `lean_globals` module has its reader (`crate`,
/// or a dependency's identifier); a read is rewritten whatever follows it (`.get()`).
pub fn rewrites_with(
    file: &Path,
    text: &str,
    calls: &BTreeMap<String, String>,
    ports: &BTreeMap<String, String>,
    statics: &BTreeMap<String, String>,
    generic: &dyn Fn(&str) -> bool,
) -> Vec<Rewrite> {
    let mut out = vec![];
    let uses = lc_uses(text);
    // Code only another Lean version compiles: no check of this one verifies a rewrite there.
    let gated = gated_regions(text);
    let in_gated = |o: usize| gated.iter().any(|&(s, e)| s <= o && o < e);
    let mut line_start = 0;
    for (i, line) in text.lines().enumerate() {
        let start = line_start;
        line_start += line.len() + 1;
        if line.trim_start().starts_with("use ")
            || line.trim_start().starts_with("//")
            // A crossing kept on purpose (`// lean-calls: <why>`, as --check skips it).
            || line.contains(MARKER)
            || uses.iter().any(|u| u.start <= start && start < u.end)
        {
            continue;
        }
        let mut at = 0;
        while let Some(p) = line[at..].find("lean_calls::") {
            let start = at + p;
            let rest = &line[start + "lean_calls::".len()..];
            let path = path_text(rest);
            let after = &rest[path.len()..];
            at = start + "lean_calls::".len() + path.len();
            if in_gated(line_start - line.len() - 1 + start) {
                continue;
            }
            if let Some(base) = statics.get(&path.replace("r#", "")) {
                out.push(Rewrite {
                    file: file.to_path_buf(),
                    line: i + 1,
                    from: format!("lean_calls::{path}"),
                    to: format!("{base}::lean_globals::{path}"),
                    decl: format!("static {path}"),
                });
                continue;
            }
            if !(after.starts_with('(') || after.starts_with("::<")) {
                continue;
            }
            let Some(decl) = calls.get(&path.replace("r#", "")) else {
                continue;
            };
            let Some(target) = ports.get(decl) else {
                continue;
            };
            let tf = turbofish(after);
            out.push(Rewrite {
                file: file.to_path_buf(),
                line: i + 1,
                from: format!("lean_calls::{path}{tf}"),
                to: if generic(target) {
                    format!("{target}{tf}")
                } else {
                    target.clone()
                },
                decl: decl.clone(),
            });
        }
        // Calls through a name a `use` binds (`lc::f(..)`, `f(..)` after `use ..::f;`): the
        // path it stands for, rewritten as written. `apply` replaces the first occurrence on the
        // line, so only a use that is that first occurrence is taken.
        for (name, full) in uses
            .iter()
            .filter(|u| u.scope.0 <= start && start < u.scope.1)
            .flat_map(|u| &u.names)
        {
            for at in name_uses(line, name) {
                if in_gated(start + at) {
                    continue;
                }
                let tail = &line[at + name.len()..];
                let rest = match tail.strip_prefix("::") {
                    Some(t) if !path_text(t).is_empty() => format!("::{}", path_text(t)),
                    _ => String::new(),
                };
                let after = &line[at + name.len() + rest.len()..];
                let written = format!("{full}{rest}");
                if let Some(p) = written.strip_prefix("lean_calls::")
                    && let Some(base) = statics.get(&p.replace("r#", ""))
                {
                    let from = format!("{name}{rest}");
                    if line.find(&from) == Some(at) {
                        out.push(Rewrite {
                            file: file.to_path_buf(),
                            line: i + 1,
                            from,
                            to: format!("{base}::lean_globals::{p}"),
                            decl: format!("static {p}"),
                        });
                    }
                    continue;
                }
                if !(after.starts_with('(') || after.starts_with("::<")) {
                    continue;
                }
                let tf = turbofish(after);
                let from = format!("{name}{rest}{tf}");
                if line.find(&from) != Some(at) {
                    continue;
                }
                let Some(path) = format!("{full}{rest}")
                    .strip_prefix("lean_calls::")
                    .map(|p| p.replace("r#", ""))
                else {
                    continue;
                };
                let Some(decl) = calls.get(&path) else {
                    continue;
                };
                let Some(target) = ports.get(decl) else {
                    continue;
                };
                out.push(Rewrite {
                    file: file.to_path_buf(),
                    line: i + 1,
                    from,
                    to: if generic(target) {
                        format!("{target}{tf}")
                    } else {
                        target.clone()
                    },
                    decl: decl.clone(),
                });
            }
        }
    }
    out
}

/// `text` without the lean-calls `use` statements none of whose names is used any more (after
/// their calls were rewritten), and how many it dropped. A name counts as still used wherever
/// it appears as an identifier (a function passed by name as well as called), and a re-export
/// (`pub use`) is never dropped.
pub fn without_unused_uses(text: &str) -> (String, usize) {
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mentioned = |l: &str, n: &str| {
        l.match_indices(n).any(|(at, _)| {
            let before = &l[..at];
            let after = &l[at + n.len()..];
            !before.ends_with(ident)
                && !before.ends_with('.')
                && !before.ends_with("::")
                && !after.starts_with(ident)
        })
    };
    let uses = lc_uses(text);
    let mut out = text.to_string();
    let mut dropped = 0;
    for u in uses.iter().rev().filter(|u| !u.public) {
        let (s, e) = u.scope;
        let rest = format!("{}{}", &text[s..u.start], &text[u.end..e]);
        let used = u.names.iter().any(|(n, _)| {
            rest.lines()
                .filter(|l| !l.trim_start().starts_with("//"))
                .any(|l| mentioned(l, n))
        });
        if used {
            continue;
        }
        let end = if text[u.end..].starts_with('\n') {
            u.end + 1
        } else {
            u.end
        };
        out.replace_range(u.start..end, "");
        dropped += 1;
    }
    (out, dropped)
}

fn apply(r: &Rewrite, undo: bool) -> Result<(), String> {
    let text = std::fs::read_to_string(&r.file).map_err(|e| e.to_string())?;
    let mut lines: Vec<String> = text.lines().map(str::to_string).collect();
    let l = lines
        .get_mut(r.line - 1)
        .ok_or_else(|| format!("{}:{}: no such line", r.file.display(), r.line))?;
    let (a, b) = if undo {
        (&r.to, &r.from)
    } else {
        (&r.from, &r.to)
    };
    *l = l.replacen(a.as_str(), b, 1);
    let mut out = lines.join("\n");
    if text.ends_with('\n') {
        out.push('\n');
    }
    std::fs::write(&r.file, out).map_err(|e| e.to_string())
}

/// One span of a compiler diagnostic.
#[derive(Clone, Debug)]
struct Span {
    file: PathBuf,
    line: usize,
    byte_start: usize,
    byte_end: usize,
    primary: bool,
    label: String,
    /// The message of the diagnostic (or child note) the span belongs to, for `--explain` where
    /// the span has no label.
    message: String,
}

/// The errors `cargo check -p krate` reports: each one's spans, its children's included.
fn errors(root: &Path, krate: &str) -> Result<Vec<Vec<Span>>, String> {
    let o = std::process::Command::new("cargo")
        .args([
            "check",
            "-p",
            krate,
            "--all-targets",
            "--message-format=json",
        ])
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    fn spans_of(m: &serde_json::Value, root: &Path, out: &mut Vec<Span>) {
        // A span inside a macro's expansion also names its use site (`expansion.span`), where a
        // rewritten call passed to the macro is: every span of the chain counts.
        fn push(s: &serde_json::Value, message: &str, root: &Path, out: &mut Vec<Span>) {
            out.push(Span {
                file: root.join(s["file_name"].as_str().unwrap_or_default()),
                line: s["line_start"].as_u64().unwrap_or(0) as usize,
                byte_start: s["byte_start"].as_u64().unwrap_or(0) as usize,
                byte_end: s["byte_end"].as_u64().unwrap_or(0) as usize,
                primary: s["is_primary"].as_bool().unwrap_or(false),
                label: s["label"].as_str().unwrap_or_default().to_string(),
                message: message.to_string(),
            });
            let up = &s["expansion"]["span"];
            if up.is_object() {
                let mut site = up.clone();
                // The use site is never the primary span: conversions apply to the original only.
                site["is_primary"] = serde_json::Value::Bool(false);
                push(&site, message, root, out);
            }
        }
        let message = m["message"].as_str().unwrap_or_default();
        for s in m["spans"].as_array().into_iter().flatten() {
            push(s, message, root, out);
        }
        for c in m["children"].as_array().into_iter().flatten() {
            spans_of(c, root, out);
        }
    }
    let mut out = vec![];
    for line in String::from_utf8_lossy(&o.stdout).lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        if v["reason"] != "compiler-message" || v["message"]["level"] != "error" {
            continue;
        }
        let mut spans = vec![];
        spans_of(&v["message"], root, &mut spans);
        if !spans.is_empty() {
            out.push(spans);
        }
    }
    if !o.status.success() && out.is_empty() {
        return Err(format!(
            "cargo check -p {krate} failed:\n{}",
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(out)
}

/// The imports rustc reports unused in `krate`'s sources (`unused_imports`, its machine-applicable
/// removals): per file, (start, end, replacement).
fn unused_imports(
    root: &Path,
    krate: &str,
) -> Result<BTreeMap<PathBuf, Vec<(usize, usize, String)>>, String> {
    let o = std::process::Command::new("cargo")
        .args([
            "check",
            "-p",
            krate,
            "--all-targets",
            "--message-format=json",
        ])
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    let dir = root.join("crates").join(krate);
    let mut edits: BTreeMap<PathBuf, Vec<(usize, usize, String)>> = BTreeMap::new();
    for line in String::from_utf8_lossy(&o.stdout).lines() {
        let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
            continue;
        };
        let m = &v["message"];
        if v["reason"] != "compiler-message"
            || m["level"] != "warning"
            || m["code"]["code"] != "unused_imports"
        {
            continue;
        }
        for c in m["children"].as_array().into_iter().flatten() {
            for s in c["spans"].as_array().into_iter().flatten() {
                let (Some(to), Some("MachineApplicable")) = (
                    s["suggested_replacement"].as_str(),
                    s["suggestion_applicability"].as_str(),
                ) else {
                    continue;
                };
                let file = root.join(s["file_name"].as_str().unwrap_or_default());
                if !file.starts_with(&dir) {
                    continue;
                }
                let at = s["byte_start"].as_u64().unwrap_or(0) as usize;
                let end = s["byte_end"].as_u64().unwrap_or(0) as usize;
                edits
                    .entry(file)
                    .or_default()
                    .push((at, end, to.to_string()));
            }
        }
    }
    Ok(edits)
}

/// The text of each import rustc reports unused in `krate` now: (file, the text its removal takes).
/// A run keeps these: an import unused in this Lean version's build can be another's (code under
/// `slean_version::if_else_ge_4_36!`), and only the imports its own rewrites left unused go.
pub fn unused_import_texts(
    root: &Path,
    krate: &str,
) -> Result<BTreeSet<(PathBuf, String)>, String> {
    let mut out = BTreeSet::new();
    for (file, es) in unused_imports(root, krate)? {
        let text = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
        for (at, end, _) in es {
            if let Some(t) = text.get(at..end) {
                out.insert((file.clone(), t.to_string()));
            }
        }
    }
    Ok(out)
}

/// Whether the import removal of bytes `at..end` of `file` (its text) was reported before the run
/// (`before`, [`unused_import_texts`]): such an import stays.
pub fn was_unused(
    text: &str,
    at: usize,
    end: usize,
    file: &Path,
    before: &BTreeSet<(PathBuf, String)>,
) -> bool {
    text.get(at..end)
        .is_some_and(|t| before.contains(&(file.to_path_buf(), t.to_string())))
}

/// Removes the names of lean-calls `use` statements in `krate`'s sources that rustc reports
/// unused once their calls went direct: a group keeps the names still used. In the files this run
/// rewrote (`touched`) every unused import goes (a turbofish dropped with its call can leave `Obj`
/// unused), except those unused before the run (`before`, [`unused_import_texts`]): spec 016 FR54.
/// Returns how many removals it applied.
pub fn tidy_uses(
    root: &Path,
    krate: &str,
    touched: &BTreeSet<PathBuf>,
    before: &BTreeSet<(PathBuf, String)>,
) -> Result<usize, String> {
    let edits = unused_imports(root, krate)?;
    let mut n = 0;
    for (file, mut es) in edits {
        let mut text = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
        let uses = lc_uses(&text);
        // A whole statement's removal takes its line's newline too.
        let ours = touched.contains(&file);
        es.retain(|(at, end, _)| {
            !was_unused(&text, *at, *end, &file, before)
                && (ours || uses.iter().any(|u| u.start <= *at && *end <= u.end + 1))
        });
        es.sort_by(|a, b| b.0.cmp(&a.0));
        es.dedup_by(|b, a| b.1 > a.0);
        for (at, end, to) in &es {
            if *end <= text.len() && text.is_char_boundary(*at) && text.is_char_boundary(*end) {
                text.replace_range(*at..*end, to);
                n += 1;
            }
        }
        std::fs::write(&file, text).map_err(|e| e.to_string())?;
    }
    Ok(n)
}

/// The lean-types enums lean-calls passes as their constructor index (`u8`) and the ports take
/// as themselves: short name → path (`Purity` → `lean_types::lean::compiler::lcnf::basic::Purity`),
/// each `#[lean_enum]` enumeration (spec 016 FR68: `src/<module path>.rs`, with a
/// `from_repr(v: u8)`); a short name two modules share is left out.
pub fn repr_enums(root: &Path) -> BTreeMap<String, String> {
    let gen_dir = root.join("crates/lean-types/src");
    let mut files = vec![];
    util::walk(&gen_dir, &mut files);
    files.sort();
    let mut out: BTreeMap<String, String> = BTreeMap::new();
    let mut twice = BTreeSet::new();
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
    {
        let Ok(rel) = f.strip_prefix(&gen_dir) else {
            continue;
        };
        // A keyword's module is its raw identifier (`match.rs` is `r#match`).
        let module = rel
            .with_extension("")
            .components()
            .map(|c| c.as_os_str().to_string_lossy().to_string())
            .filter(|c| c != "mod")
            .map(|c| {
                if syn::parse_str::<syn::Ident>(&c).is_ok() {
                    c
                } else {
                    format!("r#{c}")
                }
            })
            .collect::<Vec<_>>()
            .join("::");
        let text = std::fs::read_to_string(f).unwrap_or_default();
        for (name, path) in repr_enums_of(&module, &text) {
            if out.insert(name.clone(), path).is_some() {
                twice.insert(name);
            }
        }
    }
    for n in twice {
        out.remove(&n);
    }
    out
}

/// One lean-types file's enums with a `from_repr(v: u8)`: (name, path). A `#[lean_enum]`
/// enumeration (unit constructors, at most 256) is one, as are a generated view's.
pub fn repr_enums_of(module: &str, text: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let path_of = |n: &str| {
        if module.is_empty() {
            format!("lean_types::{n}")
        } else {
            format!("lean_types::{module}::{n}")
        }
    };
    if text.contains("lean_enum(")
        && let Ok(file) = syn::parse_file(text)
    {
        for item in &file.items {
            if let syn::Item::Enum(e) = item
                && e.attrs.iter().any(|a| {
                    a.path()
                        .segments
                        .last()
                        .is_some_and(|s| s.ident == "lean_enum")
                })
                && e.variants.len() <= 256
                && e.variants
                    .iter()
                    .all(|v| matches!(v.fields, syn::Fields::Unit))
            {
                out.push((e.ident.to_string(), path_of(&e.ident.to_string())));
            }
        }
    }
    let mut current: Option<String> = None;
    let mut macro_enum = false;
    for line in text.lines() {
        let t = line.trim();
        // spec 016 FR61: `lean_enum! {` then `"<Lean name>" <Name> u8`.
        if std::mem::take(&mut macro_enum)
            && let Some(rest) = t.strip_prefix('"')
            && let Some(q) = rest.find('"')
        {
            let mut ws = rest[q + 1..].split_whitespace();
            if let (Some(n), Some("u8")) = (ws.next(), ws.next()) {
                let path = if module.is_empty() {
                    format!("lean_types::{n}")
                } else {
                    format!("lean_types::{module}::{n}")
                };
                out.push((n.to_string(), path));
            }
            continue;
        }
        if line == "lean_enum! {" {
            macro_enum = true;
            continue;
        }
        if let Some(rest) = t.strip_prefix("impl ")
            && let Some(name) = rest.strip_suffix(" {")
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            current = Some(name.to_string());
        } else if t.starts_with("pub fn from_repr(v: u8) -> ")
            && let Some(name) = current.take()
        {
            let path = if module.is_empty() {
                format!("lean_types::{name}")
            } else {
                format!("lean_types::{module}::{name}")
            };
            out.push((name, path));
        }
    }
    out
}

/// The enum path of a primary span's label `expected `X`, found `u8`` (or `found integer`).
fn repr_wrapper(label: &str, enums: &BTreeMap<String, String>) -> Option<String> {
    if !(label.ends_with("found `u8`") || label.ends_with("found integer")) {
        return None;
    }
    let name: String = label
        .strip_prefix("expected `")?
        .chars()
        .take_while(|c| *c != '`')
        .collect();
    enums.get(&name).cloned()
}

/// The edit dropping rewrite `r`'s turbofish when rustc's label at it is "expected 0 generic
/// arguments" (a port the name index took for generic: another function of its name is).
fn without_turbofish(r: &Rewrite, label: &str) -> Option<Rewrite> {
    if !label.starts_with("expected 0 generic argument") {
        return None;
    }
    let at = r.to.find("::<")?;
    Some(Rewrite {
        from: r.to.clone(),
        to: r.to[..at].to_string(),
        ..r.clone()
    })
}

/// Whether a primary span's label is `expected `u8`, found `X`` for an enum `X` (a rewritten
/// call returning the enum where its index was used).
fn repr_index(label: &str, enums: &BTreeMap<String, String>) -> bool {
    label
        .strip_prefix("expected `u8`, found `")
        .and_then(|r| r.strip_suffix('`'))
        .is_some_and(|n| enums.contains_key(n))
}

/// Whether a primary span's label is `expected `X`, found integer` or `expected `X`, found `u8``
/// for an enum `X`: the index a rewritten call returning the enum is compared with.
fn compared_index(label: &str, enums: &BTreeMap<String, String>) -> bool {
    let Some(rest) = label.strip_prefix("expected `") else {
        return false;
    };
    let Some((name, found)) = rest.split_once("`, found ") else {
        return false;
    };
    (found == "integer" || found == "`u8`") && enums.contains_key(name)
}

/// The rewritten call that `text[s..]` is compared with (`<call> == s`, `<call> != s`, ...) or
/// is a pattern of a `match` on (`match <call> { s => … }`): its extent, `(path start, after its
/// closing parenthesis)`.
fn compared_call(text: &str, s: usize, calls: &[(usize, usize)]) -> Option<(usize, usize)> {
    let before = text.get(..s)?.trim_end();
    // A pattern of a `match` on the call: `match <call> { 0 => …, … }`.
    if let Some(m) = calls
        .iter()
        .copied()
        .filter(|&(start, end)| {
            end <= s
                && text[..start].trim_end().ends_with("match")
                && text[end..].trim_start().starts_with('{')
        })
        .max_by_key(|&(start, _)| start)
        && text[m.1..s].matches('{').count() > text[m.1..s].matches('}').count()
    {
        return Some(m);
    }
    let op = ["==", "!=", "<=", ">=", "<", ">"]
        .into_iter()
        .find(|op| before.ends_with(op))?;
    let lhs_end = before[..before.len() - op.len()].trim_end().len();
    calls.iter().copied().find(|&(_, end)| end == lhs_end)
}

/// A conversion an argument or a value gets.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Wrap {
    /// `<enum path>::from_repr(…)`: an index where the port takes the enum.
    FromRepr(String),
    /// `(… as u8)`: the enum where the index was used.
    AsU8,
    /// The same object as another view (`Lean<X<Obj>>` where the value is `Lean<X<Lean<T>>>`,
    /// `Obj` where it is a `Lean<_>`, …): `Value::from_obj(Value::into_obj(…))`, or for a borrow
    /// `Value::cast_ref(Value::as_obj(…))`, the target view inferred.
    Retype { borrowed: bool },
    /// Both sides of a `Result` as other views (`Result<Obj, E>` where `Result<Lean<Expr>, E>` is
    /// wanted): `lean_obj::retype_result(…)`.
    RetypeResult,
    /// A borrow where the port takes the value by reference (`&T` wanted, `T` given): `&…`.
    Borrow,
    /// A value where the port takes it owned (`T` wanted, `&T` given): `….clone()`.
    Own,
}

/// The owned and borrowed retype conversions [`Wrap::Retype`] writes, as prefixes closed by `)`.
const RETYPE_OWNED: &str = "::lean_obj::retype(";
const RETYPE_BORROWED: &str = "::lean_obj::retype_ref(";
/// The `Result` conversion [`Wrap::RetypeResult`] writes, a prefix closed by `)`.
const RETYPE_RESULT: &str = "::lean_obj::retype_result(";

/// Whether a type rustc names in a mismatch is a view of a Lean object (`Lean<_>`, `Obj`,
/// `LArray<_>`), and whether it is a borrow of one.
fn object_view(ty: &str) -> Option<bool> {
    let (borrowed, t) = match ty.strip_prefix('&') {
        Some(t) => (true, t.trim_start()),
        None => (false, ty),
    };
    let t = t
        .trim_start_matches("lean_obj::obj::")
        .trim_start_matches("lean_obj::containers::")
        .trim_start_matches("lean_obj::")
        .trim_start_matches("lean_types::");
    // The handle types of lean-obj, every one `repr(transparent)` over an object (its `Value`s).
    let view = t.starts_with("Lean<")
        || t.starts_with("LArray<")
        || t.starts_with("LTask<")
        || t.starts_with("LScalarArray<")
        || matches!(t, "Obj" | "LString" | "Nat" | "Int" | "Closure")
        // A generic parameter (`T`, `T0`, `K`): a lean-calls call site generic over its `Value`s,
        // which a port taking `Obj` gets through a retype (`Value::into_obj`, `Value::from_obj`).
        || generic_param(t);
    view.then_some(borrowed)
}

/// Whether a type is a lone generic parameter name: an uppercase letter and digits (`T`, `T0`, `K`).
fn generic_param(t: &str) -> bool {
    let mut cs = t.chars();
    cs.next().is_some_and(|c| c.is_ascii_uppercase()) && cs.all(|c| c.is_ascii_digit())
}

/// The retype a mismatch label (`expected \`A\`, found \`B\``) between two views of a Lean
/// object calls for: `Some(borrowed)` when both are views, borrowed alike.
pub fn retype_of(label: &str) -> Option<bool> {
    // rustc names a generic parameter `type parameter \`T\``.
    let label = label
        .replace("expected type parameter `", "expected `")
        .replace("found type parameter `", "found `");
    let label = label.as_str();
    let rest = label.strip_prefix("expected `")?;
    let (want, rest) = rest.split_once("`, found `")?;
    let have = rest.strip_suffix('`')?;
    let (w, h) = (object_view(want)?, object_view(have)?);
    (w == h && want != have).then_some(w)
}

/// A mismatch only in borrowing (spec 016 FR54): `Some(true)` for `expected `&T`, found `T``
/// (borrow the argument), `Some(false)` for `expected `T`, found `&T`` (clone it), `T` the same.
pub fn borrow_of(label: &str) -> Option<bool> {
    let rest = label.strip_prefix("expected `")?;
    let (want, rest) = rest.split_once("`, found `")?;
    let have = rest.strip_suffix('`')?;
    if let Some(w) = want.strip_prefix('&') {
        (w.trim_start() == have).then_some(true)
    } else {
        let h = have.strip_prefix('&')?;
        (h.trim_start() == want).then_some(false)
    }
}

/// Whether an expression needs no parentheses before `.clone()` or after `&`: a path, a call or a
/// field chain, no operator or space at its top level.
fn is_simple_expr(e: &str) -> bool {
    let mut depth = 0i32;
    for c in e.chars() {
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' | '>' => depth -= 1,
            c if depth == 0 && (c.is_whitespace() || "+-*/%!|^=?".contains(c)) => return false,
            _ => {}
        }
    }
    !e.is_empty()
}

/// Whether a mismatch label is between two `Result`s whose `Ok` and `Err` types are each the same
/// or two owned views of a Lean object (`expected `Result<Lean<Expr>, E>`, found `Result<Obj, E>``).
pub fn retype_result_of(label: &str) -> bool {
    let parts = |t: &str| -> Option<(String, String)> {
        let inner = t.trim().strip_prefix("Result<")?.strip_suffix('>')?;
        let mut depth = 0i32;
        for (i, c) in inner.char_indices() {
            match c {
                '<' | '(' => depth += 1,
                '>' | ')' => depth -= 1,
                ',' if depth == 0 => {
                    return Some((
                        inner[..i].trim().to_string(),
                        inner[i + 1..].trim().to_string(),
                    ));
                }
                _ => {}
            }
        }
        None
    };
    let Some(rest) = label.strip_prefix("expected `") else {
        return false;
    };
    let Some((want, rest)) = rest.split_once("`, found `") else {
        return false;
    };
    let Some(have) = rest.strip_suffix('`') else {
        return false;
    };
    let (Some((wo, we)), Some((ho, he))) = (parts(want), parts(have)) else {
        return false;
    };
    let same_or_views = |a: &str, b: &str| {
        a == b || (object_view(a) == Some(false) && object_view(b) == Some(false))
    };
    (wo != ho || we != he) && same_or_views(&wo, &ho) && same_or_views(&we, &he)
}

/// Wraps the byte ranges `(start, end, wrap)` of `file`'s text, last first. Returns the conversions
/// simplified to a constructor (new text, original text), which a revert restores by text.
fn wrap(
    file: &Path,
    mut edits: Vec<(usize, usize, Wrap)>,
) -> Result<(usize, Vec<(String, String)>), String> {
    let mut text = std::fs::read_to_string(file).map_err(|e| e.to_string())?;
    edits.sort_by(|a, b| b.0.cmp(&a.0));
    edits.dedup_by_key(|e| e.0);
    let mut simplified = vec![];
    // Edits go last first, so an earlier one's offsets stay right, unless it holds one already
    // applied (a mismatched argument inside another): that one waits for the next round, as
    // its end moved.
    let mut applied: Vec<usize> = vec![];
    for (s, e, w) in edits {
        if applied.iter().any(|&a| a < e) {
            continue;
        }
        // A retype already there is not wrapped again (the mismatch is another one).
        if [RETYPE_OWNED, RETYPE_BORROWED, RETYPE_RESULT]
            .iter()
            .any(|p| text[s..e].starts_with(p))
        {
            continue;
        }
        applied.push(s);
        let arg = text[s..e].to_string();
        let new = match w {
            Wrap::FromRepr(p) => simplified_from_repr(&p, &arg),
            // A whole argument (between `(`/`,` and `)`/`,`) needs no parentheses (rustc warns
            // about them there); anywhere else they keep `x as u8 < 1` and the like parsing.
            Wrap::AsU8 if is_argument(&text, s, e) => format!("{arg} as u8"),
            // A `match` scrutinee takes no parentheses either.
            Wrap::AsU8 if text[..s].trim_end().ends_with("match") => format!("{arg} as u8"),
            Wrap::AsU8 => format!("({arg} as u8)"),
            Wrap::Retype { borrowed: false } => format!("{RETYPE_OWNED}{arg})"),
            Wrap::Retype { borrowed: true } => format!("{RETYPE_BORROWED}{arg})"),
            Wrap::RetypeResult => format!("{RETYPE_RESULT}{arg})"),
            Wrap::Borrow if is_simple_expr(&arg) => format!("&{arg}"),
            Wrap::Borrow => format!("&({arg})"),
            Wrap::Own => match arg.strip_prefix('&') {
                Some(inner) if is_simple_expr(inner) => format!("{inner}.clone()"),
                _ if is_simple_expr(&arg) => format!("{arg}.clone()"),
                _ => format!("({arg}).clone()"),
            },
        };
        if !new.contains("::from_repr(")
            && !new.ends_with(" as u8)")
            && !new.ends_with(" as u8")
            && !new.starts_with(RETYPE_OWNED)
            && !new.starts_with(RETYPE_BORROWED)
            && !new.starts_with(RETYPE_RESULT)
        {
            simplified.push((new.clone(), arg));
        }
        text.replace_range(s..e, &new);
    }
    std::fs::write(file, text).map_err(|e| e.to_string())?;
    Ok((applied.len(), simplified))
}

/// Whether bytes `s..e` of `text` are a whole call argument: `(` or `,` before them and `)` or
/// `,` after them, whitespace aside.
pub fn is_argument(text: &str, s: usize, e: usize) -> bool {
    let before = text[..s].trim_end().chars().last();
    let after = text[e..].trim_start().chars().next();
    matches!(before, Some('(' | ',')) && matches!(after, Some(')' | ','))
}

/// `<p>::from_repr(<arg>)`, or the constructor itself when `arg` is one of the enum's own
/// constructors cast to its index (`MetavarKind::Natural as u8` → `MetavarKind::Natural`).
pub fn simplified_from_repr(p: &str, arg: &str) -> String {
    let short = p.rsplit("::").next().unwrap_or(p);
    if let Some(ctor) = arg.trim().strip_suffix(" as u8")
        && let Some((ty, c)) = ctor.rsplit_once("::")
        && (ty == short || ty.ends_with(&format!("::{short}")))
        && !c.is_empty()
        && c.chars().all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
    {
        return ctor.to_string();
    }
    format!("{p}::from_repr({arg})")
}

/// Undoes the `<enum>::from_repr(…)` conversions inside the argument list of the call through
/// `r.to` (before `r` itself is reverted: lean-calls takes the index again).
fn unwrap_in(
    r: &Rewrite,
    enums: &BTreeMap<String, String>,
    simplified: &[(PathBuf, String, String)],
) -> Result<(), String> {
    let mut text = std::fs::read_to_string(&r.file).map_err(|e| e.to_string())?;
    // A conversion of the rewritten call's own result wraps the call: it goes with the rewrite.
    for pat in [RETYPE_OWNED, RETYPE_BORROWED, RETYPE_RESULT] {
        let wrapped = format!("{pat}{}", r.to);
        let line_start = text
            .split_inclusive('\n')
            .take(r.line.saturating_sub(1))
            .map(str::len)
            .sum::<usize>();
        let Some(p) = text[line_start..].find(&wrapped).map(|p| line_start + p) else {
            continue;
        };
        let inner_open = p + pat.len() - 1;
        let Some(inner_close) = matching_paren(&text, inner_open) else {
            continue;
        };
        let end = inner_close;
        let inner = text[inner_open + 1..inner_close].to_string();
        text.replace_range(p..=end, &inner);
    }
    let Some((open, mut close)) = call_extent(&text, r.line, &r.to) else {
        return std::fs::write(&r.file, text).map_err(|e| e.to_string());
    };
    let mut at = open;
    while at < close {
        let found = enums
            .values()
            .map(|w| format!("{w}::from_repr("))
            .chain([
                RETYPE_OWNED.to_string(),
                RETYPE_BORROWED.to_string(),
                RETYPE_RESULT.to_string(),
            ])
            .filter_map(|pat| text[at..close].find(&pat).map(|p| (at + p, pat)))
            .min_by_key(|(p, _)| *p);
        let Some((p, pat)) = found else {
            break;
        };
        let inner_open = p + pat.len() - 1;
        let Some(inner_close) = matching_paren(&text, inner_open) else {
            break;
        };
        let end = inner_close;
        let inner = text[inner_open + 1..inner_close].to_string();
        text.replace_range(p..=end, &inner);
        close -= end + 1 - p - inner.len();
        at = p + inner.len();
    }
    // A conversion simplified to a constructor (`MetavarKind::Natural`) has no `from_repr` to
    // undo: inside the reverted call (lean-calls takes indices, so an enum constructor there came
    // from a conversion) its original text comes back.
    for (f, new, orig) in simplified.iter().filter(|(f, _, _)| *f == r.file) {
        let _ = f;
        // The original contains the new text (`X::C as u8` holds `X::C`): search on after each one.
        let mut from = open;
        while let Some(p) = text[from..close].find(new.as_str()) {
            let at = from + p;
            text.replace_range(at..at + new.len(), orig);
            close = close + orig.len() - new.len();
            from = at + orig.len();
        }
    }
    std::fs::write(&r.file, text).map_err(|e| e.to_string())
}

/// The `)` matching the `(` at byte `open`.
fn matching_paren(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0i32;
    for (i, b) in text.as_bytes().iter().enumerate().skip(open) {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// The byte range of the argument list (from `(` to its `)`) of the call through `to` on
/// 1-based `line` of `text`, skipping a turbofish; strings and characters are not parsed (the
/// codemod's rewritten calls take expressions, not literals with parentheses).
pub fn call_extent(text: &str, line: usize, to: &str) -> Option<(usize, usize)> {
    let start = text
        .split_inclusive('\n')
        .take(line - 1)
        .map(str::len)
        .sum::<usize>();
    let line_text = text[start..].lines().next()?;
    let at = start + line_text.find(to)? + to.len();
    let bytes = text.as_bytes();
    let mut i = at;
    if text[i..].starts_with("::<") {
        let mut angle = 0i32;
        while i < bytes.len() {
            match bytes[i] {
                b'<' => angle += 1,
                b'>' => {
                    angle -= 1;
                    if angle == 0 {
                        i += 1;
                        break;
                    }
                }
                _ => {}
            }
            i += 1;
        }
    }
    if bytes.get(i) != Some(&b'(') {
        return None;
    }
    let open = i;
    let mut depth = 0i32;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((open, i));
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// A crate's recorded direct calls (`crates/<crate>/direct-calls.txt`): Lean declaration → the
/// Rust path its generated code calls instead of lean-calls (spec 016 FR54). Its generators read
/// it, so a regenerated module keeps the calls `direct-calls --write --record` made direct.
pub fn read_record(root: &Path, krate: &str) -> BTreeMap<String, String> {
    let text =
        std::fs::read_to_string(root.join("crates").join(krate).join(RECORD)).unwrap_or_default();
    text.lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .filter_map(|l| l.split_once(" = "))
        .map(|(d, p)| (d.trim().to_string(), p.trim().to_string()))
        .collect()
}

/// The file name of a crate's recorded direct calls.
pub const RECORD: &str = "direct-calls.txt";

/// Every crate's recorded declarations (spec 016 FR54): lean-calls keeps their items, whose
/// signatures the crates' generators read, even when no Rust calls them through lean-calls.
pub fn recorded_decls(root: &Path) -> BTreeSet<String> {
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return BTreeSet::new();
    };
    dirs.flatten()
        .filter(|e| e.path().join(RECORD).is_file())
        .flat_map(|e| {
            let krate = e.file_name().to_string_lossy().to_string();
            read_record(root, &krate).into_keys()
        })
        .collect()
}

/// The paths `text` calls: each maximal `a::b::c` token followed by `(` or a turbofish `::<`.
pub fn called_paths(text: &str) -> Vec<&str> {
    let b = text.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b':';
    let mut out = vec![];
    let mut i = 0;
    while i < b.len() {
        if !ident(b[i]) {
            i += 1;
            continue;
        }
        let s = i;
        while i < b.len() && ident(b[i]) {
            i += 1;
        }
        let mut tok = &text[s..i];
        let called = b.get(i) == Some(&b'(') || (tok.ends_with("::") && b.get(i) == Some(&b'<'));
        tok = tok.trim_end_matches(':');
        if called && tok.contains("::") {
            out.push(tok);
        }
    }
    out
}

/// Writes `entries` merged into the crate's record, sorted.
fn write_record(
    root: &Path,
    krate: &str,
    entries: impl Iterator<Item = (String, String)>,
) -> Result<usize, String> {
    let mut all = read_record(root, krate);
    all.extend(entries);
    let mut text = format!(
        "# {krate}'s generated code calls these Lean declarations through the Rust functions named here,\n# not through lean-calls (spec 016 FR54). Written by `cargo xtask direct-calls --crate {krate}\n# --write --record` (only calls that compiled), read by the crate's generators.\n"
    );
    for (d, p) in &all {
        text.push_str(&format!("{d} = {p}\n"));
    }
    let path = root.join("crates").join(krate).join(RECORD);
    std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(all.len())
}

/// The marker a necessary lean-calls crossing carries on its line, with its reason, so the
/// ratchet does not count it (`// lean-calls: the Rust entry takes an untyped array`).
pub const MARKER: &str = "// lean-calls:";

/// The counted lean-calls prefixes: every compiled declaration lean-calls imports, Init's and Std's
/// included, now that slean-lean holds the Lean ports and slean-init the Init/Std ones (spec 006
/// FR11: lean-calls goes once nothing crosses it).
pub(crate) const PREFIXES: [&str; 5] = [
    "lean_calls::lean::",
    "lean_calls::lake::",
    "lean_calls::lean_export::",
    "lean_calls::init::",
    "lean_calls::lean_std::",
];

/// Whether `path` (no trailing `::`) is a counted lean-calls path or one of its modules.
fn is_counted_path(path: &str) -> bool {
    PREFIXES
        .iter()
        .any(|p| path.starts_with(p) || path == p.trim_end_matches(':'))
}

/// A `use` of counted lean-calls paths: the byte range of the statement (from its line's start
/// through its `;`) and the names it binds, each with the path it stands for (`lc` for
/// `use lean_calls::lean::meta as lc;`, `basic` for `use lean_calls::lean::meta::basic;`).
#[derive(Debug, PartialEq)]
pub struct LcUse {
    pub start: usize,
    pub end: usize,
    pub names: Vec<(String, String)>,
    /// A `pub` or `pub(..)` use: a re-export, whose names other code may use through the
    /// enclosing module (`emt::f`), so it is never dropped as unused.
    pub public: bool,
    /// The byte range its names are in scope in: the block enclosing the statement (a function's
    /// body, an inline module), or the whole file for a top-level `use`.
    pub scope: (usize, usize),
}

/// The block enclosing byte `at` of `text`: from its `{` through its matching `}` (the whole text
/// at top level). Braces in strings, chars and comments are not told apart: the scope of a `use`
/// is a hint for which lines its names reach, not a parse.
pub fn scope_of(text: &str, at: usize) -> (usize, usize) {
    let b = text.as_bytes();
    let mut depth = 0usize;
    let mut open = None;
    for i in (0..at.min(b.len())).rev() {
        match b[i] {
            b'}' => depth += 1,
            b'{' if depth == 0 => {
                open = Some(i);
                break;
            }
            b'{' => depth -= 1,
            _ => {}
        }
    }
    let Some(open) = open else {
        return (0, text.len());
    };
    let mut depth = 0usize;
    for (i, &c) in b.iter().enumerate().skip(open) {
        match c {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return (open, i + 1);
                }
            }
            _ => {}
        }
    }
    (open, text.len())
}

/// The `use` statements of `text` that bind counted lean-calls paths (groups, `self` and `as`
/// included, over several lines too).
pub fn lc_uses(text: &str) -> Vec<LcUse> {
    let mut out = vec![];
    let mut from = 0;
    while let Some(i) = text[from..].find("use lean_calls::") {
        let at = from + i;
        let Some(semi) = text[at..].find(';') else {
            break;
        };
        from = at + semi + 1;
        let start = text[..at].rfind('\n').map_or(0, |n| n + 1);
        let lead = text[start..at].trim();
        if !(lead.is_empty() || lead == "pub" || lead.starts_with("pub(")) {
            continue;
        }
        let tree: String = text[at + "use ".len()..at + semi]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        let mut names = vec![];
        if !use_tree(&tree, "", &mut names) {
            continue;
        }
        names.retain(|(n, p)| n != "_" && is_counted_path(p));
        if !names.is_empty() {
            out.push(LcUse {
                start,
                end: at + semi + 1,
                names,
                public: !lead.is_empty(),
                scope: scope_of(text, at),
            });
        }
    }
    out
}

/// The names a use tree `t` binds under `prefix`, with their paths; false if `t` is not one.
fn use_tree(t: &str, prefix: &str, out: &mut Vec<(String, String)>) -> bool {
    let join = |a: &str, b: &str| {
        if a.is_empty() {
            b.to_string()
        } else {
            format!("{a}::{b}")
        }
    };
    let last = |p: &str| p.rsplit("::").next().unwrap_or(p).to_string();
    let t = t.trim();
    if let Some(open) = t.find('{') {
        let Some(inner) = t[open + 1..].strip_suffix('}') else {
            return false;
        };
        let path = t[..open].trim().trim_end_matches("::").trim();
        let full = join(prefix, path);
        let mut depth = 0usize;
        let mut item = String::new();
        for c in inner.chars().chain([',']) {
            match c {
                '{' => depth += 1,
                '}' => depth = depth.saturating_sub(1),
                ',' if depth == 0 => {
                    if !item.trim().is_empty() && !use_tree(&item, &full, out) {
                        return false;
                    }
                    item.clear();
                    continue;
                }
                _ => {}
            }
            item.push(c);
        }
        return true;
    }
    let (path, alias) = match t.split_once(" as ") {
        Some((p, a)) => (p.trim(), Some(a.trim().to_string())),
        None => (t, None),
    };
    if path.is_empty()
        || !path
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == ':' || c == '#')
    {
        return false;
    }
    let full = if path == "self" {
        prefix.to_string()
    } else {
        join(prefix, path)
    };
    let name = alias.unwrap_or_else(|| last(&full));
    out.push((name, full));
    true
}

/// The byte offsets in `line` where `name` (bound by a lean-calls `use`) is used: as a path's
/// first segment (`lc::f`), called (`f(..)`, `f::<..>(..)`), or, for a constant's
/// SCREAMING_CASE name, anywhere; never inside another identifier or after `.` or `::`. A local
/// variable that happens to share a bound module's name (`expr`, `name`) is not a use.
pub(crate) fn name_uses(line: &str, name: &str) -> Vec<usize> {
    let ident = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let constant = name.chars().any(|c| c.is_ascii_uppercase())
        && !name.chars().any(|c| c.is_ascii_lowercase());
    let mut out = vec![];
    let mut from = 0;
    while let Some(i) = line[from..].find(name) {
        let at = from + i;
        from = at + name.len();
        let before = &line[..at];
        let after = &line[at + name.len()..];
        if before.ends_with(ident) || before.ends_with('.') || before.ends_with("::") {
            continue;
        }
        if after.starts_with(ident) {
            continue;
        }
        if constant || after.starts_with("::") || after.starts_with('(') {
            out.push(at);
        }
    }
    out
}

/// The lean-calls references into Lean and Lake (not Init/Std) in one source text: each
/// counted path written out, and each use of a name a `use` binds to one (`lc::f(..)` after
/// `use lean_calls::lean::meta as lc;`), so that writing a path out or aliasing it moves no
/// count. `use` statements themselves, comment lines and lines carrying [`MARKER`] are left
/// out.
pub fn crossings_in(text: &str) -> usize {
    let uses = lc_uses(text);
    let mut n = 0;
    let mut at = 0;
    for l in text.split_inclusive('\n') {
        let start = at;
        at += l.len();
        if uses.iter().any(|u| u.start <= start && start < u.end)
            || l.trim_start().starts_with("//")
            || l.contains(MARKER)
        {
            continue;
        }
        n += PREFIXES.iter().map(|p| l.matches(p).count()).sum::<usize>();
        // A name counts where its `use` is in scope (a function-local `use` reaches its block).
        n += uses
            .iter()
            .filter(|u| u.scope.0 <= start && start < u.scope.1)
            .flat_map(|u| &u.names)
            .map(|(m, _)| name_uses(l, m).len())
            .sum::<usize>();
    }
    n
}

/// Whether a path (relative to the repository) is a counted source: a `.rs` file under a
/// crate's `src/`, not lean-calls itself, not abi-gen's regenerated `src/gen/`.
pub fn counted(path: &str) -> Option<String> {
    let rest = path.strip_prefix("crates/")?;
    let (krate, inner) = rest.split_once('/')?;
    let inner = inner.strip_prefix("src/")?;
    (krate != "lean-calls" && !inner.starts_with("gen/") && inner.ends_with(".rs"))
        .then(|| krate.to_string())
}

/// Every crate's crossings in the working tree.
pub fn crossings(root: &Path) -> BTreeMap<String, usize> {
    let mut files = vec![];
    util::walk(&root.join("crates"), &mut files);
    let mut out = BTreeMap::new();
    for f in files {
        let Ok(rel) = f.strip_prefix(root) else {
            continue;
        };
        let Some(krate) = counted(&rel.to_string_lossy()) else {
            continue;
        };
        *out.entry(krate).or_default() +=
            crossings_in(&std::fs::read_to_string(&f).unwrap_or_default());
    }
    out
}

/// Every crate's crossings at a revision (its files read through git).
pub fn crossings_at(root: &Path, rev: &str) -> Result<BTreeMap<String, usize>, String> {
    let ls = std::process::Command::new("git")
        .args(["ls-tree", "-r", "--name-only", rev, "--", "crates"])
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    if !ls.status.success() {
        return Err(format!(
            "git ls-tree {rev}: {}",
            String::from_utf8_lossy(&ls.stderr)
        ));
    }
    let paths: Vec<(String, String)> = String::from_utf8_lossy(&ls.stdout)
        .lines()
        .filter_map(|p| counted(p).map(|k| (p.to_string(), k)))
        .collect();
    use std::io::{Read, Write};
    let mut child = std::process::Command::new("git")
        .args(["cat-file", "--batch"])
        .current_dir(root)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let mut stdin = child.stdin.take().ok_or("git cat-file: no stdin")?;
    let requests: String = paths.iter().map(|(p, _)| format!("{rev}:{p}\n")).collect();
    let writer = std::thread::spawn(move || stdin.write_all(requests.as_bytes()));
    let mut data = Vec::new();
    child
        .stdout
        .take()
        .ok_or("git cat-file: no stdout")?
        .read_to_end(&mut data)
        .map_err(|e| e.to_string())?;
    writer
        .join()
        .map_err(|_| "git cat-file: writer panicked")?
        .map_err(|e| e.to_string())?;
    child.wait().map_err(|e| e.to_string())?;
    // Each answer: "<sha> blob <size>\n" + content + "\n".
    let mut out: BTreeMap<String, usize> = BTreeMap::new();
    let mut at = 0;
    for (_, krate) in &paths {
        let Some(nl) = data[at..].iter().position(|b| *b == b'\n') else {
            break;
        };
        let header = String::from_utf8_lossy(&data[at..at + nl]).to_string();
        at += nl + 1;
        let size: usize = header
            .split(' ')
            .nth(2)
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| format!("git cat-file: unexpected answer {header:?}"))?;
        let text = String::from_utf8_lossy(&data[at..at + size]);
        *out.entry(krate.clone()).or_default() += crossings_in(&text);
        at += size + 1;
    }
    Ok(out)
}

/// The crates whose crossings grew from `base` to `head`: (crate, head count, base count).
pub fn increases(
    base: &BTreeMap<String, usize>,
    head: &BTreeMap<String, usize>,
) -> Vec<(String, usize, usize)> {
    head.iter()
        .filter_map(|(c, &n)| {
            let b = base.get(c).copied().unwrap_or(0);
            (n > b).then(|| (c.clone(), n, b))
        })
        .collect()
}

/// The files renamed from one crate to another between `base` and `HEAD` (`git diff -M`), as
/// (old crate, new crate, the file's crossings at `base`).
fn renamed_across_crates(root: &Path, base: &str) -> Result<Vec<(String, String, usize)>, String> {
    let diff = std::process::Command::new("git")
        .args([
            "diff",
            "--name-status",
            "-M",
            "--diff-filter=R",
            base,
            "HEAD",
            "--",
            "crates",
        ])
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    if !diff.status.success() {
        return Err(format!(
            "git diff -M {base} HEAD: {}",
            String::from_utf8_lossy(&diff.stderr)
        ));
    }
    let mut out = Vec::new();
    for line in String::from_utf8_lossy(&diff.stdout).lines() {
        let mut f = line.split('\t');
        let (Some(_), Some(old), Some(new)) = (f.next(), f.next(), f.next()) else {
            continue;
        };
        let (Some(from), Some(to)) = (counted(old), counted(new)) else {
            continue;
        };
        if from == to {
            continue;
        }
        let text = std::process::Command::new("git")
            .args(["show", &format!("{base}:{old}")])
            .current_dir(root)
            .output()
            .map_err(|e| e.to_string())?;
        out.push((
            from,
            to,
            crossings_in(&String::from_utf8_lossy(&text.stdout)),
        ));
    }
    Ok(out)
}

/// The counts at the base with each renamed file's crossings under its new crate: moving a file
/// to another crate moves its crossings, it adds none (spec 016 FR55).
pub fn carry_renames(at_base: &mut BTreeMap<String, usize>, moved: &[(String, String, usize)]) {
    for (from, to, n) in moved {
        let f = at_base.entry(from.clone()).or_default();
        *f = f.saturating_sub(*n);
        *at_base.entry(to.clone()).or_default() += n;
    }
}

/// `--check` (pre-push, spec 016 FR55): no crate holds more crossings than at `base` (the
/// commit the push lands on), so they only go down whatever lands meanwhile.
pub fn check_crossings(root: &Path, base: &str) -> Result<(), String> {
    // Against what the tree branched from: a base that moved on (crossings removed there) is
    // not growth here. In pre-push the base is an ancestor of HEAD, its own merge base.
    let mb = std::process::Command::new("git")
        .args(["merge-base", "HEAD", base])
        .current_dir(root)
        .output()
        .map_err(|e| e.to_string())?;
    if !mb.status.success() {
        return Err(format!(
            "git merge-base HEAD {base}: {}",
            String::from_utf8_lossy(&mb.stderr)
        ));
    }
    let mb = String::from_utf8_lossy(&mb.stdout).trim().to_string();
    let mut at_base = crossings_at(root, &mb)?;
    carry_renames(&mut at_base, &renamed_across_crates(root, &mb)?);
    let head = crossings(root);
    let grew = increases(&at_base, &head);
    if !grew.is_empty() {
        let lines: Vec<String> = grew
            .iter()
            .map(|(c, n, b)| {
                format!("  {c}: {n} lean-calls crossings into Lean/Lake, {b} at {base}")
            })
            .collect();
        return Err(format!(
            "direct-calls --check (spec 016 FR55): crossings grew:\n{}\ncall the Rust functions directly (`cargo xtask direct-calls --crate <crate> --write`), or mark a crossing that must stay with `{MARKER} <why>` on its line",
            lines.join("\n")
        ));
    }
    let (h, b): (usize, usize) = (head.values().sum(), at_base.values().sum());
    println!(
        "direct-calls --check: {h} lean-calls crossings into Lean/Lake ({b} at {base}), none grew"
    );
    Ok(())
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    // `--crate all`: each crate with counted references, in turn (most first), as its own run.
    if let Some(i) = args.iter().position(|a| a == "--crate")
        && args.get(i + 1).is_some_and(|c| c == "all")
    {
        let mut by: Vec<(String, usize)> = crossings(&util::repo_root())
            .into_iter()
            .filter(|(_, n)| *n > 0)
            .collect();
        by.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        let exe = std::env::current_exe().map_err(|e| e.to_string())?;
        for (krate, _) in by {
            let mut a = args.clone();
            a[i + 1] = krate.clone();
            let out = std::process::Command::new(&exe)
                .arg("direct-calls")
                .args(&a)
                .output()
                .map_err(|e| e.to_string())?;
            let text = String::from_utf8_lossy(&out.stdout).to_string()
                + &String::from_utf8_lossy(&out.stderr);
            let last = text
                .lines()
                .rfind(|l| l.starts_with("direct-calls") || l.starts_with("error"))
                .unwrap_or("");
            println!("{krate}: {last}");
        }
        return Ok(());
    }
    let args = args.into_iter();
    let mut krate = None;
    let mut write = false;
    let mut own_only = false;
    let mut record = false;
    let mut check = false;
    let mut counts = false;
    let mut tidy = false;
    let mut explain = false;
    let mut missing = false;
    let mut classify = false;
    let mut list = false;
    let mut add_deps = false;
    let mut edges = false;
    let mut move_from: Option<(String, Vec<String>)> = None;
    let mut move_to: Option<String> = None;
    let mut merge: Option<Vec<String>> = None;
    let mut free_edges = false;
    let mut off_critical = false;
    let mut unwrap: Option<String> = None;
    let mut natives_only = false;
    let mut record_existing = false;
    let mut only: Option<BTreeSet<String>> = None;
    let mut base = "origin/main".to_string();
    let mut args = args;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--crate" => krate = Some(args.next().ok_or("--crate needs a name")?),
            "--write" => write = true,
            "--own-only" => own_only = true,
            "--record" => record = true,
            "--check" => check = true,
            "--counts" => counts = true,
            "--tidy-uses" => tidy = true,
            "--explain" => explain = true,
            "--missing-deps" => missing = true,
            "--classify" => classify = true,
            "--list" => list = true,
            "--add-deps" => add_deps = true,
            "--edges" => edges = true,
            "--move" => {
                let spec = args.next().ok_or("--move needs FROM:MODULE,MODULE…")?;
                let (from, mods) = spec
                    .split_once(':')
                    .ok_or("--move needs FROM:MODULE,MODULE…")?;
                move_from = Some((
                    from.to_string(),
                    mods.split(',').map(|m| m.trim().to_string()).collect(),
                ));
            }
            "--to" => move_to = Some(args.next().ok_or("--to needs a crate")?),
            "--merge" => {
                merge = Some(
                    args.next()
                        .ok_or("--merge needs CRATE,CRATE…")?
                        .split(',')
                        .map(|c| c.trim().to_string())
                        .collect::<Vec<_>>(),
                )
            }
            "--add-free-edges" => free_edges = true,
            "--add-edges-off-critical-path" => off_critical = true,
            "--unwrap-args" => unwrap = Some(args.next().ok_or("--unwrap-args needs callees")?),
            "--natives" => natives_only = true,
            "--record-existing" => record_existing = true,
            "--only" => {
                let list = args.next().ok_or("--only needs declarations")?;
                only = Some(list.split(',').map(|d| d.trim().to_string()).collect());
            }
            "--base" => base = args.next().ok_or("--base needs a revision")?,
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    if check {
        return check_crossings(&util::repo_root(), &base);
    }
    if let Some(callees) = unwrap {
        let callees: Vec<String> = callees.split(',').map(str::to_string).collect();
        let krate = krate.as_deref().unwrap_or("all");
        let n = crate::direct_calls_unwrap::run(&util::repo_root(), krate, &callees)?;
        println!(
            "direct-calls: the conversions around {n} argument(s) of {} dropped",
            callees.join(", ")
        );
        return Ok(());
    }
    if free_edges || off_critical {
        let added =
            crate::direct_calls_classify::add_free_edges(&util::repo_root(), true, off_critical)?;
        for (a, b, n) in &added {
            println!("direct-calls: {a} -> {b} ({n} references)");
        }
        println!(
            "direct-calls: {} dependencies added, the longest chain unchanged{}",
            added.len(),
            if off_critical {
                ""
            } else {
                " and no crate's own chain longer"
            }
        );
        return Ok(());
    }
    if let Some(group) = &merge {
        print!(
            "{}",
            crate::direct_calls_classify::merge_report(&util::repo_root(), group)?
        );
        return Ok(());
    }
    if let Some((from, mods)) = &move_from {
        let to = move_to
            .as_deref()
            .ok_or("--move needs --to CRATE[:DEP,DEP…]")?;
        let (to, new_deps) = match to.split_once(':') {
            Some((t, d)) => (t, d.split(',').map(str::to_string).collect::<Vec<_>>()),
            None => (to, Vec::new()),
        };
        print!(
            "{}",
            crate::direct_calls_classify::move_report(
                &util::repo_root(),
                from,
                mods,
                to,
                &new_deps
            )?
        );
        return Ok(());
    }
    if edges {
        print!(
            "{}",
            crate::direct_calls_classify::edges_report(&util::repo_root())
        );
        return Ok(());
    }
    if classify && list {
        print!(
            "{}",
            crate::direct_calls_classify::list(&util::repo_root(), krate.as_deref())
        );
        return Ok(());
    }
    if classify {
        print!(
            "{}",
            crate::direct_calls_classify::report(&util::repo_root(), krate.as_deref())
        );
        return Ok(());
    }
    if missing {
        for (k, v) in missing_deps(&util::repo_root(), krate.as_deref()) {
            let parts: Vec<String> = v
                .iter()
                .map(|(c, n, cycle)| format!("{c} {n}{}", if *cycle { " (cycle)" } else { "" }))
                .collect();
            println!("{k}: {}", parts.join(", "));
        }
        return Ok(());
    }
    if counts {
        let mut by: Vec<(String, usize)> = crossings(&util::repo_root()).into_iter().collect();
        by.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        for (k, n) in &by {
            println!("{n:>7} {k}");
        }
        println!("{:>7} total", by.iter().map(|(_, n)| n).sum::<usize>());
        return Ok(());
    }
    let krate = krate.ok_or(USAGE)?;
    let root = util::repo_root();
    if add_deps {
        let added = crate::direct_calls_classify::add_transitive_deps(&root, &krate, true)?;
        println!(
            "direct-calls: {} dependencies added to {krate} (its dependencies' already): {}",
            added.len(),
            added.join(", ")
        );
        return Ok(());
    }
    if tidy {
        let n = tidy_uses(&root, &krate, &BTreeSet::new(), &BTreeSet::new())?;
        println!("direct-calls: {n} unused lean-calls import(s) removed from {krate}");
        return Ok(());
    }
    let dir = root.join("crates").join(&krate);
    let cargo = std::fs::read_to_string(dir.join("Cargo.toml"))
        .map_err(|e| format!("{}: {e}", dir.join("Cargo.toml").display()))?;
    let deps = if own_only {
        BTreeMap::new()
    } else {
        workspace_deps(&cargo)
    };
    let mut ports = callable_ports(&krate, &all_targets(&root), &deps);
    // `--only`: just these declarations' calls (a fan-out that touches nothing else).
    if let Some(only) = &only {
        ports.retain(|d, _| only.contains(d));
    }
    // `--natives`: just the `@[extern]` declarations whose native fn the crate reaches.
    if natives_only {
        let natives = native_targets(&root);
        ports.retain(|d, _| natives.contains_key(d));
    }
    let calls = lean_calls_decls(&root);
    let mut files = vec![];
    util::walk(&dir.join("src"), &mut files);
    // Whether a port (its Rust path) takes generic parameters: by the functions of that name its
    // crate defines, each crate indexed once.
    let fn_index = std::cell::RefCell::new(BTreeMap::<String, BTreeMap<String, bool>>::new());
    let generic = |target: &str| -> bool {
        let first = target.split("::").next().unwrap_or_default();
        let name = target.rsplit("::").next().unwrap_or_default();
        let owner = if first == "crate" {
            krate.clone()
        } else {
            first.replace('_', "-")
        };
        let mut index = fn_index.borrow_mut();
        let fns = index
            .entry(owner.clone())
            .or_insert_with(|| generic_fns(&root.join("crates").join(&owner).join("src")));
        fns.get(name).copied().unwrap_or(false)
    };
    if record_existing {
        // The calls the crate's generated files (grammar-gen's, which read the record) already make
        // directly, by an earlier `--write` without `--record`: each port path they call, as
        // `callable_ports` writes it, recorded with its declaration. Hand-written files are left out:
        // a recorded declaration keeps its lean-calls item.
        let by_path: BTreeMap<&str, &str> = ports
            .iter()
            .map(|(d, p)| (p.as_str(), d.as_str()))
            .collect();
        let mut found = BTreeMap::new();
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "rs"))
            .filter(|f| !f.components().any(|c| c.as_os_str() == "gen"))
        {
            let text = std::fs::read_to_string(f).map_err(|e| e.to_string())?;
            if crate::gen_check::grammar_output(&text).is_none() {
                continue;
            }
            for path in called_paths(&text) {
                if let Some(d) = by_path.get(path) {
                    found.insert(d.to_string(), path.to_string());
                }
            }
        }
        let n = write_record(&root, &krate, found.into_iter())?;
        println!("direct-calls: {n} declaration(s) in crates/{krate}/{RECORD}");
        return Ok(());
    }
    // spec 016 FR59: the statics whose reader the crate's or a dependency's `lean_globals` has
    // (not for a targeted fan-out, `--only` or `--natives`).
    let statics: BTreeMap<String, String> = if only.is_some() || natives_only {
        BTreeMap::new()
    } else {
        let storage = crate::globals_gen::storage(&root, None);
        crate::direct_calls_classify::lean_calls_statics(&root)
            .into_iter()
            .filter_map(|(path, (_, sym))| {
                let (owner, _) = storage.get(&sym)?;
                let base = if *owner == krate {
                    "crate".to_string()
                } else {
                    deps.get(owner)?.clone()
                };
                Some((path, base))
            })
            .collect()
    };
    let none = BTreeMap::new();
    let mut all = vec![];
    for f in files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "rs"))
        .filter(|f| !f.components().any(|c| c.as_os_str() == "gen"))
    {
        let text = std::fs::read_to_string(f).map_err(|e| e.to_string())?;
        // A grammar-gen output's statics come from its generator (it names the readers itself).
        let st = if crate::gen_check::grammar_output(&text).is_some() {
            &none
        } else {
            &statics
        };
        all.extend(rewrites_with(f, &text, &calls, &ports, st, &generic));
    }
    if !write {
        for r in &all {
            println!(
                "{}:{}: {} -> {}",
                r.file.strip_prefix(&root).unwrap_or(&r.file).display(),
                r.line,
                r.from,
                r.to
            );
        }
        println!(
            "direct-calls: {} call(s) through lean-calls of declarations {krate} or its dependencies port",
            all.len()
        );
        return Ok(());
    }
    // Each rewritten file as it was, put back whole if the run gives up: a crate is never left
    // with rewrites the compiler rejects (a rerun would take them for the crate's own lines).
    let originals: Vec<(PathBuf, String)> = all
        .iter()
        .map(|r| r.file.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|f| {
            let text = std::fs::read_to_string(&f).map_err(|e| e.to_string())?;
            Ok((f, text))
        })
        .collect::<Result<_, String>>()?;
    let restore = || -> Result<(), String> {
        for (f, text) in &originals {
            std::fs::write(f, text).map_err(|e| e.to_string())?;
        }
        Ok(())
    };
    // The imports already unused stay (another Lean version's code can use them).
    let unused_before = unused_import_texts(&root, &krate)?;
    for r in &all {
        apply(r, false)?;
    }
    let mut kept: Vec<Rewrite> = all.clone();
    // The files put back as they were after an error no kept rewrite of theirs explains.
    let mut given_up: BTreeSet<PathBuf> = BTreeSet::new();
    let mut wrapped = 0usize;
    let mut simplified: Vec<(PathBuf, String, String)> = vec![];
    let enums = repr_enums(&root);
    // Whether a span holds a rewritten call (its value is the call's result).
    let covers = |kept: &[Rewrite], f: &Path, s: usize, e: usize| {
        let Ok(text) = std::fs::read_to_string(f) else {
            return false;
        };
        text.get(s..e)
            .is_some_and(|t| kept.iter().any(|r| r.file == f && t.contains(&r.to)))
    };
    // A variable (or a borrow of one) whose nearest single-line `let` above takes a rewritten call's
    // value: that initializer's span, where a view mismatch at the variable's use is converted.
    let binding = |kept: &[Rewrite], f: &Path, s: usize, e: usize| -> Option<(usize, usize)> {
        let text = std::fs::read_to_string(f).ok()?;
        let name = text.get(s..e)?.trim_start_matches('&');
        if name.is_empty()
            || !name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '#')
        {
            return None;
        }
        let lets = [format!("let {name} = "), format!("let mut {name} = ")];
        let mut end = text[..s].rfind('\n')?;
        for _ in 0..80 {
            let start = text[..end].rfind('\n').map_or(0, |i| i + 1);
            let line = &text[start..end];
            let t = line.trim_start();
            if let Some((pre, rest)) = lets
                .iter()
                .find_map(|p| t.strip_prefix(p.as_str()).map(|r| (p, r)))
            {
                let init = rest.trim_end().strip_suffix(';')?;
                if !kept.iter().any(|r| r.file == f && init.contains(&r.to)) {
                    return None;
                }
                let from = start + (line.len() - t.len()) + pre.len();
                return Some((from, from + init.len()));
            }
            if start == 0 {
                return None;
            }
            end = start - 1;
        }
        None
    };
    // Whether a span lies in the argument list of a rewritten call.
    let inside = |kept: &[Rewrite], f: &Path, s: usize, e: usize| {
        let Ok(text) = std::fs::read_to_string(f) else {
            return false;
        };
        kept.iter().filter(|r| r.file == f).any(|r| {
            call_extent(&text, r.line, &r.to).is_some_and(|(open, close)| open < s && e <= close)
        })
    };
    loop {
        let errs = errors(&root, &krate)?;
        if errs.is_empty() {
            break;
        }
        // First the arguments to convert, inside rewritten calls.
        let mut edits: BTreeMap<PathBuf, Vec<(usize, usize, Wrap)>> = BTreeMap::new();
        for spans in &errs {
            let Some(p) = spans.iter().find(|s| s.primary) else {
                continue;
            };
            // "arguments to this function are incorrect" labels each wrong argument on a span of
            // its own (or names it in a child note, `expected `A`, found `B``), the primary one
            // (the callee) unlabeled: those are the candidates then, each with its mismatch.
            let candidates: Vec<Span> = if p.label.is_empty() {
                spans
                    .iter()
                    .filter(|s| s.file == p.file && !std::ptr::eq(*s, p))
                    .filter_map(|s| {
                        let label = if !s.primary && !s.label.is_empty() {
                            s.label.clone()
                        } else if s.label.is_empty() && s.message.starts_with("expected `") {
                            s.message.clone()
                        } else {
                            return None;
                        };
                        Some(Span { label, ..s.clone() })
                    })
                    .collect()
            } else {
                vec![p.clone()]
            };
            for p in candidates {
                let p = &p;
                let w = if let Some(w) = repr_wrapper(&p.label, &enums)
                    && inside(&kept, &p.file, p.byte_start, p.byte_end)
                {
                    Wrap::FromRepr(w)
                } else if repr_index(&p.label, &enums)
                    && covers(&kept, &p.file, p.byte_start, p.byte_end)
                {
                    Wrap::AsU8
                } else if let Some(borrowed) = retype_of(&p.label)
                    && (inside(&kept, &p.file, p.byte_start, p.byte_end)
                        || covers(&kept, &p.file, p.byte_start, p.byte_end))
                {
                    // An argument of a rewritten call, or a rewritten call's own result.
                    Wrap::Retype { borrowed }
                } else if retype_result_of(&p.label)
                    && (inside(&kept, &p.file, p.byte_start, p.byte_end)
                        || covers(&kept, &p.file, p.byte_start, p.byte_end))
                {
                    Wrap::RetypeResult
                } else if let Some(borrow) = borrow_of(&p.label)
                    && inside(&kept, &p.file, p.byte_start, p.byte_end)
                {
                    // An argument of a rewritten call the port borrows or takes owned.
                    if borrow { Wrap::Borrow } else { Wrap::Own }
                } else if compared_index(&p.label, &enums)
                    && let Ok(text) = std::fs::read_to_string(&p.file)
                    && let Some((s, e)) = compared_call(
                        &text,
                        p.byte_start,
                        &kept
                            .iter()
                            .filter(|r| r.file == p.file)
                            .filter_map(|r| {
                                let (open, close) = call_extent(&text, r.line, &r.to)?;
                                text[..open]
                                    .ends_with(r.to.as_str())
                                    .then(|| (open - r.to.len(), close + 1))
                            })
                            .collect::<Vec<_>>(),
                    )
                {
                    // A rewritten call returning the enum, compared with an index: `(… as u8)`.
                    edits
                        .entry(p.file.clone())
                        .or_default()
                        .push((s, e, Wrap::AsU8));
                    continue;
                } else if retype_of(&p.label).is_some()
                    && let Some((s, e)) = binding(&kept, &p.file, p.byte_start, p.byte_end)
                {
                    // A variable holding a rewritten call's value: its initializer is converted.
                    edits.entry(p.file.clone()).or_default().push((
                        s,
                        e,
                        Wrap::Retype { borrowed: false },
                    ));
                    continue;
                } else {
                    continue;
                };
                edits
                    .entry(p.file.clone())
                    .or_default()
                    .push((p.byte_start, p.byte_end, w));
            }
        }
        if !edits.is_empty() {
            let mut changed = 0;
            for (f, es) in edits {
                let (n, simp) = wrap(&f, es)?;
                changed += n;
                for (new, orig) in simp {
                    simplified.push((f.clone(), new, orig));
                }
            }
            wrapped += changed;
            // Nothing applied (each one already converted): the reverts below decide.
            if changed > 0 {
                continue;
            }
        }
        // A port the name index took for generic (another function of its name is) keeps the
        // call's turbofish: rustc's "expected 0 generic arguments" at that rewritten call drops
        // it, and the check runs again.
        let mut dropped = false;
        for spans in &errs {
            let Some(p) = spans.iter().find(|s| s.primary) else {
                continue;
            };
            for r in kept
                .iter_mut()
                .filter(|r| r.file == p.file && r.line == p.line)
            {
                let Some(plain) = without_turbofish(r, &p.label) else {
                    continue;
                };
                apply(&plain, false)?;
                r.to = plain.to;
                dropped = true;
            }
        }
        if dropped {
            continue;
        }
        // Then the rewrites the remaining errors point at (any of their spans).
        let lines: BTreeSet<(PathBuf, usize)> = errs
            .iter()
            .flatten()
            .map(|s| (s.file.clone(), s.line))
            .collect();
        let (bad, good): (Vec<Rewrite>, Vec<Rewrite>) = kept
            .into_iter()
            .partition(|r| lines.contains(&(r.file.clone(), r.line)));
        kept = good;
        // An error no rewritten line carries (a type inferred from a rewritten call, reported at
        // the enclosing `?` or closure) reverts the rewrites within three lines of its spans.
        let (bad, good): (Vec<Rewrite>, Vec<Rewrite>) = if bad.is_empty() {
            kept.into_iter().partition(|r| {
                lines
                    .iter()
                    .any(|(f, l)| *f == r.file && r.line.abs_diff(*l) <= 3)
            })
        } else {
            (bad, kept)
        };
        kept = good;
        // Last: a type a rewritten call changed reaches a use further down its function, or a
        // closure's or a binding's declared type above it; each error still unattributed
        // reverts the nearest rewrite in its file, above or below.
        let (bad, good): (Vec<Rewrite>, Vec<Rewrite>) = if bad.is_empty() {
            let nearest: BTreeSet<(PathBuf, usize)> = lines
                .iter()
                .filter_map(|(f, l)| {
                    kept.iter()
                        .filter(|r| r.file == *f)
                        .min_by_key(|r| r.line.abs_diff(*l))
                        .map(|r| (f.clone(), r.line))
                })
                .collect();
            kept.into_iter()
                .partition(|r| nearest.contains(&(r.file.clone(), r.line)))
        } else {
            (bad, kept)
        };
        kept = good;
        if bad.is_empty() {
            // Errors only in rewritten files with no rewrite left (a conversion its reverted call
            // left behind): those files come back as they were, once each, and the check reruns.
            let files: BTreeSet<PathBuf> = lines
                .iter()
                .map(|(f, _)| f.clone())
                .filter(|f| !given_up.contains(f) && originals.iter().any(|(o, _)| o == f))
                .collect();
            if !files.is_empty() {
                for (f, text) in originals.iter().filter(|(f, _)| files.contains(f)) {
                    std::fs::write(f, text).map_err(|e| e.to_string())?;
                }
                kept.retain(|r| !files.contains(&r.file));
                given_up.extend(files);
                continue;
            }
            restore()?;
            return Err(format!(
                "cargo check -p {krate} still fails at lines no rewrite touched: {lines:?} (every rewritten file is put back as it was)"
            ));
        }
        for r in &bad {
            if explain {
                // The error that reverts it: one with a span on its line, else the nearest.
                let why = errs
                    .iter()
                    .filter_map(|spans| {
                        let near = spans
                            .iter()
                            .filter(|s| s.file == r.file)
                            .map(|s| s.line.abs_diff(r.line))
                            .min()?;
                        let label = spans
                            .iter()
                            .find(|s| s.primary)
                            .map(|s| {
                                if s.label.is_empty() {
                                    s.message.clone()
                                } else {
                                    s.label.clone()
                                }
                            })
                            .unwrap_or_default();
                        Some((near, label))
                    })
                    .min_by_key(|(near, _)| *near)
                    .map(|(_, l)| l)
                    .unwrap_or_default();
                println!(
                    "reverted {}:{}: {} -> {}: {why}",
                    r.file.strip_prefix(&root).unwrap_or(&r.file).display(),
                    r.line,
                    r.from,
                    r.to
                );
            }
            unwrap_in(r, &enums, &simplified)?;
            apply(r, true)?;
        }
    }
    // The `use` statements whose every name went with the calls it served; checked like the
    // rewrites, and all put back if the crate no longer builds without them.
    let mut dropped = 0;
    let mut before: Vec<(PathBuf, String)> = vec![];
    let touched: BTreeSet<PathBuf> = kept.iter().map(|r| r.file.clone()).collect();
    for f in &touched {
        let text = std::fs::read_to_string(f).map_err(|e| e.to_string())?;
        let (out, n) = without_unused_uses(&text);
        if n > 0 {
            std::fs::write(f, out).map_err(|e| e.to_string())?;
            before.push((f.clone(), text));
            dropped += n;
        }
    }
    if dropped > 0 && !errors(&root, &krate)?.is_empty() {
        for (f, text) in &before {
            std::fs::write(f, text).map_err(|e| e.to_string())?;
        }
        println!(
            "direct-calls: dropping {dropped} unused lean-calls `use` statement(s) broke the build: kept them"
        );
        dropped = 0;
    }
    if dropped > 0 {
        println!("direct-calls: {dropped} lean-calls `use` statement(s) no longer used, removed");
    }
    let tidied = tidy_uses(&root, &krate, &touched, &unused_before)?;
    if tidied > 0 {
        println!("direct-calls: {tidied} unused lean-calls import(s) removed from groups");
    }
    // The rewritten paths have other lengths: rustfmt lays the calls out again.
    let fmt = std::process::Command::new("cargo")
        .args(["fmt", "-p", &krate])
        .current_dir(&root)
        .status()
        .map_err(|e| e.to_string())?;
    if !fmt.success() {
        return Err(format!("cargo fmt -p {krate} failed"));
    }
    // A rewrite inside a grammar-gen output is recorded even without --record: the generator reads
    // the record, and gen-check would otherwise regenerate the call through lean-calls again.
    let generated: Vec<&Rewrite> = kept
        .iter()
        .filter(|r| {
            std::fs::read_to_string(&r.file)
                .is_ok_and(|t| crate::gen_check::grammar_output(&t).is_some())
        })
        .collect();
    if record || !generated.is_empty() {
        let entries: Vec<(String, String)> = if record {
            kept.iter()
                .map(|r| (r.decl.clone(), r.to.clone()))
                .collect()
        } else {
            generated
                .iter()
                .map(|r| (r.decl.clone(), r.to.clone()))
                .collect()
        };
        let n = write_record(&root, &krate, entries.into_iter())?;
        println!("direct-calls: {n} declaration(s) in crates/{krate}/{RECORD}");
    }
    println!(
        "direct-calls: {} of {} call(s) rewritten, {wrapped} argument(s) converted with from_repr (the rest kept their lean-calls path: their Rust function's signature differs)",
        kept.len(),
        all.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 016 FR54: a lean-calls call's turbofish (its result view) goes with the rewrite when
    /// the port is not generic, and a mismatch between two views of one Lean object is converted
    /// in place (`Value::from_obj(Value::into_obj(..))`, or `cast_ref(as_obj(..))` for a borrow),
    /// what batch 3 left as "expected 0 generic arguments" and "expected `Lean<X<Obj>>`, found
    /// `Lean<X<Lean<T>>>`" (254 of 462 reverts in six crates).
    /// spec 016 FR54: a turbofish kept for a port that is not generic (the name index saw a
    /// generic function of the same name) goes when rustc says "expected 0 generic arguments".
    #[test]
    fn a_turbofish_the_port_rejects_goes() {
        let r = Rewrite {
            file: PathBuf::from("a.rs"),
            line: 3,
            from: "lean_calls::lean::compiler::lcnf::compiler_m::run::<Decl>".into(),
            to: "crate::lcnf::compiler_m_ports::m_entries::compiler_m_run::<Decl>".into(),
            decl: "Lean.Compiler.LCNF.CompilerM.run".into(),
        };
        let e = without_turbofish(&r, "expected 0 generic arguments").expect("dropped");
        assert_eq!(e.from, r.to);
        assert_eq!(
            e.to,
            "crate::lcnf::compiler_m_ports::m_entries::compiler_m_run"
        );
        assert!(without_turbofish(&r, "expected `u8`, found `Phase`").is_none());
        let plain = Rewrite {
            to: e.to.clone(),
            ..r.clone()
        };
        assert!(without_turbofish(&plain, "expected 0 generic arguments").is_none());
    }

    /// spec 016 FR54: a call under a module named by a raw identifier (`r#match`, `r#do`) is
    /// rewritten (its key has no `r#`, as the lean-calls file path), and a calls-aux.txt item's doc
    /// line names its declaration; a MacroM wrapper's does not.
    /// spec 016 FR54: the symbol each port's glue defines its entry under, for the `@[extern]`
    /// declarations a port implements through `@[export]`.
    #[test]
    fn exported_symbols_name_their_ports() {
        let text = "lean_obj::export! {\n    port \"Lean.Meta.inferTypeImp\" = crate::infer_type::exports::infer_type_imp {\n        fn lean_infer_type(x0: lean_types::lean::expr::Expr, x1: void) -> eio lean_obj::Obj;\n        boxed lean_infer_type___boxed;\n    }\n    port \"Lean.Meta.f\" = crate::f {\n        fn l_Lean_Meta_f(x0: lean_obj::Obj) -> lean_obj::Obj;\n    }\n}\n";
        assert_eq!(
            symbols_of(
                "    /// `Lean.Meta.inferType`\n    #[slot]\n    pub fn infer_type(m: &mut M<'_>, a0: Expr) -> R = \"lean_infer_type\"(a0, m..4 owned(0, 1, 2, 3));\n"
            ),
            [(
                "Lean.Meta.inferType".to_string(),
                "lean_infer_type".to_string()
            )]
        );
        assert_eq!(
            exported_symbols_of(text),
            [
                (
                    "lean_infer_type".to_string(),
                    "Lean.Meta.inferTypeImp".to_string()
                ),
                ("l_Lean_Meta_f".to_string(), "Lean.Meta.f".to_string())
            ]
        );
    }

    /// spec 016 FR59: a lean-calls static read, written out or through a `use`d name, is rewritten
    /// to its crate's `lean_globals` reader whatever follows it, a raw identifier kept.
    /// spec 016 FR54: an import already unused before a run (used by another Lean version's code)
    /// is not removed by it; one its rewrites left unused is.
    #[test]
    fn imports_unused_before_the_run_stay() {
        let text = "use lean_types::compat::{CompatWriteLog, write_log_decl, write_log_missing};\nuse x::Obj;\n";
        let file = Path::new("crates/a/src/b.rs");
        let at = text.find(", write_log_missing").unwrap();
        let end = at + ", write_log_missing".len();
        let before: BTreeSet<(PathBuf, String)> =
            [(file.to_path_buf(), ", write_log_missing".to_string())].into();
        assert!(was_unused(text, at, end, file, &before));
        let obj = text.find("use x::Obj;\n").unwrap();
        assert!(!was_unused(
            text,
            obj,
            obj + "use x::Obj;\n".len(),
            file,
            &before
        ));
    }

    /// spec 016 FR54: a mismatch between two `Result`s of object views (or equal types) is converted;
    /// one with any other type is not.
    #[test]
    fn results_of_other_views_are_converted() {
        assert!(retype_result_of(
            "expected `Result<Lean<Expr>, Lean<Exception>>`, found `Result<Obj, Lean<Exception>>`"
        ));
        assert!(retype_result_of(
            "expected `Result<Lean<Option<Lean<Name>>>, Lean<Exception>>`, found `Result<Obj, Obj>`"
        ));
        assert!(!retype_result_of(
            "expected `Result<Obj, Obj>`, found `Result<(), Obj>`"
        ));
        assert!(!retype_result_of(
            "expected `Result<Obj, Lean<E>>`, found `Result<Obj, Lean<E>>`"
        ));
        assert_eq!(retype_of("expected `Lean<Expr>`, found `Obj`"), Some(false));
        assert_eq!(retype_of("expected `Obj`, found `LString`"), Some(false));
        assert_eq!(retype_of("expected `&Nat`, found `&Obj`"), Some(true));
        assert_eq!(retype_of("expected `u8`, found `Obj`"), None);
    }

    /// spec 016 FR54: a port with the port check's notes (`(unchecked)`, `(value-only)`) or a
    /// `(via M)` note is as callable as any.
    /// spec 016 FR54: a port line naming another crate's function by an absolute path
    /// (`::slean_lean::pp::formatter::f`) is that crate's port, called as `slean_lean::pp::formatter::f`.
    #[test]
    fn absolute_port_paths_name_their_crate() {
        let root = std::env::temp_dir().join(format!("slean-dc-abs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        crate::lean_export::attributed_crate_for_test(
            &root.join("crates/slean-lean"),
            "pub mod pp {\n    pub mod formatter {\n        #[lean_obj::lean_export(\"Lean.ppDedent.formatter\")]\n        pub fn pp_dedent_formatter() -> Obj { todo!() }\n    }\n}\n",
        );
        crate::lean_export::attributed_crate_for_test(
            &root.join("crates/slean-lake"),
            "lean_obj::lean_ports! {\n    export \"Lean.ppDedent.formatter\" = ::slean_lean::pp::formatter::pp_dedent_formatter;\n}\npub mod a {\n    #[lean_obj::lean_export(\"Lake.x\")]\n    pub fn x() -> Obj { todo!() }\n}\n",
        );
        let all = all_port_paths(&root);
        assert_eq!(
            all.get("Lean.ppDedent.formatter"),
            Some(&(
                "slean-lean".to_string(),
                "pp::formatter::pp_dedent_formatter".to_string()
            ))
        );
        assert_eq!(
            all.get("Lake.x"),
            Some(&("slean-lake".to_string(), "a::x".to_string()))
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 016 FR71: an import in lean-types' `externs` is a port of lean-types at its module path
    /// (a keyword module raw); a ports.txt port of the same declaration wins (positive control).
    #[test]
    fn externs_are_lean_types_ports() {
        let root = std::env::temp_dir().join(format!("slean-dc-ext-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ext = root.join("crates/lean-types/src/externs/lean/meta/match");
        std::fs::create_dir_all(&ext).unwrap();
        std::fs::write(
            ext.join("match_eqs.rs"),
            "lean_obj::import! {\n    /// `Lean.Meta.Match.getEquationsForImpl`\n    pub fn get_equations_for_impl(n0: Name) -> Name = \"lean_get_match_equations_for\";\n    /// `panicCore`\n    pub fn panic_core(msg0: LString) -> Obj = \"lean_panic_fn\";\n}\n",
        )
        .unwrap();
        crate::lean_export::attributed_crate_for_test(
            &root.join("crates/slean-init"),
            "pub mod core_data {\n    #[lean_obj::lean_export(\"panicCore\")]\n    pub fn panic_core() -> Obj { todo!() }\n}\n",
        );
        let all = all_port_paths(&root);
        assert_eq!(
            all.get("Lean.Meta.Match.getEquationsForImpl"),
            Some(&(
                "lean-types".to_string(),
                "externs::lean::meta::r#match::match_eqs::get_equations_for_impl".to_string()
            ))
        );
        assert_eq!(
            all.get("panicCore"),
            Some(&(
                "slean-init".to_string(),
                "core_data::panic_core".to_string()
            ))
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 016 FR54: an argument a rewritten call wants borrowed is borrowed, one it wants owned is
    /// cloned (positive control: a mismatch in the type itself is neither).
    /// spec 016 FR54: a call site generic over its values (`T: Value`) reaches a port taking `Obj`
    /// through a retype, both ways (positive control: a non-generic name is not a view).
    #[test]
    fn generic_parameters_retype_to_obj() {
        assert_eq!(
            retype_of("expected `Obj`, found type parameter `T`"),
            Some(false)
        );
        assert_eq!(
            retype_of("expected type parameter `T`, found `Obj`"),
            Some(false)
        );
        assert_eq!(
            retype_of("expected `&Lean<Inhabited<Obj>>`, found `&Lean<Inhabited<T>>`"),
            Some(true)
        );
        assert_eq!(
            retype_of("expected `Obj`, found type parameter `Foo`"),
            None
        );
    }

    #[test]
    fn borrow_mismatches_are_converted() {
        assert_eq!(
            borrow_of("expected `&Lean<Expr>`, found `Lean<Expr>`"),
            Some(true)
        );
        assert_eq!(
            borrow_of("expected `Lean<Name>`, found `&Lean<Name>`"),
            Some(false)
        );
        assert_eq!(
            borrow_of("expected `&Lean<Expr>`, found `Lean<Name>`"),
            None
        );
        assert_eq!(borrow_of("expected `u32`, found `char`"), None);
        assert!(is_simple_expr("stx.get_arg(&i).clone()"));
        assert!(is_simple_expr("crate::a::f::<T>(x, y)"));
        assert!(!is_simple_expr("a + b"));
        assert!(!is_simple_expr("x as u8"));
    }

    #[test]
    fn ports_with_notes_are_callable() {
        let ports = port_paths(
            "Lean.A.f = a::f (value-only)\nLean.A.g = a::g (unchecked)\nLean.A.h = a::h (via M)\n",
        );
        assert_eq!(ports.get("Lean.A.f").map(String::as_str), Some("a::f"));
        assert_eq!(ports.get("Lean.A.g").map(String::as_str), Some("a::g"));
        assert_eq!(ports.get("Lean.A.h").map(String::as_str), Some("a::h"));
    }

    #[test]
    fn statics_read_their_crates_reader() {
        let statics: BTreeMap<String, String> = [
            (
                "lean::parser::types::MAX_PREC".to_string(),
                "slean_lean".to_string(),
            ),
            ("lean::meta::match::EXT".to_string(), "crate".to_string()),
        ]
        .into();
        let src = "use lean_calls::lean::parser::types::MAX_PREC;\nlet a = lean_calls::lean::parser::types::MAX_PREC.get().clone();\nlet b = MAX_PREC.get();\nlet c = lean_calls::lean::meta::r#match::EXT.get();\n";
        let none = BTreeMap::new();
        let rs = rewrites_with(Path::new("a.rs"), src, &none, &none, &statics, &|_| false);
        assert_eq!(rs.len(), 3, "{rs:?}");
        assert_eq!(
            rs[0].to,
            "slean_lean::lean_globals::lean::parser::types::MAX_PREC"
        );
        assert_eq!(
            (rs[1].from.as_str(), rs[1].to.as_str()),
            (
                "MAX_PREC",
                "slean_lean::lean_globals::lean::parser::types::MAX_PREC"
            )
        );
        assert_eq!(rs[2].to, "crate::lean_globals::lean::meta::r#match::EXT");
    }

    #[test]
    fn raw_identifier_paths_and_calls_aux_docs() {
        assert_eq!(
            path_text("lean::meta::r#match::f::<T>(x)"),
            "lean::meta::r#match::f"
        );
        assert_eq!(path_text("MAX_PREC.get()"), "MAX_PREC");
        assert_eq!(path_text("::f"), "");
        let calls: BTreeMap<String, String> = [(
            "lean::meta::match::basic::get".to_string(),
            "Lean.Meta.Match.get".to_string(),
        )]
        .into();
        let ports: BTreeMap<String, String> = [(
            "Lean.Meta.Match.get".to_string(),
            "crate::m::get".to_string(),
        )]
        .into();
        let src = "use lean_calls::lean::meta::r#match as lm;\nlet a = lean_calls::lean::meta::r#match::basic::get(x);\nlet b = lm::basic::get(y);\n";
        let rs = rewrites_of(Path::new("a.rs"), src, &calls, &ports, &|_| false);
        assert_eq!(rs.len(), 2, "{rs:?}");
        assert_eq!(rs[0].from, "lean_calls::lean::meta::r#match::basic::get");
        assert_eq!(rs[1].from, "lm::basic::get");
        assert_eq!(
            doc_decl("/// `Lean.throwError._at_.f.spec_0` (calls-aux.txt, checked)"),
            Some("Lean.throwError._at_.f.spec_0")
        );
        assert_eq!(doc_decl("/// `Lean.Macro.f`"), Some("Lean.Macro.f"));
        assert_eq!(
            doc_decl("/// `Lean.Macro.f` over a `MacroM` handle: its context"),
            None
        );
    }

    #[test]
    fn turbofishes_and_object_views_are_converted() {
        assert_eq!(turbofish("::<Lean<Expr>>(m, e)"), "::<Lean<Expr>>");
        assert_eq!(
            turbofish("::<fn(Obj) -> Obj, Obj>(f)"),
            "::<fn(Obj) -> Obj, Obj>"
        );
        assert_eq!(turbofish("(m, e)"), "");
        let calls: BTreeMap<String, String> = [(
            "lean::environment::get_state".to_string(),
            "Lean.getState".to_string(),
        )]
        .into();
        let ports: BTreeMap<String, String> = [(
            "Lean.getState".to_string(),
            "slean_lean::env::environment::persistent_get_state".to_string(),
        )]
        .into();
        let src = "let s = lean_calls::lean::environment::get_state::<Obj>(ext, env);\n";
        let plain = rewrites_of(Path::new("a.rs"), src, &calls, &ports, &|_| false);
        assert_eq!(
            plain[0].from,
            "lean_calls::lean::environment::get_state::<Obj>"
        );
        assert_eq!(
            plain[0].to,
            "slean_lean::env::environment::persistent_get_state"
        );
        let generic = rewrites_of(Path::new("a.rs"), src, &calls, &ports, &|_| true);
        assert_eq!(
            generic[0].to,
            "slean_lean::env::environment::persistent_get_state::<Obj>"
        );
        assert_eq!(
            retype_of(
                "expected `Lean<SolverExtension<Obj>>`, found `Lean<SolverExtension<Lean<State>>>`"
            ),
            Some(false)
        );
        assert_eq!(retype_of("expected `Obj`, found `Lean<Expr>`"), Some(false));
        assert_eq!(
            retype_of(
                "expected `&Lean<PersistentArray<Obj>>`, found `&Lean<PersistentArray<Lean<InfoTree>>>`"
            ),
            Some(true)
        );
        assert_eq!(retype_of("expected `u8`, found `MessageKind`"), None);
        assert_eq!(
            retype_of("expected `Result<Obj, Obj>`, found `Result<(), Obj>`"),
            None
        );
        assert_eq!(retype_of("expected `Obj`, found `&Lean<Expr>`"), None);
    }

    /// spec 016 FR55: a name a `use` binds to a counted lean-calls path counts at each use, as
    /// the path written out does, and the `use` itself does not count, so that aliasing a path or
    /// writing an alias out moves no crate's count (slean-meta had about 600 calls behind `lc::`,
    /// `lcl::`, `cm::` that the ratchet did not see).
    #[test]
    fn aliased_crossings_count_as_written_out() {
        let aliased = "use lean_calls::lean::meta::basic as cm;\nuse lean_calls::lean::meta::{\n    self as lcm,\n    whnf::{whnf, whnf_r as wr},\n};\nuse lean_calls::init::prelude as ip;\nuse lean_calls::lean::expr;\n\nfn f() {\n    let a = cm::get_lctx(m)?;\n    let b = lcm::infer_type::infer(m, e)?;\n    let c = whnf(m, e)? + wr(m, e)?;\n    let d = ip::hash(s);\n    let e = expr::app(f, x) + x.cm + calc::f() + other::cm::g();\n    let expr = e.clone();\n    g(expr, &expr);\n}\n";
        let written = "fn f() {\n    let a = lean_calls::lean::meta::basic::get_lctx(m)?;\n    let b = lean_calls::lean::meta::infer_type::infer(m, e)?;\n    let c = lean_calls::lean::meta::whnf::whnf(m, e)? + lean_calls::lean::meta::whnf::whnf_r(m, e)?;\n    let d = lean_calls::init::prelude::hash(s);\n    let e = lean_calls::lean::expr::app(f, x) + x.cm + calc::f() + other::cm::g();\n}\n";
        assert_eq!(crossings_in(written), 6);
        assert_eq!(crossings_in(aliased), 6, "the aliased form counts the same");
        let uses = lc_uses(aliased);
        let names: Vec<(&str, &str)> = uses
            .iter()
            .flat_map(|u| u.names.iter().map(|(n, p)| (n.as_str(), p.as_str())))
            .collect();
        assert_eq!(
            names,
            [
                ("cm", "lean_calls::lean::meta::basic"),
                ("lcm", "lean_calls::lean::meta"),
                ("whnf", "lean_calls::lean::meta::whnf::whnf"),
                ("wr", "lean_calls::lean::meta::whnf::whnf_r"),
                ("ip", "lean_calls::init::prelude"),
                ("expr", "lean_calls::lean::expr"),
            ]
        );
    }

    /// spec 016 FR54: a call through a `use`d name is rewritten to the port, as the written-out
    /// path is, and a `use` whose names are no longer used afterwards goes.
    #[test]
    fn calls_through_used_names_are_rewritten() {
        let calls: BTreeMap<String, String> = [
            ("lean::meta::basic::get_lctx", "Lean.Meta.getLCtx"),
            ("lean::meta::whnf::whnf", "Lean.Meta.whnf"),
        ]
        .into_iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
        let ports: BTreeMap<String, String> = [
            ("Lean.Meta.getLCtx", "slean_lean::meta::basic::get_lctx"),
            ("Lean.Meta.whnf", "slean_lean::meta::whnf::whnf"),
        ]
        .into_iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
        let src = "use lean_calls::lean::meta::basic as cm;\nuse lean_calls::lean::meta::whnf::whnf;\nfn f() {\n    let a = cm::get_lctx(m)?;\n    let c = whnf(m, e)?;\n    let k = calc::get_lctx(m);\n}\n";
        let rs = rewrites_of(Path::new("a.rs"), src, &calls, &ports, &|_| false);
        let got: Vec<(usize, &str, &str)> = rs
            .iter()
            .map(|r| (r.line, r.from.as_str(), r.to.as_str()))
            .collect();
        assert_eq!(
            got,
            [
                (4, "cm::get_lctx", "slean_lean::meta::basic::get_lctx"),
                (5, "whnf", "slean_lean::meta::whnf::whnf"),
            ]
        );
        let after = "use lean_calls::lean::meta::basic as cm;\nuse lean_calls::lean::meta::whnf::whnf;\nfn f() {\n    let a = slean_lean::meta::basic::get_lctx(m)?;\n    let c = slean_lean::meta::whnf::whnf(m, e)?;\n    let k = cm::other(m);\n}\n";
        let (out, n) = without_unused_uses(after);
        assert_eq!(n, 1, "{out}");
        assert!(
            out.starts_with("use lean_calls::lean::meta::basic as cm;\nfn f()"),
            "{out}"
        );
        // A re-export (grind's `mod emt { pub use ..::{f}; }`, called as `emt::f`) stays.
        let reexport = "mod emt {\n    pub use lean_calls::lean::meta::e::{f, g};\n}\nfn h() {\n    emt::f(m);\n}\n";
        assert_eq!(without_unused_uses(reexport), (reexport.to_string(), 0));
        assert!(lc_uses(reexport)[0].public);
        let crate_reexport = "pub(crate) use lean_calls::lean::syntax as syntax_calls;\n";
        assert_eq!(without_unused_uses(crate_reexport).1, 0);
        // A function passed by name (grind's `transform_target_with(m, g, sym_unfold_reducible)`)
        // is still used.
        let by_name = "use lean_calls::lean::meta::sym::sym_m::unfold_reducible as sym_unfold;\nfn h() {\n    t(m, g, sym_unfold)\n}\n";
        assert_eq!(without_unused_uses(by_name).1, 0);
        // A function-local `use` reaches its own block only: slean-compiler's float_let_in has
        // `use ..::float_let_in::beq;` in one function and its own `fn beq` helper elsewhere.
        let scoped = "fn a() {\n    use lean_calls::lean::meta::whnf::whnf;\n    whnf(m, e);\n}\nfn whnf(m: u8, e: u8) {}\nfn b() {\n    whnf(m, e);\n}\n";
        assert_eq!(crossings_in(scoped), 1);
        let rs = rewrites_of(Path::new("a.rs"), scoped, &calls, &ports, &|_| false);
        let got: Vec<usize> = rs.iter().map(|r| r.line).collect();
        assert_eq!(got, [3], "only the call in the use's block");
    }

    /// spec 016 FR54: `--record-existing` finds the paths a file calls: each `a::b` token before
    /// `(` or a turbofish; a single name, a `use` path and a type are not calls.
    #[test]
    fn called_paths_are_found() {
        let src = "use g::h;\nlet x = a::b::c(1);\nlet y = d::e::<T>(2);\nlet z = f(3);\nlet t: m::N = n::k;\n";
        assert_eq!(called_paths(src), vec!["a::b::c", "d::e"]);
    }

    /// spec 016 FR56: `--missing-deps` counts a crate's calls whose declaration a crate it does not
    /// depend on ports, by that crate, and marks a crate that depends on it (a cycle); calls into
    /// its dependencies are not counted.
    #[test]
    fn calls_into_crates_not_depended_on_are_counted() {
        let calls: BTreeMap<String, String> = decls_of(
            "lean::a",
            "lean_obj::import! {\n    /// `Lean.A.f`\n    pub fn f(x: X) -> R = \"l_Lean_A_f\";\n    /// `Lean.A.g`\n    pub fn g(x: X) -> R = \"l_Lean_A_g\";\n    /// `Lean.A.h`\n    pub fn h(x: X) -> R = \"l_Lean_A_h\";\n}\n",
        )
        .into_iter()
        .collect();
        let all: BTreeMap<String, (String, String)> = [
            ("Lean.A.f", "other", "a::f"),
            ("Lean.A.g", "up", "a::g"),
            ("Lean.A.h", "dep", "a::h"),
        ]
        .into_iter()
        .map(|(d, c, p)| (d.to_string(), (c.to_string(), p.to_string())))
        .collect();
        let dep = |names: &[&str]| -> BTreeMap<String, String> {
            names
                .iter()
                .map(|n| (n.to_string(), n.replace('-', "_")))
                .collect()
        };
        let deps: BTreeMap<String, BTreeMap<String, String>> = [
            ("me".to_string(), dep(&["dep"])),
            ("up".to_string(), dep(&["me"])),
            ("other".to_string(), dep(&[])),
            ("dep".to_string(), dep(&[])),
        ]
        .into_iter()
        .collect();
        let reaches = |a: &str, b: &str| deps.get(a).is_some_and(|m| m.contains_key(b));
        let src = "let x = lean_calls::lean::a::f(x);\nlet y = lean_calls::lean::a::f(y);\nlet z = lean_calls::lean::a::g(z);\nlet w = lean_calls::lean::a::h(w);\n";
        let sources = vec![(PathBuf::from("x.rs"), src.to_string())];
        assert_eq!(
            missing_deps_of("me", &sources, &calls, &all, &deps, &reaches),
            vec![("other".to_string(), 2, false), ("up".to_string(), 1, true)]
        );
    }

    /// spec 016 FR54: a lean-calls item's C symbol and a `native fn`'s Rust function are read, over
    /// several lines too, so an `@[extern]` declaration's calls can call its Rust function.
    #[test]
    fn extern_symbols_and_their_natives_are_read() {
        let lc = "lean_obj::import! {\n    /// `Lean.Expr.eqv`\n    #[slot]\n    pub fn eqv(a0: &Expr, b1: &Expr) -> bool = \"lean_expr_eqv\";\n    /// `Lean.Expr.long`\n    pub fn long(\n        a0: &Expr,\n    ) -> Expr = \"lean_expr_long\";\n}\n";
        assert_eq!(
            symbols_of(lc),
            vec![
                ("Lean.Expr.eqv".to_string(), "lean_expr_eqv".to_string()),
                ("Lean.Expr.long".to_string(), "lean_expr_long".to_string())
            ]
        );
        let natives = "slean_leanobj::native! {\n    native fn lean_expr_eqv(a: &Expr, b: &Expr) -> bool = slean_leanobj::expr_eq::expr_eqv;\n    native fn lean_expr_long(\n        a: &Expr,\n    ) -> Expr = crate::cpp::long;\n}\n";
        assert_eq!(
            natives_of(natives),
            vec![
                (
                    "lean_expr_eqv".to_string(),
                    "slean_leanobj::expr_eq::expr_eqv".to_string()
                ),
                ("lean_expr_long".to_string(), "crate::cpp::long".to_string())
            ]
        );
        // The generated glue's natives (`abi-gen --exports`) name their boxed entry after the path.
        let generated = "lean_obj::export! {\n    natives n;\n    native fn lean_llvm_create_context(x0: void) -> usize = crate::compiler::ir::llvm_natives::create_context boxed l_Lean_LLVM_createContext___boxed;\n}\n";
        assert_eq!(
            natives_of(generated),
            vec![(
                "lean_llvm_create_context".to_string(),
                "crate::compiler::ir::llvm_natives::create_context".to_string()
            )]
        );
    }

    /// spec 016 FR54: a lean-calls call of a declaration the crate ports is
    /// rewritten to the Rust function its ports.txt names; one of an unported declaration, a
    /// `use` line, a non-call path and a generated constant's entry are left alone.
    #[test]
    fn calls_of_own_ports_become_direct() {
        let lc = "lean_obj::import! {\n    /// `Lean.A.f`\n    #[slot]\n    pub fn f(m: &mut M, x: X) -> R = \"l_Lean_A_f\";\n    /// `Lean.A.g`\n    #[slot]\n    pub fn g(x: X) -> R = \"l_Lean_A_g\";\n    /// `Lean.A.h`\n    pub fn h() -> R = \"l_Lean_A_h\";\n}\n";
        let mut calls: BTreeMap<String, String> = decls_of("lean::a", lc).into_iter().collect();
        calls.extend(decls_of(
            "lean::b",
            "lean_obj::import! {\n    /// `Lean.B.k`\n    #[slot]\n    pub fn k(x: X) -> R = \"l_Lean_B_k\";\n}\n",
        ));
        assert_eq!(
            calls.get("lean::a::f").map(String::as_str),
            Some("Lean.A.f")
        );
        assert_eq!(
            calls.get("lean::a::h").map(String::as_str),
            Some("Lean.A.h")
        );
        let ports = port_paths(
            "Lean.A.f = a::entries::f (via M)\n# unreferenced (x): Lean.A.g\nLean.A.h = a::lean_consts::c_h\n",
        );
        let all: BTreeMap<String, (String, String)> = ports
            .into_iter()
            .map(|(d, p)| (d, ("me".to_string(), p)))
            .chain([(
                "Lean.B.k".to_string(),
                ("dep-crate".to_string(), "b::k".to_string()),
            )])
            .collect();
        let deps = workspace_deps(
            "[package]\nname = \"me\"\n\n[dependencies]\n# a comment\ndep-crate = { path = \"../dep-crate\" }\nrustc-hash = \"2\"\n\n[dev-dependencies]\nother = { path = \"../other\" }\n",
        );
        assert_eq!(deps.get("dep-crate").map(String::as_str), Some("dep_crate"));
        assert!(!deps.contains_key("other"));
        let ports = callable_ports("me", &all, &deps);
        assert_eq!(
            ports.get("Lean.B.k").map(String::as_str),
            Some("dep_crate::b::k")
        );
        assert_eq!(
            ports.get("Lean.A.f").map(String::as_str),
            Some("crate::a::entries::f")
        );
        let src = "use lean_calls::lean::a::f;\nlet y = lean_calls::lean::a::f(m, x)?;\nlet z = lean_calls::lean::a::g(x);\nlet p = lean_calls::lean::a::f;\nlet q = lean_calls::lean::a::h();\nlet k = lean_calls::lean::b::k(x);\nlet t = lean_calls::lean::a::f(m, x)?; // lean-calls: tested on purpose\n";
        let rs = rewrites_of(Path::new("x.rs"), src, &calls, &ports, &|_| false);
        // The marked call (`// lean-calls: <why>`) stays.
        assert_eq!(rs.len(), 2, "{rs:?}");
        assert_eq!((rs[0].line, rs[0].to.as_str()), (2, "crate::a::entries::f"));
        assert_eq!((rs[1].line, rs[1].to.as_str()), (6, "dep_crate::b::k"));
        // An enum passed as its index is converted for the port, and the enum a port returns is
        // converted back where its index was used; other mismatches are not.
        let enums: BTreeMap<String, String> = repr_enums_of(
            "lean::compiler::lcnf::basic",
            "pub enum Purity {\n    Pure = 0,\n}\n\nimpl Purity {\n    pub fn from_repr(v: u8) -> Purity {\n        todo!()\n    }\n}\n\nimpl Other {\n    pub fn get(&self) -> u8 {\n        0\n    }\n}\n",
        )
        .into_iter()
        .collect();
        assert_eq!(enums.len(), 1, "{enums:?}");
        // spec 016 FR61: an enum the generator writes as a `lean_enum!` invocation.
        let macro_enums = repr_enums_of(
            "lean::compiler::lcnf::basic",
            "lean_enum! {\n    \"Lean.Compiler.LCNF.Purity\" Purity u8\n    {\n        \"Lean.Compiler.LCNF.Purity.pure\" Pure = 0;\n    }\n}\n\nlean_enum! {\n    \"Lean.Wide\" Wide u16\n    {\n    }\n}\n",
        );
        assert_eq!(
            macro_enums,
            vec![(
                "Purity".to_string(),
                "lean_types::lean::compiler::lcnf::basic::Purity".to_string()
            )]
        );
        // spec 016 FR68: a `#[lean_enum]` enumeration; an inductive (fields) is not one.
        let item_enums = repr_enums_of(
            "lean::compiler::lcnf::basic",
            "#[lean_obj::lean_enum(\"Lean.Compiler.LCNF.Purity\")]\n#[derive(LeanBEq)]\npub enum Purity {\n    Pure,\n    Impure,\n}\n\n#[lean_obj::lean_enum(\"Lean.Compiler.LCNF.Arg\")]\npub enum Arg {\n    Erased,\n    Fvar(crate::lean::expr::FVarId),\n}\n",
        );
        assert_eq!(
            item_enums,
            vec![(
                "Purity".to_string(),
                "lean_types::lean::compiler::lcnf::basic::Purity".to_string()
            )]
        );
        assert_eq!(
            repr_wrapper("expected `Purity`, found `u8`", &enums).as_deref(),
            Some("lean_types::lean::compiler::lcnf::basic::Purity")
        );
        assert_eq!(
            repr_wrapper("expected `Purity`, found integer", &enums).as_deref(),
            Some("lean_types::lean::compiler::lcnf::basic::Purity")
        );
        assert_eq!(repr_wrapper("expected `Expr`, found `u8`", &enums), None);
        assert!(repr_index("expected `u8`, found `Purity`", &enums));
        assert!(compared_index("expected `Purity`, found integer", &enums));
        // spec 036 FR1: code only another Lean version compiles is left alone.
        let text = "let a = lean_calls::f(x);\nlet r = slean_version::if_else_ge_4_37!({ lean_calls::f(y) } else { 0 });\n#[cfg(feature = \"lean_4_33\")]\nfn g() { lean_calls::f(z); }\nslean_version::if_ge_4_35! { use x; }\nlet b = lean_calls::f(w);\n";
        let gated = gated_regions(text);
        let at = |s: &str| text.find(s).unwrap();
        let inside = |o: usize| gated.iter().any(|&(s, e)| s <= o && o < e);
        assert!(!inside(at("f(x)")) && !inside(at("f(w)")));
        assert!(inside(at("f(y)")) && inside(at("f(z)")) && inside(at("use x")));
        assert!(compared_index("expected `Purity`, found `u8`", &enums));
        assert!(!compared_index("expected `Expr`, found integer", &enums));
        let text = "if a::f(&x) != 0 { }";
        let s = text.find('0').unwrap();
        assert_eq!(compared_call(text, s, &[(3, 11)]), Some((3, 11)));
        assert_eq!(compared_call(text, s, &[(3, 10)]), None);
        let text = "match a::f(&x) {\n    0 => 1,\n    _ => 2,\n}";
        let s = text.find("0 =>").unwrap();
        assert_eq!(compared_call(text, s, &[(6, 14)]), Some((6, 14)));
        assert!(!repr_index("expected `u8`, found `Expr`", &enums));
        // An enum result converted to its index needs no parentheses as a whole argument.
        assert!(is_argument("f(a, x(y), b)", 5, 9));
        assert!(is_argument("f(\n    x(y),\n)", 7, 11));
        assert!(!is_argument("if x(y) < 1 {", 3, 7));
        // A constructor cast to its index converts back to the constructor itself.
        let p = "lean_types::lean::metavar_context::MetavarKind";
        assert_eq!(
            simplified_from_repr(p, "MetavarKind::Natural as u8"),
            "MetavarKind::Natural"
        );
        assert_eq!(
            simplified_from_repr(p, "kind"),
            "lean_types::lean::metavar_context::MetavarKind::from_repr(kind)"
        );
        assert_eq!(
            simplified_from_repr(p, "Other::Natural as u8"),
            "lean_types::lean::metavar_context::MetavarKind::from_repr(Other::Natural as u8)"
        );
        // Only a rewritten call's own arguments are converted: not a match arm after it, nor
        // the arguments of a call next to it.
        let text = "let r = match crate::a::f(m, g(pu))? {\n    0 => h(pu),\n    _ => k,\n};\nlet s = crate::a::f::<T>(\n    m,\n    pu,\n);\n";
        let (open, close) = call_extent(text, 1, "crate::a::f").unwrap();
        assert_eq!(&text[open..=close], "(m, g(pu))");
        let (open, close) = call_extent(text, 5, "crate::a::f").unwrap();
        assert_eq!(&text[open..=close], "(\n    m,\n    pu,\n)");
        assert_eq!(call_extent(text, 2, "crate::a::f"), None);
    }

    /// spec 016 FR55: every lean-calls crossing is counted, Init's and Std's included (not in comments,
    /// not on a line marked as necessary) in crates' sources outside lean-calls and abi-gen's
    /// src/gen/; a crate holding more than at the base fails the check, whatever its count.
    #[test]
    fn crossings_only_go_down() {
        let src = "let a = lean_calls::lean::expr::app(f, x);\n// lean_calls::lean::expr::app\nlet b = lean_calls::init::prelude::hash(s) + lean_calls::lake::a::b(c);\nlet c = lean_calls::lean_export::x::y();\nlet d = lean_calls::lean::e::f(x); // lean-calls: untyped entry\n";
        assert_eq!(crossings_in(src), 4);
        assert_eq!(
            counted("crates/slean-lean/src/elab/a/b.rs").as_deref(),
            Some("slean-lean")
        );
        assert_eq!(counted("crates/slean-lean/src/gen/constants.rs"), None);
        assert_eq!(counted("crates/lean-calls/src/lean/expr.rs"), None);
        assert_eq!(counted("crates/slean-lean/tests/elab/t.rs"), None);
        let base: BTreeMap<String, usize> = [("a".to_string(), 3), ("b".to_string(), 4)]
            .into_iter()
            .collect();
        let head: BTreeMap<String, usize> = [
            ("a".to_string(), 3),
            ("b".to_string(), 5),
            ("c".to_string(), 1),
            ("d".to_string(), 0),
        ]
        .into_iter()
        .collect();
        assert_eq!(
            increases(&base, &head),
            vec![("b".to_string(), 5, 4), ("c".to_string(), 1, 0)]
        );
    }

    /// spec 016 FR55: a file renamed into another crate (a crate split, a new crate) brings its
    /// crossings along; only crossings beyond those grow a crate.
    #[test]
    fn renamed_files_carry_their_crossings() {
        let mut base: BTreeMap<String, usize> = [("cli".to_string(), 123), ("x".to_string(), 2)]
            .into_iter()
            .collect();
        carry_renames(&mut base, &[("cli".to_string(), "driver".to_string(), 120)]);
        let head = |cli: usize, driver: usize| -> BTreeMap<String, usize> {
            [
                ("cli".to_string(), cli),
                ("driver".to_string(), driver),
                ("x".to_string(), 2),
            ]
            .into_iter()
            .collect()
        };
        assert!(increases(&base, &head(3, 120)).is_empty());
        assert_eq!(
            increases(&base, &head(3, 121)),
            vec![("driver".to_string(), 121, 120)]
        );
        assert_eq!(
            increases(&base, &head(4, 120)),
            vec![("cli".to_string(), 4, 3)]
        );
    }

    /// spec 016 FR54: reverting a rewrite also restores the index its
    /// converted arguments had, and only inside its own call.
    #[test]
    fn a_reverted_rewrite_gets_its_indices_back() {
        let dir = std::env::temp_dir().join(format!("slean-direct-calls-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("a.rs");
        let p = "lean_types::lean::compiler::lcnf::basic::Purity";
        let q = "lean_types::lean::compiler::lcnf::compiler_m::Phase";
        std::fs::write(
            &f,
            format!(
                "let r = crate::a::run(m, {p}::from_repr(pu), g({q}::from_repr(ph as u8)));\nlet s = h({p}::from_repr(pu));\n"
            ),
        )
        .unwrap();
        let r = Rewrite {
            file: f.clone(),
            line: 1,
            from: "lean_calls::lean::a::run".to_string(),
            to: "crate::a::run".to_string(),
            decl: "Lean.A.run".to_string(),
        };
        let enums: BTreeMap<String, String> = [
            ("Purity".to_string(), p.to_string()),
            ("Phase".to_string(), q.to_string()),
        ]
        .into_iter()
        .collect();
        unwrap_in(&r, &enums, &[]).unwrap();
        apply(&r, true).unwrap();
        assert_eq!(
            std::fs::read_to_string(&f).unwrap(),
            format!(
                "let r = lean_calls::lean::a::run(m, pu, g(ph as u8));\nlet s = h({p}::from_repr(pu));\n"
            )
        );
        // A conversion simplified to a constructor gets its original text back (which holds
        // the new text) inside the reverted call only, without looping on it.
        std::fs::write(
            &f,
            "let r = crate::a::run(m, MetavarKind::Natural, MetavarKind::Natural);\nlet s = h(MetavarKind::Natural);\n",
        )
        .unwrap();
        let simplified = vec![(
            f.clone(),
            "MetavarKind::Natural".to_string(),
            "MetavarKind::Natural as u8".to_string(),
        )];
        unwrap_in(&r, &enums, &simplified).unwrap();
        apply(&r, true).unwrap();
        assert_eq!(
            std::fs::read_to_string(&f).unwrap(),
            "let r = lean_calls::lean::a::run(m, MetavarKind::Natural as u8, MetavarKind::Natural as u8);\nlet s = h(MetavarKind::Natural);\n"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
