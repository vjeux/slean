//! `cargo xtask remaining`: the Lean code left to port, per owner (PORTING.md's owners), counting
//! the code lines of declarations with compiled code. A declaration is ported when an active
//! ports.txt entry names it (on), when a pending entry does (pending), or when a Rust function of
//! a file porting its module mirrors its name (Rust-internal: helpers called only from Rust);
//! otherwise it is left. A module none of whose declarations is ported counts whole.

use crate::port_context::{chunks, display_name};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  remaining [--lean-src DIR] [--root DIR] [--module M] [--by-kind] [--wip] [--modules OWNERS] [--work-left [--reached FILE]]
      The Lean code left to port, per owner, in code lines of declarations with compiled code
      (theorems, structures, inductives, classes and axioms need no port; derived instances have
      no source; Init, Std and the modules kept in Lean are left out), beside what is ported:
      named by an active ports.txt entry (on), by a pending one, or mirrored by a Rust function
      of a file porting the module (Rust-internal). --lean-src defaults to target/lean4/src.
";

/// One owner's code lines.
#[derive(Default, Debug, Clone)]
pub struct Left {
    /// Modules none of whose declarations is ported, and their lines.
    pub modules: usize,
    pub module_lines: usize,
    /// Declarations left in the other modules, and their lines.
    pub decls: usize,
    pub decl_lines: usize,
    pub on_lines: usize,
    pub pending_lines: usize,
    pub internal_lines: usize,
    /// The lines of the declarations left in partly ported modules, by kind ([`kind_of`]).
    pub kinds: BTreeMap<&'static str, usize>,
}

/// The ports.txt entries across every crate, by source name: (active, pending).
pub fn port_entries(root: &Path) -> (BTreeSet<String>, BTreeSet<String>) {
    let (mut on, mut pending) = (BTreeSet::new(), BTreeSet::new());
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return (on, pending);
    };
    for d in dirs.flatten() {
        let Ok(text) = crate::lean_export::ports_text(&d.path()) else {
            continue;
        };
        for l in text.lines().map(str::trim) {
            // spec 040 FR33: a private declaration the Rust engine replaced, with refscan's
            // evidence that nothing references it, is done (the coordinator, Dec 10).
            if let Some(rest) = l.strip_prefix("# unreferenced (")
                && let Some((_, name)) = rest.split_once("): ")
            {
                on.insert(display_name(name.trim()).to_string());
                continue;
            }
            // Every held entry is ported but off: `# pending (<reason>): …` (a batch's gate, perf,
            // Mathlib, init!) and `# compiled (<reason>): …` (hot accessors kept compiled) count as
            // pending, not Left (elaborator core, Dec 10: 64 held accessors read as unported).
            let held = ["# pending (", "# compiled ("]
                .iter()
                .find_map(|p| l.strip_prefix(p))
                .and_then(|r| r.split_once("): "))
                .map(|(_, e)| e);
            let (set, l) = match held {
                Some(e) => (&mut pending, e),
                None if l.is_empty() || l.starts_with('#') => continue,
                None => (&mut on, l),
            };
            if let Some((lean, _)) = l.split_once('=') {
                set.insert(display_name(lean.trim()).to_string());
            }
        }
    }
    (on, pending)
}

/// A name with only its letters and digits, lowercased (`isDefEq`, `is_def_eq` → `isdefeq`).
pub fn norm(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

/// The modules a Rust file ports (the Lean source files its header comments name:
/// `src/Lean/X/Y.lean`, `src/lake/Lake/X.lean`).
pub(crate) fn ported_modules_of(text: &str) -> Vec<String> {
    ported_modules(text)
}

fn ported_modules(text: &str) -> Vec<String> {
    let head: String = text
        .lines()
        .take_while(|l| l.starts_with("//") || l.trim().is_empty() || l.starts_with("#!"))
        .collect::<Vec<_>>()
        .join("\n");
    let mut out = vec![];
    let mut rest = head.as_str();
    while let Some(i) = rest.find(".lean") {
        let before = &rest[..i];
        let start = before
            .rfind(|c: char| c == '`' || c == '(' || c == ' ' || c == '\n')
            .map_or(0, |j| j + 1);
        let path = &before[start..];
        let path = path
            .strip_prefix("src/lake/")
            .or_else(|| path.strip_prefix("src/"))
            .unwrap_or(path);
        if path.starts_with("Lean/")
            || path.starts_with("Lake/")
            || path.starts_with("LeanExport/")
            || path == "Lean"
            || path == "LeanExport"
            // The executable drivers (spec 002's driver ports: a bin crate's Rust `main`).
            || matches!(path, "LeanChecker" | "LeanIR" | "Leanc" | "LakeMain")
        {
            out.push(path.replace('/', "."));
        }
        rest = &rest[i + 5..];
    }
    out
}

/// The normalized names of the Rust functions in the files porting each module.
pub fn rust_fns(root: &Path) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let name = d.file_name().to_string_lossy().to_string();
        if matches!(name.as_str(), "lean-calls" | "lean-types" | "lean-glue") {
            continue;
        }
        let mut files = vec![];
        crate::util::walk(&d.path().join("src"), &mut files);
        for f in files.iter().filter(|f| {
            f.extension().is_some_and(|e| e == "rs")
                && !f.components().any(|c| c.as_os_str() == "gen")
        }) {
            let Ok(text) = std::fs::read_to_string(f) else {
                continue;
            };
            let mods = ported_modules(&text);
            if mods.is_empty() {
                continue;
            }
            let mut fns = BTreeSet::new();
            for (i, _) in text.match_indices("fn ") {
                let ok_before = i == 0
                    || text[..i].ends_with(|c: char| c.is_whitespace() || c == '(' || c == ')');
                if !ok_before {
                    continue;
                }
                let ident: String = text[i + 3..]
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                if !ident.is_empty() {
                    fns.insert(norm(&ident));
                }
            }
            // The Lean functions its doc comments name (``/// `JoinPointFinder.find` ``: ports
            // document the declaration they port, whatever the Rust function's name).
            for l in text.lines().map(str::trim_start) {
                let Some(doc) = l.strip_prefix("///").or_else(|| l.strip_prefix("//!")) else {
                    continue;
                };
                for (k, span) in doc.split('`').enumerate() {
                    if k % 2 == 1
                        && let Some(first) = span.split_whitespace().next()
                    {
                        let last = first.rsplit('.').next().unwrap_or(first);
                        if !last.is_empty() {
                            fns.insert(norm(last));
                        }
                    }
                }
            }
            for m in mods {
                out.entry(m).or_default().extend(fns.iter().cloned());
            }
        }
    }
    // A declaration still forwarded to its compiled original is not ported, whatever a doc
    // comment says (kernel-perf, Dec 10: "X stays Lean's (forwarded)" docs hid ~300 live lines).
    for (m, names) in forwarded_names(root) {
        if let Some(set) = out.get_mut(&m) {
            for n in names {
                set.remove(&n);
            }
        }
    }
    out
}

/// Per swapped module, the normalized names of the declarations its export block still
/// forwards to their compiled originals (a `forward [...]` line's `// <name> def` comment; aux
/// declarations such as `._redArg` or `._lam_0` are left out).
pub fn forwarded_names(root: &Path) -> BTreeMap<String, BTreeSet<String>> {
    let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) else {
            continue;
        };
        let (mut module, mut in_forward) = (String::new(), false);
        for l in text.lines().map(str::trim) {
            if let Some(m) = l
                .strip_prefix("module ")
                .and_then(|r| r.split_once('"'))
                .and_then(|(_, r)| r.split_once('"'))
            {
                module = m.0.to_string();
            } else if l.starts_with("forward [") {
                in_forward = !l.ends_with("];");
            } else if in_forward && l.starts_with(']') {
                in_forward = false;
            } else if in_forward
                && let Some((_, c)) = l.split_once("// ")
                && let Some(name) = c.split_whitespace().next()
                && !name.split('.').any(|s| s.starts_with('_'))
            {
                let last = name.rsplit('.').next().unwrap_or(name);
                out.entry(module.clone()).or_default().insert(norm(last));
            }
        }
    }
    out
}

/// The code lines (lines with a token that is not a doc comment) of a source text.
fn code_lines(text: &str) -> BTreeSet<usize> {
    crate::lean_scan::tokenize(text)
        .into_iter()
        .filter(|t| !matches!(t.tok, crate::lean_scan::Tok::Doc(_)))
        .map(|t| t.line)
        .collect()
}

/// Whether a declaration has no compiled code to port: a theorem, structure, inductive, class or
/// axiom, or a type-level `def`/`abbrev` (an UpperCamelCase name such as a monad stack).
pub fn no_code(c: &crate::port_context::Chunk) -> bool {
    let last = c.name.rsplit('.').next().unwrap_or(&c.name);
    matches!(
        c.kind,
        "theorem" | "lemma" | "structure" | "inductive" | "class" | "axiom"
    ) || (matches!(c.kind, "def" | "abbrev")
        && last.starts_with(|ch: char| ch.is_ascii_uppercase()))
        || (c.kind == "opaque" && implemented_by(c).is_none() && type_valued(c))
        || (c.kind == "opaque" && extern_attr(c))
        || (c.kind == "instance" && prop_instance(c))
        || noncomputable(c)
}

/// Whether a declaration carries `@[extern]`: an extern `opaque` has no code to port (its code is the
/// runtime's, or an `@[export]` implementation's, counted where that is defined: the coordinator,
/// Dec 10, on LLVMBindings).
fn extern_attr(c: &crate::port_context::Chunk) -> bool {
    let Some(at) = c.text.find(c.kind) else {
        return false;
    };
    let attrs = &c.text[..at];
    attrs.contains("@[extern") || attrs.contains(", extern")
}

/// Whether a declaration is `noncomputable` (no IR, nothing compiled: the coordinator, Dec 10,
/// Lake.Workspace.ofSize): the modifier before its keyword.
fn noncomputable(c: &crate::port_context::Chunk) -> bool {
    let Some(at) = c.text.find(c.kind) else {
        return false;
    };
    c.text[..at]
        .split_whitespace()
        .any(|w| w == "noncomputable")
}

/// Whether an instance is of a Prop-valued class (`instance : Nonempty (RpcEncodable α)`, an
/// iterator's `Finite` or `Productive`): erased,
/// no compiled code (server, Dec 10).
fn prop_instance(c: &crate::port_context::Chunk) -> bool {
    let Some(at) = c.text.find("instance") else {
        return false;
    };
    let head = c.text[at..].split(":=").next().unwrap_or("");
    let head = head.split(" where").next().unwrap_or(head);
    let Some((_, ty)) = head.rsplit_once(" : ") else {
        return false;
    };
    let class = ty.trim().split_whitespace().next().unwrap_or("");
    let class = class.rsplit('.').next().unwrap_or(class);
    matches!(
        class,
        "Nonempty" | "Subsingleton" | "IsEmpty" | "Fact" | "Nontrivial" | "Finite" | "Productive"
    ) || class.starts_with("Lawful")
}

/// Whether an `opaque` declares a type (`opaque NestedType (ts : Array Type) : Type`): erased,
/// no compiled code (server, Dec 10).
fn type_valued(c: &crate::port_context::Chunk) -> bool {
    let Some(at) = c.text.find("opaque ") else {
        return false;
    };
    let head = c.text[at..].split(":=").next().unwrap_or("").trim_end();
    let ty = head.rsplit(':').next().unwrap_or("").trim();
    ty.starts_with("Type") || ty.starts_with("Sort") || ty == "Prop"
}

/// The function an `@[implemented_by f]` declaration runs: its compiled code is f's.
pub fn implemented_by(c: &crate::port_context::Chunk) -> Option<String> {
    let i = c.text.find("implemented_by ")?;
    let name: String = c.text[i + "implemented_by ".len()..]
        .chars()
        .take_while(|ch| !matches!(ch, ']' | ',' | ' ' | '\n'))
        .collect();
    (!name.is_empty()).then_some(name)
}

/// How a declaration stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    On,
    Pending,
    Internal,
    Left,
}

/// Whether `remaining`'s Lean sources are the release toolchain's (then its .ilean names the
/// anonymous instances; else the local build's, matching the patched sources).
static RELEASE_SOURCES: std::sync::OnceLock<bool> = std::sync::OnceLock::new();

/// The .ilean of `rel` matching the sources: the release toolchain's when the sources are its
/// own, else the local build's (falling back to the release's when there is no local build).
fn ilean_path(sysroot: &Path, local_build: &Path, rel: &str, release_sources: bool) -> PathBuf {
    let local = local_build.join(rel).with_extension("ilean");
    if !release_sources && local.is_file() {
        local
    } else {
        sysroot.join("lib/lean").join(rel).with_extension("ilean")
    }
}

/// The declarations a module's `.ilean` (the reference toolchain's) starts at each source line,
/// 1-based: the generated names of anonymous instances (`instance : ToJson X` is
/// `instToJsonX`), which port-context names `<ns>.<instance at line N>` (server, Dec 10).
pub fn ilean_decls(rel: &str) -> BTreeMap<usize, Vec<String>> {
    let mut out: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let Ok(sysroot) = crate::gen_check::lean_sysroot() else {
        return out;
    };
    let rel = rel.strip_prefix("lake/").unwrap_or(rel);
    // The local Lean build's, which matches the (patched) sources the chunks come from
    // (target/lean4/src); the release's lines are off where a lean-patch adds lines.
    let path = ilean_path(
        &sysroot,
        &crate::util::repo_root().join("target/lean4/build/release/stage1/lib/lean"),
        rel,
        RELEASE_SOURCES.get().copied().unwrap_or(false),
    );
    let Ok(text) = std::fs::read_to_string(&path) else {
        return out;
    };
    let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) else {
        return out;
    };
    if let Some(d) = v["decls"].as_object() {
        for (name, r) in d {
            if let Some(l) = r.get(0).and_then(|x| x.as_u64()) {
                out.entry(l as usize + 1).or_default().push(name.clone());
            }
        }
    }
    out
}

/// The status of chunk `c`: [`chunk_status`], and for a left `@[implemented_by f]` declaration
/// (no compiled code of its own: calls go to f) the status of `f`, resolved in the enclosing
/// namespaces (server, Dec 10).
pub fn decl_status(
    c: &crate::port_context::Chunk,
    module: &str,
    decls: &BTreeMap<usize, Vec<String>>,
    on: &BTreeSet<String>,
    pending: &BTreeSet<String>,
    fns: &BTreeMap<String, BTreeSet<String>>,
) -> Status {
    let own = chunk_status_from(&c.name, Some(c.start), module, decls, on, pending, fns);
    let Some(f) = implemented_by(c).filter(|_| own == Status::Left) else {
        return own;
    };
    let mut cands = vec![];
    let mut prefix = c.name.as_str();
    while let Some((p, _)) = prefix.rsplit_once('.') {
        cands.push(format!("{p}.{f}"));
        prefix = p;
    }
    cands.push(f);
    let sts: Vec<Status> = cands
        .iter()
        .map(|n| status(n, module, on, pending, fns))
        .collect();
    for want in [Status::On, Status::Pending, Status::Internal] {
        if sts.contains(&want) {
            return want;
        }
    }
    own
}

/// [`status`] of a chunk named `name`, an anonymous instance resolved to the declarations its
/// line starts (`decls`, [`ilean_decls`]): the best status among them. The tests' entry; the
/// counts go through [`decl_status`].
#[cfg(test)]
pub fn chunk_status(
    name: &str,
    module: &str,
    decls: &BTreeMap<usize, Vec<String>>,
    on: &BTreeSet<String>,
    pending: &BTreeSet<String>,
    fns: &BTreeMap<String, BTreeSet<String>>,
) -> Status {
    chunk_status_from(name, None, module, decls, on, pending, fns)
}

/// [`chunk_status`], an anonymous instance also matched to a declaration the .ilean starts on a
/// line of its chunk above the `instance` keyword, from `start` (its attributes or docstring: the
/// declaration range starts at the modifiers; lake-config, Dec 10: EStateT's `@[always_inline]`
/// instances).
pub fn chunk_status_from(
    name: &str,
    start: Option<usize>,
    module: &str,
    decls: &BTreeMap<usize, Vec<String>>,
    on: &BTreeSet<String>,
    pending: &BTreeSet<String>,
    fns: &BTreeMap<String, BTreeSet<String>>,
) -> Status {
    let found: Option<Vec<String>> = name
        .split("<instance at line ")
        .nth(1)
        .and_then(|r| r.trim_end_matches('>').parse::<usize>().ok())
        .map(|n| {
            decls
                .range(start.unwrap_or(n).min(n)..=n)
                .flat_map(|(_, v)| v.iter().cloned())
                .collect::<Vec<String>>()
        })
        .filter(|v| !v.is_empty());
    if let Some(names) = found.as_ref() {
        let sts: Vec<Status> = names
            .iter()
            // The .ilean names a private instance with its `_private.<M>.0.` prefix; the ported and
            // unreferenced sets hold display names.
            .map(|x| status(display_name(x), module, on, pending, fns))
            .collect();
        for want in [Status::On, Status::Pending, Status::Internal] {
            if sts.contains(&want) {
                return want;
            }
        }
        return Status::Left;
    }
    status(name, module, on, pending, fns)
}

/// The status of a declaration of `module` named `name` (its source name).
pub fn status(
    name: &str,
    module: &str,
    on: &BTreeSet<String>,
    pending: &BTreeSet<String>,
    fns: &BTreeMap<String, BTreeSet<String>>,
) -> Status {
    // A source name escaped with guillemets (`Lean.Parser.Attr.«tactic_alt»`) is the same
    // declaration as the entry's plain name (`Lean.Parser.Attr.tactic_alt`): the coordinator, Dec 12,
    // runtime's ported grammar declarations counted as left.
    if name.contains('«') {
        let plain = name.replace(['«', '»'], "");
        let st = status(&plain, module, on, pending, fns);
        if st != Status::Left {
            return st;
        }
    }
    // A private declaration's entry carries its mangled name (`_private.<module>.0.<name>`), which
    // the .ilean and the source do not (server, Dec 10).
    let private = format!("_private.{module}.0.{name}");
    let public = name
        .strip_prefix("_private.")
        .and_then(|r| r.split_once(".0."))
        .map_or(name, |(_, n)| n);
    if on.contains(name) || on.contains(&private) || on.contains(public) {
        return Status::On;
    }
    if pending.contains(name) || pending.contains(&private) || pending.contains(public) {
        return Status::Pending;
    }
    let last = norm(name.rsplit('.').next().unwrap_or(name));
    if fns
        .get(module)
        .is_some_and(|f| f.contains(&last) || f.contains(&format!("{last}q")))
    {
        return Status::Internal;
    }
    Status::Left
}

/// A declaration's kind, for the breakdown of the work left (the coordinator, Dec 10): an
/// `instance`, a monad-generic helper (a `Monad`-class or monad-variable binder in its header), a
/// private helper, code built from syntax quotations, or other. Derived instances have no source
/// and are counted from the export blocks' forwards instead ([`derived_forwards`]).
pub fn kind_of(c: &crate::port_context::Chunk) -> &'static str {
    if c.kind == "instance" {
        return "instance";
    }
    // The header: the declaration's lines up to its `:=` (or its first 6 lines).
    let head: String = c.text.lines().take(6).collect::<Vec<_>>().join(" ");
    let head = head.split(":=").next().unwrap_or("");
    if [
        "[Monad ",
        "[MonadLiftT",
        "[MonadLift ",
        "[MonadEnv ",
        "[MonadOptions ",
        "[MonadRef ",
        "[MonadQuotation ",
        "[MonadError ",
        "[MonadTrace ",
        "{m : Type",
        "(m : Type",
        "{m :",
        "[MonadControlT",
        "[MonadFinally ",
        "[MonadExcept",
    ]
    .iter()
    .any(|p| head.contains(p))
    {
        return "monad-generic";
    }
    if c.text.lines().any(|l| {
        let l = l.trim_start();
        l.starts_with("private ") || l.starts_with("@[") && l.contains("] private ")
    }) {
        return "private";
    }
    if c.text.contains("`(") {
        return "quotation";
    }
    "other"
}

/// The compiled declarations with source in the sources under `src` (outside Init and Std): name
/// to (owner, code lines).
pub fn decl_index(src: &Path) -> Result<BTreeMap<String, (String, usize)>, String> {
    let mut out = BTreeMap::new();
    for m in crate::porting::collect(src)? {
        if ["Init", "Std"]
            .iter()
            .any(|r| m.name == *r || m.name.starts_with(&format!("{r}.")))
        {
            continue;
        }
        let Ok(text) = std::fs::read_to_string(src.join(&m.rel)) else {
            continue;
        };
        let code = code_lines(&text);
        let owner = crate::porting::owner(&m.name).to_string();
        for c in chunks(&text).into_iter().filter(|c| !no_code(c)) {
            out.insert(
                c.name.clone(),
                (owner.clone(), code.range(c.start..=c.end).count()),
            );
        }
    }
    Ok(out)
}

/// The forwards of derived instances (compiled declarations with no source: an instance name
/// `inst...` that no source declares) in the generated export blocks under `root`, per owner.
pub fn derived_forwards(
    root: &Path,
    index: &BTreeMap<String, (String, usize)>,
) -> BTreeMap<String, usize> {
    let mut out: BTreeMap<String, usize> = BTreeMap::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) else {
            continue;
        };
        let mut owner = String::new();
        let mut in_forward = false;
        for line in text.lines() {
            let t = line.trim();
            if let Some(m) = t
                .strip_prefix("module ")
                .and_then(|r| r.split_once('"'))
                .and_then(|(_, r)| r.split_once('"'))
            {
                owner = crate::porting::owner(m.0).to_string();
            }
            if t.starts_with("forward [") {
                in_forward = !t.ends_with("];");
                continue;
            }
            if in_forward {
                if t.starts_with("];") {
                    in_forward = false;
                    continue;
                }
                let Some((_, comment)) = t.split_once("// ") else {
                    continue;
                };
                let decl = comment.split_whitespace().next().unwrap_or("");
                let base = crate::originals::base_decl(decl);
                let last = base.rsplit('.').next().unwrap_or(base);
                if last.starts_with("inst") && !index.contains_key(base) {
                    *out.entry(owner.clone()).or_default() += 1;
                }
            }
        }
    }
    out
}

/// The remaining work per owner, from the sources under `src`.
pub fn remaining(
    src: &Path,
    on: &BTreeSet<String>,
    pending: &BTreeSet<String>,
    fns: &BTreeMap<String, BTreeSet<String>>,
) -> Result<BTreeMap<String, Left>, String> {
    let mut out: BTreeMap<String, Left> = BTreeMap::new();
    for m in crate::porting::collect(src)? {
        // Init and Std, and the modules PORTING.md keeps in Lean, stay Lean.
        if ["Init", "Std"]
            .iter()
            .any(|r| m.name == *r || m.name.starts_with(&format!("{r}.")))
            || crate::porting::owner(&m.name) == "stays Lean"
        {
            continue;
        }
        let text =
            std::fs::read_to_string(src.join(&m.rel)).map_err(|e| format!("{}: {e}", m.rel))?;
        let code = code_lines(&text);
        // Declarations without compiled code (theorems, structures, inductives, classes,
        // axioms) need no port.
        let decls = ilean_decls(&m.rel);
        let cs: Vec<_> = chunks(&text)
            .into_iter()
            .filter(|c| !no_code(c) && !codeless(c, &m.name, &m.rel, &src, &decls))
            .collect();
        let lines_of = |c: &crate::port_context::Chunk| code.range(c.start..=c.end).count();
        let st: Vec<Status> = cs
            .iter()
            .map(|c| decl_status(c, &m.name, &decls, on, pending, fns))
            .collect();
        let left = out
            .entry(crate::porting::owner(&m.name).to_string())
            .or_default();
        if st.iter().all(|s| *s == Status::Left) {
            left.modules += 1;
            left.module_lines += cs.iter().map(&lines_of).sum::<usize>();
            continue;
        }
        for (c, s) in cs.iter().zip(&st) {
            let n = lines_of(c);
            match s {
                Status::On => left.on_lines += n,
                Status::Pending => left.pending_lines += n,
                Status::Internal => left.internal_lines += n,
                Status::Left => {
                    left.decls += 1;
                    left.decl_lines += n;
                    *left.kinds.entry(kind_of(c)).or_default() += n;
                }
            }
        }
    }
    Ok(out)
}

/// The table of [`remaining`]'s result.
pub fn table(left: &BTreeMap<String, Left>, head: &str) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "Remaining Lean code to port at {head} (code lines of declarations with compiled code; Init and Std stay Lean):\n\n| owner | unported modules (lines) | decls left in other modules (lines) | left | ported on | pending | Rust-internal |\n|---|--:|--:|--:|--:|--:|--:|"
    );
    let mut rows: Vec<(&String, &Left)> = left.iter().collect();
    rows.sort_by_key(|(_, l)| std::cmp::Reverse(l.module_lines + l.decl_lines));
    let mut t = Left::default();
    for (o, l) in rows {
        let _ = writeln!(
            s,
            "| {o} | {} ({}) | {} ({}) | {} | {} | {} | {} |",
            l.modules,
            l.module_lines,
            l.decls,
            l.decl_lines,
            l.module_lines + l.decl_lines,
            l.on_lines,
            l.pending_lines,
            l.internal_lines
        );
        t.modules += l.modules;
        t.module_lines += l.module_lines;
        t.decls += l.decls;
        t.decl_lines += l.decl_lines;
        t.on_lines += l.on_lines;
        t.pending_lines += l.pending_lines;
        t.internal_lines += l.internal_lines;
    }
    let _ = writeln!(
        s,
        "| **all** | {} ({}) | {} ({}) | **{}** | {} | {} | {} |",
        t.modules,
        t.module_lines,
        t.decls,
        t.decl_lines,
        t.module_lines + t.decl_lines,
        t.on_lines,
        t.pending_lines,
        t.internal_lines
    );
    s
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args: Vec<String> = args.collect();
    // --root DIR: the checkout whose ports.txt and Rust sources count (a fresh origin/main for the
    // hourly report), default this one.
    let root = args
        .iter()
        .position(|a| a == "--root")
        .and_then(|i| args.get(i + 1))
        .map_or_else(crate::util::repo_root, std::path::PathBuf::from);
    let src = args
        .iter()
        .position(|a| a == "--lean-src")
        .and_then(|i| args.get(i + 1))
        .map_or_else(|| root.join("target/lean4/src"), std::path::PathBuf::from);
    // spec 040 FR26: the .ilean that names anonymous instances must match the sources the
    // chunks come from: the release toolchain's for its sources, the local (patched) build's
    // otherwise (oracle, Dec 12: release sources against the local .ilean counted two ported
    // instances Left, whose lines a lean-patch shifts).
    let _ = RELEASE_SOURCES.set(
        crate::gen_check::lean_sysroot()
            .ok()
            .and_then(|s| s.canonicalize().ok())
            .zip(src.canonicalize().ok())
            .is_some_and(|(sys, s)| s.starts_with(sys)),
    );
    let head = std::process::Command::new("git")
        .args(["rev-parse", "--short=8", "HEAD"])
        .current_dir(&root)
        .output()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();
    let (on, pending) = port_entries(&root);
    let fns = rust_fns(&root);
    // --forwarded [--owner O]: the declarations counted Left because their compiled symbols
    // still sit in an export block's `forward [...]` list, per owner and module with their lines
    // (elaborator core, Dec 10: to burn down exactly what is counted).
    if args.iter().any(|a| a == "--forwarded") {
        let only = args
            .iter()
            .position(|a| a == "--owner")
            .and_then(|i| args.get(i + 1));
        let mut rows: Vec<(String, String, String, usize)> = vec![];
        for (module, names) in forwarded_names(&root) {
            let owner = crate::porting::owner(&module).to_string();
            if only.is_some_and(|o| *o != owner) {
                continue;
            }
            let rel = module.replace('.', "/") + ".lean";
            let Some(path) = [src.join(&rel), src.join("lake").join(&rel)]
                .into_iter()
                .find(|p| p.exists())
            else {
                continue;
            };
            let Ok(text) = std::fs::read_to_string(&path) else {
                continue;
            };
            let code = code_lines(&text);
            let decls = ilean_decls(&rel);
            for c in chunks(&text) {
                let last = c.name.rsplit('.').next().unwrap_or(&c.name);
                if no_code(&c)
                    || codeless(&c, &module, &rel, &src, &decls)
                    || !names.contains(&norm(last))
                {
                    continue;
                }
                if decl_status(&c, &module, &decls, &on, &pending, &fns) == Status::Left {
                    let n = code.range(c.start..=c.end).count();
                    rows.push((owner.clone(), module.clone(), c.name.clone(), n));
                }
            }
        }
        rows.sort();
        let total: usize = rows.iter().map(|r| r.3).sum();
        println!(
            "remaining --forwarded at {head}: {} declaration(s), {total} line(s) Left because their symbols are in a forward list",
            rows.len()
        );
        for (owner, module, name, n) in rows {
            println!("{owner}\t{module}\t{name}\t{n}");
        }
        return Ok(());
    }
    // --module M: each declaration of M with its status, for an owner checking the count.
    if let Some(module) = args
        .iter()
        .position(|a| a == "--module")
        .and_then(|i| args.get(i + 1))
    {
        let rel = module.replace('.', "/") + ".lean";
        let path = [src.join(&rel), src.join("lake").join(&rel)]
            .into_iter()
            .find(|p| p.exists())
            .ok_or_else(|| format!("{module}: no source under {}", src.display()))?;
        let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
        let code = code_lines(&text);
        let decls = ilean_decls(&rel);
        println!(
            "{module}: Rust functions of files porting it: {}",
            fns.get(module.as_str()).map_or(0, |f| f.len())
        );
        for c in chunks(&text) {
            let n = code.range(c.start..=c.end).count();
            let s = if no_code(&c) {
                "no code".to_string()
            } else if codeless(&c, module, &rel, &src, &decls) {
                "no code (no compiled symbol)".to_string()
            } else {
                format!("{:?}", decl_status(&c, module, &decls, &on, &pending, &fns))
            };
            println!("{s:10} {n:5}  {} {}", c.kind, c.name);
        }
        return Ok(());
    }
    // --work-left [--reached FILE]: per owner, the lines left with a rough hours-left (600 lines an
    // hour), beside the reached (a) forwards (a discovery run's discovery.tsv), the copied
    // constants and the startup initializer modules (the coordinator's load balancing, Dec 10).
    if args.iter().any(|a| a == "--work-left") {
        let left = remaining(&src, &on, &pending, &fns)?;
        let reached_file = args
            .iter()
            .position(|a| a == "--reached")
            .and_then(|i| args.get(i + 1));
        let mut tests: BTreeSet<String> = BTreeSet::new();
        let mut inits: BTreeMap<String, usize> = BTreeMap::new();
        if let Some(f) = reached_file {
            for l in std::fs::read_to_string(f)
                .map_err(|e| format!("{f}: {e}"))?
                .lines()
            {
                let cols: Vec<&str> = l.split('\t').collect();
                if cols.len() < 3 {
                    continue;
                }
                tests.insert(cols[0].trim_end_matches("___boxed").to_string());
                if cols[0].starts_with("meta_initialize_") {
                    *inits.entry(cols[2].to_string()).or_default() += 1;
                }
            }
        }
        let (ported, _) = port_entries(&root);
        // Policy-held entries are not work left to rebalance (the coordinator, Dec 10): perf holds
        // (`# compiled (hot accessor …)`, `# pending (perf …)`, hot-from-compiled, net loss,
        // mathlib/startup) and lean-derive's derived instances; their symbols leave the reached
        // counts.
        let held: BTreeSet<String> = policy_held(&root)
            .iter()
            .map(|n| crate::refscan::c_symbol(n))
            .collect();
        let mut fwd: BTreeMap<String, usize> = BTreeMap::new();
        let mut consts: BTreeMap<String, usize> = BTreeMap::new();
        if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
            for d in dirs.flatten() {
                if let Ok(t) = std::fs::read_to_string(d.path().join("src/gen/exports.rs")) {
                    for (m, s) in crate::originals::unported_forwards(&t, &ported) {
                        if tests.contains(&s) && !held.contains(&s) {
                            *fwd.entry(crate::porting::owner(&m).to_string())
                                .or_default() += 1;
                        }
                    }
                    for (m, _, _) in crate::originals::copied_globals(&t) {
                        *consts
                            .entry(crate::porting::owner(&m).to_string())
                            .or_default() += 1;
                    }
                }
            }
        }
        let mut rows: Vec<(&String, usize)> = left
            .iter()
            .map(|(o, l)| (o, l.module_lines + l.decl_lines))
            .collect();
        rows.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
        println!(
            "Work left per owner at {head} (hours: lines left at 600 an hour; flagged under 2 hours{}):\n\n| owner | lines left | ~hours | reached (a) forwards | copied constants | startup init modules |\n|---|--:|--:|--:|--:|--:|",
            reached_file.map_or(String::new(), |f| format!("; reached and startup from {f}"))
        );
        for (o, n) in rows {
            let h = n as f64 / 600.0;
            println!(
                "| {o}{} | {n} | {h:.1} | {} | {} | {} |",
                if h < 2.0 { " ⚑" } else { "" },
                fwd.get(o).copied().unwrap_or(0),
                consts.get(o).copied().unwrap_or(0),
                inits.get(o).copied().unwrap_or(0)
            );
        }
        return Ok(());
    }
    // --modules OWNER[,OWNER...]: those owners' modules with code left, most lines first.
    if let Some(owners) = args
        .iter()
        .position(|a| a == "--modules")
        .and_then(|i| args.get(i + 1))
    {
        let owners: Vec<&str> = owners.split(',').collect();
        let mut rows: Vec<(String, String, &str, usize)> = vec![];
        for m in crate::porting::collect(&src)? {
            let owner = crate::porting::owner(&m.name);
            if !owners.contains(&owner) {
                continue;
            }
            let text = std::fs::read_to_string(src.join(&m.rel)).map_err(|e| e.to_string())?;
            let code = code_lines(&text);
            let decls = ilean_decls(&m.rel);
            let cs: Vec<_> = chunks(&text)
                .into_iter()
                .filter(|c| !no_code(c) && !codeless(c, &m.name, &m.rel, &src, &decls))
                .collect();
            // As `--module` judges them (an `@[implemented_by f]` declaration takes f's status).
            let st: Vec<Status> = cs
                .iter()
                .map(|c| decl_status(c, &m.name, &decls, &on, &pending, &fns))
                .collect();
            let left: usize = cs
                .iter()
                .zip(&st)
                .filter(|(_, s)| **s == Status::Left)
                .map(|(c, _)| code.range(c.start..=c.end).count())
                .sum();
            if left == 0 {
                continue;
            }
            let kind = if st.iter().all(|s| *s == Status::Left) {
                "unported"
            } else {
                "partly ported"
            };
            rows.push((owner.to_string(), m.name.clone(), kind, left));
        }
        rows.sort_by(|a, b| a.0.cmp(&b.0).then(b.3.cmp(&a.3)));
        println!("| owner | module | state | lines left |\n|---|---|---|--:|");
        for (o, m, k, n) in rows {
            println!("| {o} | {m} | {k} | {n} |");
        }
        return Ok(());
    }
    let left = remaining(&src, &on, &pending, &fns)?;
    print!("{}", table(&left, &head));
    let index = if args.iter().any(|a| a == "--by-kind" || a == "--wip") {
        decl_index(&src)?
    } else {
        BTreeMap::new()
    };
    // --by-kind: the declarations left in partly ported modules, by kind, per owner.
    if args.iter().any(|a| a == "--by-kind") {
        let derived = derived_forwards(&root, &index);
        const KINDS: [&str; 5] = ["instance", "monad-generic", "private", "quotation", "other"];
        println!(
            "\nThe lines of the declarations left in partly ported modules, by kind (derived instances have no source: the last column counts their forwarded compiled declarations):\n\n| owner | instances | monad-generic | private | quotation-built | other | derived-instance forwards |\n|---|--:|--:|--:|--:|--:|--:|"
        );
        let mut rows: Vec<(&String, &Left)> = left.iter().collect();
        rows.sort_by_key(|(_, l)| std::cmp::Reverse(l.decl_lines));
        let mut tot = [0usize; 5];
        let mut tot_derived = 0;
        for (o, l) in rows {
            let cells: Vec<usize> = KINDS
                .iter()
                .map(|k| l.kinds.get(k).copied().unwrap_or(0))
                .collect();
            for (t, c) in tot.iter_mut().zip(&cells) {
                *t += c;
            }
            let d = derived.get(o).copied().unwrap_or(0);
            tot_derived += d;
            println!(
                "| {o} | {} | {} | {} | {} | {} | {d} |",
                cells[0], cells[1], cells[2], cells[3], cells[4]
            );
        }
        println!(
            "| **all** | {} | {} | {} | {} | {} | {tot_derived} |",
            tot[0], tot[1], tot[2], tot[3], tot[4]
        );
    }
    // --wip: the declarations written but not landed (entries of the remote's wip/* branches
    // that main's ports.txt files lack), per branch.
    if args.iter().any(|a| a == "--wip") {
        // Every entry of main's ports.txt files, active or commented in any form (pending, off for
        // performance, draft), read as the branches' are.
        let mut main_entries = BTreeSet::new();
        if let Ok(dirs) = std::fs::read_dir(root.join("crates")) {
            for d in dirs.flatten() {
                if let Ok(t) = crate::lean_export::ports_text(&d.path()) {
                    main_entries.extend(entry_names(&t));
                }
            }
        }
        let (rows, union) = wip_lines(&root, &index, &main_entries);
        println!(
            "\nWritten, not landed (entries of origin's wip/* branches that main lacks, with their source lines):\n\n| branch | declarations | lines |\n|---|--:|--:|"
        );
        let (mut d, mut n) = (0, 0);
        for (b, decls, lines) in &rows {
            println!("| {b} | {decls} | {lines} |");
            d += decls;
            n += lines;
        }
        println!(
            "| sum over branches | {d} | {n} |\n| **distinct (branches overlap)** | {} | {} |",
            union.len(),
            union.iter().map(|x| index[x].1).sum::<usize>()
        );
    }
    Ok(())
}

/// The declarations a ports.txt names, active or commented in any form (pending, off for
/// performance, draft).
pub fn entry_names(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for l in text.lines().map(str::trim) {
        let entry = match crate::perf_ports::classify(l) {
            Some((_, entry)) => entry,
            None => match l.split_once("# pending (batch off until the landing gate): ") {
                Some((_, e)) => e,
                None if l.is_empty() || l.starts_with('#') => continue,
                None => l,
            },
        };
        if let Some((lean, _)) = entry.split_once('=') {
            out.insert(crate::port_context::display_name(lean.trim()).to_string());
        }
    }
    out
}

/// The entries (active or pending) of each `origin/wip/*` branch's ports.txt files that
/// `main_entries` lacks: per branch, how many have a source declaration in `index`, and their
/// code lines.
pub fn wip_lines(
    root: &Path,
    index: &BTreeMap<String, (String, usize)>,
    main_entries: &BTreeSet<String>,
) -> (Vec<(String, usize, usize)>, BTreeSet<String>) {
    let mut union = BTreeSet::new();
    let git = |args: &[&str]| -> String {
        std::process::Command::new("git")
            .args(args)
            .current_dir(root)
            .output()
            .map(|o| String::from_utf8_lossy(&o.stdout).to_string())
            .unwrap_or_default()
    };
    let auth = crate::push::auth_options();
    let mut f: Vec<&str> = auth.iter().map(|s| s.as_str()).collect();
    f.extend([
        "fetch",
        "-q",
        "origin",
        "+refs/heads/wip/*:refs/remotes/origin/wip/*",
    ]);
    let _ = git(&f);
    let mut out = vec![];
    for r in git(&[
        "for-each-ref",
        "--format=%(refname:short)",
        "refs/remotes/origin/wip/",
    ])
    .lines()
    {
        let mut seen = BTreeSet::new();
        for path in git(&["ls-tree", "-r", "--name-only", r, "--", "crates"])
            .lines()
            .filter(|p| p.ends_with("/ports.txt"))
        {
            for l in git(&["show", &format!("{r}:{path}")])
                .lines()
                .map(str::trim)
            {
                let l = match l.split_once("# pending (batch off until the landing gate): ") {
                    Some((_, l)) => l,
                    None => match crate::perf_ports::classify(l) {
                        Some((_, entry)) => entry,
                        None if l.is_empty() || l.starts_with('#') => continue,
                        None => l,
                    },
                };
                if let Some((lean, _)) = l.split_once('=') {
                    let name = crate::port_context::display_name(lean.trim()).to_string();
                    if !main_entries.contains(&name) && index.contains_key(&name) {
                        seen.insert(name);
                    }
                }
            }
        }
        let lines = seen.iter().map(|n| index[n].1).sum();
        union.extend(seen.iter().cloned());
        out.push((
            r.trim_start_matches("origin/").to_string(),
            seen.len(),
            lines,
        ));
    }
    (out, union)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR26: the .ilean naming anonymous instances matches the sources: the release
    /// toolchain's for its own sources even when a local build exists, else the local build's
    /// (positive control), else the release's.
    #[test]
    fn the_ilean_matches_the_sources() {
        let d = std::env::temp_dir().join(format!("slean-ilean-{}", std::process::id()));
        let local = d.join("local");
        std::fs::create_dir_all(local.join("Lean")).unwrap();
        std::fs::write(local.join("Lean/Environment.ilean"), "{}").unwrap();
        let sys = d.join("sys");
        let rel = "Lean/Environment.lean";
        assert_eq!(
            super::ilean_path(&sys, &local, rel, false),
            local.join("Lean/Environment.ilean")
        );
        assert_eq!(
            super::ilean_path(&sys, &local, rel, true),
            sys.join("lib/lean/Lean/Environment.ilean")
        );
        assert_eq!(
            super::ilean_path(&sys, &d.join("none"), rel, false),
            sys.join("lib/lean/Lean/Environment.ilean")
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 040 FR26: an `@[extern]` opaque has no code to port; a plain opaque value does.
    #[test]
    fn extern_opaques_have_no_code() {
        let chunk = |name: &str, text: &str| crate::port_context::Chunk {
            name: name.to_string(),
            start: 1,
            end: 2,
            text: text.to_string(),
            kind: "opaque",
        };
        assert!(no_code(&chunk(
            "Lean.LLVM.createContext",
            "@[extern \"lean_llvm_create_context\"]\nopaque createContext : BaseIO (Context ctx)",
        )));
        assert!(no_code(&chunk(
            "Lean.Meta.Grind.mkEqProof",
            "@[extern \"lean_grind_mk_eq_proof\"] -- forward definition\nopaque mkEqProof (a b : Expr) : GoalM Expr",
        )));
        assert!(!no_code(&chunk("Lean.x", "opaque x : Nat")));
    }

    /// spec 040 FR26: a driver's port (a bin crate's Rust `main`, whose header names
    /// `src/LeanChecker.lean`) mirrors its module like a library port does; a Lean file outside
    /// the ported trees names no module.
    #[test]
    fn driver_ports_name_their_module() {
        assert_eq!(
            ported_modules("//! Port of lean4 `src/LeanChecker.lean` (v4.36.0).\n\nfn main() {}\n"),
            vec!["LeanChecker".to_string()]
        );
        assert_eq!(
            ported_modules("//! Port of `src/LeanIR.lean`.\n"),
            vec!["LeanIR".to_string()]
        );
        assert!(ported_modules("//! Reads `tests/Foo.lean`.\n").is_empty());
        // Positive control: a driver function in a file without the module header stays Left.
        let root = std::env::temp_dir().join(format!("slean-drivers-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("crates/a/src")).unwrap();
        std::fs::create_dir_all(root.join("crates/b/src")).unwrap();
        std::fs::write(
            root.join("crates/a/src/driver.rs"),
            "//! Port of lean4 `src/LeanChecker.lean`.\n\npub fn check_olean() {}\n",
        )
        .unwrap();
        std::fs::write(
            root.join("crates/b/src/other.rs"),
            "//! Unrelated helpers.\n\npub fn check_export() {}\n",
        )
        .unwrap();
        let fns = rust_fns(&root);
        let none = BTreeSet::new();
        assert_eq!(
            status("checkOlean", "LeanChecker", &none, &none, &fns),
            Status::Internal
        );
        assert_eq!(
            status("checkExport", "LeanChecker", &none, &none, &fns),
            Status::Left
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 040 FR33: a `# unreferenced (…): name` line (a private declaration the Rust engine
    /// spec 040 FR26: a declaration with no compiled symbol in its module's C is no code; one with
    /// a symbol, or exported under another name, is (positive controls); no C, no verdict.
    #[test]
    fn declarations_without_a_compiled_symbol_are_no_code() {
        let dir = std::env::temp_dir().join(format!("slean-codeless-{}", std::process::id()));
        let c_dir = dir.join("build/release/stage1/lib/temp");
        std::fs::create_dir_all(&c_dir).unwrap();
        std::fs::write(
            c_dir.join("M.c"),
            "LEAN_EXPORT lean_object* l_M_f(lean_object* x_1) {\nreturn x_1;\n}\n",
        )
        .unwrap();
        let src = dir.join("src");
        let chunk = |name: &str, text: &str| crate::port_context::Chunk {
            name: name.into(),
            start: 1,
            end: 1,
            text: text.into(),
            kind: "def",
        };
        let none = BTreeMap::new();
        assert!(!codeless(
            &chunk("M.f", "def f := 1"),
            "M",
            "M.lean",
            &src,
            &none
        ));
        assert!(codeless(
            &chunk("M.g", "def g := 1"),
            "M",
            "M.lean",
            &src,
            &none
        ));
        assert!(!codeless(
            &chunk("M.h", "@[export lean_h]\ndef h := 1"),
            "M",
            "M.lean",
            &src,
            &none
        ));
        assert!(!codeless(
            &chunk("N.g", "def g := 1"),
            "N",
            "N.lean",
            &src,
            &none
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// replaced, with refscan's evidence) counts as done; a plain comment does not.
    #[test]
    fn unreferenced_entries_count_as_done() {
        let root = std::env::temp_dir().join(format!("slean-unref-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("crates/x")).unwrap();
        std::fs::write(
            root.join("crates/x/ports.txt"),
            "# unreferenced (oracle refscan 0123abcd: no reference in slean or Mathlib's compiled code): _private.Lean.M.0.Lean.f\n# a comment: _private.Lean.M.0.Lean.g\n",
        )
        .unwrap();
        let (on, _) = port_entries(&root);
        assert!(on.contains(display_name("_private.Lean.M.0.Lean.f")));
        assert!(!on.contains(display_name("_private.Lean.M.0.Lean.g")));
        let _ = std::fs::remove_dir_all(&root);
    }

    /// spec 040 FR26: a private anonymous instance, resolved through the .ilean (which names it
    /// `_private.<M>.0.<name>`), takes the status of its display name: an unreferenced record or
    /// an entry of it counts.
    #[test]
    fn private_anonymous_instances_resolve_by_display_name() {
        let m = "Lake.CLI.Main";
        let decls: BTreeMap<usize, Vec<String>> = [(
            187,
            vec!["_private.Lake.CLI.Main.0.Lake.instMonadLiftLogIOCliStateM".to_string()],
        )]
        .into_iter()
        .collect();
        let on: BTreeSet<String> = ["Lake.instMonadLiftLogIOCliStateM".to_string()]
            .into_iter()
            .collect();
        let none = BTreeSet::new();
        let fns = BTreeMap::new();
        assert_eq!(
            chunk_status("Lake.<instance at line 187>", m, &decls, &on, &none, &fns),
            Status::On
        );
        assert_eq!(
            chunk_status("Lake.<instance at line 187>", m, &decls, &none, &none, &fns),
            Status::Left
        );
    }

    /// spec 040 FR26: an anonymous instance (port-context's `<ns>.<instance at line N>`) counts
    /// spec 040 FR26: an `@[implemented_by f]` declaration takes f's status (it has no compiled
    /// spec 040 FR26: a private declaration's entry (its mangled `_private.<module>.0.` name)
    /// counts for it, and an instance of a Prop-valued class has no code (server, Dec 10).
    #[test]
    fn private_entries_and_prop_instances_count() {
        let m = "Lean.Server.Rpc.Deriving";
        let on: BTreeSet<String> =
            ["_private.Lean.Server.Rpc.Deriving.0.Lean.Server.instCoeX".to_string()]
                .into_iter()
                .collect();
        let (none, fns) = (BTreeSet::new(), BTreeMap::new());
        assert_eq!(
            status("Lean.Server.instCoeX", m, &on, &none, &fns),
            Status::On
        );
        assert_eq!(
            status(
                "_private.Lean.Server.Rpc.Deriving.0.Lean.Server.instCoeX",
                m,
                &on,
                &none,
                &fns
            ),
            Status::On
        );
        let inst = |text: &str| crate::port_context::Chunk {
            name: "Lean.Server.<instance at line 197>".to_string(),
            start: 197,
            end: 198,
            text: text.to_string(),
            kind: "instance",
        };
        assert!(no_code(&inst(
            "instance : Nonempty (RpcEncodable α) :=\n  ⟨default⟩"
        )));
        assert!(!no_code(&inst(
            "instance : Inhabited (RpcEncodable α) :=\n  ⟨default⟩"
        )));
        // Std.Iterators.Finite and Productive are Prop-valued (server, Dec 10: the persistent hash
        // map iterator's `instFinite`).
        assert!(no_code(&inst(
            "instance instFinite : Finite (Zipper α β) Id :=\n  .of_finitenessRelation instFinitenessRelation"
        )));
    }

    /// spec 040 FR26: an anonymous instance whose declaration range starts at its attributes, on a
    /// line above the `instance` keyword, still resolves (lake-config, Dec 10: EStateT's
    /// `@[always_inline]` instances).
    #[test]
    fn anonymous_instances_resolve_from_their_attributes() {
        let decls: BTreeMap<usize, Vec<String>> =
            [(189, vec!["Lake.EStateT.instMonad".to_string()])]
                .into_iter()
                .collect();
        let on: BTreeSet<String> = ["Lake.EStateT.instMonad".to_string()].into_iter().collect();
        let (none, fns) = (BTreeSet::new(), BTreeMap::new());
        let m = "Lake.Util.EStateT";
        let name = "Lake.EStateT.<instance at line 190>";
        assert_eq!(
            chunk_status(name, m, &decls, &on, &none, &fns),
            Status::Left
        );
        assert_eq!(
            chunk_status_from(name, Some(189), m, &decls, &on, &none, &fns),
            Status::On
        );
    }

    /// spec 040 FR26: a declaration its module's export block still forwards to the compiled
    /// original is not Internal, whatever a doc comment names (kernel-perf, Dec 10).
    #[test]
    fn forwarded_declarations_are_not_internal() {
        let root = std::env::temp_dir().join(format!("slean-rem-fwd-{}", std::process::id()));
        std::fs::create_dir_all(root.join("crates/slean-lean/src/gen")).unwrap();
        std::fs::create_dir_all(root.join("crates/slean-lean/src/sym")).unwrap();
        std::fs::write(
            root.join("crates/slean-lean/src/gen/exports.rs"),
            "lean_obj::export! {\n    module sym_m = \"Lean.Meta.Sym.SymM\";\n    forward [\n        l_Lean_Meta_Sym_SymM_run(O) -> O; // Lean.Meta.Sym.SymM.run def (@& TObject) : TObject\n        l_Lean_Meta_Sym_SymM_run___redArg(O) -> O; // Lean.Meta.Sym.SymM.run._redArg def (@& TObject) : TObject\n    ];\n}\n",
        )
        .unwrap();
        std::fs::write(
            root.join("crates/slean-lean/src/sym/sym_m.rs"),
            "//! Port of `src/Lean/Meta/Sym/SymM.lean`.\n/// `SymM.run` stays Lean's (forwarded).\nfn share() {}\n",
        )
        .unwrap();
        let fwd = forwarded_names(&root);
        assert_eq!(fwd.get("Lean.Meta.Sym.SymM").map(|s| s.len()), Some(1));
        let fns = rust_fns(&root);
        let (none, on) = (BTreeSet::new(), BTreeSet::new());
        assert_eq!(
            status(
                "Lean.Meta.Sym.SymM.run",
                "Lean.Meta.Sym.SymM",
                &on,
                &none,
                &fns
            ),
            Status::Left
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// code of its own), and a type-valued `opaque` has no code at all (server, Dec 10).
    #[test]
    fn implemented_by_takes_its_implementations_status() {
        let chunk = |name: &str, text: &str| crate::port_context::Chunk {
            name: name.to_string(),
            start: 1,
            end: 2,
            text: text.to_string(),
            kind: "opaque",
        };
        let on: BTreeSet<String> = ["Lean.Elab.Do.DoOpsRef.toDoOpsImpl".to_string()]
            .into_iter()
            .collect();
        let none = BTreeSet::new();
        let (fns, decls) = (BTreeMap::new(), BTreeMap::new());
        let m = "Lean.Elab.Do.Basic";
        let g = chunk(
            "Lean.Elab.Do.DoOpsRef.toDoOps",
            "@[implemented_by DoOpsRef.toDoOpsImpl]\nopaque DoOpsRef.toDoOps (r : DoOpsRef) : DoOps",
        );
        assert_eq!(decl_status(&g, m, &decls, &on, &none, &fns), Status::On);
        assert!(!no_code(&g));
        let h = chunk("Lean.Elab.Do.h", "@[implemented_by hImpl]\nopaque h : Nat");
        assert_eq!(decl_status(&h, m, &decls, &on, &none, &fns), Status::Left);
        let t = chunk(
            "Lean.Server.Overview.NestedType",
            "opaque NestedType (ts : Array Type) : Type",
        );
        assert!(no_code(&t));
        assert!(!no_code(&chunk("Lean.x", "opaque x : Nat")));
        // spec 040 FR26: a noncomputable declaration has no compiled code (positive control: the
        // same def without the modifier counts).
        let def = |text: &str| crate::port_context::Chunk {
            name: "Lake.Workspace.ofSize".to_string(),
            start: 1,
            end: 2,
            text: text.to_string(),
            kind: "def",
        };
        assert!(no_code(&def(
            "noncomputable def Workspace.ofSize (n : Nat) (h : 0 < n) : Workspace := {}"
        )));
        assert!(!no_code(&def(
            "def Workspace.ofSize (n : Nat) (h : 0 < n) : Workspace := {}"
        )));
    }

    /// with the status of the declarations its line starts in the .ilean (`instToJsonX`), not as
    /// left (server, Dec 10).
    #[test]
    fn anonymous_instances_resolve_to_their_generated_names() {
        let decls: BTreeMap<usize, Vec<String>> =
            [(20, vec!["Lean.Lsp.instFileSourceX".to_string()])]
                .into_iter()
                .collect();
        let on: BTreeSet<String> = ["Lean.Lsp.instFileSourceX".to_string()]
            .into_iter()
            .collect();
        let none = BTreeSet::new();
        let fns = BTreeMap::new();
        let m = "Lean.Server.FileSource";
        assert_eq!(
            chunk_status(
                "Lean.Lsp.<instance at line 20>",
                m,
                &decls,
                &on,
                &none,
                &fns
            ),
            Status::On
        );
        assert_eq!(
            chunk_status(
                "Lean.Lsp.<instance at line 23>",
                m,
                &decls,
                &on,
                &none,
                &fns
            ),
            Status::Left
        );
        assert_eq!(
            chunk_status("Lean.Lsp.instFileSourceX", m, &decls, &on, &none, &fns),
            Status::On
        );
    }

    /// spec 040 FR26: a declaration is ported when an active entry names it (on), a pending
    /// entry does, or a Rust function of a file porting its module mirrors its name
    /// (Rust-internal); a module with none counts whole; in the others each declaration left
    /// counts its own code lines.
    #[test]
    fn remaining_work_counts_modules_and_declarations() {
        let dir = std::env::temp_dir().join(format!("slean-remaining-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("Lean")).unwrap();
        std::fs::create_dir_all(dir.join("lake/Lake")).unwrap();
        // The roots and drivers the module scan expects (Init and Std are left out of the count).
        for f in [
            "Init.lean",
            "Std.lean",
            "lake/Lake.lean",
            "LeanExport.lean",
            "lake/LakeMain.lean",
            "LeanChecker.lean",
            "Leanc.lean",
            "LeanIR.lean",
        ] {
            std::fs::write(dir.join(f), "").unwrap();
        }
        std::fs::write(dir.join("Lean.lean"), "import Lean.A\nimport Lean.B\n").unwrap();
        std::fs::write(
            dir.join("Lean/A.lean"),
            "namespace Lean\n\ndef f (x : Nat) : Nat :=\n  x + 1\n\ndef g : Nat := 2\n\ndef isHelper? : Nat := 3\n\ndef k : Nat := 4\n\nend Lean\n",
        )
        .unwrap();
        std::fs::write(dir.join("Lean/B.lean"), "def h : Nat := 3\n").unwrap();
        let on: BTreeSet<String> = ["Lean.f".to_string()].into_iter().collect();
        let pending: BTreeSet<String> = ["Lean.g".to_string()].into_iter().collect();
        // A Rust file whose header names Lean/A.lean defines `is_helper_q`.
        let text = "//! Port of `Lean.A` (`src/Lean/A.lean`).\n\npub fn is_helper_q() {}\n";
        assert_eq!(ported_modules(text), vec!["Lean.A".to_string()]);
        let fns: BTreeMap<String, BTreeSet<String>> = [(
            "Lean.A".to_string(),
            ["ishelperq".to_string()].into_iter().collect(),
        )]
        .into_iter()
        .collect();
        let left = remaining(&dir, &on, &pending, &fns).unwrap();
        let all: Left = left.values().fold(Left::default(), |mut t, l| {
            t.modules += l.modules;
            t.module_lines += l.module_lines;
            t.decls += l.decls;
            t.decl_lines += l.decl_lines;
            t.on_lines += l.on_lines;
            t.pending_lines += l.pending_lines;
            t.internal_lines += l.internal_lines;
            t
        });
        // In Lean/A.lean: f on (2 lines), g pending, isHelper? Rust-internal, k left (1 line
        // each); Lean/B.lean (and the empty roots) count as unported modules.
        assert_eq!(
            (
                all.on_lines,
                all.pending_lines,
                all.internal_lines,
                all.decls,
                all.decl_lines
            ),
            (2, 1, 1, 1, 1)
        );
        assert_eq!(all.module_lines, 1, "{all:?}");
    }
}

/// The Lean names of policy-held entries across the crates' ports.txt: perf holds and derived
/// instances, which the work-left table does not count as work to rebalance.
pub fn policy_held(root: &Path) -> BTreeSet<String> {
    const MARKERS: &[&str] = &[
        "# compiled (",
        "# pending (perf",
        "# pending (hot",
        "# pending (net loss",
        "# pending (mathlib/startup",
        "# pending (derived instances",
    ];
    let mut out = BTreeSet::new();
    let Ok(dirs) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for d in dirs.flatten() {
        let Ok(text) = crate::lean_export::ports_text(&d.path()) else {
            continue;
        };
        for l in text.lines().map(str::trim) {
            if MARKERS.iter().any(|m| l.starts_with(m))
                && let Some((_, rest)) = l.split_once("): ")
                && let Some((lean, _)) = rest.split_once('=')
            {
                out.insert(lean.trim().to_string());
            }
        }
    }
    out
}

/// The `l_` symbols a module's compiled C defines (functions and static data), cached per file;
/// `None` when the C is absent (no Lean build: nothing can be told).
fn compiled_symbols(src: &Path, rel: &str) -> Option<std::rc::Rc<BTreeSet<String>>> {
    thread_local! {
        static CACHE: std::cell::RefCell<BTreeMap<String, Option<std::rc::Rc<BTreeSet<String>>>>> =
            Default::default();
    }
    let rel_c = rel
        .strip_prefix("lake/")
        .unwrap_or(rel)
        .replace(".lean", ".c");
    let path = src
        .parent()?
        .join("build/release/stage1/lib/temp")
        .join(&rel_c);
    let key = path.display().to_string();
    if let Some(v) = CACHE.with(|c| c.borrow().get(&key).cloned()) {
        return v;
    }
    let v = std::fs::read_to_string(&path).ok().map(|text| {
        let mut set = BTreeSet::new();
        for l in text.lines() {
            if l.starts_with(' ') || l.starts_with('\t') || l.starts_with('#') {
                continue;
            }
            let head = if l.trim_end().ends_with('{') {
                l
            } else if let Some((lhs, _)) = l.split_once(" = ") {
                lhs
            } else {
                continue;
            };
            if let Some(i) = head.find("l_") {
                let s: String = head[i..]
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                set.insert(s);
            }
        }
        std::rc::Rc::new(set)
    });
    // Without the module's C (a toolchain checkout, not a Lean build: the lander's box), the
    // toolchain's shared libraries' exported symbols stand in (every compiled declaration's
    // `l_…` symbol is exported).
    let v = v.or_else(|| shared_symbols(src));
    CACHE.with(|c| c.borrow_mut().insert(key, v.clone()));
    v
}

/// The `l_…` symbols the toolchain's shared libraries (`lib/lean/*.so`, next to `src/lean`)
/// export, once per process.
fn shared_symbols(src: &Path) -> Option<std::rc::Rc<BTreeSet<String>>> {
    thread_local! {
        static SHARED: std::cell::RefCell<Option<Option<std::rc::Rc<BTreeSet<String>>>>> =
            const { std::cell::RefCell::new(None) };
    }
    if let Some(v) = SHARED.with(|s| s.borrow().clone()) {
        return v;
    }
    let lib = src.parent()?.parent()?.join("lib/lean");
    let mut set = BTreeSet::new();
    for e in std::fs::read_dir(&lib).ok()?.flatten() {
        let p = e.path();
        if !p.to_string_lossy().contains(".so") {
            continue;
        }
        if let Ok(o) = std::process::Command::new("nm")
            .args(["-D", "--defined-only"])
            .arg(&p)
            .output()
        {
            for l in String::from_utf8_lossy(&o.stdout).lines() {
                if let Some(s) = l.split_whitespace().nth(2)
                    && s.starts_with("l_")
                {
                    set.insert(s.to_string());
                }
            }
        }
    }
    let v = (!set.is_empty()).then(|| std::rc::Rc::new(set));
    SHARED.with(|s| *s.borrow_mut() = Some(v.clone()));
    v
}

/// spec 040 FR26: a declaration with no compiled code: none of its names (an anonymous
/// instance's through the .ilean) has a symbol in its module's compiled C (build, Dec 10:
/// FamilyDef's Prop instances and a `Nonempty` instance with nested binders counted Left).
/// Without the C (no Lean build), the toolchain's shared libraries' exported symbols stand in.
pub fn codeless(
    c: &crate::port_context::Chunk,
    module: &str,
    rel: &str,
    src: &Path,
    decls: &BTreeMap<usize, Vec<String>>,
) -> bool {
    // An `@[export X]` or `@[extern …]` declaration compiles under another symbol (or none of its
    // own): never judged codeless here (Kernel.Environment.find? is `lean_kernel_find`).
    if c.text.lines().any(|l| {
        l.trim_start().starts_with("@[") && (l.contains("export ") || l.contains("extern"))
    }) {
        return false;
    }
    let Some(syms) = compiled_symbols(src, rel) else {
        return false;
    };
    let names: Vec<String> = match c
        .name
        .split("<instance at line ")
        .nth(1)
        .and_then(|r| r.trim_end_matches('>').parse::<usize>().ok())
    {
        Some(line) => decls
            .range(c.start.min(line)..=line)
            .flat_map(|(_, v)| v.iter().cloned())
            .collect(),
        None if c.name.contains('<') => return false,
        None => vec![c.name.clone()],
    };
    if names.is_empty() {
        return false;
    }
    !names.iter().any(|n| {
        [n.clone(), format!("_private.{module}.0.{n}")]
            .iter()
            .any(|full| {
                let sym = crate::refscan::c_symbol(full);
                syms.contains(&sym)
                    || syms
                        .range(format!("{sym}___")..)
                        .next()
                        .is_some_and(|s| s.starts_with(&format!("{sym}___")))
            })
    })
}

#[cfg(test)]
mod guillemet_tests {
    use std::collections::{BTreeMap, BTreeSet};

    /// spec 040 FR26: a source name escaped with guillemets matches the entry's plain name
    /// (positive control: an unported escaped name stays left).
    #[test]
    fn escaped_source_names_match_plain_entries() {
        let on: BTreeSet<String> = ["Lean.Parser.Attr.tactic_alt".to_string()].into();
        let none = BTreeSet::new();
        let fns = BTreeMap::new();
        assert_eq!(
            super::status(
                "Lean.Parser.Attr.«tactic_alt»",
                "Lean.Parser.Attr",
                &on,
                &none,
                &fns
            ),
            super::Status::On
        );
        assert_eq!(
            super::status(
                "Lean.Parser.Attr.«tactic_tag»",
                "Lean.Parser.Attr",
                &on,
                &none,
                &fns
            ),
            super::Status::Left
        );
    }
}
