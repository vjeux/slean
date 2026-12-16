//! `cargo xtask porting`: PORTING.md, the inventory of Lean v4.36.0's Lean-written
//! implementation for the module-by-module port to Rust: sizes per area, import layers, and the
//! C++ for comparison.

use crate::util::{self, Args};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  porting [--lean-src DIR] [--out FILE] [--check] [--owner NAME]
      Regenerate PORTING.md from Lean's sources (default: v4.36.0 as released, from a git worktree
      target/lean4-pristine of the target/lean4 checkout, whatever patches that carries): modules and lines of the Lean-written implementation per area,
      the import layers between areas, and Lean's C++ for comparison. --check fails if the file
      is out of date. --owner prints that owner's modules in import order (layer, code lines,
      module, ported or not per target/slean/ported.txt) instead.
";

/// A Lean module of Lean's own sources.
pub(crate) struct Module {
    pub(crate) name: String,
    /// Path relative to the source root, e.g. `Lean/Elab/Term.lean`.
    pub(crate) rel: String,
    lines: usize,
    /// Lines with code: at least one token that is not a comment or doc comment.
    pub(crate) code: usize,
    imports: Vec<String>,
    /// Has `prelude`: imports nothing implicitly (not even `Init`).
    prelude: bool,
}

/// The source roots of Lean's Lean code: (directory under src, module prefix, root module file).
const ROOTS: &[(&str, &str)] = &[
    ("Init", "Init.lean"),
    ("Std", "Std.lean"),
    ("Lean", "Lean.lean"),
    ("lake/Lake", "lake/Lake.lean"),
    ("LeanExport", "LeanExport.lean"),
];

/// Single-file executables' drivers.
const DRIVERS: &[&str] = &[
    "lake/LakeMain.lean",
    "LeanChecker.lean",
    "Leanc.lean",
    "LeanIR.lean",
];

/// Areas are directories; one with more code lines than this is broken down into its children.
const SPLIT_ABOVE: usize = 12_000;

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["lean-src", "out", "owner"])?;
    args.check(&["lean-src", "out", "check", "owner"])?;
    let root = util::repo_root();
    let src = match args.value("lean-src") {
        Some(s) => PathBuf::from(s),
        None => pristine_sources(&root)?,
    };
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or(root.join("PORTING.md"));
    if let Some(who) = args.value("owner") {
        return list_owner(&src, who);
    }
    let text = generate(&src)?;
    if args.has("check") {
        let old = std::fs::read_to_string(&out).unwrap_or_default();
        if old != text {
            return Err(format!(
                "{} is out of date: run `cargo xtask porting`",
                out.display()
            ));
        }
        return Ok(());
    }
    std::fs::write(&out, text).map_err(|e| format!("{}: {e}", out.display()))?;
    eprintln!("porting: wrote {}", out.display());
    Ok(())
}

fn read_module(src: &Path, rel: &str) -> Result<Module, String> {
    let path = src.join(rel);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let lines = text.lines().count();
    let mut code_lines = BTreeSet::new();
    for t in crate::lean_scan::tokenize(&text) {
        if !matches!(t.tok, crate::lean_scan::Tok::Doc(_)) {
            code_lines.insert(t.line);
        }
    }
    let name = module_name(rel);
    Ok(Module {
        name,
        rel: rel.to_string(),
        lines,
        code: code_lines.len(),
        imports: imports(&text),
        prelude: text
            .lines()
            .any(|l| l.split("--").next().unwrap_or("").trim() == "prelude"),
    })
}

/// `Lean/Elab/Term.lean` → `Lean.Elab.Term`; `lake/Lake/Build.lean` → `Lake.Build`.
fn module_name(rel: &str) -> String {
    let rel = rel.strip_prefix("lake/").unwrap_or(rel);
    rel.trim_end_matches(".lean").replace('/', ".")
}

/// The modules a file imports: its header's `import` commands, with any `public`, `meta`,
/// `private` and `all` keywords.
fn imports(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_comment = 0usize;
    for line in text.lines() {
        // Without a trailing line comment (`module -- shake: keep-all`).
        let l = line.split("--").next().unwrap_or("").trim();
        let raw = line.trim();
        // Block comments in the header (copyright notices).
        if in_comment > 0 || raw.starts_with("/-") {
            in_comment += raw.matches("/-").count();
            in_comment = in_comment.saturating_sub(raw.matches("-/").count());
            continue;
        }
        if l.is_empty() || l == "module" || l == "prelude" {
            continue;
        }
        let mut words: Vec<&str> = l.split_whitespace().collect();
        while let Some(w) = words.first() {
            if matches!(*w, "public" | "meta" | "private") {
                words.remove(0);
            } else {
                break;
            }
        }
        if words.first() != Some(&"import") {
            break;
        }
        out.extend(
            words[1..]
                .iter()
                .filter(|w| **w != "all")
                .map(|w| w.to_string()),
        );
    }
    out
}

pub(crate) fn collect(src: &Path) -> Result<Vec<Module>, String> {
    let mut modules = Vec::new();
    for (dir, root_file) in ROOTS {
        modules.push(read_module(src, root_file)?);
        let mut files = Vec::new();
        util::walk(&src.join(dir), &mut files);
        files.sort();
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "lean"))
        {
            let rel = f.strip_prefix(src).unwrap().to_string_lossy().to_string();
            modules.push(read_module(src, &rel)?);
        }
    }
    for d in DRIVERS {
        modules.push(read_module(src, d)?);
    }
    Ok(modules)
}

/// The directory a module belongs to: `Lean/Elab/Term.lean` → `Lean/Elab`; the root module of
/// a directory (`Lean/Elab.lean`, `Lean.lean`, `lake/Lake.lean`) → that directory; the
/// executables' drivers → `(drivers)`.
fn dir_of(rel: &str, dirs: &BTreeSet<String>) -> String {
    if DRIVERS.contains(&rel) {
        return "(drivers)".into();
    }
    let no_ext = rel.trim_end_matches(".lean");
    if dirs.contains(no_ext) {
        return no_ext.to_string();
    }
    no_ext
        .rsplit_once('/')
        .map(|(parent, _)| parent.to_string())
        .unwrap_or_default()
}

/// The area of each module: its directory, broken down while an area is larger than
/// `SPLIT_ABOVE` code lines. The files directly in a split directory form `<dir>/*.lean`.
fn areas(modules: &[Module]) -> BTreeMap<String, String> {
    let mut dirs = BTreeSet::new();
    for m in modules {
        let mut p = m.rel.as_str();
        while let Some((parent, _)) = p.rsplit_once('/') {
            dirs.insert(parent.to_string());
            p = parent;
        }
    }
    // Code lines per directory, cumulative.
    let mut size: BTreeMap<String, usize> = BTreeMap::new();
    for m in modules {
        let dir = dir_of(&m.rel, &dirs);
        let parts: Vec<&str> = dir.split('/').collect();
        for i in 1..=parts.len() {
            *size.entry(parts[..i].join("/")).or_default() += m.code;
        }
    }
    let has_children = |d: &str| {
        let prefix = format!("{d}/");
        dirs.iter().any(|k| k.starts_with(&prefix))
    };
    let mut out = BTreeMap::new();
    for m in modules {
        let dir = dir_of(&m.rel, &dirs);
        let parts: Vec<&str> = dir.split('/').collect();
        // Start at the top directory (`lake/Lake` for Lake), descend while the area is too big;
        // `Init` and `Std` stay whole here.
        let mut depth = if parts[0] == "lake" {
            2.min(parts.len())
        } else {
            1
        };
        let splittable = parts[0] == "Lean" || parts[0] == "lake";
        while splittable && depth < parts.len() && size[&parts[..depth].join("/")] > SPLIT_ABOVE {
            depth += 1;
        }
        let area = parts[..depth].join("/");
        let area = if splittable
            && depth == parts.len()
            && size[&area] > SPLIT_ABOVE
            && has_children(&area)
        {
            format!("{area}/*.lean")
        } else {
            area
        };
        out.insert(m.name.clone(), area);
    }
    out
}

fn generate(src: &Path) -> Result<String, String> {
    let modules = collect(src)?;
    // Every module imports something, unless it is a `prelude` module: an empty list is a header
    // the parser did not understand.
    let bad: Vec<&str> = modules
        .iter()
        .filter(|m| m.imports.is_empty() && !m.prelude)
        .map(|m| m.rel.as_str())
        .collect();
    if !bad.is_empty() {
        return Err(format!("no imports found in: {}", bad.join(", ")));
    }
    let area_of = areas(&modules);
    let by_name: BTreeMap<&str, &Module> = modules.iter().map(|m| (m.name.as_str(), m)).collect();

    // Per area: modules, lines, code lines.
    #[derive(Default)]
    struct Stat {
        modules: usize,
        lines: usize,
        code: usize,
    }
    let mut stats: BTreeMap<String, Stat> = BTreeMap::new();
    for m in &modules {
        let s = stats.entry(area_of[&m.name].clone()).or_default();
        s.modules += 1;
        s.lines += m.lines;
        s.code += m.code;
    }

    // Import layers: a module's layer is 1 + the largest layer of what it imports.
    let mut layer: BTreeMap<String, usize> = BTreeMap::new();
    fn layer_of<'a>(
        name: &'a str,
        by_name: &BTreeMap<&'a str, &'a Module>,
        layer: &mut BTreeMap<String, usize>,
        stack: &mut Vec<&'a str>,
    ) -> usize {
        if let Some(l) = layer.get(name) {
            return *l;
        }
        let Some(m) = by_name.get(name) else { return 0 };
        if stack.contains(&name) {
            return 0;
        }
        stack.push(name);
        let l = m
            .imports
            .iter()
            .map(|i| layer_of(i, by_name, layer, stack) + 1)
            .max()
            .unwrap_or(0);
        stack.pop();
        layer.insert(name.to_string(), l);
        l
    }
    for m in &modules {
        layer_of(&m.name, &by_name, &mut layer, &mut Vec::new());
    }

    // Area graph: area → areas it imports (outside itself).
    let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for m in &modules {
        let a = &area_of[&m.name];
        let entry = deps.entry(a.clone()).or_default();
        for i in &m.imports {
            if let Some(b) = area_of.get(i)
                && b != a
            {
                entry.insert(b.clone());
            }
        }
    }
    // An area's median module layer: areas with low layers import little and can be ported
    // first. (Directories mix low- and high-level modules, so areas import each other in
    // cycles; module layers are exact.)
    let mut area_layers: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for m in &modules {
        area_layers
            .entry(area_of[&m.name].clone())
            .or_default()
            .push(layer[&m.name]);
    }
    for ls in area_layers.values_mut() {
        ls.sort();
    }
    let median = |a: &str| {
        let ls = &area_layers[a];
        ls[ls.len() / 2]
    };

    let total = |pred: &dyn Fn(&str) -> bool| -> (usize, usize, usize) {
        modules
            .iter()
            .filter(|m| pred(&m.rel))
            .fold((0, 0, 0), |a, m| (a.0 + 1, a.1 + m.lines, a.2 + m.code))
    };
    let mut md = String::new();
    let _ = writeln!(md, "# Porting Lean to Rust\n");
    let _ = writeln!(
        md,
        "Generated by `cargo xtask porting` from Lean v4.36.0's sources (`target/lean4/src`); do not edit by hand.\n"
    );
    let _ = writeln!(
        md,
        "slean ports Lean's whole implementation to Rust, module by module and faithfully (the approach of TypeScript's port to Go): each Rust module replaces a compiled Lean module behind the same C symbols and `@[export]`s, on Lean's own objects wherever Lean code can see them, so the mixed system always runs and the oracle checks every step. `Init` and `Std`, the library people import, keep their declarations in Lean (proofs refer to them by name) while their compiled code moves to Rust too (slean-init, spec 002 DEC-14: no Lean-generated C at the end); user and Mathlib code (tactics, macros, elaborators, `#eval`, `lakefile.lean`) stays Lean, compiled and run by slean and calling the Rust implementation through Lean's API. Method, milestones (P0 to P4) and owners: [PLAN.md](PLAN.md), \"The Rust port\".\n"
    );
    let _ = writeln!(md, "{PLUGGING}");
    let _ = writeln!(md, "## Size\n");
    let _ = writeln!(
        md,
        "Lines: all lines; code: lines with code (no blank, comment or doc-comment lines).\n"
    );
    let _ = writeln!(md, "| Part | Modules | Lines | Code |");
    let _ = writeln!(md, "|---|--:|--:|--:|");
    for (label, prefix) in [
        ("Lean's implementation (`src/Lean`)", "Lean"),
        ("Lake (`src/lake`)", "lake/"),
        ("LeanExport", "LeanExport"),
        (
            "Init (declarations Lean, compiled code to Rust: slean-init)",
            "Init",
        ),
        (
            "Std (declarations Lean, compiled code to Rust: slean-init)",
            "Std",
        ),
    ] {
        let (n, l, c) = total(&|rel: &str| rel.starts_with(prefix));
        let _ = writeln!(md, "| {label} | {n} | {l} | {c} |");
    }
    let (n, l, c) = total(&|rel: &str| DRIVERS.contains(&rel));
    let _ = writeln!(
        md,
        "| Executable drivers (`LakeMain`, `LeanChecker`, `Leanc`, `LeanIR`) | {n} | {l} | {c} |"
    );
    let _ = writeln!(md);
    let cpp = cpp_sizes(src)?;
    let _ = writeln!(md, "For comparison, Lean's C++ (`.cpp` and `.h`):\n");
    let _ = writeln!(md, "| Directory | Files | Lines |");
    let _ = writeln!(md, "|---|--:|--:|");
    for (dir, (files, lines)) in &cpp {
        let _ = writeln!(md, "| `src/{dir}` | {files} | {lines} |");
    }
    let _ = writeln!(md);

    // Totals of the main subtrees of `src/Lean` and of Lake.
    let _ = writeln!(md, "## Main parts of the implementation\n");
    let _ = writeln!(
        md,
        "Totals per subtree of `src/Lean` (each directory with its root module, e.g. `Lean/Elab.lean`) and Lake; nested rows are included in their parent.\n"
    );
    let _ = writeln!(md, "| Subtree | Modules | Lines | Code |");
    let _ = writeln!(md, "|---|--:|--:|--:|");
    let mut subtrees: Vec<String> =
        vec!["Lean/*.lean (core: Environment, Expr, CoreM, ...)".into()];
    for d in [
        "Parser",
        "ParserCompiler",
        "Elab",
        "Elab/Tactic",
        "Meta",
        "Meta/Tactic",
        "Meta/Tactic/Grind",
        "Meta/Tactic/Simp",
        "Meta/Tactic/BVDecide",
        "Meta/Sym",
        "Compiler",
        "Compiler/LCNF",
        "Compiler/IR",
        "PrettyPrinter",
        "DocString",
        "Linter",
        "Server",
        "Language",
        "Widget",
        "Data",
        "Util",
        "LibrarySuggestions",
        "PostprocessTraces",
        "Cadical",
    ] {
        subtrees.push(format!("Lean/{d}"));
    }
    subtrees.push("lake/Lake".into());
    for t in &subtrees {
        let (n, l, c) = if t.starts_with("Lean/*.lean") {
            total(&|rel: &str| {
                rel.starts_with("Lean/")
                    && rel.matches('/').count() == 1
                    && !src.join(rel.trim_end_matches(".lean")).is_dir()
            })
        } else {
            let dir = t.clone();
            total(&|rel: &str| rel.starts_with(&format!("{dir}/")) || rel == format!("{dir}.lean"))
        };
        let _ = writeln!(md, "| `{t}` | {n} | {l} | {c} |");
    }
    let _ = writeln!(md);

    // Owners: code lines per owner, and per area.
    let mut by_owner: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    for m in &modules {
        let e = by_owner.entry(owner(&m.name)).or_default();
        e.0 += 1;
        e.1 += m.code;
    }
    let _ = writeln!(md, "## Owners\n");
    let _ = writeln!(
        md,
        "Who ports what ([PLAN.md](PLAN.md), \"The Rust port\"), by module prefix (`OWNERS` in `xtask/src/porting.rs`).\n"
    );
    let _ = writeln!(md, "| Owner | Modules | Code |");
    let _ = writeln!(md, "|---|--:|--:|");
    let mut owners: Vec<(&&str, &(usize, usize))> = by_owner.iter().collect();
    owners.sort_by_key(|(_, (_, c))| std::cmp::Reverse(*c));
    for (o, (n, c)) in owners {
        let _ = writeln!(md, "| {o} | {n} | {c} |");
    }
    let _ = writeln!(md);
    let area_owners = |area: &str| -> String {
        let mut per: BTreeMap<&str, usize> = BTreeMap::new();
        for m in modules.iter().filter(|m| area_of[&m.name] == area) {
            *per.entry(owner(&m.name)).or_default() += m.code;
        }
        let mut v: Vec<(&str, usize)> = per.into_iter().collect();
        v.sort_by_key(|(o, c)| (std::cmp::Reverse(*c), *o));
        if v.len() == 1 {
            v[0].0.to_string()
        } else {
            v.iter()
                .map(|(o, c)| format!("{o} {c}"))
                .collect::<Vec<_>>()
                .join(", ")
        }
    };

    let _ = writeln!(md, "## Areas, in import order\n");
    let _ = writeln!(
        md,
        "Areas are directories, split while larger than {SPLIT_ABOVE} code lines (`dir/*.lean`: the files directly in a split directory); `Init` and `Std` stay whole. A module's layer is its import depth: 1 + the largest layer of what it imports (`Init.Prelude` is 0). Areas are sorted by the median layer of their modules: low layers import little and can be ported first. Directories mix foundational and high-level modules, so the range matters too.\n"
    );
    let _ = writeln!(
        md,
        "| Area | Modules | Lines | Code | Median layer | Layers | Owners |"
    );
    let _ = writeln!(md, "|---|--:|--:|--:|--:|--:|---|");
    let mut order: Vec<&String> = stats.keys().collect();
    order.sort_by_key(|a| (median(a), (*a).clone()));
    for area in &order {
        let s = &stats[*area];
        let ls = &area_layers[*area];
        let _ = writeln!(
            md,
            "| `{area}` | {} | {} | {} | {} | {}–{} | {} |",
            s.modules,
            s.lines,
            s.code,
            median(area),
            ls[0],
            ls[ls.len() - 1],
            area_owners(area)
        );
    }
    let _ = writeln!(md);

    let _ = writeln!(md, "{PROFILE}");
    downstream_api(&mut md, &modules, &area_of)?;
    let _ = writeln!(md, "## What each area imports\n");
    let _ = writeln!(
        md,
        "The other areas each area's modules import directly, in the order above.\n"
    );
    for area in &order {
        let d: Vec<String> = deps
            .get(*area)
            .into_iter()
            .flatten()
            .map(|d| format!("`{d}`"))
            .collect();
        if d.is_empty() {
            let _ = writeln!(md, "- `{area}`: nothing");
        } else {
            let _ = writeln!(md, "- `{area}`: {}", d.join(", "));
        }
    }
    let _ = writeln!(md);
    Ok(md)
}

/// Files and lines of Lean's C++ per directory under `src`.
fn cpp_sizes(src: &Path) -> Result<BTreeMap<String, (usize, usize)>, String> {
    let mut out = BTreeMap::new();
    for dir in [
        "runtime",
        "kernel",
        "library",
        "util",
        "initialize",
        "shell",
    ] {
        let mut files = Vec::new();
        util::walk(&src.join(dir), &mut files);
        let mut n = 0;
        let mut lines = 0;
        for f in files
            .iter()
            .filter(|f| f.extension().is_some_and(|e| e == "cpp" || e == "h"))
        {
            n += 1;
            lines += std::fs::read_to_string(f)
                .map_err(|e| format!("{}: {e}", f.display()))?
                .lines()
                .count();
        }
        out.insert(dir.to_string(), (n, lines));
    }
    Ok(out)
}

/// Where the time goes, per area: measurements from ELABORATOR.md section 1 (perf on Lean
/// v4.36.0, frame-pointer build), not recomputed here.
const PROFILE: &str = "## Where the time goes

From [ELABORATOR.md](ELABORATOR.md) section 1, which has the method and caveats: Lean's own profiler categories and `perf` on a uniform 400-module Mathlib sample (Mathlib-400) and lean-bench's Mathlib programs. Inclusive numbers of outer functions are lower bounds.

| Area | Mathlib-400 | lean-bench Mathlib | Where |
|---|--:|--:|---|
| `Lean/Meta` core: `isDefEq` (inclusive) | ≥25.5% | ≥59.8% | `Meta/ExprDefEq`, `Meta/LevelDefEq`, ... |
| `Lean/Meta` core: type class resolution (inclusive) | ≥18.5% | ≥39.5% | `Meta/SynthInstance` |
| `Lean/Meta` core: `whnf` | 12.5% | 14.9% | `Meta/WHNF` |
| `Lean/Meta` core: `inferType` | 8.5% | 11.8% | `Meta/InferType` |
| `Lean/Meta/Tactic/Simp` (inclusive) | ≥13.2% | ≥13.4% | `simp`, `dsimp` |
| `Lean/Meta/DiscrTree` | 3.6% | 6.2% | instance and simp-lemma indexes |
| `instantiateMVars` (C++ in v4.36.0, ported) | 2.5% | 5.1% | `src/library/instantiate_mvars.cpp` |
| other `Lean.Elab.*`/`Lean.Meta.*` (exclusive) | 17.8% | 26.4% | |
| import (`Lean/Environment`, .olean) | 19.8% | 7.3% | `finalizeImport`, `mark_persistent` |
| interpreter (Mathlib's tactics, linters) | 19.4% | 18.7% | slean-ir |
| kernel (C++) | 8.7% | 3.3% | slean-kernel-lean |

The `Lean/Meta` core is the hot spot; `Lean/Elab`, the compiler, the parser and the server matter mostly for compatibility and for the build's critical path.
";

/// How a port plugs into `slean` and is checked.
const PLUGGING: &str = "## How a port plugs in

- **Design** (vjeux, Dec 8): PORT-DESIGN.md. Lean's object model stays (layouts, symbols, calling conventions), its algorithms are ported line for line (messages, traces, answer order and limits are observable), and its module structure is mirrored: one Rust file per Lean file in the subsystem's crate, one function per definition, same names and order. Data that never escapes to Lean code (type class tables, grind's queues, the compiler's pass data, Lake's scheduler) is plain Rust. Order by profile share: type classes and the unifier, then simp, then the elaborator and tactics, each optimized right after it passes the results bar.
- **Crates and owners** (PORT-DESIGN.md section 6; SAFETY.md's tiers): lean-obj (tier 1, the object core: frontend, with elaborator core's monad handles, catch combinators and closures, and runtime's Shared/Persistent), lean-types and lean-glue (generated views and their glue: frontend), IR's typed calls and exports (`import!`/`export!`), slean-core (core vocabulary, Lean.Data, Environment, extensions: olean/db), slean-meta and slean-simp (MetaM, type classes, simp, the monad runtime: elaborator core), slean-elab (elaborators, info trees, snapshots, the command driver: frontend), slean-tactic (tactics), slean-grind and slean-sym (kernel, kernel-perf), slean-parser, slean-pp (runtime) and the linters (slean-elab's linter module), slean-compiler (IR), slean-lake and slean-server (build). lean-abi (the first generated layer, with unchecked accessors) was deleted Dec 11: code uses lean-types.
- **Memory safety** (SAFETY.md, spec 003): three tiers. Tier 1 (lean-obj, the runtime and the few crates that map files or run machine code) holds every `unsafe` block, each with a `SAFETY:` comment, within a reviewed budget. Tier 2 (glue: lean-glue, IR's exports and imports) is generated invocations of lean-obj's macros only. Tier 3 is everything else, ported code included: `#![forbid(unsafe_code)]`. A porting crate's unsafe count may only go down until it reaches zero and joins the forbid list (`cargo xtask unsafe-report --check`, run by CI and `cargo xtask pre-push`). Ported code writes no `unsafe`: what the safe API lacks goes into lean-obj (or the generator) first. First-attempt files (`legacy/`) count as tier 1 until their owner rewrites them.
- **Generated layer** (`cargo xtask abi-gen --safe`, crates/lean-abi-gen; checked in under crates/lean-types/src/gen/, one file per Lean module, never edited by hand; spec 026). From the layouts Lean's compiler stores in the .olean files (ctorLayoutExt, impureTypeExt, impureTrivialStructureInfoExt), every Lean type is `lean_obj::Lean<kinds::T>` at the path of its module (`Lean.Meta.Context` of Lean/Meta/Basic.lean is `lean_types::lean::meta::basic::Context`). `t.view()` destructures it after checking its shape (boxed or constructor object, tag, field count, scalar size), with objects borrowed and scalars by value. The trait `TApi` (`use lean_types::prelude::*`) has the constructors (owned arguments only), getters and functional updates `with_<field>` (in place when exclusive, a copy otherwise). Enumerations are Rust enums, single-field structures are kinds over their field, computed-field types (Expr, Level, Name) construct through Lean's `_override` (lean-glue), and type parameters that are types are generics. List, Option, Prod, boxed scalars, the monads (`lean_types::monad::{CoreM, MetaM, TermM, TacticM, CommandM}`, elaborator core's `&mut` Layer handles with state guards) and Hash/Eq from Lean's instances (`HashEq`) are written by hand in lean-types. Typed calls into compiled Lean and the exports of ported functions (every symbol form) come from IR's generator (`import!`, `export!`); module initialization runs scheduled constants through the interpreter, with registrations pointing at the export symbols.
- **Writing a port** (the reference ports are being rewritten onto lean-types): translate the Lean source's bodies into safe Rust over lean-types and the monad handles. Exceptions go through Lean's catch combinators (`lean_obj::except::try_catch` and friends), never a bare `Err(_)` match. State changes go through the state guard, and calls into Lean happen only after the guard is dropped. Closures handed to Lean are `Closure::from_fn` (`Fn + 'static`, no handle captured). Do not read the generated C. Heartbeats (spec 001 FR5, deferred): Lean objects are allocated through Lean's allocator, which charges them as in Lean; a Rust loop that allocates no Lean objects charges per step (`lean_obj::charge`), so a runaway computation still hits its limit. Nothing else: no allocation mirroring or per-call matching, since parity with Lean's counts is a phase after the port.
- **Port context** (`cargo xtask port-context --module <M> [--write]`, spec 040 FR25): before porting a module, generate its context file and read it instead of grepping lean-calls, lean-types and the IR: for each declaration with compiled code, in source order, its Lean source, the export signature its ports.txt entry generates, every function its compiled code calls resolved to a ported Rust path, a lean-calls function with its typed signature or an `import!` line (specializations and lean.h inlines flagged; `BaseIO` callees return their value directly, `IO`/`EIO` ones an `EST.Out`; a task combinator — `IO.asTask`, `TacticM.par`, `wrapAsync`, ... — runs a closure you hand it on another thread, so wrap the Lean objects such a Rust closure captures in `lean_obj::Shared`, or concurrent reference counting frees them; a callee that stores a closure in a descriptor compaction serializes — `registerPersistentEnvExtension`, `registerBuiltinAttribute`, `register*Attribute`, extension descriptors — must get an exported Rust function wrapped in an `import!` pap, never a Rust closure (`Closure::from_fn`) — likewise an instance object built as a `global` port whose fields close over compiled `_lam_N` lambdas: port each lambda as an exported Rust function and build the instance from `import!` paps of them —, or incremental snapshots fail with \"external objects cannot be compacted\"), and the lean-types API of the types it uses. `--write` puts it in the porting crate's `port-context/<M>.md` (ignored by git); regenerate it after main moves.

- **Unit and swap** (kept from the first attempt): Lean compiles each module to one C file, and calls inside a module are direct and often inlined, so compiled callers reach a module's Rust only once every one of its *required symbols* is in Rust: those other linked code references, its initializers (`initialize_`, `runtime_initialize_`, `meta_initialize_<Module>`), and the native code of its public declarations and of their `_redArg` forms (`l_<name>`, `l_<name>___redArg` and their `___boxed` wrappers, which the interpreter tries first), plus the `___boxed` wrapper of every function it replaces (the original's would run the renamed original, a second copy of its closed terms). `cargo xtask slean` then takes the module's object out of its archive and links a copy whose Rust-defined symbols are renamed `slean_lean_<symbol>`, so its other globals still run natively; a partly covered module is reported. Rust callers use ported bodies at once. Reference every crate's entry points from the binary (slean-frontend's `legacy_entry_points` and the like) so the linker keeps them.
- **Switching**: `SLEAN_RUST=<modules|all|none>` picks the ports in use (default all); a disabled port forwards every entry point, initializers included, to the renamed original. `slean --slean-ported` prints one JSON line per module of Lean's implementation.
- **Checking** (results only): `SLEAN_RUST_CHECK=<modules|all>` runs the port and then the original at each call of those modules' entry points, compares the results structurally (whatever their sharing), logs each mismatch as a JSON line to `SLEAN_RUST_CHECK_LOG=<file>` and keeps the original's result, so the output never changes. `SLEAN_RUST_CHECK_SHARING=1` and `SLEAN_CHECK_HEARTBEATS=1` add sharing and heartbeat comparisons (debugging aids). The C++ ports' `SLEAN_CROSSCHECK=1` aborts at the first mismatch.
- **Quotation-built code** is ported like any other code, now: build the `Syntax` the quotation denotes (its node kinds and atoms as in the source; `SourceInfo.fromRef` of the current ref; hygiene through `MonadQuotation`, i.e. `addMacroScope` with the current macro scope and main module). When a kind is unclear, check the compiled closed constants; slean/runtime.md in the Space notes has the recipe. Monad-generic helpers are not exempt and nothing stays compiled for them: each is written as plain Rust in the caller's monad once its callers are Rust, and the all-Rust finish line needs every one still reached (`cargo xtask remaining --by-kind` counts them; `link-check --run-tests` names the ones hit).
- **Eliminators and builtin registrations are not hand-ported** (vjeux's decision, Dec 10). The compiler-generated eliminators (`casesOn`-style `ctorElim`, `.elim` and their `_redArg` forms) come from `#[derive(LeanInductive)]` on the Rust type (runtime implements it in lean-derive). Builtin registrations (builtin attributes, doc strings, declaration ranges) are attribute macros on the ported function, such as `#[builtin_term_elab(kind, lean_src = \"file:line\")]` with the doc string taken from its `///` comment; compiler-ir builds the macros and their registry and publishes the recipe, and owners then add the attribute to their ported builtins.
- **Derived instances.** Instances that `deriving` generates (`ToJson`/`FromJson`, `BEq`, `Hashable`, `Ord`, `Repr`, `Inhabited`, `DecidableEq` and the like, such as `Lean.Lsp.instToJsonLocation.toJson`) come from Rust derive macros (crate lean-derive) that follow Lean's deriving rules, attached to the generated types (spec 002 FR17, vjeux Dec 9). Never port them by hand.
- **Allocation idioms** (coordinator, Dec 11; slean freed about twice the reference's objects: on lean4's tests/elab/parsePrelude.lean `lean_dec_ref_cold` + `lean_del_core_other` retired 550M instructions against the reference's 208M for its dec_ref/del/free). Write ports the way Lean's compiler compiles the source: (1) hoist closed terms (names, strings, empty containers, constant paps and closures) into `closed!`/`lean_obj::LeanLazy` statics, which are persistent and never reference-counted; never build them per call (meta2: `LString::new` 1.35% and `Name.str`/`appendCore` 1.8% of instructions; 80 files define a per-call `name(&[...])` helper). (2) No per-call placeholders: a take-out update (`x.with_f(placeholder)` while the field is changed) swaps in a persistent empty value or uses the field in place, never `LArray::new()`/a fresh empty structure each time (the syntax stack's placeholders cost parsePrelude 8.7%: 2.499 G to 2.282 G instructions). (3) Drop extra references before a functional update, so `with_*` and array updates mutate in place instead of copying (`Obj::copy_ctor` 1.7–2.3%, `lean_copy_expand_array` 1%). (4) No `Vec` ↔ `LArray` round trips: build the Lean array directly (`push`, `make_mut`) instead of collecting a `Vec` and converting it (`finish_grow`/`realloc`/`from_iter` about 2% on meta2).
- **Ports that cost instructions.** When batch-check or `cargo xtask perf --rust-bisect` shows a port costing more than 2% on a lean-bench program, its owner switches its entries to `# pending` (off) at once, keeping the code, with a comment giving the cost, and adds a perf/OPPORTUNITIES.md row; no fix is attempted then (vjeux, Dec 9: \"Please focus the throughput\"). It comes back on in its subsystem's optimization pass, or once its callers are Rust if the cost is calls from compiled code.
- **Function hooks.** Inside a large module not yet ported, a hot function can be replaced alone through a lean-patches/ patch that makes its body call an `@[extern]` hook whose C default calls the Lean original; the hook honors its module's switch and goes away when the whole module is ported.
- **Testing a port.** Callers often inline or specialize a module's functions, so most real calls never reach its entry points: reach one through a compiled Lean function that calls it without specializing it, and write a differential test only where Lean's tests don't reach the code. Deliberately broken ports (positive controls) are for new kinds of checks or harnesses, not for each port (spec 004 DEC-3).
- **Checks and gate** (spec 004 FR1–FR3). Commit and push as often as you like with `cargo xtask push` (its pre-push builds, formats and runs the spec and unsafe checks). New ports stay switched off (`# pending` in ports.txt) until their batch, 2,000+ Lean lines or about three hours of writing, passes the landing gate once: the workspace build and Lean's tests in plain mode (`cargo xtask oracle lean-tests --landing-gate`). Check mode is a debugging tool (`--gate-check`), not part of the gate. lean-bench, Mathlib, the memory checks and ASan run after landing on the oracle (`cargo xtask batch-check`), and a batch they flag is fixed forward or switched off by its owner. Each landing appends a porting/batches.tsv row.
- **Old-style ports** (the first attempt, Dec 8: written against Lean's generated C, allocation for allocation). Each stays green and is rewritten in the new style by its owner when its subsystem comes up; its file is deleted then. Until then it counts as tier 1 (SAFETY.md), with a deadline: rewritten on lean-types, or deleted, by Dec 11 (the end of SAFETY.md's migration days). slean-core/src/legacy (olean/db): Lean.AuxRecursor, DeprecatedModule, HeadIndex, Hygiene, InternalExceptionId, LoadDynlib, Modifiers, OriginalConstKind, PrivateName, ProjFns, Runtime, ToLevel. slean-olean-abi (olean/db): Lean.Environment (partial). slean-elab/src/legacy (frontend): Lean.Elab.RecAppSyntax. slean-meta (elaborator core): Lean.Meta.DiscrTree.Basic, Main and Types, Lean.Util.InstantiateLevelParams. slean-grind (kernel): Lean.Meta.Tactic.Grind.AC.Seq, AC.ToExpr, AC.VarRename, Arith.Cutsat.VarRename, Arith.Linear.ToExpr, Arith.Linear.VarRename, Arith.Types, Arith.Util, CastLike, CheckResult, EMatchTheoremPtr, SynthInstance, Theorems, VarRename. slean-lake (build): Lake.Build.Key, Build.Trace, Config.Defaults, Config.Kinds, Config.Lang, Util.Casing, Util.Date, Util.Error, Util.Exit, Util.FilePath, Util.Name, Util.NativeLib, Util.Opaque, Util.String. Their framework, slean-leanobj's allocation-exact helpers (`compiled`'s cell reuse, `statics`' closed-term layouts, `module_init!`'s aliases), goes when its last user is rewritten. Kept for good: the swap and check machinery (`port`, `entry!`, `module_init!`), `port-sigs`, `port-skeleton` and `decl-sigs`, the panic hook, the interface tools (`interfaces`, `downstream-api`).
- **`Init` and `Std`** (vjeux, Dec 14: \"build the full zero-C compiler\"; spec 002 FR29, DEC-14): their declarations stay Lean, as the library everything is proved against, and their compiled code moves to Rust in slean-init, ported as any other module (ports.txt, export glue; a swapped module forwards what it does not port to its original, which stays linked until nothing reaches it). Five lanes port in parallel, each in its own module and ports.txt section (system: runtime; core_data: frontend; arith: perf-kernel; tactics: tactics; sat: perf-sat; startup: elaborator core); the owners below follow them. The end state links no Lean-generated C: the IR interpreter and JIT run what no port defines.
";

/// Who ports what (PLAN.md, "The Rust port"): the first matching module-name prefix wins.
/// `Init` and `Std` by slean-init's lanes (spec 002 FR29), core_data's (frontend) by default.
const OWNERS: &[(&str, &str)] = &[
    ("Init.System", "runtime"),
    ("Init.Dynamic", "runtime"),
    ("Std.Internal", "runtime"),
    ("Std.Sync", "runtime"),
    ("Std.Time", "runtime"),
    ("Init.Data.Nat", "perf-kernel"),
    ("Init.Data.Int", "perf-kernel"),
    ("Init.Data.Fin", "perf-kernel"),
    ("Init.Data.UInt", "perf-kernel"),
    ("Init.Data.SInt", "perf-kernel"),
    ("Init.Data.BitVec", "perf-kernel"),
    ("Init.Data.Rat", "perf-kernel"),
    ("Init.Data.Float", "perf-kernel"),
    ("Init.Tactics", "tactics"),
    ("Init.Omega", "tactics"),
    ("Init.Grind", "tactics"),
    ("Init.Simproc", "tactics"),
    ("Std.Tactic.Do", "tactics"),
    ("Std.Sat", "perf-sat"),
    ("Std.Tactic.BVDecide", "perf-sat"),
    ("Init", "frontend"),
    ("Std", "frontend"),
    // Moved from frontend on Dec 10 (frontend's word): to docstring, elab-decl, elab-do and runtime.
    ("Lean.Elab.StructInst", "runtime"),
    // Dec 10 rebalancing (the coordinator): slean-env's hand-written modules are elab-do's
    // (since 05:04, olean/db being on lean-derive only); the Expr/Level/Declaration/LocalContext
    // leftovers, Lean.Data and Lean.Util runtime's (since 01:14); and whole modules handed to
    // the owners nearly done.
    // Dec 12 03:33 (the coordinator): elab-do is done (box released); frontend owns its modules.
    ("Lean.Environment", "frontend"),
    ("Lean.CoreM", "frontend"),
    ("Lean.EnvExtension", "frontend"),
    ("Lean.Attributes", "runtime"),
    ("Lean.KeyedDeclsAttribute", "runtime"),
    ("Lean.ScopedEnvExtension", "runtime"),
    ("Lean.Structure", "elaborator core"),
    ("Lean.MonadEnv", "runtime"),
    ("Lean.Log", "runtime"),
    ("Lean.Message", "elaborator core"),
    ("Lean.ResolveName", "elaborator core"),
    ("Lean.Syntax", "runtime"),
    ("Lean.MetavarContext", "elaborator core"),
    ("Lean.Data.Options", "elaborator core"),
    ("Lean.Data.Position", "elaborator core"),
    ("Lean.Data.RArray", "elaborator core"),
    ("Lean.ToExpr", "elaborator core"),
    ("Lean.Data.Lsp", "runtime"),
    ("Lean.Data.JsonRpc", "runtime"),
    // 12:07 (runtime): Lean.Data.Json and its submodules to elab-decl (JsonRpc stays server's).
    ("Lean.Data.Json", "elaborator core"),
    ("Lean.Expr", "runtime"),
    ("Lean.Level", "elaborator core"),
    ("Lean.Declaration", "elaborator core"),
    ("Lean.LocalContext", "runtime"),
    ("Lean.Shell", "elaborator core"),
    ("Lean.Elab.Coinductive", "elaborator core"),
    ("Lean.Elab.Idbg", "elaborator core"),
    ("Lean.Elab.SyntheticMVars", "tactics"),
    ("Lean.Elab.BuiltinNotation", "tactics"),
    ("Lean.Elab.Calc", "tactics"),
    ("Lean.Meta.Tactic.Simp.BuiltinSimprocs", "tactics"),
    ("Lean.Meta.Tactic.Simp.Simproc", "tactics"),
    ("Lean.Meta.Tactic.Simp.Arith.Int.Basic", "tactics"),
    ("Lean.Compiler.LCNF.Simp.Main", "IR"),
    ("Lean.Compiler.LCNF.Probing", "IR"),
    ("Lean.Compiler.LCNF.Passes", "IR"),
    ("LeanIR", "IR"),
    // 08:00 (the coordinator): tactics hands Split, SplitIf and SolveByElim to tactic-meta;
    // elab-do hands ToExpr, Html.Syntax/Elab, Message, Position, RArray, NameMap.Basic and
    // Options to meta-match (above); kernel perf hands PreDefinition to elab-decl.
    ("Lean.Meta.Tactic.Split", "tactics"),
    ("Lean.Meta.Tactic.SplitIf", "tactics"),
    ("Lean.Elab.Tactic.Split", "tactics"),
    ("Lean.Meta.Tactic.SolveByElim", "tactics"),
    ("Lean.Elab.Tactic.SolveByElim", "tactics"),
    ("Lean.Data.Html.Syntax", "elaborator core"),
    ("Lean.Data.Html.Elab", "elaborator core"),
    ("Lean.Data.NameMap.Basic", "elaborator core"),
    // 09:06 (tactics): Induction, Injection and Unfold to tactic-do.
    ("Lean.Elab.Tactic.Induction", "tactics"),
    ("Lean.Meta.Tactic.Injection", "tactics"),
    ("Lean.Meta.Tactic.Unfold", "tactics"),
    ("Lean.Elab.Tactic.Unfold", "tactics"),
    // 09:07 (elab-do): the forwards of these go to meta-match; elab-do keeps Environment,
    // EnvExtension, CoreM, AddDecl, Attributes, KeyedDeclsAttribute, ScopedEnvExtension,
    // Exception, DeprecatedModule and Util.Path.
    ("Lean.ReducibilityAttrs", "elaborator core"),
    ("Lean.Util.CollectAxioms", "elaborator core"),
    ("Lean.InternalExceptionId", "elaborator core"),
    ("Lean.AddDecl", "frontend"),
    ("Lean.Exception", "frontend"),
    ("Lean.DeprecatedModule", "frontend"),
    ("Lean.Util.Path", "runtime"),
    // 09:08 (runtime): the environment and code-quality linters and DocString.Links to tactic-meta.
    ("Lean.Linter.EnvLinter", "tactics"),
    ("Lean.Linter.CodeQuality", "tactics"),
    ("Lean.Linter.TacticTypeCheck", "tactics"),
    ("Lean.Linter.AmbiguousOpen", "tactics"),
    ("Lean.Linter.Sets", "tactics"),
    ("Lean.Linter.CoreInternal", "tactics"),
    ("Lean.Linter.PersistentLintLog", "tactics"),
    ("Lean.Linter.UnusedVariables", "kernel perf"),
    ("Lean.Linter.List", "kernel perf"),
    ("Lean.Linter.Deprecated", "kernel perf"),
    ("Lean.Linter.Util", "kernel perf"),
    ("Lean.Linter.Builtin", "kernel perf"),
    ("Lean.Linter.Omit", "kernel perf"),
    ("Lean.DocString.Links", "tactics"),
    // 10:06 (runtime): the config-eval derive handlers to docstring.
    ("Lean.Elab.ConfigEval.DeriveEvalConfigItem", "runtime"),
    ("Lean.Elab.ConfigEval.DeriveEvalTerm", "runtime"),
    // 10:06 (tactics, frontend): Deriving.Basic, Deriving.TypeName, Contradiction and Rfl to
    // tactic-meta; frontend's unported Parallel, BuiltinEvalCommand, MatchExpr,
    // ErrorExplanation, ElabRules and StructInstHint to lake-config (the 10:00 rebalance).
    ("Lean.Elab.Deriving.Basic", "tactics"),
    ("Lean.Elab.Deriving.TypeName", "tactics"),
    ("Lean.Meta.Tactic.Contradiction", "tactics"),
    ("Lean.Meta.Tactic.Rfl", "tactics"),
    ("Lean.Elab.Parallel", "IR"),
    ("Lean.Elab.BuiltinEvalCommand", "IR"),
    ("Lean.Elab.MatchExpr", "IR"),
    ("Lean.Elab.ErrorExplanation", "IR"),
    ("Lean.Elab.ElabRules", "IR"),
    ("Lean.Elab.StructInstHint", "IR"),
    // 10:53 (IR, the coordinator's load balancing): 13 LCNF modules to tactic-do.
    ("Lean.Compiler.LCNF.FVarUtil", "IR"),
    ("Lean.Compiler.LCNF.Closure", "IR"),
    ("Lean.Compiler.LCNF.DependsOn", "IR"),
    ("Lean.Compiler.LCNF.Bind", "IR"),
    ("Lean.Compiler.LCNF.Simp.SimpM", "IR"),
    ("Lean.Compiler.LCNF.Simp.DiscrM", "IR"),
    ("Lean.Compiler.LCNF.Simp.InlineCandidate", "IR"),
    ("Lean.Compiler.LCNF.Simp.InlineProj", "IR"),
    ("Lean.Compiler.LCNF.Simp.SimpValue", "IR"),
    ("Lean.Compiler.LCNF.Simp.Used", "IR"),
    ("Lean.Compiler.LCNF.Simp.DefaultAlt", "IR"),
    ("Lean.Compiler.LCNF.Simp.Basic", "IR"),
    ("Lean.Compiler.LCNF.Simp.Config", "IR"),
    // 11:29 (compiler-ir, the coordinator): LLVMBindings to kernel (ExplicitRC below too; its
    // builtin_initialize stays compiler-ir's startup work); 12:06: EmitLLVM to server.
    ("Lean.Compiler.IR.LLVMBindings", "kernel perf"),
    ("Lean.Compiler.IR.EmitLLVM", "runtime"),
    // 12:15 (IR): PassManager, ToDecl and Irrelevant are runtime's modules now.
    ("Lean.Compiler.LCNF.PassManager", "runtime"),
    ("Lean.Compiler.LCNF.ToDecl", "runtime"),
    ("Lean.Compiler.LCNF.Irrelevant", "runtime"),
    // 14:12 (IR, the coordinator): five LCNF passes to tactic-do; runtime's LCNF modules (its
    // batches port them) off IR's rows; 14:13 (elaborator core): LazyDiscrTree to olean/db.
    ("Lean.Compiler.LCNF.ElimDeadBranches", "IR"),
    ("Lean.Compiler.LCNF.JoinPoints", "IR"),
    ("Lean.Compiler.LCNF.FloatLetIn", "IR"),
    ("Lean.Compiler.LCNF.SpecInfo", "IR"),
    ("Lean.Compiler.LCNF.ReduceJpArity", "IR"),
    ("Lean.Compiler.LCNF.DeclHash", "runtime"),
    ("Lean.Compiler.LCNF.ToExpr", "elaborator core"),
    ("Lean.Compiler.LCNF.LiveVars", "runtime"),
    ("Lean.Compiler.LCNF.SplitSCC", "runtime"),
    ("Lean.Compiler.LCNF.PullLetDecls", "IR"),
    ("Lean.Compiler.LCNF.SimpCase", "runtime"),
    ("Lean.Compiler.LCNF.Toposort", "runtime"),
    ("Lean.Compiler.LCNF.InferType", "IR"),
    ("Lean.Compiler.LCNF.CompatibleTypes", "IR"),
    ("Lean.Compiler.LCNF.PrettyPrinter", "elaborator core"),
    ("Lean.Compiler.LCNF.Check", "IR"),
    ("Lean.Compiler.LCNF.Main", "runtime"),
    ("Lean.Meta.LazyDiscrTree", "olean/db"),
    ("Lean.Elab.BuiltinCommand", "runtime"),
    ("Lean.Elab.Declaration", "runtime"),
    ("Lean.Elab.DefView", "runtime"),
    ("Lean.Elab.MutualDef", "elaborator core"),
    ("Lean.Elab.LetRec", "elaborator core"),
    ("Lean.Elab.DeclNameGen", "elaborator core"),
    ("Lean.Elab.GuardMsgs", "elaborator core"),
    ("Lean.Elab.Extra", "elaborator core"),
    ("Lean.Elab.InfoTree.Types", "runtime"),
    ("Lean.Elab.InfoTrees", "frontend"),
    // 19:16 (elab-do, the coordinator's 19:00 rebalance): Lean.Language.Lean (Util, Types),
    // Frontend, Open and SetOption to grind-elab; Quotation (Precheck), Print and Eval to kernel perf.
    ("Lean.Language.Lean", "tactics"),
    ("Lean.Elab.Frontend", "tactics"),
    ("Lean.Elab.Quotation", "kernel perf"),
    ("Lean.Elab.Print", "kernel perf"),
    ("Lean.Elab.Eval", "kernel perf"),
    ("Lean.Elab.Open", "tactics"),
    ("Lean.Elab.SetOption", "tactics"),
    ("Lean.Elab.Syntax", "tactics"),
    ("Lean.Elab.Macro", "tactics"),
    ("Lean.Elab.MacroArgUtil", "tactics"),
    ("Lean.Elab.MacroRules", "tactics"),
    ("Lean.Elab.Mixfix", "tactics"),
    ("Lean.Elab.Notation", "tactics"),
    // 14:12 (runtime): ConfigEval to tactic-meta but Basic (DeriveEval* are docstring's above).
    ("Lean.Elab.ConfigEval.Basic", "elaborator core"),
    ("Lean.Elab.ConfigEval", "tactics"),
    // The coordinator's 11:07 split (Dec 10): PreDefinition is kernel perf's.
    ("Lean.Elab.PreDefinition", "elaborator core"),
    // Moved Dec 9 20:15 (the coordinator, Dec 10): completion, code actions and widgets to
    // elaborator core; the server test harness to meta-match.
    ("Lean.Server.Completion", "elaborator core"),
    ("Lean.Server.CodeActions", "elaborator core"),
    // 16:47 (the coordinator): Lean.Widget (all 9 modules) back to server (the later row).
    ("Lean.Server.Test", "elaborator core"),
    // Dec 9, twenty agents (spec 006 DEC-4): the rest of Lake.Config, Toml and Util is
    // lake-config's; the server and widgets are server's.
    // 04:19 (the coordinator): Lake.Config.Meta and Lake.CLI.Translate move from IR to frontend.
    ("Lake.Config.Meta", "frontend"),
    ("Lake.CLI.Translate", "frontend"),
    ("Lake.Config", "IR"),
    ("Lake.Toml", "IR"),
    ("Lake.Util", "IR"),
    // 22:21 (build, the coordinator's rebalance): six Lake modules to server (before the generic Lake row).
    ("Lake.CLI.Serve", "runtime"),
    ("Lake.Reservoir", "runtime"),
    ("Lake.Load.Toml", "runtime"),
    ("Lake.Load.Manifest", "runtime"),
    ("Lake.Load.Lean.Eval", "runtime"),
    ("Lake.Version", "runtime"),
    ("Lake", "IR"),
    ("LakeMain", "runtime"),
    ("Lean.Server", "runtime"),
    ("Lean.Widget", "runtime"),
    ("Lean.CompactedRegion", "olean/db"),
    ("Lean.ImportingFlag", "olean/db"),
    ("Lean.ExtraModUses", "olean/db"),
    ("Lean.Replay", "olean/db"),
    ("Lean.Util.InstantiateLevelParams", "elaborator core"),
    ("Lean.Elab.Deriving", "tactics"),
    // The impure-phase backend passes are compiler-ir's (IR and compiler-ir, Dec 9).
    ("Lean.Compiler.LCNF.EmitC", "compiler-ir"),
    ("Lean.Compiler.LCNF.ExplicitRC", "kernel perf"),
    ("Lean.Compiler.LCNF.ExplicitBoxing", "compiler-ir"),
    ("Lean.Compiler.LCNF.ExpandResetReuse", "compiler-ir"),
    ("Lean.Compiler.LCNF.ResetReuse", "compiler-ir"),
    ("Lean.Compiler.LCNF.CoalesceRC", "compiler-ir"),
    ("Lean.Compiler.LCNF.ToImpure", "compiler-ir"),
    ("Lean.Compiler.LCNF.ToImpureType", "compiler-ir"),
    // Moved to runtime and compiler-ir on Dec 10 (IR's word).
    ("Lean.Compiler.LCNF.Types", "runtime"),
    ("Lean.Compiler.LCNF.Simp.ConstantFold", "elaborator core"),
    // 17:55 (IR, the coordinator's load balance): four LCNF passes to kernel; 20:08 (kernel):
    // ToMono and Specialize on to tactic-meta.
    ("Lean.Compiler.LCNF.Specialize", "tactics"),
    ("Lean.Compiler.LCNF.ToMono", "tactics"),
    ("Lean.Compiler.LCNF.Internalize", "kernel perf"),
    ("Lean.Compiler.LCNF.PushProj", "kernel perf"),
    // 18:40 (runtime): FuzzyMatching, the profiler and HTML (but CharRef; Syntax and Elab are
    // meta-match's above) to server.
    ("Lean.Data.FuzzyMatching", "runtime"),
    ("Lean.Util.ProfilerServer", "runtime"),
    ("Lean.Util.Profiler", "runtime"),
    ("Lean.Data.Html.CharRef", "runtime"),
    ("Lean.Data.Html", "runtime"),
    // 18:46 (elaborator core, the coordinator's rebalance): five Meta modules to build.
    ("Lean.Meta.Transform", "IR"),
    ("Lean.Meta.Hint", "IR"),
    ("Lean.Meta.CollectMVars", "IR"),
    ("Lean.Meta.Sorry", "IR"),
    ("Lean.Meta.Structure", "IR"),
    // 19:14 (runtime): ReplaceLevel to tactic-do; TopDownAnalyze and Parser.Tactic.Doc to
    // tactic-meta.
    ("Lean.Util.ReplaceLevel", "tactics"),
    ("Lean.PrettyPrinter.Delaborator.TopDownAnalyze", "tactics"),
    ("Lean.Parser.Tactic.Doc", "tactics"),
    // 20:08 (runtime): four modules to server.
    ("Lean.Util.Trace", "runtime"),
    ("Lean.Data.RBMap", "runtime"),
    ("Lean.Data.Iterators.Producers.PersistentHashMap", "runtime"),
    ("Lean.Util.ForEachExprWhere", "runtime"),
    // 21:00 (runtime's handoff, the coordinator's rebalance): to elaborator core.
    ("Lean.Parser!", "elaborator core"),
    ("Lean.PrettyPrinter.Delaborator.Builtins", "elaborator core"),
    ("Lean.PrettyPrinter.Delaborator.SubExpr", "elaborator core"),
    ("Lean.PrettyPrinter.Formatter", "elaborator core"),
    ("Lean.PrettyPrinter.Parenthesizer", "elaborator core"),
    ("Lean.PrettyPrinter.Basic", "elaborator core"),
    ("Lean.Linter.Extra.UnusedDecidableInType", "elaborator core"),
    ("Lean.Linter.Extra.UnnecessarySeqFocus", "elaborator core"),
    ("Lean.Linter.Extra.DupNamespace", "elaborator core"),
    ("Lean.Linter.GlobalAttributeIn", "elaborator core"),
    ("Lean.Linter.Init", "elaborator core"),
    ("Lean.Util.Reprove", "elaborator core"),
    ("Lean.Util.TestExtern", "elaborator core"),
    ("Lean.Util.Profile", "elaborator core"),
    ("Lean.Util.LeanOptions", "elaborator core"),
    ("Lean.Util.ReplaceExpr", "elaborator core"),
    ("Lean.Util.ForEachExpr", "elaborator core"),
    ("Lean.Util.CollectLooseBVars", "elaborator core"),
    ("Lean.Util.SCC", "elaborator core"),
    ("Lean.Util.ParamMinimizer", "elaborator core"),
    ("Lean.Util.NumApps", "elaborator core"),
    ("Lean.Util.NumObjs", "elaborator core"),
    ("Lean.Data.Format", "elaborator core"),
    ("Lean.Data.Array", "elaborator core"),
    ("Lean.Data.Trie", "elaborator core"),
    ("Lean.Data.NameTrie", "elaborator core"),
    ("Lean.Data.AssocList", "elaborator core"),
    ("Lean.Data.RBTree", "elaborator core"),
    ("Lean.Data.PersistentHashSet", "elaborator core"),
    ("Lean.Data.PersistentHashMap", "elaborator core"),
    ("Lean.Data.KVMap", "elaborator core"),
    ("Lean.Parser.Basic", "elaborator core"),
    ("Lean.Parser.Types", "elaborator core"),
    // 21:26-21:27 (frontend and kernel, the coordinator's rebalance): to tactics.
    ("Lean.Elab.InfoTree.Util", "tactics"),
    ("Lean.Elab.ErrorUtils", "tactics"),
    ("Lean.Elab.WhereFinally", "tactics"),
    ("Lean.Meta.Tactic.Grind.PropagatorAttr", "tactics"),
    ("Lean.Meta.Tactic.Grind.Parser", "tactics"),
    ("Lean.Meta.Tactic.Grind.AC.DenoteExpr", "tactics"),
    ("Lean.Meta.Tactic.Grind.Normalizer", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.Cutsat.Types", "tactics"),
    ("Lean.Meta.Tactic.Grind.BVDecide.Types", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.Linear.Types", "tactics"),
    // 21:33 (docstring, the coordinator's load balance): to build, the DocString ones on to server at 22:21 (AC's Op entries land with
    // docstring's bv batch 10; porting/owner-splits.md).
    ("Lean.Meta.Tactic.BVDecide.Normalize.Enums", "tactics"),
    ("Lean.Meta.Tactic.BVDecide.Normalize.Basic", "tactics"),
    ("Lean.Meta.Tactic.BVDecide.Normalize.AC", "tactics"),
    ("Lean.Elab.DocString.Builtin.Parsing", "runtime"),
    ("Lean.DocString.Add", "runtime"),
    ("Lean.DocString.Extension", "runtime"),
    ("Lean.DocString.View", "runtime"),
    ("Lean.Elab.DocString!", "runtime"),
    ("Lean.Elab.DocString.Builtin!", "runtime"),
    ("Lean.Elab.DocString.Builtin.Keywords", "runtime"),
    ("Lean.DocString!", "runtime"),
    // 22:21 (build, the coordinator's rebalance): the DocString modules above and these to server.
    // 22:33 (IR, the coordinator's load balance): six LCNF modules to meta-match.
    ("Lean.Compiler.LCNF.WithPtrEq", "elaborator core"),
    ("Lean.Compiler.LCNF.LambdaLifting", "elaborator core"),
    ("Lean.Compiler.LCNF.LCtx", "elaborator core"),
    ("Lean.Compiler.LCNF.ConfigOptions", "elaborator core"),
    ("Lean.Compiler.LCNF.Renaming", "elaborator core"),
    ("Lean.Compiler.LCNF.AuxDeclCache", "elaborator core"),
    // 23:09 (frontend, the coordinator's load balance): to docstring.
    ("Lean.Language.Basic", "runtime"),
    ("Lean.Elab.AssertExists", "runtime"),
    // 23:58 (elab-do, the coordinator's load balance): to runtime.
    ("Lean.Elab.Do.Legacy", "runtime"),
    ("Lean.Elab.Do.Basic", "runtime"),
    ("Lean.Elab.Do.InferControlInfo", "runtime"),
    // 00:00 (IR, the coordinator's rebalance): to lake-config.
    ("Lean.Compiler.LCNF.CompilerM", "IR"),
    ("Lean.Compiler.LCNF.BaseTypes", "IR"),
    // 01:38 (frontend): to tactics.
    ("Lean.Elab.DeprecatedSyntax", "tactics"),
    // 02:20 (frontend, the coordinator's load balance): to server.
    ("Lean.Elab.Binders", "runtime"),
    ("Lean.Elab.DeclModifiers", "runtime"),
    ("Lean.Elab.Exception", "runtime"),
    ("Lean.Elab.BuiltinTerm", "runtime"),
    // 02:46 (frontend, the coordinator's load balance): to meta-match.
    ("Lean.Elab.Command!", "elaborator core"),
    ("Lean.Elab.Task", "elaborator core"),
    ("Lean.Elab.Attributes", "elaborator core"),
    ("Lean.Elab.AuxDef", "elaborator core"),
    ("Lean.Language.Util", "elaborator core"),
    ("Lean.Elab.MatchAltView", "elaborator core"),
    ("Lean.Elab.Command.Scope", "elaborator core"),
    // The generic runtime rows after the specific moves above (first match wins: they shadowed
    // FuzzyMatching, the profiler, HTML, ReplaceLevel, TopDownAnalyze and the 20:08 moves).
    ("Lean.Data", "runtime"),
    ("Lean.Util", "runtime"),
    ("Lean.PrettyPrinter", "runtime"),
    ("Lean.Compiler.LCNF.FixedParams", "IR"),
    ("Lean.Compiler.LCNF.Visibility", "runtime"),
    ("Lean.Compiler.LCNF.SimpleGroundExpr", "compiler-ir"),
    ("Lean.Compiler.LCNF.PropagateBorrow", "compiler-ir"),
    ("Lean.Compiler.LCNF.InferBorrow", "compiler-ir"),
    ("Lean.Compiler.LCNF", "IR"),
    ("Lean.Compiler", "compiler-ir"),
    ("Leanc", "IR"),
    ("Lean.Parser", "runtime"),
    ("Lean.ParserCompiler", "runtime"),
    ("Lean.Linter", "runtime"),
    ("Lean.DocString.Parser", "runtime"),
    ("Lean.DocString.Formatter", "runtime"),
    ("Lean.DocString.Markdown", "tactics"),
    ("Lean.DocString.Syntax", "runtime"),
    ("Lean.DocString", "runtime"),
    ("Lean.Elab.DocString", "runtime"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Proof", "tactics"),
    (
        "Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize",
        "tactics",
    ),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Types", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.PP", "tactics"),
    (
        "Lean.Meta.Tactic.Grind.Arith.CommRing.DenoteExpr",
        "tactics",
    ),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Inv", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Reify", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Action", "tactics"),
    ("Lean.Meta.Tactic.Grind", "kernel perf"),
    ("Lean.Elab.Tactic.Grind", "tactics"),
    ("LeanChecker", "kernel perf"),
    // 11:00 (kernel perf): the arithmetic and ground-evaluation parts of Sym to grind-elab.
    ("Lean.Meta.Sym.Arith", "tactics"),
    ("Lean.Meta.Sym.Simp.EvalGround", "tactics"),
    ("Lean.Meta.Sym.DSimp.EvalGround", "tactics"),
    ("Lean.Meta.Sym.Grind", "tactics"),
    ("Lean.Meta.Sym.Simp.Arith", "tactics"),
    ("Lean.Meta.Sym", "kernel perf"),
    // bv_decide: the SAT side is kernel perf's, the frontend (normalization, reflection, the
    // tactic itself) is tactics' (coordinator, Dec 8).
    ("Lean.Meta.Tactic.BVDecide.LRAT", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide.External", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide.Counterexample", "kernel perf"),
    // 11:08 (kernel perf): Prover.Cegar to docstring but Cegar.Basic; Prover.Basic and Bitblast stay.
    (
        "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic",
        "kernel perf",
    ),
    ("Lean.Meta.Tactic.BVDecide.Prover.Cegar", "runtime"),
    ("Lean.Meta.Tactic.BVDecide.Prover", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide", "runtime"),
    ("Lean.Elab.Tactic.BVDecide", "runtime"),
    ("Lean.Cadical", "kernel perf"),
    // LeanExport is ported like the rest of Lean (vjeux, Dec 7: the whole implementation in Rust); kernel perf owns slean's exporter.
    ("LeanExport", "kernel perf"),
    ("Lean.Meta.Tactic.Simp", "elaborator core"),
    ("Lean.Meta.Tactic.FunInd", "tactics"),
    ("Lean.Meta.Tactic.TryThis", "tactics"),
    ("Lean.Meta.Tactic.Try", "tactics"),
    ("Lean.Elab.Tactic.Try", "tactics"),
    ("Lean.Meta.Tactic.Cbv", "tactics"),
    ("Lean.Elab.Tactic.CbvSimproc", "tactics"),
    ("Lean.Meta.Tactic.IndependentOf", "tactics"),
    ("Lean.Elab.Tactic.Do", "tactics"),
    ("Lean.Elab.Tactic.VCGen", "tactics"),
    ("Lean.Meta.Tactic", "tactics"),
    ("Lean.Elab.Tactic", "tactics"),
    ("Lean.LibrarySuggestions", "runtime"),
    ("Lean.Meta.Match", "elaborator core"),
    ("Lean.Meta.Constructions", "elaborator core"),
    ("Lean.Meta.IndPredBelow", "elaborator core"),
    ("Lean.Meta.SizeOf", "elaborator core"),
    ("Lean.Meta", "elaborator core"),
    // PORT-DESIGN.md section 6: the elaborator, info trees, snapshots and the command driver are
    // the frontend's; the rest of Lean's core files (the vocabulary: Expr, Syntax, CoreM, ...)
    // olean/db's.
    ("Lean.Elab.Do", "frontend"),
    ("Lean.Elab.BuiltinDo", "frontend"),
    ("Lean.Elab.Structure", "elaborator core"),
    ("Lean.Elab.Inductive", "elaborator core"),
    ("Lean.Elab.MutualInductive", "elaborator core"),
    ("Lean.Elab.ComputedFields", "elaborator core"),
    ("Lean.Elab.Match", "elaborator core"),
    ("Lean.Elab.PatternVar", "elaborator core"),
    // Handed from frontend to tactic-do (coordinator, Dec 10).
    ("Lean.Elab", "frontend"),
    ("Lean.Language", "frontend"),
    ("Lean", "olean/db"),
];

/// The owner of a module: the first prefix of `OWNERS` that is the module or one of its
/// ancestors.
pub(crate) fn owner(module: &str) -> &'static str {
    OWNERS
        .iter()
        .find(|(p, _)| row_matches(p, module))
        .map(|(_, o)| *o)
        .unwrap_or("frontend")
}

/// The section on the API downstream libraries use, from `porting/downstream-api.json` (written
/// by `cargo xtask downstream-api` from a Mathlib build); nothing when the file is absent.
fn downstream_api(
    md: &mut String,
    modules: &[Module],
    area_of: &BTreeMap<String, String>,
) -> Result<(), String> {
    let path = util::repo_root().join("porting/downstream-api.json");
    let Ok(text) = std::fs::read_to_string(&path) else {
        return Ok(());
    };
    let json: serde_json::Value =
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let sum = |v: &serde_json::Value| -> u64 {
        v.as_object()
            .map(|o| o.values().filter_map(|n| n.as_u64()).sum())
            .unwrap_or(0)
    };
    struct Use {
        name: String,
        module: String,
        values: u64,
        ir: u64,
    }
    let uses: Vec<Use> = json["declarations"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|d| Use {
            name: d["name"].as_str().unwrap_or_default().to_string(),
            module: d["module"].as_str().unwrap_or_default().to_string(),
            values: sum(&d["value_refs"]),
            ir: sum(&d["ir_refs"]),
        })
        .collect();
    let libraries: Vec<String> = json["libraries"]
        .as_object()
        .map(|o| {
            o.iter()
                .map(|(k, v)| format!("{k} {}", v.as_str().unwrap_or("?")))
                .collect()
        })
        .unwrap_or_default();
    let known: BTreeSet<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let _ = writeln!(md, "## The API downstream libraries use\n");
    let _ = writeln!(
        md,
        "From [`porting/downstream-api.json`](porting/downstream-api.json) (`cargo xtask downstream-api`): the declarations of Lean's implementation that {} mention in their declarations' types and values (*value refs*: how many of their declarations) or call from compiled code (*IR refs*: how many IR declarations). A port must keep all of them callable with identical semantics. {} declarations are used, {} of them from compiled code.\n",
        libraries.join(", "),
        uses.len(),
        uses.iter().filter(|u| u.ir > 0).count()
    );
    // Per area and per owner.
    let mut per_area: BTreeMap<String, (usize, u64, u64)> = BTreeMap::new();
    let mut per_owner: BTreeMap<&str, (usize, u64, u64)> = BTreeMap::new();
    for u in &uses {
        let area = if known.contains(u.module.as_str()) {
            area_of[&u.module].clone()
        } else {
            format!("({})", u.module)
        };
        let e = per_area.entry(area).or_default();
        e.0 += 1;
        e.1 += u.values;
        e.2 += u.ir;
        let o = per_owner.entry(owner(&u.module)).or_default();
        o.0 += 1;
        o.1 += u.values;
        o.2 += u.ir;
    }
    let _ = writeln!(md, "| Owner | Declarations used | Value refs | IR refs |");
    let _ = writeln!(md, "|---|--:|--:|--:|");
    let mut owners: Vec<_> = per_owner.into_iter().collect();
    owners.sort_by_key(|(o, (n, _, _))| (std::cmp::Reverse(*n), *o));
    for (o, (n, v, i)) in owners {
        let _ = writeln!(md, "| {o} | {n} | {v} | {i} |");
    }
    let _ = writeln!(md);
    let (by_area, most) =
        crate::downstream_summary::tables(&crate::downstream_summary::reference_sysroot()?)?;
    let _ = writeln!(
        md,
        "By area (`cargo xtask downstream-summary`; areas by defining module; data = inductive types, constructors, recursors and structure projections, from the toolchain's .olean files; *value refs only* = mentioned in downstream types and values but never called from downstream compiled code):\n"
    );
    let _ = writeln!(md, "{by_area}");
    let _ = writeln!(
        md,
        "The 30 most referenced (*downstream declarations*: per library the larger of its value and IR counts, a lower bound of their union, summed over the libraries):\n"
    );
    let _ = writeln!(md, "{most}");
    let _ = writeln!(md, "| Area | Declarations used | Value refs | IR refs |");
    let _ = writeln!(md, "|---|--:|--:|--:|");
    let mut areas: Vec<_> = per_area.into_iter().collect();
    areas.sort_by_key(|(a, (n, _, _))| (std::cmp::Reverse(*n), a.clone()));
    for (a, (n, v, i)) in areas {
        let _ = writeln!(md, "| `{a}` | {n} | {v} | {i} |");
    }
    let _ = writeln!(md);
    let _ = writeln!(md, "The 50 most used declarations:\n");
    let _ = writeln!(md, "| Declaration | Module | Value refs | IR refs |");
    let _ = writeln!(md, "|---|---|--:|--:|");
    let mut top: Vec<&Use> = uses.iter().collect();
    top.sort_by_key(|u| (std::cmp::Reverse(u.values + u.ir), u.name.clone()));
    for u in top.into_iter().take(50) {
        let _ = writeln!(
            md,
            "| `{}` | `{}` | {} | {} |",
            u.name, u.module, u.values, u.ir
        );
    }
    let _ = writeln!(md);
    Ok(())
}

/// `--owner NAME`: the owner's modules in import order, with layer, code lines and port status.
fn list_owner(src: &Path, who: &str) -> Result<(), String> {
    let modules = collect(src)?;
    let by_name: BTreeMap<&str, &Module> = modules.iter().map(|m| (m.name.as_str(), m)).collect();
    let mut layer: BTreeMap<String, usize> = BTreeMap::new();
    fn depth<'a>(
        n: &'a str,
        by: &BTreeMap<&'a str, &'a Module>,
        memo: &mut BTreeMap<String, usize>,
    ) -> usize {
        if let Some(d) = memo.get(n) {
            return *d;
        }
        let d = by
            .get(n)
            .map(|m| {
                m.imports
                    .iter()
                    .map(|i| depth(i, by, memo) + 1)
                    .max()
                    .unwrap_or(0)
            })
            .unwrap_or(0);
        memo.insert(n.to_string(), d);
        d
    }
    let ported: BTreeSet<String> =
        std::fs::read_to_string(util::repo_root().join("target/slean/ported.txt"))
            .unwrap_or_default()
            .lines()
            .filter_map(|l| l.strip_suffix("\t1").map(str::to_string))
            .collect();
    let mut rows: Vec<(usize, &Module)> = modules
        .iter()
        .filter(|m| owner(&m.name) == who)
        .map(|m| (depth(&m.name, &by_name, &mut layer), m))
        .collect();
    rows.sort_by_key(|(d, m)| (*d, m.name.clone()));
    let total: usize = rows.iter().map(|(_, m)| m.code).sum();
    println!("{} modules, {total} code lines", rows.len());
    for (d, m) in rows {
        let status = if ported.contains(&m.name) {
            "ported"
        } else {
            ""
        };
        println!("{d:4} {:6} {} {status}", m.code, m.name);
    }
    Ok(())
}

/// Lean v4.36.0's sources as released (target/lean4-pristine/src, a git worktree of the
/// target/lean4 checkout at the tag, made on first use), so that PORTING.md does not depend on
/// the lean-patches the local target/lean4 carries.
fn pristine_sources(root: &Path) -> Result<PathBuf, String> {
    let dir = root.join("target/lean4-pristine");
    if !dir.join("src").is_dir() {
        let status = std::process::Command::new("git")
            .arg("-C")
            .arg(root.join("target/lean4"))
            .args(["worktree", "add", "--detach"])
            .arg(&dir)
            .arg("v4.36.0")
            .status()
            .map_err(|e| format!("git worktree add: {e}"))?;
        if !status.success() {
            return Err(format!(
                "git worktree add {} v4.36.0 failed (is target/lean4 a checkout of Lean? clone https://github.com/leanprover/lean4 there)",
                dir.display()
            ));
        }
    }
    Ok(dir.join("src"))
}

#[cfg(test)]
mod owners_tests {
    use super::OWNERS;

    /// Every OWNERS row can match: no earlier row is the same module or a prefix of it (first
    /// match wins; Dec 10, generic Lean.Data/Lean.Util rows silently shadowed later moves).
    #[test]
    fn no_owners_row_is_shadowed() {
        let mut shadowed = vec![];
        for (i, (m, o)) in OWNERS.iter().enumerate() {
            // A prefix row is shadowed only by an earlier prefix row covering it; an exact row by any
            // earlier row matching its module.
            let base = m.trim_end_matches('!');
            if let Some((p, po)) = OWNERS[..i].iter().find(|(p, _)| {
                super::row_matches(p, base) && (m.ends_with('!') || !p.ends_with('!'))
            }) {
                shadowed.push(format!("{m} -> {o} (shadowed by {p} -> {po})"));
            }
        }
        assert!(
            shadowed.is_empty(),
            "shadowed OWNERS rows:\n{}",
            shadowed.join("\n")
        );
    }
}

/// Whether an OWNERS row matches `module`: the module and its submodules, or only the module
/// itself when the row ends in `!` (an aggregate such as `Lean.Parser!`, whose submodules stay
/// with their own rows).
fn row_matches(row: &str, module: &str) -> bool {
    match row.strip_suffix('!') {
        Some(exact) => module == exact,
        None => module == row || module.starts_with(&format!("{row}.")),
    }
}
