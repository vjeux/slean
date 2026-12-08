//! `cargo xtask porting`: PORTING.md, the inventory of Lean v4.36.0's Lean-written
//! implementation for the module-by-module port to Rust: sizes per area, import layers, and the
//! C++ for comparison.

use crate::util::{self, Args};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  porting [--lean-src DIR] [--out FILE] [--check]
      Regenerate PORTING.md from Lean's sources (default target/lean4/src, as checked out by
      `cargo xtask lean-build`): modules and lines of the Lean-written implementation per area,
      the import layers between areas, and Lean's C++ for comparison. --check fails if the file
      is out of date.
";

/// A Lean module of Lean's own sources.
struct Module {
    name: String,
    /// Path relative to the source root, e.g. `Lean/Elab/Term.lean`.
    rel: String,
    lines: usize,
    /// Lines with code: at least one token that is not a comment or doc comment.
    code: usize,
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
    let args = Args::parse(args, &["lean-src", "out"])?;
    args.check(&["lean-src", "out", "check"])?;
    let root = util::repo_root();
    let src = args
        .value("lean-src")
        .map(PathBuf::from)
        .unwrap_or(root.join("target/lean4/src"));
    let out = args
        .value("out")
        .map(PathBuf::from)
        .unwrap_or(root.join("PORTING.md"));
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

fn collect(src: &Path) -> Result<Vec<Module>, String> {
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
        // `Init` and `Std` stay Lean, and stay whole here.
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
        "slean ports Lean's whole implementation to Rust, module by module and faithfully (the approach of TypeScript's port to Go): each Rust module replaces a compiled Lean module behind the same C symbols and `@[export]`s, on Lean's own objects wherever Lean code can see them, so the mixed system always runs and the oracle checks every step. `Init` and `Std`, the library people import, stay Lean, as does user and Mathlib code (tactics, macros, elaborators, `#eval`, `lakefile.lean`), compiled and run by slean and calling the Rust implementation through Lean's API. Method, milestones (P0 to P4) and owners: [PLAN.md](PLAN.md), \"The Rust port\".\n"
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
        ("Init (stays Lean)", "Init"),
        ("Std (stays Lean)", "Std"),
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
    owners.sort_by_key(|(o, (_, c))| (**o == "stays Lean", std::cmp::Reverse(*c)));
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

- **Unit: a whole module.** Lean compiles each module to one C file; calls inside a module are direct (and often inlined), so a function cannot be swapped alone. A Rust port defines every global C symbol of the module's object file (its `l_*` functions and constants, its `initialize_<Module>`), with the same ABI and on Lean's own objects wherever Lean code can see them. The interpreter finds native code by those names too, so interpreted Mathlib code calls the port.
- **Build.** `cargo xtask slean` finds the symbols the Rust crates define (the dev-profile rlibs of `slean-cli`'s closure). For each module they cover entirely, it keeps the module's original object with all its global symbols renamed `slean_lean_<symbol>`, as it already does for C++ (`slean_cpp_<symbol>`). A module covered only partly is an error, so nothing half-switches.
- **Switching** (agreed with the oracle track): `SLEAN_RUST=<modules|all|none>` picks the ports in use (default: all). A disabled port forwards each entry point, its initializer included, to the renamed Lean original. `slean --slean-ported` prints one JSON line `{\"module\": ..., \"ported\": true|false}` per module of Lean's implementation, for the oracle's share-replaced numbers.
- **Checking.** `SLEAN_RUST_CHECK=<modules|all>` runs the Lean original and the port at each call of those modules' entry points. It compares results, sharing and heartbeats with slean-leanobj's crosscheck: results by structure and sharing, or by differences from the inputs for updated states; `ST.Ref` states are snapshotted and restored around the extra run. It appends one JSON line per mismatch to `SLEAN_RUST_CHECK_LOG=<file>` (`{\"module\", \"function\", \"call\", \"expected\", \"actual\"}`), without changing the output. The C++ ports' `SLEAN_CROSSCHECK=1` aborts at the first mismatch instead.
- **Function hooks.** Inside a large module not yet ported, a hot function can be replaced alone through a lean-patches/ patch that makes its body call an `@[extern]` hook, whose C default calls the Lean original (the only way calls inside a module reach Rust). The Rust hook honors the switch of its module, forwarding to the original when the module is not in `SLEAN_RUST`, is cross-checked the same way, and goes away when the whole module is ported.
- **Gate.** A port lands when `cargo xtask oracle lean-tests` and `lean-bench` give results identical to the reference, both with the port and under `SLEAN_RUST_CHECK`, and `--slean-ported` reports it.
";

/// Who ports what (PLAN.md, "The Rust port"): the first matching module-name prefix wins.
/// `Init` and `Std` stay Lean.
const OWNERS: &[(&str, &str)] = &[
    ("Init", "stays Lean"),
    ("Std", "stays Lean"),
    ("Lake", "build"),
    ("LakeMain", "build"),
    ("Lean.Server", "build"),
    ("Lean.Widget", "build"),
    ("Lean.Environment", "olean/db"),
    ("Lean.EnvExtension", "olean/db"),
    ("Lean.ScopedEnvExtension", "olean/db"),
    ("Lean.CompactedRegion", "olean/db"),
    ("Lean.ImportingFlag", "olean/db"),
    ("Lean.ExtraModUses", "olean/db"),
    ("Lean.Replay", "olean/db"),
    ("Lean.Util.InstantiateLevelParams", "elaborator core"),
    ("Lean.Data", "olean/db"),
    ("Lean.Util", "olean/db"),
    ("Lean.PrettyPrinter", "olean/db"),
    ("Lean.Compiler", "IR"),
    ("LeanIR", "IR"),
    ("Leanc", "IR"),
    ("Lean.Parser", "runtime"),
    ("Lean.ParserCompiler", "runtime"),
    ("Lean.Linter", "runtime"),
    ("Lean.DocString", "runtime"),
    ("Lean.Elab.DocString", "runtime"),
    ("Lean.Meta.Tactic.Grind", "kernel"),
    ("Lean.Elab.Tactic.Grind", "kernel"),
    ("LeanChecker", "kernel"),
    ("Lean.Meta.Sym", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide", "kernel perf"),
    ("Lean.Elab.Tactic.BVDecide", "kernel perf"),
    ("Lean.Cadical", "kernel perf"),
    ("LeanExport", "kernel perf"),
    ("Lean.Meta.Tactic.Simp", "elaborator core"),
    ("Lean.Meta.Tactic", "tactics"),
    ("Lean.Elab.Tactic", "tactics"),
    ("Lean.LibrarySuggestions", "tactics"),
    ("Lean.Meta", "elaborator core"),
    ("Lean", "frontend"),
];

/// The owner of a module: the first prefix of `OWNERS` that is the module or one of its
/// ancestors.
fn owner(module: &str) -> &'static str {
    OWNERS
        .iter()
        .find(|(p, _)| module == *p || module.starts_with(&format!("{p}.")))
        .map(|(_, o)| *o)
        .unwrap_or("frontend")
}
