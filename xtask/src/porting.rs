//! `cargo xtask porting`: PORTING.md, the inventory of Lean v4.36.0's Lean-written
//! implementation for the module-by-module port to Rust: sizes per area, import layers, and the
//! C++ for comparison.

use crate::util::{self, Args};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

pub const USAGE: &str = "  porting [--lean-src DIR] [--out FILE] [--check] [--owner NAME]
      Regenerate PORTING.md from Lean's sources (default target/lean4/src, as checked out by
      `cargo xtask lean-build`): modules and lines of the Lean-written implementation per area,
      the import layers between areas, and Lean's C++ for comparison. --check fails if the file
      is out of date. --owner prints that owner's modules in import order (layer, code lines,
      module, ported or not per target/slean/ported.txt) instead.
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
    let args = Args::parse(args, &["lean-src", "out", "owner"])?;
    args.check(&["lean-src", "out", "check", "owner"])?;
    let root = util::repo_root();
    let src = args
        .value("lean-src")
        .map(PathBuf::from)
        .unwrap_or(root.join("target/lean4/src"));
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

- **Paused** (vjeux, Dec 8): no new ports until the new porting plan is agreed.
- **Method** (vjeux, Dec 8): port from the module's Lean source as straightforward, idiomatic Rust, at translation speed. Do not read the generated C, and do not mirror the compiler's closures, specializations, cell reuse or allocation sites. Signatures (symbol names, the `_redArg` and `___boxed` forms, which arguments are borrowed or owned) come from the compiled module, through `cargo xtask port-skeleton --module Lean.X --out FILE`; bodies come from the Lean source. Heartbeats: charge approximately where the Lean source allocates (one allocation per constructor or closure the source builds; the Rust helpers that build Lean objects do it), with no exactness requirement; per-command totals should stay within a few percent of Lean's. A test or Mathlib file whose outcome changes because of heartbeats is fixed when it shows up. Port a whole area (dozens of modules, thousands of lines) between full gate runs; while writing, run only a fast smoke check (build, the area's own test files and a few hundred tests); land a batch every few hours, reporting the Lean lines ported per hour (target: 1,000 or more).
- **Unit: a whole module.** Lean compiles each module to one C file. Calls inside a module are direct and often inlined, so a function cannot be swapped alone. A Rust port, one Rust module per Lean module with a comment naming the source file, defines the module's *required symbols*: those other code references (the undefined symbols of every other linked object, Lean's C++ included), its initializers (`initialize_`, `runtime_initialize_`, `meta_initialize_<Module>`), and the native code of its public declarations and of their `_redArg` forms (`l_<name>`, `l_<name>___redArg` and their `___boxed` wrappers), which other modules' C and IR call by name (the interpreter tries `___boxed` first); interpreting their IR instead would allocate differently. A port also defines the `___boxed` wrapper of every function it replaces: the original's wrapper would run the renamed original, whose closed terms are a second copy (the kernel agent's +3 heartbeats on grind's Theorems). They keep the same ABI and calling convention (which arguments are borrowed or owned: the compiled module's signatures, from `port-skeleton`). The compiler's other helpers (`_spec_N`, `_lam_N`, `_closed_N`, ...) need no counterpart: the original keeps them under their own names. Interpreted code calls native code by symbol name, so it reaches the port too.
- **Build.** `cargo xtask slean` finds the symbols the Rust crates define, from the dev-profile rlibs of `slean-cli`'s closure. When they cover a module's required symbols, the module's object leaves its archive and a copy is linked instead in which the symbols Rust defines are renamed `slean_lean_<symbol>`, as for C++ (`slean_cpp_<symbol>`); its other globals keep their names, so code that calls them (the interpreter included) still runs them natively. A module covered partly is an error listing the missing symbols, so nothing half-switches. Reference every entry point from the binary (`slean_frontend::lean::entry_points()` and the like) so the linker keeps them.
- **API** (`slean_leanobj::port`): in each entry point, `port::enabled(MODULE)` decides between the port and the original (`port::original::<F>(\"l_...\")`, the renamed symbol); `port::object(MODULE, function, shape, owned, rust, lean)` and `port::scalar(MODULE, function, owned, rust, lean)` run the cross-check when it is on; `owned` lists the arguments the entry point consumes, and in check mode each run gets its own new reference to them, so both runs see the same reference counts (`rust` itself never takes extra references). `slean_leanobj::entry!(MODULE, \"Lean.f\", fn l_Lean_f(a: O, b: O) -> O, owned [a, b], body)` writes such an entry point in one line (the original looked up once; `-> u8` and other scalars use `port::scalar`; an optional `shape: Shape::DiffFrom(env)` for results that update an input, such as an environment; `unchecked` instead of `owned [...]` for an entry point whose effect on shared state must not run twice, such as an extension write logged in `declChangeLog`). In check mode the port runs first with its thread's stdout/stderr dropped (only the original's output shows); heartbeats are compared only when the port wrote nothing, and on a difference the port runs once more, warm (the first run pays for closed terms both runs initialize on first use). `slean_leanobj::module_init!` writes the three initializers: imports first, each step stopping at the first error; `globals` (objects the initializer sets) are copied from the original when the port is disabled and into the original when it is enabled, so the original that checks and forwarders run sees the same state (the same `IO.Ref`s); `aliases` (`SyncPtr` globals of static objects) point at the original's objects, so objects built by either implementation share one identity, as in Lean (sharing shows in .olean files and in the cross-check). `slean_leanobj::compiled` has what compiled code does with objects: `take`/`take_some`/`build`/`free` for cell reuse (reset/reuse), IO results (`io_ok`, `io_error`, `io_take`, `io_try!`), closures and `apply`, and the instance dictionaries of generic monadic code (`Monad`, `MonadExcept`, `MonadRef`, `MonadError`); `slean_leanobj::inductive::ctor_elims!` defines an inductive's compiler-made eliminators (`enum_elims!` for an enumeration, whose values are unboxed `u8`); `slean_leanobj::static_name!(X = \"Lean.M.0.f\")` a static `Name` chain with its hashes computed at compile time; `module_init!`'s optional `scalar_globals: [l_M_flag: u8];` scalar globals the initializer sets. `slean_leanobj::statics` has static objects laid out like the compiler's closed terms (`static_string!`, `StaticCtor`, `StaticArray`, `StaticClosure`, `SyncPtr` for exported `const lean_object*` globals) and `ObjOnce` for lazily built constants; use them where they make the port simpler, not to reproduce the compiled code. Reference ports: `crates/slean-frontend/src/lean/` (`Lean.PrivateName`: pure functions and a static name; `Lean.Runtime`: globals set by the initializer; `Lean.InternalExceptionId`: an `IO.Ref` created at initialization, static closures and IO results).
- **Switching** (agreed with the oracle track): `SLEAN_RUST=<modules|all|none>` picks the ports in use (default: all). A disabled port forwards each entry point, initializers included, to the renamed original. `slean --slean-ported` prints one JSON line `{\"module\": ..., \"ported\": true|false}` per module of Lean's implementation, for the oracle's share-replaced numbers.
- **Checking.** `SLEAN_RUST_CHECK=<modules|all>` runs the port and then the original at each call of those modules' entry points. The port's result is digested and released before the original runs, so both start from the same reference counts. Results are compared structurally (`crosscheck::structural`: a digest by value, whatever the sharing; strings, numbers and scalar arrays by value, closures by arity and fixed arguments); `SLEAN_RUST_CHECK_SHARING=1` also compares sharing and `SLEAN_CHECK_HEARTBEATS=1` heartbeats, both off by default. The shapes are slean-leanobj's crosscheck shapes (`ST.Ref` states snapshotted and restored around the extra run: `crosscheck_m`, elaborator core). Each mismatch appends one JSON line to `SLEAN_RUST_CHECK_LOG=<file>` (`{\"module\", \"function\", \"call\", \"expected\", \"actual\"}`), and the original's result and heartbeats are kept, so the output never changes. The C++ ports' `SLEAN_CROSSCHECK=1` aborts at the first mismatch instead.
- **Function hooks.** Inside a large module not yet ported, a hot function can be replaced alone through a lean-patches/ patch that makes its body call an `@[extern]` hook, whose C default calls the Lean original (the only way calls inside a module reach Rust). The Rust hook honors its module's switch, forwarding to the original when the module is not in `SLEAN_RUST`, is cross-checked the same way, and goes away when the whole module is ported.
- **Testing a port.** Callers often inline or specialize a module's generic functions, so most real calls never reach its entry points. In an interpreted test file, reach one through a compiled Lean function that calls it without specializing it (e.g. `DiscrTree.insert` calls `insertKeyValue___redArg`); an `@[extern \"l_...\"] opaque` does not work there, since the interpreter looks up the opaque's own symbol (it works only in natively compiled code, such as a `lake exe`). Run the file plain, under `SLEAN_RUST=none` and under `SLEAN_RUST_CHECK`, and prove the path is real with a deliberately broken port (it must change the plain output and log mismatches under the check). `SLEAN_RUST_CHECK_VERBOSE=1` adds both serializations to the log.
- **Gate.** A batch lands when `cargo xtask oracle lean-tests` and `lean-bench` give the same outcomes as the reference (messages, verdicts, declarations) with its ports on, with `SLEAN_RUST_CHECK` covering them and an empty log (structural results), and with `SLEAN_RUST=none`, and when `--slean-ported` reports the ports. Heartbeats are an informational metric, not a landing gate: `cargo xtask oracle heartbeats --slean <bin> --rust <the batch's modules>` against `--rust none` goes in the batch's commit message. Run it on a quiet box: Lean's main-thread heartbeats depend on task timing, so the release itself varies on some commands, and about 0.4% of tests/elab commands vary only in slean, through its different thread timing (not allocations); the oracle's rule (a command constant on both sides must be equal, a varying one must have overlapping ranges over N runs) accounts for that, and load makes more commands flip. A deliberately broken port must show up as mismatches in the log (the positive control).
- **`Init` and `Std`**: their declarations stay Lean, as the library everything is proved against. The executable code of their hot functions moves to Rust by the same symbol replacement (runtime track, after R3, profiled on Mathlib's metaprograms once native compilation works), keeping observable behavior and outcome parity with the oracle.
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
    ("Lean.Level", "olean/db"),
    ("Lean.Declaration", "olean/db"),
    ("Lean.Message", "olean/db"),
    ("Lean.Exception", "olean/db"),
    ("Lean.Log", "olean/db"),
    ("Lean.Util.InstantiateLevelParams", "elaborator core"),
    ("Lean.Level", "olean/db"),
    ("Lean.Declaration", "olean/db"),
    ("Lean.Message", "olean/db"),
    ("Lean.Exception", "olean/db"),
    ("Lean.Log", "olean/db"),
    ("Lean.Elab.Deriving", "tactics"),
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
    // bv_decide: the SAT side is kernel perf's, the frontend (normalization, reflection, the
    // tactic itself) is tactics' (coordinator, Dec 8).
    ("Lean.Meta.Tactic.BVDecide.LRAT", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide.External", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide.Counterexample", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide.Prover", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide", "tactics"),
    ("Lean.Elab.Tactic.BVDecide", "tactics"),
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
pub(crate) fn owner(module: &str) -> &'static str {
    OWNERS
        .iter()
        .find(|(p, _)| module == *p || module.starts_with(&format!("{p}.")))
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
