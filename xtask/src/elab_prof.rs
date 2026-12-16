//! `cargo xtask elab-prof`: where Lean's elaborator spends its time, for the elaborator-core
//! track (ELABORATOR.md).
//!
//! `run` elaborates files with a `lean` binary under Lean's own profiler (`-Dprofiler=true`) and,
//! unless `--no-perf`, under `perf record` with call graphs (frame pointers by default, which a
//! Lean built with them has (Lean's own CMake build with `-fno-omit-frame-pointer`), or pass
//! `--call-graph dwarf` for a stock build). `report` aggregates the runs: Lean's profiler
//! categories, and from the perf samples the time per Lean function (self and inclusive), per
//! elaborator component ("bucket": whnf, isDefEq, type classes, simp, ...), and per runtime leaf
//! class (reference counting, allocation, ...).
//!
//! Lean's C symbols are demangled with a port of `Name.demangle`
//! (Lean v4.36.0 `src/Lean/Compiler/NameMangling.lean`, Apache-2.0).

use crate::util::{self, Args};
use slean_oracle::process::{self, Spec};
use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

pub const USAGE: &str =
    "  elab-prof run --lean FILE --out DIR [--lean-path P] [--root DIR] [--files-from FILE]
                [--module-prefix P] [--sample N [--seed S]] [--jobs N] [--freq HZ]
                [--call-graph fp|dwarf]
                [--no-perf | --instructions] [--timeout S] [--lean-arg ARG]... [--env K=V]...
                FILE|MODULE...
      Elaborate each file with `lean -Dprofiler=true` (under `perf record -g` unless
      --no-perf; --instructions counts retired instructions and cycles with `perf stat`
      instead), writing
      DIR/<name>.out (Lean's output), DIR/<name>.perf.data and
      DIR/<name>.usage.json. A MODULE (no .lean suffix) is resolved against --root.
      --files-from takes one file or module per line, or a library root such as Mathlib.lean
      (its `import` lines); --module-prefix P keeps the modules starting with P. --sample N
      picks N of them uniformly (deterministic per --seed).
      --lean-path sets LEAN_PATH (e.g. `lake env printenv LEAN_PATH` in a Mathlib checkout);
      --env sets other variables (SLEAN_META=off, SLEAN_RUST_CHECK=…, ...).
  elab-prof compare A B [--metric instructions|cycles|user|wall] [--top N]
      For the files of run directories A and B: the ratio B/A of the metric (total, geometric
      mean, extremes), and whether Lean's messages (the output without profiler lines) are
      identical.
  elab-prof report DIR... [--top N] [--json FILE] [--callers SYM]... [--bucket B]...
      Aggregate the runs in DIR: Lean's profiler categories; from the perf samples, the time
      per elaborator component (inclusive, and exclusive by innermost component), per runtime
      leaf class, and the top functions by self and inclusive time. --callers prints who calls
      the functions whose demangled name contains SYM; --bucket prints the top functions
      inside a component.
";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut args = args.peekable();
    match args.next().as_deref() {
        Some("run") => run_files(args),
        Some("report") => report(args),
        Some("compare") => compare(args),
        _ => Err(format!("usage:\n{USAGE}")),
    }
}

// ---------------------------------------------------------------------------------------------
// Running

fn slug(path: &Path, root: Option<&Path>) -> String {
    let rel = root.and_then(|r| path.strip_prefix(r).ok()).unwrap_or(path);
    let s = rel.with_extension("").to_string_lossy().replace('/', ".");
    s.trim_start_matches('.').to_string()
}

fn run_files(args: impl Iterator<Item = String>) -> Result<(), String> {
    let known = [
        "lean",
        "out",
        "lean-path",
        "root",
        "files-from",
        "jobs",
        "freq",
        "call-graph",
        "no-perf",
        "timeout",
        "lean-arg",
        "sample",
        "seed",
        "module-prefix",
        "env",
        "instructions",
    ];
    let args = Args::parse(
        args,
        &[
            "lean",
            "out",
            "lean-path",
            "root",
            "files-from",
            "jobs",
            "freq",
            "call-graph",
            "timeout",
            "lean-arg",
            "sample",
            "seed",
            "module-prefix",
            "env",
        ],
    )?;
    args.check(&known)?;
    let lean = PathBuf::from(args.value("lean").ok_or("--lean is required")?);
    let lean = std::fs::canonicalize(&lean).map_err(|e| format!("{}: {e}", lean.display()))?;
    let out = PathBuf::from(args.value("out").ok_or("--out is required")?);
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let root = args.value("root").map(PathBuf::from);
    let freq = args.value("freq").unwrap_or("499").to_string();
    let call_graph = args.value("call-graph").unwrap_or("fp").to_string();
    // --instructions counts retired instructions with `perf stat` instead of sampling.
    let instructions = args.has("instructions");
    let perf = !args.has("no-perf") && !instructions;
    let timeout: u64 = args
        .value("timeout")
        .unwrap_or("3600")
        .parse()
        .map_err(|e| format!("--timeout: {e}"))?;
    let lean_args: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "lean-arg")
        .filter_map(|(_, v)| v.clone())
        .collect();
    let mut names: Vec<String> = args.positional.clone();
    if let Some(f) = args.value("files-from") {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
        // One file or module per line; `import M` / `public import M` lines (a library's root
        // file, such as Mathlib.lean) count as the module M, other Lean lines are skipped.
        for l in text.lines() {
            let l = l.trim();
            let l = l.strip_prefix("public ").unwrap_or(l);
            let l = match l.strip_prefix("import ") {
                Some(m) => m.trim(),
                None if l.contains(' ') || l == "module" || l.starts_with("--") => continue,
                None => l,
            };
            if !l.is_empty() && !l.starts_with('#') {
                names.push(l.to_string());
            }
        }
    }
    if let Some(prefix) = args.value("module-prefix") {
        // e.g. `Mathlib.` to skip a root file's imports of other packages (Std, Batteries)
        names.retain(|n| n.starts_with(prefix));
    }
    if let Some(n) = args.value("sample") {
        // A deterministic uniform sample (splitmix64, partial Fisher-Yates), in input order.
        let n: usize = n.parse().map_err(|e| format!("--sample: {e}"))?;
        let mut state: u64 = args
            .value("seed")
            .unwrap_or("1")
            .parse()
            .map_err(|e| format!("--seed: {e}"))?;
        let mut next = || {
            state = state.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        };
        let mut idx: Vec<usize> = (0..names.len()).collect();
        let k = n.min(idx.len());
        for i in 0..k {
            let j = i + (next() % (idx.len() - i) as u64) as usize;
            idx.swap(i, j);
        }
        let mut chosen = idx[..k].to_vec();
        chosen.sort();
        names = chosen.into_iter().map(|i| names[i].clone()).collect();
    }
    let mut files = Vec::new();
    for n in &names {
        let p = if n.ends_with(".lean") {
            PathBuf::from(n)
        } else {
            let r = root
                .as_ref()
                .ok_or_else(|| format!("{n}: a module name needs --root"))?;
            r.join(n.replace('.', "/")).with_extension("lean")
        };
        let p = std::fs::canonicalize(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        files.push(p);
    }
    if files.is_empty() {
        return Err("no files".into());
    }
    let root_canon = root.as_ref().and_then(|r| std::fs::canonicalize(r).ok());
    let jobs = util::jobs(&args);
    process::install_signal_handlers();
    let results = util::par_map(&files, jobs, |file| {
        let name = slug(file, root_canon.as_deref());
        let log = out.join(format!("{name}.out"));
        let data = out.join(format!("{name}.perf.data"));
        // `lean` computes the module name of its input from the working directory (its `--root`
        // default), so run in --root to get the module names Lake builds with: private names and
        // the module system depend on them.
        let cwd = root_canon
            .clone()
            .unwrap_or_else(|| file.parent().unwrap().to_path_buf());
        let mut spec = if perf {
            Spec::new("perf", &cwd).args([
                "record".to_string(),
                "-q".into(),
                "-F".into(),
                freq.clone(),
                "--call-graph".into(),
                call_graph.clone(),
                "-o".into(),
                data.display().to_string(),
                "--".into(),
                lean.display().to_string(),
            ])
        } else {
            Spec::new(&lean, &cwd)
        };
        spec = spec
            .arg("-Dprofiler=true")
            .args(lean_args.iter().cloned())
            .arg(file.as_os_str().to_owned())
            .timeout(Duration::from_secs(timeout));
        if let Some(lp) = args.value("lean-path") {
            spec = spec.env("LEAN_PATH", lp);
        }
        for (k, v) in &args.flags {
            if k == "env"
                && let Some((name, value)) = v.as_deref().and_then(|v| v.split_once('='))
            {
                spec = spec.env(name, value);
            }
        }
        spec.perf = instructions;
        let r = process::run(&spec, &log);
        let line = match &r {
            Ok(o) => {
                let json = serde_json::json!({
                    "file": file.display().to_string(),
                    "exit": o.exit.to_string(),
                    "wall_s": o.usage.wall_s,
                    "user_s": o.usage.user_s,
                    "sys_s": o.usage.sys_s,
                    "max_rss_kb": o.usage.max_rss_kb,
                    "instructions": o.usage.instructions,
                    "cycles": o.usage.cycles,
                });
                let _ = std::fs::write(
                    out.join(format!("{name}.usage.json")),
                    serde_json::to_string_pretty(&json).unwrap(),
                );
                format!(
                    "{name}: {} wall {:.1} s user {:.1} s rss {} MB",
                    o.exit,
                    o.usage.wall_s,
                    o.usage.user_s,
                    o.usage.max_rss_kb / 1024
                )
            }
            Err(e) => format!("{name}: error {e}"),
        };
        eprintln!("{line}");
        line
    });
    let failed = results
        .iter()
        .filter(|l| !l.contains("exit code 0"))
        .count();
    eprintln!(
        "elab-prof: {} files, {failed} not exit code 0",
        results.len()
    );
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Lean symbol demangling (port of `Name.demangle`, Lean v4.36.0 NameMangling.lean)

#[derive(Clone, Debug, PartialEq)]
enum Comp {
    Str(String),
    Num(u64),
}

struct Demangler<'a> {
    s: &'a [u8],
    res: Vec<Comp>,
}

impl Demangler<'_> {
    fn hex(&self, p: usize, k: usize) -> Option<(usize, u32)> {
        let mut acc = 0u32;
        for i in 0..k {
            let c = *self.s.get(p + i)?;
            let d = match c {
                b'0'..=b'9' => c - b'0',
                b'a'..=b'f' => c - b'a' + 10,
                _ => return None,
            };
            acc = (acc << 4) | d as u32;
        }
        Some((p + k, acc))
    }

    fn push_str(&mut self, acc: String) {
        self.res.push(Comp::Str(acc));
    }

    fn name_start(&mut self, mut p: usize) {
        loop {
            if p == self.s.len() {
                return;
            }
            let ch = self.s[p];
            p += 1;
            if ch.is_ascii_digit() {
                if ch == b'0' && self.s.get(p) == Some(&b'0') {
                    return self.aux(p + 1, String::new(), 0);
                }
                // decodeNum
                let mut n = (ch - b'0') as u64;
                loop {
                    if p == self.s.len() {
                        self.res.push(Comp::Num(n));
                        return;
                    }
                    let c = self.s[p];
                    p += 1;
                    if c.is_ascii_digit() {
                        n = n.wrapping_mul(10).wrapping_add((c - b'0') as u64);
                    } else {
                        self.res.push(Comp::Num(n));
                        if p == self.s.len() {
                            return;
                        }
                        p += 1;
                        break;
                    }
                }
                continue; // nameStart again
            } else if ch == b'_' {
                return self.aux(p, String::new(), 1);
            } else {
                return self.aux(p, (ch as char).to_string(), 0);
            }
        }
    }

    fn aux(&mut self, mut p: usize, mut acc: String, mut ucount: usize) {
        loop {
            if p == self.s.len() {
                acc.push_str(&"_".repeat(ucount / 2));
                self.push_str(acc);
                return;
            }
            let ch = self.s[p];
            p += 1;
            if ch == b'_' {
                ucount += 1;
                continue;
            }
            if ucount.is_multiple_of(2) {
                acc.push_str(&"_".repeat(ucount / 2));
                acc.push(ch as char);
                ucount = 0;
                continue;
            }
            if ch.is_ascii_digit() {
                acc.push_str(&"_".repeat(ucount / 2));
                self.push_str(std::mem::take(&mut acc));
                if ch == b'0' && self.s.get(p) == Some(&b'0') {
                    p += 1;
                    ucount = 0;
                    continue;
                }
                // decodeNum, then nameStart
                let mut n = (ch - b'0') as u64;
                loop {
                    if p == self.s.len() {
                        self.res.push(Comp::Num(n));
                        return;
                    }
                    let c = self.s[p];
                    p += 1;
                    if c.is_ascii_digit() {
                        n = n.wrapping_mul(10).wrapping_add((c - b'0') as u64);
                    } else {
                        self.res.push(Comp::Num(n));
                        if p == self.s.len() {
                            return;
                        }
                        return self.name_start(p + 1);
                    }
                }
            }
            let esc = match ch {
                b'x' => self.hex(p, 2),
                b'u' => self.hex(p, 4),
                b'U' => self.hex(p, 8),
                _ => None,
            };
            if let Some((q, v)) = esc {
                acc.push_str(&"_".repeat(ucount / 2));
                acc.push(char::from_u32(v).unwrap_or('?'));
                p = q;
                ucount = 0;
                continue;
            }
            self.push_str(std::mem::take(&mut acc));
            acc.push_str(&"_".repeat(ucount / 2));
            acc.push(ch as char);
            ucount = 0;
        }
    }
}

fn demangle_comps(mangled: &str) -> Vec<Comp> {
    let mut d = Demangler {
        s: mangled.as_bytes(),
        res: Vec::new(),
    };
    d.name_start(0);
    d.res
}

fn comps_to_string(c: &[Comp]) -> String {
    let mut s = String::new();
    for (i, x) in c.iter().enumerate() {
        if i > 0 {
            s.push('.');
        }
        match x {
            Comp::Str(t) => s.push_str(t),
            Comp::Num(n) => s.push_str(&n.to_string()),
        }
    }
    s
}

/// A frame's function, demangled: `name` is the full demangled name; `base` drops the private
/// prefix and the compiler's suffixes (`_redArg`, `_lam_N`, `spec_N`, `_boxed`, ...), and for a
/// specialization `f._at_.g.spec_N` it is `f`.
#[derive(Clone, Debug)]
struct FnName {
    base: String,
}

fn strip_private(c: &[Comp]) -> &[Comp] {
    if let Some(Comp::Str(s)) = c.first()
        && s == "_private"
        && let Some(i) = c.iter().position(|x| *x == Comp::Num(0))
    {
        return &c[i + 1..];
    }
    c
}

fn is_suffix_comp(x: &Comp) -> bool {
    match x {
        Comp::Num(_) => false,
        Comp::Str(s) => {
            s.starts_with('_')
                || (s.starts_with("spec_") && s[5..].chars().all(|c| c.is_ascii_digit()))
        }
    }
}

fn demangle_symbol(sym: &str) -> FnName {
    let lean = sym
        .strip_prefix("l_")
        .or_else(|| sym.strip_prefix("_init_l_"))
        .or_else(|| {
            // package symbols: lp_<pkg>_<name>
            sym.strip_prefix("lp_")
                .and_then(|r| r.split_once('_').map(|(_, n)| n))
        });
    match lean {
        Some(m) if !m.is_empty() && !sym.contains("::") => {
            let comps = demangle_comps(m);
            let c = strip_private(&comps);
            let end = c.iter().position(is_suffix_comp).unwrap_or(c.len());
            let mut base = comps_to_string(&c[..end.max(1).min(c.len())]);
            if base.is_empty() {
                base = comps_to_string(&comps);
            }
            FnName { base }
        }
        _ => {
            // C/C++: drop the parameter list and the ABI tags.
            let mut s = sym.to_string();
            if let Some(i) = s.find('(') {
                s.truncate(i);
            }
            if let Some(i) = s.find("[abi:") {
                s.truncate(i);
            }
            if let Some(i) = s.find('+')
                && s[i + 1..].starts_with("0x")
            {
                s.truncate(i);
            }
            FnName { base: s }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Buckets

/// Elaborator components, by demangled base-name prefix. Checked in order; the first match
/// wins. A frame with no match belongs to no component (runtime, data structures, ...), and
/// its time goes to the innermost component on its stack.
const BUCKETS: &[(&str, &[&str])] = &[
    (
        "instantiateMVars",
        &[
            "Lean.instantiateMVars",
            "Lean.instantiateLevelMVars",
            "Lean.Meta.instantiateMVars",
            "Lean.MVarId.instantiateMVars",
            "lean_instantiate_expr_mvars",
            "lean_instantiate_level_mvars",
            "lean::instantiate_mvars",
            "lean::instantiate_lmvars",
            "Lean.instantiateExprMVars",
        ],
    ),
    (
        "DiscrTree",
        &[
            "Lean.Meta.DiscrTree.",
            "Lean.Meta.LazyDiscrTree.",
            "Lean.Meta.Grind.EMatchTheorem",
        ],
    ),
    (
        "synthInstance",
        &[
            "Lean.Meta.synthInstance",
            "Lean.Meta.SynthInstance.",
            "Lean.Meta.trySynthInstance",
            "Lean.Meta.synthPending",
            "Lean.Meta.SynthNorm.",
            "Lean.Meta.getInstances",
            "Lean.Elab.Term.synthesizeInstMVarCore",
            "Lean.Elab.Term.synthesizeSyntheticMVars",
            "Lean.Meta.isClass",
            "Lean.Meta.isClassQuick",
            "Lean.Meta.isClassExpensive",
        ],
    ),
    (
        "isDefEq",
        &[
            "Lean.Meta.isExprDefEq",
            "Lean.Meta.isDefEq",
            "Lean.Meta.isLevelDefEq",
            "Lean.Meta.ExprDefEq.",
            "Lean.Meta.checkpointDefEq",
            "Lean.Meta.isDefEqStuck",
            "Lean.Meta.CheckAssignment.",
            "Lean.Meta.checkAssignment",
            "Lean.Meta.processPostponed",
            "Lean.Meta.solveUnificationHint",
            "Lean.Meta.isExprDefEqAux",
            "Lean.Meta.Offset",
            "Lean.Meta.isDefEqOffsetNat",
            "Lean.Meta.evalNat",
            "Lean.Meta.lazyDeltaReduction",
            "Lean.Meta.unstuckMVar",
        ],
    ),
    (
        "whnf",
        &[
            "Lean.Meta.whnf",
            "Lean.Meta.unfoldDefinition",
            "Lean.Meta.reduceMatcher",
            "Lean.Meta.reduceRec",
            "Lean.Meta.reduceNat",
            "Lean.Meta.reduceBinNatOp",
            "Lean.Meta.reduceNative",
            "Lean.Meta.reduceProj",
            "Lean.Meta.reduceProjOf",
            "Lean.Meta.project",
            "Lean.Meta.unfoldProjInst",
            "Lean.Meta.getUnfoldableConst",
            "Lean.Meta.getConstNoEx",
            "Lean.Meta.smartUnfolding",
            "Lean.Meta.canUnfold",
            "Lean.Meta.getStuckMVar",
            "Lean.Meta.toCtorIfLit",
            "Lean.Meta.WHNF",
            "Lean.Meta.deltaBetaDefinition",
            "Lean.Meta.unfoldNestedMatchers",
            "Lean.Meta.reduce",
            "Lean.Meta.Match.MatcherInfo",
            "Lean.Meta.getMatcherInfo",
            "Lean.Meta.isAuxDef",
            "Lean.Meta.zetaReduce",
            "Lean.Meta.headBeta",
        ],
    ),
    (
        "inferType",
        &[
            "Lean.Meta.inferType",
            "Lean.Meta.InferType.",
            "Lean.Meta.throwFunctionExpected",
            "Lean.Meta.isProp",
            "Lean.Meta.isProof",
            "Lean.Meta.isType",
            "Lean.Meta.isTypeFormer",
            "Lean.Meta.getLevel",
            "Lean.Meta.typeFormerTypeLevel",
            "Lean.Meta.isPropQuick",
            "Lean.Meta.isProofQuick",
            "Lean.Meta.getFunInfo",
            "Lean.Meta.FunInfo",
        ],
    ),
    (
        "kernel",
        &[
            "lean::type_checker",
            "lean::environment",
            "lean::add_inductive",
            "lean::inductive",
            "lean_add_decl",
            "lean_kernel_",
            "Lean.Kernel.",
            "Lean.Environment.addDecl",
            "Lean.addDecl",
            "lean::expr_eq_fn",
            "lean::check_",
        ],
    ),
    (
        "interpreter",
        &[
            "lean::ir::",
            "lean_run_init",
            "lean_eval_const",
            "lean_run_mod_init",
        ],
    ),
    (
        "simp",
        &[
            "Lean.Meta.Simp.",
            "Lean.Meta.simp",
            "Lean.Meta.dsimp",
            "Lean.Meta.SimpTheorems",
            "Lean.Meta.mkSimpTheorems",
            "Lean.Meta.Simproc",
            "Lean.Meta.Tactic.Simp",
            "Lean.Elab.Tactic.mkSimpContext",
            "Lean.Elab.Tactic.simpLocation",
            "Lean.Meta.SimpExtension",
            "Lean.Meta.mkCongrSimp",
            "Lean.Meta.mkSimpCongrTheorem",
        ],
    ),
    ("grind", &["Lean.Meta.Grind."]),
    (
        "omega/decide",
        &[
            "Lean.Elab.Tactic.Omega.",
            "Lean.Elab.Tactic.BVDecide.",
            "Std.Tactic.BVDecide",
        ],
    ),
    (
        "compiler",
        &["Lean.Compiler.", "Lean.IR.", "lean::ir::emit", "Lean.EmitC"],
    ),
    (
        "parser",
        &[
            "Lean.Parser.",
            "Lean.PrettyPrinter.",
            "Lean.Syntax.",
            "Lean.Widget.",
        ],
    ),
    (
        "import/olean",
        &[
            "Lean.importModules",
            "Lean.readModuleData",
            "Lean.finalizeImport",
            "Lean.Environment.ofKernelEnv",
            "Lean.mkInitialExtensionStates",
            "lean_read_module_data",
            "lean_save_module_data",
            "lean::compacted_region",
            "lean::object_compactor",
            "Lean.writeModule",
            "Lean.saveModuleData",
            "Lean.mkModuleData",
        ],
    ),
    ("linter", &["Lean.Linter.", "Lean.Elab.Command.runLinters"]),
    (
        "tactic(other)",
        &["Lean.Elab.Tactic.", "Lean.MVarId.", "Lean.Meta.Tactic."],
    ),
    (
        "elab(other)",
        &["Lean.Elab.", "Lean.Meta.", "Lean.Language."],
    ),
];

fn bucket_of(base: &str) -> Option<u8> {
    BUCKETS
        .iter()
        .position(|(_, prefixes)| prefixes.iter().any(|p| base.starts_with(p)))
        .map(|i| i as u8)
}

/// Runtime leaf classes, by the leaf frame's base name.
const LEAF_CLASSES: &[(&str, &[&str])] = &[
    (
        "rc/free",
        &[
            "lean_dec_ref",
            "lean_inc_ref",
            "lean_del",
            "lean::lean_del",
            "lean_free_object",
            "lean_free_small",
            "mi_free",
            "_mi_free",
            "mi_page_free",
            "_mi_page_free",
            "lean_mark_mt",
            "lean_dec",
            "lean_inc",
            "lean::deactivate",
            "lean::dec_ref",
        ],
    ),
    (
        "alloc",
        &[
            "lean_alloc",
            "mi_malloc",
            "_mi_malloc",
            "mi_heap_malloc",
            "mi_theap_malloc",
            "_mi_page_malloc",
            "mi_new",
            "_mi_heap",
            "mi_zalloc",
            "_mi_theap",
            "mi_page",
            "_mi_page",
            "lean_mk_",
            "lean_copy_expand_array",
            "lean_array_push",
            "lean_copy_",
            "lean::mk_",
            "lean_expr_mk",
        ],
    ),
    (
        "hash/eq",
        &[
            "lean_expr_eqv",
            "lean_expr_equal",
            "lean::expr_eq_fn",
            "lean_name_eq",
            "Lean.Name.quickLt",
            "Lean.Name.beq",
            "Lean.Name.hash",
            "lean_expr_hash",
            "lean_string_hash",
            "lean::hash",
            "Lean.Expr.equal",
            "Lean.Expr.eqv",
            "__memcmp",
            "lean_string_dec_eq",
        ],
    ),
    (
        "maps",
        &[
            "Lean.PersistentHashMap.",
            "Std.DHashMap.",
            "Std.HashMap.",
            "Lean.HashMap",
            "Std.DTreeMap.",
            "Lean.RBNode.",
            "Lean.SMap.",
            "Lean.PersistentArray.",
            "Lean.NameMap",
            "Lean.PrefixTree",
            "Lean.PrefixTreeNode",
            "std::__1::__hash",
            "Array.binSearch",
            "Lean.AssocList",
            "Lean.LocalContext.",
            "Lean.MetavarContext.",
            "Lean.PersistentHashSet",
        ],
    ),
    (
        "expr-ops",
        &[
            "lean::replace_rec_fn",
            "lean::instantiate",
            "lean::abstract",
            "lean::get_loose_bvar_range",
            "lean::has_loose_bvar",
            "lean::lift_loose_bvars",
            "lean::lower_loose_bvars",
            "lean::find_fn",
            "lean_expr_instantiate",
            "lean_expr_abstract",
            "lean_expr_lift",
            "lean_expr_lower",
            "lean_find_expr",
            "lean_replace_expr",
            "lean::get_app_args",
            "lean::get_app_rev_args",
            "lean::get_app_fn",
            "Lean.Expr.",
            "Lean.Level.",
            "lean_level_",
            "lean::level",
            "lean::is_",
            "lean::get_",
            "Lean.ExprStructEq",
        ],
    ),
    (
        "env-lookup",
        &[
            "Lean.Environment.",
            "Lean.EnvExtension",
            "Lean.PersistentEnvExtension",
            "Lean.ScopedEnvExtension",
            "Lean.Kernel.Environment.find",
            "Lean.getReducibilityStatus",
            "Lean.ConstantInfo.",
            "Lean.SimplePersistentEnvExtension",
            "Lean.TagDeclarationExtension",
            "Lean.MapDeclarationExtension",
        ],
    ),
    (
        "st-ref/task",
        &[
            "lean_st_ref",
            "lean_task",
            "lean_io_",
            "pthread_",
            "__GI___pthread",
            "lean::task_manager",
            "lll_",
            "__lll",
        ],
    ),
];

fn leaf_class_of(base: &str) -> usize {
    LEAF_CLASSES
        .iter()
        .position(|(_, prefixes)| prefixes.iter().any(|p| base.starts_with(p)))
        .unwrap_or(LEAF_CLASSES.len())
}

// ---------------------------------------------------------------------------------------------
// Reporting

#[derive(Default)]
struct Agg {
    names: Vec<String>,
    ids: HashMap<String, u32>,
    total: u64,
    samples: u64,
    truncated: u64,
    self_t: Vec<u64>,
    incl_t: Vec<u64>,
    bucket_incl: Vec<u64>,
    bucket_excl: Vec<u64>,
    /// innermost bucket x leaf class
    matrix: BTreeMap<(usize, usize), u64>,
    leaf_class: Vec<u64>,
    /// (callee, caller) -> time, for --callers
    callers: HashMap<(u32, u32), u64>,
    /// (function, direct callee or u32::MAX for self) -> time, for --callees
    callees: HashMap<(u32, u32), u64>,
    /// bucket -> fn -> self time
    bucket_self: HashMap<(u8, u32), u64>,
    sym_cache: HashMap<String, (u32, Option<u8>)>,
}

impl Agg {
    fn intern(&mut self, sym: &str) -> (u32, Option<u8>) {
        if let Some(&r) = self.sym_cache.get(sym) {
            return r;
        }
        let base = demangle_symbol(sym).base;
        let b = bucket_of(&base);
        let id = match self.ids.get(&base) {
            Some(&i) => i,
            None => {
                let i = self.names.len() as u32;
                self.names.push(base.clone());
                self.ids.insert(base, i);
                self.self_t.push(0);
                self.incl_t.push(0);
                i
            }
        };
        self.sym_cache.insert(sym.to_string(), (id, b));
        (id, b)
    }
}

struct SampleCtx {
    seen_fn: Vec<u64>,
    stamp: u64,
}

/// What `add_sample` looks for besides the aggregates: the stack depth limit, and the
/// functions whose callers (`--callers`) and callees (`--callees`) are wanted.
struct Wants<'a> {
    max_stack: usize,
    callers: &'a [u32],
    callees: &'a [u32],
}

fn add_sample(
    agg: &mut Agg,
    ctx: &mut SampleCtx,
    period: u64,
    frames: &[(u32, Option<u8>)],
    kernel_leaf: bool,
    wants: &Wants,
) {
    let (max_stack, want_callers, want_callees) = (wants.max_stack, wants.callers, wants.callees);
    if frames.is_empty() && !kernel_leaf {
        return;
    }
    agg.total += period;
    agg.samples += 1;
    if frames.len() + usize::from(kernel_leaf) >= max_stack {
        agg.truncated += period;
    }
    let nb = BUCKETS.len() + 1;
    if agg.bucket_incl.is_empty() {
        agg.bucket_incl = vec![0; nb];
        agg.bucket_excl = vec![0; nb];
        agg.leaf_class = vec![0; LEAF_CLASSES.len() + 2];
    }
    // leaf class
    let lc = if kernel_leaf {
        LEAF_CLASSES.len() + 1
    } else {
        leaf_class_of(&agg.names[frames[0].0 as usize])
    };
    agg.leaf_class[lc] += period;
    if let Some(&(leaf, _)) = frames.first()
        && !kernel_leaf
    {
        agg.self_t[leaf as usize] += period;
    }
    ctx.stamp += 1;
    if ctx.seen_fn.len() < agg.names.len() {
        ctx.seen_fn.resize(agg.names.len(), 0);
    }
    let mut seen_bucket = [false; 64];
    let mut innermost: Option<u8> = None;
    for &(f, b) in frames {
        if ctx.seen_fn[f as usize] != ctx.stamp {
            ctx.seen_fn[f as usize] = ctx.stamp;
            agg.incl_t[f as usize] += period;
        }
        if let Some(b) = b {
            if innermost.is_none() {
                innermost = Some(b);
            }
            if !seen_bucket[b as usize] {
                seen_bucket[b as usize] = true;
                agg.bucket_incl[b as usize] += period;
            }
        }
    }
    let ib = innermost.map(|b| b as usize).unwrap_or(BUCKETS.len());
    agg.bucket_excl[ib] += period;
    *agg.matrix.entry((ib, lc)).or_default() += period;
    if let Some(b) = innermost {
        // the self time of the innermost component's frames: attribute the sample to the
        // innermost frame of that component.
        if let Some(&(f, _)) = frames.iter().find(|(_, fb)| *fb == Some(b)) {
            *agg.bucket_self.entry((b, f)).or_default() += period;
        }
    }
    if !want_callers.is_empty() {
        for (i, &(f, _)) in frames.iter().enumerate() {
            if want_callers.contains(&f) {
                // skip recursive self-calls to find the real caller
                if let Some(&(c, _)) = frames[i + 1..].iter().find(|(c, _)| *c != f) {
                    *agg.callers.entry((f, c)).or_default() += period;
                }
                break;
            }
        }
    }
    if !want_callees.is_empty() {
        // for each wanted function on the stack: its outermost occurrence and the direct callee
        for &w in want_callees {
            if let Some(i) = frames.iter().rposition(|(f, _)| *f == w) {
                let callee = frames[..i]
                    .iter()
                    .rev()
                    .find(|(c, _)| *c != w)
                    .map(|x| x.0)
                    .unwrap_or(u32::MAX);
                *agg.callees.entry((w, callee)).or_default() += period;
            }
        }
    }
}

fn perf_max_stack() -> usize {
    std::fs::read_to_string("/proc/sys/kernel/perf_event_max_stack")
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(127)
}

fn read_perf(
    agg: &mut Agg,
    data: &Path,
    callers_pat: &[String],
    callees_pat: &[String],
) -> Result<(), String> {
    let mut child = Command::new("perf")
        .args([
            "script",
            "-F",
            "comm,tid,period,ip,sym",
            "--no-inline",
            "-i",
        ])
        .arg(data)
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("perf script: {e}"))?;
    let stdout = child.stdout.take().unwrap();
    let reader = BufReader::with_capacity(1 << 20, stdout);
    let max_stack = perf_max_stack();
    let mut ctx = SampleCtx {
        seen_fn: Vec::new(),
        stamp: 0,
    };
    let mut frames: Vec<(u32, Option<u8>)> = Vec::new();
    let mut period = 0u64;
    let mut kernel_leaf = false;
    let mut first_frame = true;
    let mut in_sample = false;
    let mut want: Vec<u32> = Vec::new();
    let mut want_callees: Vec<u32> = Vec::new();
    let mut want_checked = 0usize;
    for line in reader.lines() {
        let line = line.map_err(|e| e.to_string())?;
        if line.is_empty() {
            if in_sample {
                if want_checked < agg.names.len()
                    && (!callers_pat.is_empty() || !callees_pat.is_empty())
                {
                    for (i, n) in agg.names.iter().enumerate().skip(want_checked) {
                        if callers_pat.iter().any(|p| n.contains(p.as_str())) {
                            want.push(i as u32);
                        }
                        if callees_pat.iter().any(|p| n == p) {
                            want_callees.push(i as u32);
                        }
                    }
                    want_checked = agg.names.len();
                }
                let wants = Wants {
                    max_stack,
                    callers: &want,
                    callees: &want_callees,
                };
                add_sample(agg, &mut ctx, period, &frames, kernel_leaf, &wants);
            }
            frames.clear();
            in_sample = false;
            continue;
        }
        if !line.starts_with([' ', '\t']) {
            in_sample = true;
            first_frame = true;
            kernel_leaf = false;
            period = line
                .split_whitespace()
                .last()
                .and_then(|p| p.parse().ok())
                .unwrap_or(1);
            continue;
        }
        let t = line.trim_start();
        let (addr, sym) = t.split_once(' ').unwrap_or((t, "[unknown]"));
        let is_kernel = addr.len() >= 16 && addr.starts_with("ffff");
        if is_kernel {
            if first_frame {
                kernel_leaf = true;
            }
            first_frame = false;
            continue;
        }
        first_frame = false;
        let r = agg.intern(sym.trim());
        frames.push(r);
    }
    if in_sample {
        let wants = Wants {
            max_stack,
            callers: &want,
            callees: &want_callees,
        };
        add_sample(agg, &mut ctx, period, &frames, kernel_leaf, &wants);
    }
    let _ = child.wait();
    Ok(())
}

/// `cumulative profiling times:` of Lean's profiler: category -> seconds.
fn parse_lean_profile(text: &str) -> BTreeMap<String, f64> {
    let mut out = BTreeMap::new();
    let mut on = false;
    for line in text.lines() {
        if line.starts_with("cumulative profiling times:") {
            on = true;
            continue;
        }
        if !on {
            continue;
        }
        if !line.starts_with('\t') {
            on = false;
            continue;
        }
        let l = line.trim();
        let Some((cat, num)) = l.rsplit_once(' ') else {
            continue;
        };
        let (v, unit) = num
            .find(|c: char| c.is_alphabetic() || c == 'μ')
            .map(|i| num.split_at(i))
            .unwrap_or((num, "s"));
        let Ok(v) = v.parse::<f64>() else { continue };
        let secs = match unit {
            "ms" => v / 1e3,
            "us" | "μs" => v / 1e6,
            "ns" => v / 1e9,
            _ => v,
        };
        *out.entry(cat.to_string()).or_insert(0.0) += secs;
    }
    out
}

fn pct(x: u64, t: u64) -> f64 {
    if t == 0 {
        0.0
    } else {
        100.0 * x as f64 / t as f64
    }
}

/// Lean's output without the profiler's lines (`... took ...` and the cumulative times), which
/// vary from run to run: what must be identical between two runs of the same file.
fn messages_of(text: &str) -> String {
    let mut out = String::new();
    let mut in_cumulative = false;
    for line in text.lines() {
        if line.starts_with("cumulative profiling times:") {
            in_cumulative = true;
            continue;
        }
        if in_cumulative && line.starts_with('\t') {
            continue;
        }
        in_cumulative = false;
        if line.contains(" took ") {
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

/// `elab-prof compare A B`: per file, the ratio B/A of a metric, and whether Lean's messages are
/// identical.
fn compare(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["metric", "top"])?;
    args.check(&["metric", "top"])?;
    let metric = args.value("metric").unwrap_or("instructions").to_string();
    let top: usize = args
        .value("top")
        .unwrap_or("15")
        .parse()
        .map_err(|e| format!("--top: {e}"))?;
    let [a, b] = args.positional.as_slice() else {
        return Err(format!("compare needs two run directories\n{USAGE}"));
    };
    let load = |dir: &str| -> Result<BTreeMap<String, (serde_json::Value, String)>, String> {
        let mut files = Vec::new();
        util::walk(Path::new(dir), &mut files);
        let mut m = BTreeMap::new();
        for f in files {
            let n = f.file_name().unwrap().to_string_lossy().to_string();
            let Some(stem) = n.strip_suffix(".usage.json") else {
                continue;
            };
            let j: serde_json::Value = serde_json::from_str(
                &std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?,
            )
            .map_err(|e| format!("{}: {e}", f.display()))?;
            let out = std::fs::read_to_string(f.with_file_name(format!("{stem}.out")))
                .unwrap_or_default();
            m.insert(stem.to_string(), (j, messages_of(&out)));
        }
        Ok(m)
    };
    let (ma, mb) = (load(a)?, load(b)?);
    let mut rows = Vec::new();
    let (mut sum_a, mut sum_b, mut log_sum) = (0f64, 0f64, 0f64);
    let mut differ = Vec::new();
    let mut failed = Vec::new();
    for (name, (ja, oa)) in &ma {
        let Some((jb, ob)) = mb.get(name) else {
            continue;
        };
        let ok = |j: &serde_json::Value| j["exit"] == "exit code 0";
        if !ok(ja) || !ok(jb) {
            failed.push(name.clone());
            continue;
        }
        if oa != ob {
            differ.push(name.clone());
        }
        let key = match metric.as_str() {
            "instructions" => "instructions",
            "cycles" => "cycles",
            "user" => "user_s",
            "wall" => "wall_s",
            m => {
                return Err(format!(
                    "--metric {m}: expected instructions, cycles, user or wall"
                ));
            }
        };
        let (Some(va), Some(vb)) = (ja[key].as_f64(), jb[key].as_f64()) else {
            return Err(format!("{name}: no {key} (run with --instructions?)"));
        };
        sum_a += va;
        sum_b += vb;
        log_sum += (vb / va).ln();
        rows.push((name.clone(), va, vb));
    }
    if rows.is_empty() {
        return Err("no file succeeded in both runs".into());
    }
    rows.sort_by(|x, y| (x.2 / x.1).partial_cmp(&(y.2 / y.1)).unwrap());
    println!(
        "{} files in both runs (metric: {metric}; ratio = B / A)",
        rows.len()
    );
    println!(
        "  total A {sum_a:.4e}  B {sum_b:.4e}  ratio {:.4}  geomean {:.4}",
        sum_b / sum_a,
        (log_sum / rows.len() as f64).exp()
    );
    println!(
        "  messages identical: {} of {}",
        rows.len() - differ.len(),
        rows.len()
    );
    for n in &differ {
        println!("  MESSAGES DIFFER: {n}");
    }
    for n in &failed {
        println!("  failed in A or B: {n}");
    }
    println!("lowest ratios:");
    for (n, va, vb) in rows.iter().take(top) {
        println!("  {:.4}  {n}  ({va:.4e} -> {vb:.4e})", vb / va);
    }
    println!("highest ratios:");
    for (n, va, vb) in rows.iter().rev().take(top) {
        println!("  {:.4}  {n}  ({va:.4e} -> {vb:.4e})", vb / va);
    }
    Ok(())
}

/// The owner of a function, by its demangled name: Lean's runtime (`lean_*`, `lean::*`,
/// mimalloc), a Rust crate (`crate::...`), the C library, or the top-level namespace of compiled
/// Lean code (`Lean`, `Std`, `Array`, ...).
fn group_of(name: &str) -> String {
    let n = name.trim_start_matches('<');
    if n.starts_with("lean_") || n.starts_with("lean::") {
        return "runtime (lean_*)".into();
    }
    if n.starts_with("mi_") || n.starts_with("_mi_") {
        return "runtime (mimalloc)".into();
    }
    if let Some(i) = n.find("::") {
        return format!("rust {}", &n[..i]);
    }
    if let Some(i) = n.find('.')
        && n[..i]
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
    {
        return format!("lean {}", &n[..i]);
    }
    "libc / kernel / other".into()
}

fn report(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(
        args,
        &["top", "json", "callers", "callees", "bucket", "jobs"],
    )?;
    args.check(&["top", "json", "callers", "callees", "bucket", "jobs"])?;
    let top: usize = args
        .value("top")
        .unwrap_or("40")
        .parse()
        .map_err(|e| format!("--top: {e}"))?;
    let callers: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "callers")
        .filter_map(|(_, v)| v.clone())
        .collect();
    let callees: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "callees")
        .filter_map(|(_, v)| v.clone())
        .collect();
    let bucket_names: Vec<String> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "bucket")
        .filter_map(|(_, v)| v.clone())
        .collect();
    if args.positional.is_empty() {
        return Err(format!("report needs a run directory\n{USAGE}"));
    }
    let mut outs = Vec::new();
    let mut datas = Vec::new();
    for d in &args.positional {
        let mut files = Vec::new();
        util::walk(Path::new(d), &mut files);
        for f in files {
            let n = f.to_string_lossy();
            if n.ends_with(".out") {
                outs.push(f.clone());
            } else if n.ends_with(".perf.data") {
                datas.push(f.clone());
            }
        }
    }
    outs.sort();
    datas.sort();
    let mut so = std::io::stdout().lock();
    // Lean profiler categories
    let mut cats: BTreeMap<String, f64> = BTreeMap::new();
    let mut per_file: Vec<(String, f64, BTreeMap<String, f64>)> = Vec::new();
    for f in &outs {
        let text = std::fs::read_to_string(f).unwrap_or_default();
        let p = parse_lean_profile(&text);
        let tot: f64 = p.values().sum();
        for (k, v) in &p {
            *cats.entry(k.clone()).or_insert(0.0) += v;
        }
        per_file.push((
            f.file_name()
                .unwrap()
                .to_string_lossy()
                .trim_end_matches(".out")
                .to_string(),
            tot,
            p,
        ));
    }
    let cat_total: f64 = cats.values().sum();
    writeln!(
        so,
        "== Lean profiler: {} files, {:.1} s in categories",
        outs.len(),
        cat_total
    )
    .unwrap();
    let mut cv: Vec<_> = cats.iter().collect();
    cv.sort_by(|a, b| b.1.partial_cmp(a.1).unwrap());
    for (k, v) in &cv {
        if **v / cat_total < 0.001 {
            continue;
        }
        writeln!(so, "  {:>9.2} s {:>5.1}%  {k}", v, 100.0 * **v / cat_total).unwrap();
    }
    // perf
    let jobs = util::jobs(&args).min(datas.len().max(1));
    let parts = util::par_map(&datas, jobs, |d| {
        let mut a = Agg::default();
        let r = read_perf(&mut a, d, &callers, &callees);
        (r, a)
    });
    let mut agg = Agg::default();
    for (r, a) in parts {
        r?;
        merge(&mut agg, a);
    }
    if agg.samples == 0 {
        writeln!(so, "(no perf samples)").unwrap();
        return Ok(());
    }
    let t = agg.total;
    writeln!(
        so,
        "\n== perf: {} files, {} samples, {:.3e} cycles; {:.1}% of samples hit the stack depth limit",
        datas.len(),
        agg.samples,
        t as f64,
        pct(agg.truncated, t)
    )
    .unwrap();
    writeln!(so, "  component           inclusive  exclusive(innermost)").unwrap();
    let mut order: Vec<usize> = (0..=BUCKETS.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(agg.bucket_excl[i]));
    for &i in &order {
        let name = if i < BUCKETS.len() {
            BUCKETS[i].0
        } else {
            "(none)"
        };
        writeln!(
            so,
            "  {:<18} {:>9.1}%  {:>9.1}%",
            name,
            pct(agg.bucket_incl[i], t),
            pct(agg.bucket_excl[i], t)
        )
        .unwrap();
    }
    writeln!(so, "\n== leaf class (where the CPU is when sampled)").unwrap();
    let lc_name = |i: usize| -> &str {
        if i < LEAF_CLASSES.len() {
            LEAF_CLASSES[i].0
        } else if i == LEAF_CLASSES.len() {
            "other"
        } else {
            "kernel(os)"
        }
    };
    for (i, v) in agg.leaf_class.iter().enumerate() {
        writeln!(so, "  {:<12} {:>6.1}%", lc_name(i), pct(*v, t)).unwrap();
    }
    writeln!(so, "\n== component x leaf class (% of all cycles)").unwrap();
    write!(so, "  {:<18}", "").unwrap();
    for i in 0..agg.leaf_class.len() {
        write!(so, " {:>10}", lc_name(i)).unwrap();
    }
    writeln!(so).unwrap();
    for &b in &order {
        if pct(agg.bucket_excl[b], t) < 0.5 {
            continue;
        }
        let name = if b < BUCKETS.len() {
            BUCKETS[b].0
        } else {
            "(none)"
        };
        write!(so, "  {:<18}", name).unwrap();
        for lc in 0..agg.leaf_class.len() {
            let v = agg.matrix.get(&(b, lc)).copied().unwrap_or(0);
            write!(so, " {:>10.1}", pct(v, t)).unwrap();
        }
        writeln!(so).unwrap();
    }
    let mut by_self: Vec<u32> = (0..agg.names.len() as u32).collect();
    by_self.sort_by_key(|&i| std::cmp::Reverse(agg.self_t[i as usize]));
    // self time by owner: the runtime, each Rust crate, and each top-level namespace of compiled
    // Lean code (Lean = the frontend's code; Std, Array, List, Nat, String, ... = Init/Std)
    let mut groups: HashMap<String, u64> = HashMap::new();
    for (i, n) in agg.names.iter().enumerate() {
        *groups.entry(group_of(n)).or_insert(0) += agg.self_t[i];
    }
    let mut gv: Vec<_> = groups.into_iter().collect();
    gv.sort_by_key(|g| std::cmp::Reverse(g.1));
    writeln!(
        so,
        "\n== self time by owner (runtime, Rust crate, Lean namespace)"
    )
    .unwrap();
    for (g, v) in gv.iter().take(top) {
        writeln!(so, "  {:>6.2}%  {g}", pct(*v, t)).unwrap();
    }
    writeln!(so, "\n== top {top} functions by self time").unwrap();
    for &i in by_self.iter().take(top) {
        writeln!(
            so,
            "  {:>6.2}%  {:>6.2}% incl  {}",
            pct(agg.self_t[i as usize], t),
            pct(agg.incl_t[i as usize], t),
            agg.names[i as usize]
        )
        .unwrap();
    }
    let mut by_incl: Vec<u32> = (0..agg.names.len() as u32).collect();
    by_incl.sort_by_key(|&i| std::cmp::Reverse(agg.incl_t[i as usize]));
    writeln!(so, "\n== top {top} Lean/C++ functions by inclusive time").unwrap();
    for &i in by_incl.iter().take(top * 2) {
        writeln!(
            so,
            "  {:>6.2}% incl {:>6.2}% self  {}",
            pct(agg.incl_t[i as usize], t),
            pct(agg.self_t[i as usize], t),
            agg.names[i as usize]
        )
        .unwrap();
    }
    for bn in &bucket_names {
        let Some(b) = BUCKETS.iter().position(|(n, _)| n == bn) else {
            writeln!(so, "\nunknown component {bn}").unwrap();
            continue;
        };
        let mut v: Vec<(u32, u64)> = agg
            .bucket_self
            .iter()
            .filter(|((bb, _), _)| *bb as usize == b)
            .map(|((_, f), t)| (*f, *t))
            .collect();
        v.sort_by_key(|x| std::cmp::Reverse(x.1));
        writeln!(
            so,
            "\n== {bn}: innermost frames of the component (exclusive time incl. runtime callees)"
        )
        .unwrap();
        for (f, x) in v.iter().take(top) {
            writeln!(so, "  {:>6.2}%  {}", pct(*x, t), agg.names[*f as usize]).unwrap();
        }
    }
    if !callers.is_empty() {
        let mut v: Vec<((u32, u32), u64)> = agg.callers.iter().map(|(k, v)| (*k, *v)).collect();
        v.sort_by_key(|x| std::cmp::Reverse(x.1));
        writeln!(so, "\n== callers").unwrap();
        for ((f, c), x) in v.iter().take(top * 2) {
            writeln!(
                so,
                "  {:>6.2}%  {}  <-  {}",
                pct(*x, t),
                agg.names[*f as usize],
                agg.names[*c as usize]
            )
            .unwrap();
        }
    }
    if !callees.is_empty() {
        let mut v: Vec<((u32, u32), u64)> = agg.callees.iter().map(|(k, v)| (*k, *v)).collect();
        v.sort_by_key(|x| (x.0.0, std::cmp::Reverse(x.1)));
        writeln!(
            so,
            "\n== callees (inclusive time of each function, by direct callee)"
        )
        .unwrap();
        let mut last = u32::MAX;
        let mut shown = 0;
        for ((f, c), x) in &v {
            if *f != last {
                let tot: u64 = v.iter().filter(|((g, _), _)| g == f).map(|(_, x)| x).sum();
                writeln!(so, "  {:>6.2}%  {}", pct(tot, t), agg.names[*f as usize]).unwrap();
                last = *f;
                shown = 0;
            }
            if shown < top {
                let cn = if *c == u32::MAX {
                    "<self>"
                } else {
                    &agg.names[*c as usize]
                };
                writeln!(so, "      {:>6.2}%  {}", pct(*x, t), cn).unwrap();
                shown += 1;
            }
        }
    }
    if let Some(j) = args.value("json") {
        let buckets: Vec<_> = (0..=BUCKETS.len())
            .map(|i| {
                serde_json::json!({
                    "component": if i < BUCKETS.len() { BUCKETS[i].0 } else { "(none)" },
                    "inclusive_pct": pct(agg.bucket_incl[i], t),
                    "exclusive_pct": pct(agg.bucket_excl[i], t),
                })
            })
            .collect();
        let fns: Vec<_> = by_incl
            .iter()
            .take(500)
            .map(|&i| {
                serde_json::json!({
                    "name": agg.names[i as usize],
                    "self_pct": pct(agg.self_t[i as usize], t),
                    "incl_pct": pct(agg.incl_t[i as usize], t),
                })
            })
            .collect();
        let files: Vec<_> = per_file
            .iter()
            .map(|(n, tot, p)| serde_json::json!({"file": n, "total_s": tot, "categories": p}))
            .collect();
        let json = serde_json::json!({
            "lean_profiler": cats,
            "files": files,
            "perf": {"samples": agg.samples, "cycles": agg.total, "components": buckets, "functions": fns},
        });
        std::fs::write(j, serde_json::to_string_pretty(&json).unwrap())
            .map_err(|e| format!("{j}: {e}"))?;
    }
    Ok(())
}

fn merge(into: &mut Agg, from: Agg) {
    let map: Vec<u32> = from
        .names
        .iter()
        .map(|n| match into.ids.get(n) {
            Some(&i) => i,
            None => {
                let i = into.names.len() as u32;
                into.names.push(n.clone());
                into.ids.insert(n.clone(), i);
                into.self_t.push(0);
                into.incl_t.push(0);
                i
            }
        })
        .collect();
    for (i, &m) in map.iter().enumerate() {
        into.self_t[m as usize] += from.self_t[i];
        into.incl_t[m as usize] += from.incl_t[i];
    }
    into.total += from.total;
    into.samples += from.samples;
    into.truncated += from.truncated;
    if into.bucket_incl.is_empty() {
        into.bucket_incl = vec![0; BUCKETS.len() + 1];
        into.bucket_excl = vec![0; BUCKETS.len() + 1];
        into.leaf_class = vec![0; LEAF_CLASSES.len() + 2];
    }
    for (i, v) in from.bucket_incl.iter().enumerate() {
        into.bucket_incl[i] += v;
    }
    for (i, v) in from.bucket_excl.iter().enumerate() {
        into.bucket_excl[i] += v;
    }
    for (i, v) in from.leaf_class.iter().enumerate() {
        into.leaf_class[i] += v;
    }
    for (k, v) in from.matrix {
        *into.matrix.entry(k).or_default() += v;
    }
    for ((f, c), v) in from.callers {
        *into
            .callers
            .entry((map[f as usize], map[c as usize]))
            .or_default() += v;
    }
    for ((f, c), v) in from.callees {
        let c = if c == u32::MAX { c } else { map[c as usize] };
        *into.callees.entry((map[f as usize], c)).or_default() += v;
    }
    for ((b, f), v) in from.bucket_self {
        *into.bucket_self.entry((b, map[f as usize])).or_default() += v;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn demangles_lean_symbols() {
        assert_eq!(
            demangle_symbol("l_Lean_Meta_whnfCore").base,
            "Lean.Meta.whnfCore"
        );
        assert_eq!(
            demangle_symbol(
                "l_Lean_Meta_whnfEasyCases___at___00__private_Lean_Meta_WHNF_0__Lean_Meta_whnfCore_go_spec__3"
            )
            .base,
            "Lean.Meta.whnfEasyCases"
        );
        assert_eq!(
            demangle_symbol(
                "l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg"
            )
            .base,
            "Lean.EnvExtension.getStateUnsafe"
        );
        assert_eq!(
            demangle_symbol("l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg").base,
            "Std.DTreeMap.Internal.Impl.Const.get?"
        );
        assert_eq!(
            demangle_symbol("lean::replace_rec_fn::apply(lean::expr const&, unsigned int)").base,
            "lean::replace_rec_fn::apply"
        );
    }

    #[test]
    fn parses_lean_profile() {
        let t = "x\ncumulative profiling times:\n\tsimp 11.7s\n\ttypeclass inference 34.8ms\n";
        let p = parse_lean_profile(t);
        assert!((p["simp"] - 11.7).abs() < 1e-9);
        assert!((p["typeclass inference"] - 0.0348).abs() < 1e-9);
    }
}
