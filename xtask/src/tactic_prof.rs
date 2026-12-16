//! `cargo xtask tactic-prof`: where the time of tactic execution goes, to order the tactics
//! track's port by profile share (PORT-DESIGN.md, "Order: by profile share").
//!
//! It reads `cargo xtask elab-prof run` directories made with `--lean-arg -Dprofiler.threshold=0`:
//! - Lean's profiler prints `tactic execution of K took T` for every `evalTactic` call on syntax
//!   kind K, with T its exclusive time: `time_task.cpp` subtracts nested profiled tasks (nested
//!   tactics, type class inference, `simp`, the kernel, interpretation) from it. Totals and call
//!   counts per kind.
//! - The perf samples (`<name>.perf.data`): the self and inclusive time of each Lean module's
//!   compiled code. Every IR declaration of the toolchain's modules (their specializations and
//!   lambdas included, which live in the module that created them) is mapped to its C symbol.

use crate::porting;
use crate::util::{self, Args};
use slean_ir::name::{mangled_boxed_name, package_symbol_prefix};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub const USAGE: &str = "  tactic-prof DIR... [--top N] [--owner NAME] [--lib DIR] [--json FILE] [--unmapped N] [--jobs N]
      From `cargo xtask elab-prof run` directories made with `--lean-arg -Dprofiler.threshold=0`:
      Lean's profiler time of `tactic execution` per syntax kind (the exclusive time of each
      `evalTactic` call: nested tactics, type class inference, simp and the kernel excluded), and
      from the perf samples the self and inclusive time of each Lean module's compiled code,
      per owner (PORTING.md), with the modules of --owner (default tactics) listed. Symbols come
      from the IR of the library --lib (default: the reference toolchain's lib/lean); inclusive
      times need call stacks, i.e. a Lean built with frame pointers (Lean's own CMake build with `-fno-omit-frame-pointer`).
      --unmapped N lists the N hottest leaf symbols that are not the library's compiled code.
";

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let flags = ["top", "owner", "lib", "json", "jobs", "unmapped"];
    let args = Args::parse(args, &flags)?;
    args.check(&flags)?;
    if args.positional.is_empty() {
        return Err(format!("usage:\n{USAGE}"));
    }
    let top: usize = args
        .value("top")
        .map(|t| t.parse().map_err(|e| format!("--top: {e}")))
        .transpose()?
        .unwrap_or(40);
    let who = args.value("owner").unwrap_or("tactics");
    let unmapped: usize = args
        .value("unmapped")
        .map(|t| t.parse().map_err(|e| format!("--unmapped: {e}")))
        .transpose()?
        .unwrap_or(0);
    let jobs = util::jobs(&args);
    let mut outs = Vec::new();
    let mut perfs = Vec::new();
    for d in &args.positional {
        let entries = std::fs::read_dir(d).map_err(|e| format!("{d}: {e}"))?;
        for e in entries.flatten() {
            let p = e.path();
            let n = p.file_name().and_then(|n| n.to_str()).unwrap_or_default();
            if n.ends_with(".perf.data") {
                perfs.push(p);
            } else if n.ends_with(".out") {
                outs.push(p);
            }
        }
    }
    outs.sort();
    perfs.sort();

    // Lean's profiler.
    let profiles = util::par_map(&outs, jobs, |p| {
        std::fs::read(p).map(|t| parse_profile(&String::from_utf8_lossy(&t)))
    });
    let mut prof = Profile::default();
    for p in profiles {
        prof.merge(p.map_err(|e| e.to_string())?);
    }

    // perf.
    let lib = match args.value("lib") {
        Some(l) => PathBuf::from(l),
        None => crate::downstream_summary::reference_sysroot()?
            .join("lib")
            .join("lean"),
    };
    let symbols = Symbols::load(&lib, jobs)?;
    let aggs = util::par_map(&perfs, jobs, |p| read_perf(p, &symbols));
    let mut agg = PerfAgg::new(symbols.modules.len());
    for a in aggs {
        agg.merge(a?);
    }

    let mut report = render(&prof, &agg, &symbols, who, top, outs.len());
    if unmapped > 0 {
        let t = agg.total as f64;
        let _ = writeln!(
            report,
            "\nleaf symbols outside the library's compiled code, by self time:"
        );
        let mut rows: Vec<_> = agg.unmapped.iter().collect();
        rows.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
        for (sym, x) in rows.into_iter().take(unmapped) {
            let _ = writeln!(report, "  {:>6.2}%  {sym}", pct(*x as f64, t));
        }
    }
    print!("{report}");
    if let Some(j) = args.value("json") {
        let json = to_json(&prof, &agg, &symbols);
        std::fs::write(j, serde_json::to_string_pretty(&json).unwrap())
            .map_err(|e| format!("{j}: {e}"))?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Lean's profiler output

#[derive(Default)]
struct Profile {
    /// Syntax kind -> (seconds, calls), from `tactic execution of K took T` lines.
    kinds: HashMap<String, (f64, u64)>,
    /// `cumulative profiling times:` category -> seconds.
    categories: BTreeMap<String, f64>,
    /// `tactic execution of` lines whose time could not be read (output interleaved with
    /// Lean's messages).
    unparsed: u64,
}

impl Profile {
    fn merge(&mut self, o: Profile) {
        for (k, (s, n)) in o.kinds {
            let e = self.kinds.entry(k).or_default();
            e.0 += s;
            e.1 += n;
        }
        for (c, s) in o.categories {
            *self.categories.entry(c).or_default() += s;
        }
        self.unparsed += o.unparsed;
    }
}

const TACTIC_EXECUTION: &str = "tactic execution of ";

fn parse_profile(text: &str) -> Profile {
    let mut p = Profile::default();
    let mut cumulative = false;
    for line in text.lines() {
        if line.starts_with("cumulative profiling times:") {
            cumulative = true;
            continue;
        }
        if cumulative {
            if let Some(l) = line.strip_prefix('\t')
                && let Some((cat, t)) = l.trim().rsplit_once(' ')
                && let Some(s) = seconds(t)
            {
                *p.categories.entry(cat.to_string()).or_default() += s;
                continue;
            }
            cumulative = false;
        }
        let Some(i) = line.find(TACTIC_EXECUTION) else {
            continue;
        };
        let rest = &line[i + TACTIC_EXECUTION.len()..];
        match rest
            .split_once(" took ")
            .and_then(|(k, t)| Some((k, seconds(t)?)))
        {
            Some((kind, s)) => {
                let e = p.kinds.entry(kind.to_string()).or_default();
                e.0 += s;
                e.1 += 1;
            }
            None => p.unparsed += 1,
        }
    }
    p
}

/// A duration as Lean's profiler prints it (`display_profiling_time`: `12.3ms`, `1.23s`,
/// possibly in exponent notation), in seconds.
fn seconds(t: &str) -> Option<f64> {
    let t = t.trim();
    let (num, scale) = if let Some(n) = t.strip_suffix("ms") {
        (n, 1e-3)
    } else if let Some(n) = t.strip_suffix("μs").or_else(|| t.strip_suffix("us")) {
        (n, 1e-6)
    } else if let Some(n) = t.strip_suffix("ns") {
        (n, 1e-9)
    } else {
        (t.strip_suffix('s')?, 1.0)
    };
    num.parse::<f64>().ok().map(|v| v * scale)
}

// ---------------------------------------------------------------------------------------------
// Symbols of compiled Lean code -> module

struct Symbols {
    modules: Vec<String>,
    owners: Vec<&'static str>,
    of_symbol: HashMap<String, u32>,
}

impl Symbols {
    /// Every IR declaration (and its boxed wrapper) of every module under `lib`.
    fn load(lib: &Path, jobs: usize) -> Result<Symbols, String> {
        let mut files = Vec::new();
        util::walk(lib, &mut files);
        let mut mods: Vec<(String, PathBuf)> = files
            .into_iter()
            .filter(|f| f.extension().is_some_and(|e| e == "olean"))
            .filter_map(|f| {
                let rel = f.strip_prefix(lib).ok()?.with_extension("");
                let name = rel
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect::<Vec<_>>()
                    .join(".");
                Some((name, f))
            })
            .collect();
        mods.sort();
        let irs = util::par_map(&mods, jobs, |(_, olean)| {
            let ir = olean.with_extension("ir");
            if ir.is_file() {
                slean_ir::load::read_ir_file(&ir)
            } else {
                slean_ir::load::read_olean(olean)
            }
        });
        let mut s = Symbols {
            modules: Vec::with_capacity(mods.len()),
            owners: Vec::with_capacity(mods.len()),
            of_symbol: HashMap::new(),
        };
        for ((name, olean), ir) in mods.iter().zip(irs) {
            let ir = ir.map_err(|e| format!("{}: {e:?}", olean.display()))?;
            let m = s.modules.len() as u32;
            s.owners.push(porting::owner(name));
            s.modules.push(name.clone());
            let prefix = package_symbol_prefix(ir.package.as_deref());
            for d in &ir.decls {
                if let slean_ir::types::Decl::Fdecl { name, .. } = d {
                    let sym = name.mangle(&prefix);
                    s.of_symbol.insert(mangled_boxed_name(&sym), m);
                    s.of_symbol.insert(sym, m);
                }
            }
        }
        Ok(s)
    }
}

/// Where a sample's frame belongs: a module's compiled code, or a class of native code.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Frame {
    Module(u32),
    Class(usize),
}

const CLASSES: &[&str] = &[
    "runtime (lean_* C API)",
    "C++ (lean::, kernel, interpreter, library)",
    "allocator (mimalloc)",
    "other native code",
    "unknown",
    "operating system (on behalf of the frames below)",
];

/// The class of samples whose leaf is in the operating system.
const OS: usize = 5;

fn class_of(sym: &str) -> usize {
    if sym.starts_with("lean_") {
        0
    } else if sym.starts_with("lean::") {
        1
    } else if sym.starts_with("mi_") || sym.starts_with("_mi_") {
        2
    } else if sym == "[unknown]" {
        4
    } else {
        3
    }
}

struct PerfAgg {
    total: u64,
    samples: u64,
    self_mod: Vec<u64>,
    incl_mod: Vec<u64>,
    self_class: Vec<u64>,
    /// Self time of the leaf symbols that are not compiled code of the library.
    unmapped: HashMap<String, u64>,
}

impl PerfAgg {
    fn new(n: usize) -> PerfAgg {
        PerfAgg {
            total: 0,
            samples: 0,
            self_mod: vec![0; n],
            incl_mod: vec![0; n],
            self_class: vec![0; CLASSES.len()],
            unmapped: HashMap::new(),
        }
    }

    fn merge(&mut self, o: PerfAgg) {
        self.total += o.total;
        self.samples += o.samples;
        for (a, b) in self.self_mod.iter_mut().zip(o.self_mod) {
            *a += b;
        }
        for (a, b) in self.incl_mod.iter_mut().zip(o.incl_mod) {
            *a += b;
        }
        for (a, b) in self.self_class.iter_mut().zip(o.self_class) {
            *a += b;
        }
        for (s, x) in o.unmapped {
            *self.unmapped.entry(s).or_default() += x;
        }
    }

    fn add(&mut self, period: u64, frames: &[Frame], seen: &mut Vec<u32>) {
        if frames.is_empty() {
            return;
        }
        self.total += period;
        self.samples += 1;
        match frames[0] {
            Frame::Module(m) => self.self_mod[m as usize] += period,
            Frame::Class(c) => self.self_class[c] += period,
        }
        seen.clear();
        for f in frames {
            if let Frame::Module(m) = *f
                && !seen.contains(&m)
            {
                seen.push(m);
                self.incl_mod[m as usize] += period;
            }
        }
    }
}

/// The samples of one perf.data file (`perf script`, as `elab-prof report` reads them).
fn read_perf(data: &Path, symbols: &Symbols) -> Result<PerfAgg, String> {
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
    let mut reader = BufReader::with_capacity(1 << 20, child.stdout.take().unwrap());
    let mut agg = PerfAgg::new(symbols.modules.len());
    let mut frames: Vec<Frame> = Vec::new();
    let mut seen = Vec::new();
    let mut period = 0u64;
    let mut kernel_leaf = false;
    let mut first = true;
    let mut buf = Vec::new();
    let mut leaf_sym: Option<String> = None;
    loop {
        buf.clear();
        let n = reader
            .read_until(b'\n', &mut buf)
            .map_err(|e| format!("{}: {e}", data.display()))?;
        if n == 0 {
            break;
        }
        // Symbols are ASCII; anything else (a demangled C++ name, a path) only needs to stay
        // distinct.
        let text = String::from_utf8_lossy(&buf);
        let line = text.trim_end_matches(['\n', '\r']);
        if line.is_empty() {
            if kernel_leaf {
                frames.insert(0, Frame::Class(OS));
            } else if let Some(s) = leaf_sym.take()
                && matches!(frames.first(), Some(Frame::Class(_)))
            {
                *agg.unmapped.entry(s).or_default() += period;
            }
            agg.add(period, &frames, &mut seen);
            frames.clear();
            leaf_sym = None;
            continue;
        }
        if !line.starts_with([' ', '\t']) {
            period = line
                .split_whitespace()
                .last()
                .and_then(|p| p.parse().ok())
                .unwrap_or(1);
            first = true;
            kernel_leaf = false;
            continue;
        }
        let t = line.trim_start();
        let (addr, sym) = t.split_once(' ').unwrap_or((t, "[unknown]"));
        let sym = sym.trim();
        if addr.len() >= 16 && addr.starts_with("ffff") {
            if first {
                kernel_leaf = true;
            }
            first = false;
            continue;
        }
        first = false;
        if frames.is_empty() {
            leaf_sym = Some(sym.to_string());
        }
        frames.push(match symbols.of_symbol.get(sym) {
            Some(&m) => Frame::Module(m),
            None => Frame::Class(class_of(sym)),
        });
    }
    if !frames.is_empty() {
        if kernel_leaf {
            frames.insert(0, Frame::Class(OS));
        }
        agg.add(period, &frames, &mut seen);
    }
    let _ = child.wait();
    Ok(agg)
}

// ---------------------------------------------------------------------------------------------
// Report

fn pct(x: f64, t: f64) -> f64 {
    if t > 0.0 { 100.0 * x / t } else { 0.0 }
}

fn render(
    prof: &Profile,
    agg: &PerfAgg,
    symbols: &Symbols,
    who: &str,
    top: usize,
    nfiles: usize,
) -> String {
    let mut s = String::new();
    let all: f64 = prof.categories.values().sum();
    let tac = prof
        .categories
        .get("tactic execution")
        .copied()
        .unwrap_or(0.0);
    let by_kind: f64 = prof.kinds.values().map(|v| v.0).sum();
    let calls: u64 = prof.kinds.values().map(|v| v.1).sum();
    let _ = writeln!(
        s,
        "Lean's profiler, {nfiles} files: {all:.1} s in all categories, tactic execution {tac:.1} s ({:.1}%); per-kind lines {by_kind:.1} s over {calls} calls ({} lines unreadable)",
        pct(tac, all),
        prof.unparsed
    );
    let _ = writeln!(
        s,
        "\ntactic execution by syntax kind (exclusive; % of tactic execution, % of all categories):"
    );
    let mut kinds: Vec<_> = prof.kinds.iter().collect();
    kinds.sort_by(|a, b| b.1.0.total_cmp(&a.1.0).then_with(|| a.0.cmp(b.0)));
    for (k, (sec, n)) in kinds.iter().take(top) {
        let _ = writeln!(
            s,
            "  {:>6.2}%  {:>6.2}%  {:>9.3} s  {:>8} calls  {k}",
            pct(*sec, tac),
            pct(*sec, all),
            sec,
            n
        );
    }
    let mut by_prefix: BTreeMap<&str, f64> = BTreeMap::new();
    for (k, (sec, _)) in &prof.kinds {
        *by_prefix.entry(kind_origin(k)).or_default() += sec;
    }
    let _ = writeln!(s, "\ntactic execution by origin of the syntax kind:");
    let mut origins: Vec<_> = by_prefix.into_iter().collect();
    origins.sort_by(|a, b| b.1.total_cmp(&a.1));
    for (o, sec) in origins {
        let _ = writeln!(s, "  {:>6.2}%  {sec:>9.3} s  {o}", pct(sec, tac));
    }

    let t = agg.total as f64;
    let _ = writeln!(
        s,
        "\nperf: {} samples; self time by owner of the compiled code (% of all samples):",
        agg.samples
    );
    let mut owners: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
    for (m, &o) in symbols.owners.iter().enumerate() {
        let e = owners.entry(o).or_default();
        e.0 += agg.self_mod[m];
    }
    let mut rows: Vec<(String, u64)> = owners
        .into_iter()
        .map(|(o, (x, _))| (o.to_string(), x))
        .collect();
    for (c, name) in CLASSES.iter().enumerate() {
        rows.push((name.to_string(), agg.self_class[c]));
    }
    rows.sort_by(|a, b| b.1.cmp(&a.1));
    for (o, x) in rows {
        let _ = writeln!(s, "  {:>6.2}%  {o}", pct(x as f64, t));
    }
    let mine: Vec<usize> = (0..symbols.modules.len())
        .filter(|&m| symbols.owners[m] == who)
        .collect();
    let own_self: u64 = mine.iter().map(|&m| agg.self_mod[m]).sum();
    let _ = writeln!(
        s,
        "\nmodules of {who}: self {:.2}% of all samples; by self time (self %, inclusive %):",
        pct(own_self as f64, t)
    );
    let mut by_self = mine.clone();
    by_self.sort_by(|&a, &b| agg.self_mod[b].cmp(&agg.self_mod[a]));
    for &m in by_self.iter().take(top) {
        let _ = writeln!(
            s,
            "  {:>6.2}%  {:>6.2}%  {}",
            pct(agg.self_mod[m] as f64, t),
            pct(agg.incl_mod[m] as f64, t),
            symbols.modules[m]
        );
    }
    let _ = writeln!(
        s,
        "\nmodules of {who} by inclusive time (inclusive %, self %):"
    );
    let mut by_incl = mine;
    by_incl.sort_by(|&a, &b| agg.incl_mod[b].cmp(&agg.incl_mod[a]));
    for &m in by_incl.iter().take(top) {
        let _ = writeln!(
            s,
            "  {:>6.2}%  {:>6.2}%  {}",
            pct(agg.incl_mod[m] as f64, t),
            pct(agg.self_mod[m] as f64, t),
            symbols.modules[m]
        );
    }
    s
}

/// The package a syntax kind comes from, by its name: Lean's own grammar or a library's.
fn kind_origin(kind: &str) -> &'static str {
    const ORIGINS: &[(&str, &str)] = &[
        ("Lean.", "Lean"),
        ("null", "Lean (null node: tactic sequence built by a macro)"),
        ("Mathlib.", "Mathlib"),
        ("Batteries.", "Batteries"),
        ("Aesop.", "Aesop"),
        ("Qq.", "Qq"),
        ("Plausible.", "Plausible"),
        ("ProofWidgets.", "ProofWidgets"),
    ];
    ORIGINS
        .iter()
        .find(|(p, _)| kind.starts_with(p))
        .map(|(_, o)| *o)
        .unwrap_or("other (unqualified: macro-generated or private kinds)")
}

fn to_json(prof: &Profile, agg: &PerfAgg, symbols: &Symbols) -> serde_json::Value {
    let t = agg.total as f64;
    let mut kinds: Vec<_> = prof.kinds.iter().collect();
    kinds.sort_by(|a, b| b.1.0.total_cmp(&a.1.0).then_with(|| a.0.cmp(b.0)));
    let modules: Vec<_> = (0..symbols.modules.len())
        .filter(|&m| agg.incl_mod[m] > 0)
        .map(|m| {
            serde_json::json!({
                "module": symbols.modules[m],
                "owner": symbols.owners[m],
                "self_pct": pct(agg.self_mod[m] as f64, t),
                "incl_pct": pct(agg.incl_mod[m] as f64, t),
            })
        })
        .collect();
    serde_json::json!({
        "profiler": {
            "categories": prof.categories,
            "tactic_kinds": kinds.iter().map(|(k, (s, n))| serde_json::json!({"kind": k, "seconds": s, "calls": n})).collect::<Vec<_>>(),
            "unparsed_lines": prof.unparsed,
        },
        "perf": {
            "samples": agg.samples,
            "period_total": agg.total,
            "classes": CLASSES.iter().enumerate().map(|(c, n)| serde_json::json!({"class": n, "self_pct": pct(agg.self_class[c] as f64, t)})).collect::<Vec<_>>(),
            "modules": modules,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn profiler_lines() {
        let p = parse_profile(
            "tactic execution of Lean.Parser.Tactic.omega took 12.5ms\n\
             tactic execution of Lean.Parser.Tactic.omega took 1.5s\n\
             tactic execution of null took 2.25e-02ms\n\
             tactic execution of Lean.Parser.Tactic.simp took 1\n\
             cumulative profiling times:\n\
             \ttactic execution 1.6s\n\
             \ttypeclass inference 250ms\n",
        );
        let (s, n) = p.kinds["Lean.Parser.Tactic.omega"];
        assert!((s - 1.5125).abs() < 1e-9 && n == 2);
        assert!((p.kinds["null"].0 - 2.25e-5).abs() < 1e-12);
        assert_eq!(p.unparsed, 1);
        assert!((p.categories["tactic execution"] - 1.6).abs() < 1e-9);
        assert!((p.categories["typeclass inference"] - 0.25).abs() < 1e-9);
    }
}
