//! Performance tracking (`cargo xtask perf`): retired user-space instructions and wall time of
//! slean against the reference Lean on the oracle's items, written as a results table in the
//! repository (`perf/README.md`, one JSON file per run in `perf/results/`).
//!
//! Every run measures one process at a time with `perf stat -e instructions:u`, alternating the
//! two sides round after round (so that slow drifts of the machine affect both alike), keeps the
//! best of the rounds, and reads the reference toolchain's `lib/lean` into the page cache before
//! each measured process, so that the disk is not measured. Only results that the oracle checks
//! are compared: slean is measured on an item only if it passes the item, the reference only if
//! it meets the item's own expectation.
//!
//! The machine description and the page-cache warming are adapted from lean-bench's runner
//! (`runner/src/machine.rs`, `runner/src/run.rs`; https://github.com/vjeux/lean-bench, Apache-2.0,
//! Copyright 2026 Christopher Chedeau).

use crate::corpus::{self, Ctx, Item, Mode, Status, Task};
use crate::process::{self, Exit, Spec, Usage};
use crate::toolchain;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::fmt::Write as _;
use std::path::Path;

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Machine {
    /// A name given with `--machine-id`, to tell machines apart.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,
    pub cpu: String,
    pub logical_cpus: usize,
    pub physical_cores: usize,
    pub memory_gib: f64,
    pub os: String,
    pub kernel: String,
}

fn read(path: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_default()
}

/// The machine, without its host name.
pub fn describe_machine(id: Option<String>) -> Machine {
    let cpuinfo = read("/proc/cpuinfo");
    let field = |l: &str, k: &str| {
        l.strip_prefix(k)
            .map(|r| r.trim_start_matches([' ', '\t', ':']).trim().to_string())
    };
    let cpu = cpuinfo
        .lines()
        .find_map(|l| field(l, "model name"))
        .unwrap_or_else(|| "unknown".into());
    let mut cores = HashSet::new();
    let (mut phys, mut core) = (String::new(), String::new());
    for l in cpuinfo.lines() {
        if let Some(v) = field(l, "physical id") {
            phys = v;
        } else if let Some(v) = field(l, "core id") {
            core = v;
        } else if l.trim().is_empty() && !core.is_empty() {
            cores.insert((phys.clone(), core.clone()));
        }
    }
    let logical = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(0);
    let mem_kb: f64 = read("/proc/meminfo")
        .lines()
        .find_map(|l| l.strip_prefix("MemTotal:"))
        .and_then(|v| v.trim().trim_end_matches("kB").trim().parse().ok())
        .unwrap_or(0.0);
    let os = read("/etc/os-release")
        .lines()
        .find_map(|l| l.strip_prefix("PRETTY_NAME="))
        .map(|v| v.trim_matches('"').to_string())
        .unwrap_or_else(|| std::env::consts::OS.to_string());
    Machine {
        id,
        cpu,
        logical_cpus: logical,
        physical_cores: if cores.is_empty() {
            logical
        } else {
            cores.len()
        },
        memory_gib: (mem_kb / 1024.0 / 1024.0 * 10.0).round() / 10.0,
        os,
        kernel: read("/proc/sys/kernel/osrelease")
            .trim()
            .split('-')
            .next()
            .unwrap_or("")
            .to_string(),
    }
}

/// Reads the files Lean loads from `dir` (a toolchain's `lib/lean`): everything but static
/// libraries and `.ilean` files.
fn warm(dir: &Path) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let path = e.path();
        match e.file_type() {
            Ok(t) if t.is_dir() => warm(&path),
            Ok(t) if t.is_file() && !path.extension().is_some_and(|x| x == "a" || x == "ilean") => {
                if let Ok(mut f) = std::fs::File::open(&path) {
                    let _ = std::io::copy(&mut f, &mut std::io::sink());
                }
            }
            _ => {}
        }
    }
}

fn warm_file(path: &Path) {
    if let Ok(mut f) = std::fs::File::open(path) {
        let _ = std::io::copy(&mut f, &mut std::io::sink());
    }
}

/// The best (smallest) of a side's rounds, per measure.
#[derive(Serialize, Deserialize, Clone, Copy, Debug)]
pub struct Best {
    pub instructions: u64,
    pub wall_s: f64,
    pub user_s: f64,
    pub sys_s: f64,
    pub max_rss_kb: u64,
    pub major_faults: u64,
}

/// A run with more major page faults than this read the program from disk: it is not a
/// program's time (spec 005 FR2). A few faults (a freshly written build output, a page of a
/// temporary file) cost microseconds; the warm-up runs this guards against had thousands.
pub const MAJOR_FAULTS_LIMIT: u64 = 100;

impl Best {
    /// The best of the runs that read nothing significant from disk (`None` if every run did,
    /// or there is none).
    pub fn of(runs: &[Usage]) -> Option<Best> {
        let runs: Vec<&Usage> = runs
            .iter()
            .filter(|u| u.major_faults <= MAJOR_FAULTS_LIMIT)
            .collect();
        if runs.is_empty() {
            return None;
        }
        let minf = |f: fn(&Usage) -> f64| runs.iter().map(|u| f(u)).fold(f64::INFINITY, f64::min);
        let minu = |f: fn(&Usage) -> u64| runs.iter().map(|u| f(u)).min().unwrap_or(0);
        Some(Best {
            instructions: minu(|u| u.instructions.unwrap_or(0)),
            wall_s: minf(|u| u.wall_s),
            user_s: minf(|u| u.user_s),
            sys_s: minf(|u| u.sys_s),
            max_rss_kb: minu(|u| u.max_rss_kb),
            major_faults: minu(|u| u.major_faults),
        })
    }
}

/// The order of the measured runs: round after round, every item, its sides alternating
/// (spec 005 FR1), the reference first in even rounds and slean first in odd ones (spec 005
/// FR9: the later of two back-to-back runs tends to be the faster), as (round, item, side
/// 0 = reference / 1 = slean); `measured[k][s]` says whether side `s` of item `k` is measured
/// at all.
pub fn schedule(measured: &[[bool; 2]], runs: u32) -> Vec<(u32, usize, usize)> {
    let mut out = vec![];
    for round in 0..runs {
        let sides: [usize; 2] = if round % 2 == 0 { [0, 1] } else { [1, 0] };
        for (k, m) in measured.iter().enumerate() {
            for s in sides {
                if m[s] {
                    out.push((round, k, s));
                }
            }
        }
    }
    out
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct PerfItem {
    pub corpus: String,
    pub id: String,
    pub mode: Mode,
    pub reference: Option<Best>,
    pub slean: Option<Best>,
    /// The fewest instructions over every completed run of each side, faulted runs included
    /// (page faults cost time, not instructions): set even when every run read from disk and
    /// `reference`/`slean` (times) are not.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reference_instructions: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slean_instructions: Option<u64>,
    /// Why a side was not measured, or why a measured run was dropped.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct PerfReport {
    /// UTC, `YYYY-MM-DDTHH:MM:SSZ`.
    pub date: String,
    /// The slean commit measured (`git rev-parse --short HEAD` of the checkout).
    pub commit: String,
    /// Hash of the slean binary.
    pub slean: String,
    pub reference: String,
    pub machine: Machine,
    pub runs: u32,
    pub items: Vec<PerfItem>,
    /// The share of Lean's implementation the measured slean replaced with Rust.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub port: Option<crate::porting::Progress>,
}

/// Seconds since the Unix epoch as a UTC time `YYYY-MM-DDTHH:MM:SSZ` (Howard Hinnant's civil
/// date algorithm).
pub fn utc(secs: u64) -> String {
    let days = (secs / 86400) as i64;
    let rem = secs % 86400;
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}
/// A measured command's environment on one side, as the oracle's check gives it
/// (corpus::run_cmd_side): slean's own (its `--slean-env` switches, SLEAN_IMAGES=0 for timing, its
/// padding), or the reference's padding.
fn side_env(
    slean: Option<&crate::slean::Slean>,
    reference_padding: &[(String, String)],
    spec: Spec,
    slean_side: bool,
) -> Spec {
    match (slean, slean_side) {
        (Some(sl), true) => sl.apply(spec),
        _ => reference_padding.iter().fold(spec, |s, (k, v)| s.env(k, v)),
    }
}

/// The commands of one measured run of one side of an item: untimed setup steps (`lake build`
/// of a `lake-exe` program), the measured command, and its expected exit code. Made anew for
/// every run, since a `lake build` program needs a fresh copy of its project.
fn run_specs(ctx: &Ctx, item: &Item, slean_side: bool) -> Result<(Vec<Spec>, Spec, i32), String> {
    match &item.task {
        Task::Kernel(t) => {
            let expected = match t.expected {
                corpus::Outcome::Reject => 1,
                _ => 0,
            };
            let spec = if slean_side {
                let sl = ctx.slean.as_ref().ok_or("slean is not run")?;
                sl.apply(toolchain::clean_env(Spec::new(&sl.bin, &ctx.work)))
                    .arg("check")
                    .arg(&t.export)
            } else {
                ctx.reference
                    .spec("leanchecker", &ctx.work)
                    .arg("--from-export")
                    .arg(&t.export)
            };
            Ok((vec![], spec.timeout(t.timeout), expected))
        }
        Task::OleanCheck(t) => {
            let spec = if slean_side {
                t.slean_spec(ctx, ctx.slean.as_ref().ok_or("slean is not run")?)
            } else {
                t.reference_spec(ctx)?
            };
            Ok((vec![], spec, 0))
        }
        Task::Cmd(t) => {
            let (bin, _) = corpus::cmd_side(ctx, slean_side)?;
            let dir = corpus::cmd_dir(ctx, item, t, slean_side)?;
            // The environment the oracle's check gives each side (corpus::run_cmd_side): slean's
            // switches (`--slean-env`, SLEAN_IMAGES=0 for timing) and both sides' padding.
            // Without it a measured slean ran with every port on and import images on, whatever
            // --slean-env said (Dec 8: SLEAN_RUST=none measured the same as all ports).
            let padding = corpus::reference_padding(ctx, true);
            let side_env = |spec: Spec| side_env(ctx.slean.as_ref(), &padding, spec, slean_side);
            let setup = t
                .setup
                .iter()
                .map(|s| corpus::cmd_step_spec(t, s, &bin, &dir).map(side_env))
                .collect::<Result<Vec<_>, _>>()?;
            Ok((
                setup,
                side_env(corpus::cmd_step_spec(t, &t.step, &bin, &dir)?),
                0,
            ))
        }
        Task::Module(t) => {
            // A fresh output directory per side; the module's inputs are already built.
            let dir = ctx
                .work
                .join("tmp")
                .join("perf-modules")
                .join(if slean_side { "slean" } else { "reference" })
                .join(crate::coverage::item_key(&item.id));
            crate::fetch::remove_tree(&dir)?;
            std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
            let (spec, _) = crate::modules::compile_spec(ctx, t, slean_side, &dir)?;
            Ok((vec![], spec, 0))
        }
        _ => Err(format!("{}: not a kernel, command or module item", item.id)),
    }
}

fn measurable(item: &Item) -> bool {
    matches!(
        item.task,
        Task::Kernel(_) | Task::Cmd(_) | Task::OleanCheck(_) | Task::Module(_)
    )
}

/// Measures `items` (with their corpus names): checks them with the oracle first (cached), then
/// `runs` interleaved rounds.
pub fn measure(
    ctx: &Ctx,
    items: &[(String, Item)],
    runs: u32,
    commit: &str,
    machine: Machine,
) -> Result<PerfReport, String> {
    measure_sides(ctx, items, runs, commit, machine, true)
}

/// [`measure`], measuring the reference only when `reference` (`xtask perf --slean-only`: a
/// slean-against-slean comparison, such as batch-check's instruction deltas, needs no reference
/// runs).
pub fn measure_sides(
    ctx: &Ctx,
    items: &[(String, Item)],
    runs: u32,
    commit: &str,
    machine: Machine,
    measure_reference: bool,
) -> Result<PerfReport, String> {
    // The oracle decides which sides may be compared.
    let jobs: Vec<crate::pool::Job<&Item>> = items
        .iter()
        .map(|(_, i)| crate::pool::Job {
            item: i,
            cost: i.cost,
            serial: false,
        })
        .collect();
    let checked = crate::pool::run("perf: oracle checks", jobs, ctx.jobs, |item| {
        corpus::check(ctx, item, None)
    });
    let mut out: Vec<PerfItem> = vec![];
    // Which sides are measured, per item: [reference, slean].
    let mut measured: Vec<[bool; 2]> = vec![];
    for ((corpus_name, item), res) in items.iter().zip(&checked) {
        let mut notes = vec![];
        let reference = measure_reference && measurable(item) && res.reference_ok == Some(true);
        if !measure_reference {
            notes.push("reference not measured: --slean-only".to_string());
        } else if !reference {
            notes.push(format!(
                "reference not measured: it does not meet the item's expectation: {}",
                res.reference_detail
            ));
        }
        let slean = measurable(item) && ctx.slean.is_some() && res.status == Status::Pass;
        if ctx.slean.is_some() && !slean {
            notes.push(format!(
                "slean not measured: {}{}",
                res.status.name(),
                res.decline_reason
                    .as_ref()
                    .map(|r| format!(" ({r})"))
                    .unwrap_or_default()
            ));
        }
        if matches!(item.task, Task::OleanCheck(_)) {
            notes.push(
                "leanchecker's replay skips unsafe and partial constants, which slean checks"
                    .to_string(),
            );
        }
        out.push(PerfItem {
            corpus: corpus_name.clone(),
            id: item.id.clone(),
            mode: item.mode(),
            reference: None,
            slean: None,
            reference_instructions: None,
            slean_instructions: None,
            notes,
        });
        measured.push([reference, slean]);
    }
    let lib = ctx.reference.dir.join("lib").join("lean");
    let mut usages: Vec<[Vec<Usage>; 2]> = items.iter().map(|_| [vec![], vec![]]).collect();
    let total = measured
        .iter()
        .map(|m| m.iter().filter(|x| **x).count())
        .sum::<usize>()
        * runs as usize;
    let mut done = 0;
    for (round, k, s) in schedule(&measured, runs) {
        let item = &items[k].1;
        if !measured[k][s] {
            continue;
        }
        done += 1;
        let side = if s == 0 { "reference" } else { "slean" };
        eprintln!(
            "  perf [{done}/{total}] round {} {side} {} {}",
            round + 1,
            out[k].corpus,
            out[k].id
        );
        let (setup, mut spec, expected) = run_specs(ctx, item, s == 1)?;
        // SLEAN_PERF_LOG_TAG: concurrent measurements of one item (`perf --rust-bisect`) each
        // need their own logs and `perf stat` output.
        let tag = std::env::var("SLEAN_PERF_LOG_TAG")
            .map(|t| format!("-{t}"))
            .unwrap_or_default();
        let log = ctx.log(
            "perf",
            &format!("{}-{}-{side}-{}{tag}", out[k].corpus, out[k].id, round + 1),
        );
        std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
        let mut failed = None;
        for (i, st) in setup.iter().enumerate() {
            let o = process::run(st, &log.with_extension(format!("setup{i}.log")))?;
            if o.exit != Exit::Code(0) {
                failed = Some(format!("setup step failed ({})", o.exit));
                break;
            }
        }
        if failed.is_none() {
            warm(&lib);
            if let Some(sl) = &ctx.slean {
                warm_file(&sl.bin);
            }
            spec.perf = true;
            let o = process::run(&spec, &log)?;
            if o.exit != Exit::Code(expected) {
                // The log's path inside the oracle's work directory: results are committed, and
                // carry no home path (spec 005 FR7).
                let shown = log
                    .strip_prefix(&ctx.work)
                    .map(|p| format!("<oracle work dir>/{}", p.display()))
                    .unwrap_or_else(|_| log.display().to_string());
                failed = Some(format!(
                    "{} where the oracle saw exit code {expected}; log {shown}",
                    o.exit
                ));
            } else {
                usages[k][s].push(o.usage);
            }
        }
        if let Some(why) = failed {
            out[k]
                .notes
                .push(format!("{side} run {} dropped: {why}", round + 1));
            measured[k][s] = false;
            usages[k][s].clear();
        }
    }
    for (k, item) in out.iter_mut().enumerate() {
        item.reference = Best::of(&usages[k][0]);
        item.slean = Best::of(&usages[k][1]);
        let fewest = |u: &[Usage]| {
            u.iter()
                .filter_map(|u| u.instructions)
                .filter(|n| *n > 0)
                .min()
        };
        item.reference_instructions = fewest(&usages[k][0]);
        item.slean_instructions = fewest(&usages[k][1]);
        for (s, side) in ["reference", "slean"].iter().enumerate() {
            if !usages[k][s].is_empty() && Best::of(&usages[k][s]).is_none() {
                item.notes.push(format!(
                    "{side}: every run read from disk (more than {MAJOR_FAULTS_LIMIT} major page faults), so no time is reported"
                ));
            }
        }
    }
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    Ok(PerfReport {
        date: utc(now),
        commit: commit.to_string(),
        slean: ctx
            .slean
            .as_ref()
            .map(|s| s.id.hex()[..12].to_string())
            .unwrap_or_default(),
        reference: ctx.reference.version.clone(),
        machine,
        runs,
        items: out,
        port: None,
    })
}

fn giga(n: u64) -> String {
    if n >= 1_000_000_000 {
        format!("{:.2} G", n as f64 / 1e9)
    } else {
        format!("{:.1} M", n as f64 / 1e6)
    }
}

fn geomean(v: &[f64]) -> Option<f64> {
    if v.is_empty() {
        None
    } else {
        Some((v.iter().map(|x| x.ln()).sum::<f64>() / v.len() as f64).exp())
    }
}

/// The geometric means of slean's ratios to the reference (instructions, wall time) and how many
/// items both sides were measured on.
pub fn summary(r: &PerfReport) -> (usize, Option<f64>, Option<f64>) {
    let (mut ins, mut wall) = (vec![], vec![]);
    for i in &r.items {
        if let (Some(a), Some(b)) = (i.reference, i.slean) {
            if a.instructions > 0 && b.instructions > 0 {
                ins.push(b.instructions as f64 / a.instructions as f64);
            }
            if a.wall_s > 0.0 && b.wall_s > 0.0 {
                wall.push(b.wall_s / a.wall_s);
            }
        }
    }
    (ins.len(), geomean(&ins), geomean(&wall))
}

/// The Markdown page of the latest report and the history of all of them (oldest first).
fn machine_line(m: &Machine) -> String {
    format!(
        "{}{}, {} logical CPUs, {} GiB, {}, Linux {}",
        m.id.as_ref().map(|i| format!("{i}: ")).unwrap_or_default(),
        m.cpu,
        m.logical_cpus,
        m.memory_gib,
        m.os,
        m.kernel
    )
}

/// The Markdown page of the results: for every corpus and mode, the items of the latest run
/// that measured it (runs of different corpora compose), then the history of all runs
/// (`history` sorted oldest first).
pub fn table(history: &[PerfReport]) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "# Performance\n");
    let _ = writeln!(
        s,
        "slean against the reference Lean v4.36.0 on the oracle's items, measured with `cargo xtask perf`: retired user-space instructions (`perf stat -e instructions:u`, summed over all threads) and wall time, one process at a time, the two sides alternating round after round, best of N rounds, with the reference toolchain's `lib/lean` read into the page cache before every measured process. A side is measured on an item only if the oracle accepts its result there (slean passes the item, the reference meets the item's own expectation); a dash means it was not measured, for the reason in the notes. Ratios are slean / Lean: below 1 is faster.\n"
    );
    // (corpus, mode) → the latest report measuring it.
    let mut groups: Vec<((String, Mode), &PerfReport)> = vec![];
    for r in history {
        for i in &r.items {
            let g = (i.corpus.clone(), i.mode);
            match groups.iter_mut().find(|(k, _)| *k == g) {
                Some((_, rep)) => *rep = r,
                None => groups.push((g, r)),
            }
        }
    }
    for ((corpus, mode), r) in groups {
        let what = match mode {
            Mode::Kernel => {
                "kernel (exports: `leanchecker --from-export` against `slean check`; `olean/…`: `leanchecker --fresh` against `slean check --olean`)"
            }
            Mode::Elab => "programs (`lean` against slean)",
            Mode::Decls | Mode::Oleans => "declarations",
            Mode::Edits => "incremental builds",
        };
        let _ = writeln!(s, "## {corpus}: {what}\n");
        let _ = writeln!(
            s,
            "Run of {}, slean commit `{}`, best of {} rounds; {}; machine: {}.\n",
            r.date,
            r.commit,
            r.runs,
            r.reference,
            machine_line(&r.machine)
        );
        let _ = writeln!(
            s,
            "| item | Lean instructions | slean instructions | ratio | Lean wall | slean wall | ratio | Lean max RSS | slean max RSS |"
        );
        let _ = writeln!(s, "|---|--:|--:|--:|--:|--:|--:|--:|--:|");
        let mut notes = vec![];
        let (mut ins, mut wall) = (vec![], vec![]);
        for i in r
            .items
            .iter()
            .filter(|i| i.corpus == corpus && i.mode == mode)
        {
            let cell = |b: Option<Best>, f: &dyn Fn(Best) -> String| {
                b.map(f).unwrap_or_else(|| "—".into())
            };
            let ratio = |a: Option<f64>, b: Option<f64>| match (a, b) {
                (Some(a), Some(b)) if a > 0.0 => format!("{:.3}", b / a),
                _ => "—".into(),
            };
            if let (Some(a), Some(b)) = (i.reference, i.slean) {
                if a.instructions > 0 && b.instructions > 0 {
                    ins.push(b.instructions as f64 / a.instructions as f64);
                }
                if a.wall_s > 0.0 && b.wall_s > 0.0 {
                    wall.push(b.wall_s / a.wall_s);
                }
            }
            let mb = |b: Best| format!("{:.0} MB", b.max_rss_kb as f64 / 1024.0);
            let _ = writeln!(
                s,
                "| {} | {} | {} | {} | {} | {} | {} | {} | {} |",
                i.id,
                cell(i.reference, &|b| giga(b.instructions)),
                cell(i.slean, &|b| giga(b.instructions)),
                ratio(
                    i.reference.map(|b| b.instructions as f64),
                    i.slean.map(|b| b.instructions as f64)
                ),
                cell(i.reference, &|b| format!("{:.2} s", b.wall_s)),
                cell(i.slean, &|b| format!("{:.2} s", b.wall_s)),
                ratio(i.reference.map(|b| b.wall_s), i.slean.map(|b| b.wall_s)),
                cell(i.reference, &mb),
                cell(i.slean, &mb),
            );
            for n in &i.notes {
                notes.push(format!("{}: {n}", i.id));
            }
        }
        if let (Some(gi), Some(gw)) = (geomean(&ins), geomean(&wall)) {
            let _ = writeln!(
                s,
                "\nGeometric mean of the ratios over the {} items both sides were measured on: instructions {gi:.3}, wall time {gw:.3}.",
                ins.len()
            );
        }
        if !notes.is_empty() {
            let _ = writeln!(s, "\n<details><summary>Notes ({})</summary>\n", notes.len());
            for n in notes {
                let _ = writeln!(s, "- {}", n.replace('\n', " "));
            }
            let _ = writeln!(s, "\n</details>");
        }
        let _ = writeln!(s);
    }
    if let Some((r, p)) = history
        .iter()
        .rev()
        .find_map(|r| r.port.as_ref().map(|p| (r, p)))
    {
        let _ = writeln!(s, "## Port progress\n");
        let _ = writeln!(
            s,
            "The share of Lean's Lean-written implementation (the lean4 sources at v4.36.0 outside `Init` and `Std`, weighted by code lines) that slean replaced with Rust, as `slean --slean-ported` reports it; each port is checked on its own with `cargo xtask oracle <corpus> --rust each`. At slean commit `{}` ({}):\n",
            r.commit, r.date
        );
        let _ = writeln!(s, "{}", crate::porting::table(p));
        // How the porters spent their time per landed batch (porting/batches.tsv).
        let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .map(|p| p.to_path_buf())
            .unwrap_or_default();
        match crate::porting::read_batches(&repo) {
            Ok(b) if !b.is_empty() => {
                let _ = writeln!(
                    s,
                    "Time per landed batch, as the porters report it in `porting/batches.tsv` ({} batches): writing, verifying (checks and gates), debugging the ported code, and debugging the infrastructure (harness, build, generated code, other tracks).\n\n{}",
                    b.len(),
                    crate::porting::time_split_table(&b)
                );
            }
            Ok(_) => {}
            Err(e) => {
                let _ = writeln!(s, "porting/batches.tsv: {e}\n");
            }
        }
    }
    let _ = writeln!(s, "## History\n");
    let _ = writeln!(
        s,
        "| date | commit | corpora | items compared | instructions (geometric mean of ratios) | wall time (geometric mean of ratios) | ported |"
    );
    let _ = writeln!(s, "|---|---|---|--:|--:|--:|--:|");
    for r in history {
        let (n, ins, wall) = summary(r);
        let mut corpora: Vec<&str> = r.items.iter().map(|i| i.corpus.as_str()).collect();
        corpora.dedup();
        let mut seen = HashSet::new();
        corpora.retain(|c| seen.insert(*c));
        let f = |x: Option<f64>| x.map(|v| format!("{v:.3}")).unwrap_or_else(|| "—".into());
        let ported = r
            .port
            .as_ref()
            .map(|p| {
                if p.lines == 0 {
                    "—".to_string()
                } else {
                    format!("{:.2}%", p.ported_lines as f64 * 100.0 / p.lines as f64)
                }
            })
            .unwrap_or_else(|| "—".into());
        let _ = writeln!(
            s,
            "| {} | `{}` | {} | {n} | {} | {} | {ported} |",
            r.date,
            r.commit,
            corpora.join(", "),
            f(ins),
            f(wall)
        );
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 005 FR1: a measured command runs with the environment the oracle's check gives its
    /// side: slean's switches (here SLEAN_RUST=none) and padding, or the reference's padding (Dec 8:
    /// lean-bench programs were measured with every port on whatever --slean-env said).
    #[test]
    fn measured_commands_get_their_sides_environment() {
        let sl = crate::slean::Slean::with_env(
            Path::new("/bin/true"),
            vec![("SLEAN_RUST".to_string(), "none".to_string())],
        )
        .unwrap();
        let pad = vec![("REF_PAD".to_string(), "1".to_string())];
        let has = |s: &Spec, k: &str, v: &str| {
            s.env
                .iter()
                .any(|(a, b)| a == k && b.as_deref() == Some(std::ffi::OsStr::new(v)))
        };
        let s = side_env(Some(&sl), &pad, Spec::new("/bin/lean", "/tmp"), true);
        assert!(has(&s, "SLEAN_RUST", "none"));
        assert!(!has(&s, "REF_PAD", "1"));
        let r = side_env(Some(&sl), &pad, Spec::new("/bin/lean", "/tmp"), false);
        assert!(has(&r, "REF_PAD", "1"));
        assert!(!has(&r, "SLEAN_RUST", "none"));
    }

    #[test]
    fn dates() {
        assert_eq!(utc(0), "1970-01-01T00:00:00Z");
        assert_eq!(utc(1796716800), "2026-12-08T08:00:00Z");
    }

    #[test]
    fn geometric_means() {
        assert!((geomean(&[0.5, 2.0]).unwrap() - 1.0).abs() < 1e-12);
        assert_eq!(geomean(&[]), None);
    }

    fn run(wall: f64, faults: u64) -> Usage {
        Usage {
            wall_s: wall,
            user_s: wall,
            sys_s: 0.0,
            max_rss_kb: 1,
            major_faults: faults,
            instructions: Some((wall * 1e9) as u64),
            cycles: None,
            load1: None,
        }
    }

    /// spec 005 FR1, FR9: rounds run every item with its two sides alternating, slean first in
    /// every other round, and the best of the rounds is reported.
    #[test]
    fn rounds_interleave_the_sides_and_keep_the_best() {
        let order = schedule(&[[true, true], [true, false], [false, true]], 2);
        assert_eq!(
            order,
            vec![
                (0, 0, 0),
                (0, 0, 1),
                (0, 1, 0),
                (0, 2, 1),
                (1, 0, 1),
                (1, 0, 0),
                (1, 1, 0),
                (1, 2, 1)
            ]
        );
        let b = Best::of(&[run(3.0, 0), run(2.5, 0), run(2.7, 1)]).unwrap();
        assert_eq!((b.wall_s, b.instructions), (2.5, 2_500_000_000));
    }

    /// spec 005 FR2: a run that read the program from disk is never a program's time; when
    /// every run did, none is reported.
    #[test]
    fn runs_with_major_faults_are_not_selected() {
        let b = Best::of(&[run(57.1, 16_365), run(3.66, 0), run(3.70, 0)]).unwrap();
        assert_eq!(b.wall_s, 3.66);
        let b = Best::of(&[run(1.0, MAJOR_FAULTS_LIMIT + 1), run(2.0, 3)]).unwrap();
        assert_eq!(b.wall_s, 2.0);
        assert!(Best::of(&[run(1.0, 5000), run(1.1, 4000)]).is_none());
        assert!(Best::of(&[]).is_none());
    }
}
