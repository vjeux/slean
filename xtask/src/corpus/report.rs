//! Corpus reports (spec 040 FR69, FR70): every run's raw data in JSON and a summary table
//! computed from it.

use super::compare::Verdict;
use super::modules::Modules;
use super::prepare::{LakeProbes, Prepared, ProbeRun, SideRun};
use serde::{Deserialize, Serialize};
use slean_oracle::machine::{busy_beside, cpus};
use slean_oracle::process::Usage;

/// A run with more major page faults than this is not selected for timing (spec 004 DEC-9).
pub const MAJOR_FAULTS_LIMIT: u64 = 100;

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct PackageResult {
    pub name: String,
    /// The package's key (name, commit, subdirectory, slice: `Package::key`).
    #[serde(default)]
    pub key: String,
    pub rev: String,
    #[serde(default)]
    pub category: String,
    #[serde(default)]
    pub targets: Vec<String>,
    pub verdict: Verdict,
    /// FR94: the modules of the first round's builds, reference against slean; none before both
    /// sides ended, nor in reports older than the counts.
    #[serde(default)]
    pub modules: Option<Modules>,
    #[serde(default)]
    pub problems: Vec<String>,
    #[serde(default)]
    pub prepared: Option<Prepared>,
    /// The reference's builds, in order (one per round).
    #[serde(default)]
    pub reference: Vec<SideRun>,
    /// Whether the reference's result came from an earlier run's cache.
    #[serde(default)]
    pub reference_cached: bool,
    #[serde(default)]
    pub slean: Vec<SideRun>,
    /// Declaration-level explanations of differing `.olean` files.
    #[serde(default)]
    pub olean_diffs: Vec<String>,
    /// Facts about the package that are no difference (its own toolchain pin, for one).
    #[serde(default)]
    pub notes: Vec<String>,
    /// FR23: slean's builds with the A/B environment, in order (one per A/B round).
    #[serde(default)]
    pub slean_ab: Vec<SideRun>,
    /// FR23: whether the first A/B build's Lean results agree with the reference's.
    #[serde(default)]
    pub ab_verdict: Option<Verdict>,
}

/// The peak-RSS ratio (slean over the reference) above which an agreeing package is an outlier
/// (FR17).
pub const RSS_OUTLIER: f64 = 1.25;

/// How many times stock Lean's time a module, or a package, may take, and the seconds from which that counts
/// (FR104).
const TIMES: f64 = 2.0;
const TIMES_FROM: f64 = 2.0;

/// The run of `runs` that counts for timing (FR6, spec 004 FR7, FR38–FR39): the fastest without major faults and with nothing
/// else that kept the machine busy, else the fastest without major faults, else the fastest.
pub fn best(runs: &[SideRun]) -> Option<&SideRun> {
    let fastest = |of: fn(&Usage) -> bool| {
        let runs = runs.iter().filter(|r| of(&r.usage));
        runs.min_by(|a, b| a.usage.wall_s.total_cmp(&b.usage.wall_s))
    };
    fastest(|u| u.major_faults <= MAJOR_FAULTS_LIMIT && quiet(u))
        .or_else(|| fastest(|u| u.major_faults <= MAJOR_FAULTS_LIMIT))
        .or_else(|| fastest(|_| true))
}

/// Whether nothing else kept the machine busy beside a run (spec 004 FR7).
fn quiet(u: &Usage) -> bool {
    busy_beside(u.others).is_none()
}

impl PackageResult {
    /// The package's name in the report, with what tells packages of one repository apart: the
    /// rest of its key after the commit (its subdirectory, its slice).
    pub fn label(&self) -> String {
        match self.key.split_once('~') {
            Some((_, rest)) => format!("{} ({})", self.name, rest.replace("--", "/")),
            None => self.name.clone(),
        }
    }

    /// spec 040 FR104: what slean takes more than twice stock Lean's time for, each side's best round, and
    /// two seconds at least: the package, and each target both built. The worst first.
    pub fn too_slow(&self) -> Vec<String> {
        let least = |runs: &[SideRun], of: &str| {
            let took = runs.iter().filter_map(|r| r.seconds.get(of).copied());
            took.min_by(f64::total_cmp)
        };
        let whole = |runs: &[SideRun]| best(runs).map(|r| r.usage.wall_s);
        let targets: std::collections::BTreeSet<&String> =
            self.slean.iter().flat_map(|r| r.seconds.keys()).collect();
        let both = |what: String, r: Option<f64>, s: Option<f64>| Some((what, r?, s?));
        let package = both(
            "the package".into(),
            whole(&self.reference),
            whole(&self.slean),
        );
        let mut slow: Vec<_> = targets
            .into_iter()
            .filter_map(|t| both(t.clone(), least(&self.reference, t), least(&self.slean, t)))
            .chain(package)
            .filter(|(_, r, s)| *s >= TIMES_FROM && *s > TIMES * r)
            .collect();
        slow.sort_by(|a, b| (b.2 / b.1).total_cmp(&(a.2 / a.1)));
        slow.into_iter()
            .map(|(what, r, s)| format!("{what}: {} against stock Lean's {}", secs(s), secs(r)))
            .collect()
    }

    /// The builds of either side beside which something else kept the machine busy (spec 004 FR7).
    pub fn beside(&self) -> Vec<String> {
        let of = |side: &str, runs: &[SideRun]| {
            let said = runs.iter().enumerate().filter_map(|(i, r)| {
                let said = busy_beside(r.usage.others)?;
                Some(format!(
                    "{}, {side}'s build {}: {said}",
                    self.label(),
                    i + 1
                ))
            });
            said.collect::<Vec<_>>()
        };
        [
            of("the reference", &self.reference),
            of("slean", &self.slean),
        ]
        .concat()
    }

    /// The reference's best wall time over slean's (above 1: slean is faster), only for a
    /// package whose builds agree (FR6), and where both ran on a machine that did nothing else (spec 004 FR7).
    pub fn speedup(&self) -> Option<f64> {
        if !self.verdict.agrees() {
            return None;
        }
        let (r, s) = (best(&self.reference)?, best(&self.slean)?);
        let measured = quiet(&r.usage) && quiet(&s.usage);
        (measured && s.usage.wall_s > 0.0).then(|| r.usage.wall_s / s.usage.wall_s)
    }

    /// The reference's fastest no-op rebuild over slean's (FR9), for an agreeing package.
    pub fn noop_speedup(&self) -> Option<f64> {
        if !self.verdict.agrees() {
            return None;
        }
        let fastest = |runs: &[SideRun]| {
            runs.iter()
                .filter_map(|r| r.noop.as_ref())
                .filter(|n| n.exit == slean_oracle::process::Exit::Code(0) && quiet(&n.usage))
                .map(|n| n.usage.wall_s)
                .min_by(|a, b| a.total_cmp(b))
        };
        let (r, s) = (fastest(&self.reference)?, fastest(&self.slean)?);
        (s > 0.0).then(|| r / s)
    }

    /// spec 031 FR85: the reference's fastest probe over slean's (`--lake-probes`: `setup-file`,
    /// or the rebuild after a one-line edit), for an agreeing package.
    pub fn probe_speedup(&self, probe: fn(&LakeProbes) -> &ProbeRun) -> Option<f64> {
        if !self.verdict.agrees() {
            return None;
        }
        let fastest = |runs: &[SideRun]| {
            runs.iter()
                .filter_map(|r| r.probes.as_ref())
                .map(probe)
                .filter(|p| p.exit == slean_oracle::process::Exit::Code(0) && quiet(&p.usage))
                .map(|p| p.usage.wall_s)
                .min_by(|a, b| a.total_cmp(b))
        };
        let (r, s) = (fastest(&self.reference)?, fastest(&self.slean)?);
        (s > 0.0).then(|| r / s)
    }

    /// The reference's user-space instructions over slean's (above 1: slean does less work),
    /// from the runs that count for timing, for an agreeing package whose builds were counted
    /// (`--instructions`, FR19).
    pub fn instr_ratio(&self) -> Option<f64> {
        if !self.verdict.agrees() {
            return None;
        }
        let (r, s) = (best(&self.reference)?, best(&self.slean)?);
        let (ri, si) = (r.usage.instructions?, s.usage.instructions?);
        (si > 0).then(|| ri as f64 / si as f64)
    }

    /// slean's peak RSS over the reference's (above 1: slean uses more memory), from the runs
    /// that count for timing (FR6), only for a package whose builds agree (FR17).
    pub fn rss_ratio(&self) -> Option<f64> {
        if !self.verdict.agrees() {
            return None;
        }
        let (r, s) = (best(&self.reference)?, best(&self.slean)?);
        (r.usage.max_rss_kb > 0).then(|| s.usage.max_rss_kb as f64 / r.usage.max_rss_kb as f64)
    }

    /// Why an agreeing package is a performance outlier (FR17): slower than the reference
    /// (speedup below 1) or above [`RSS_OUTLIER`] times its peak RSS; empty when it is neither.
    pub fn outliers(&self) -> Vec<String> {
        let mut why = vec![];
        if let Some(x) = self.speedup().filter(|x| *x < 1.0) {
            let wall =
                |runs: &[SideRun]| best(runs).map(|r| secs(r.usage.wall_s)).unwrap_or_default();
            why.push(format!(
                "speedup {x:.2}x (reference {}, slean {})",
                wall(&self.reference),
                wall(&self.slean)
            ));
        }
        if let Some(x) = self.rss_ratio().filter(|x| *x > RSS_OUTLIER) {
            let rss = |runs: &[SideRun]| {
                best(runs)
                    .map(|r| gb(r.usage.max_rss_kb))
                    .unwrap_or_default()
            };
            why.push(format!(
                "peak RSS {x:.2}x (reference {} GB, slean {} GB)",
                rss(&self.reference),
                rss(&self.slean)
            ));
        }
        why
    }
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Report {
    pub tier: String,
    pub manifest: String,
    pub reference: String,
    /// slean's toolchain: its build stamp's commit and key, and its extra environment.
    pub slean: Option<String>,
    pub jobs: usize,
    pub rounds: usize,
    pub cpus: Option<String>,
    /// CPU model, CPU count and memory, no hostname (spec 004 FR44).
    pub machine: String,
    pub started_utc: String,
    /// FR18: slean ran with its own defaults and the verdicts compare Lean's results, not
    /// outputs.
    #[serde(default)]
    pub out_of_the_box: bool,
    /// FR23: the A/B experiment's extra environment of slean's builds (empty: none).
    #[serde(default)]
    pub ab_env: Vec<String>,
    pub packages: Vec<PackageResult>,
}

/// Seconds as `12.3s` or `4m05s`.
/// The cores a run kept busy on average: its CPU time (user + system) over its wall time; none for
/// a run that recorded no CPU time.
pub fn parallelism(r: &SideRun) -> Option<f64> {
    let cpu = r.usage.user_s + r.usage.sys_s;
    (cpu > 0.0 && r.usage.wall_s > 0.0).then(|| cpu / r.usage.wall_s)
}

pub fn secs(s: f64) -> String {
    if s < 60.0 {
        format!("{s:.1}s")
    } else {
        format!("{}m{:02}s", (s / 60.0) as u64, (s % 60.0) as u64)
    }
}

fn gb(kb: u64) -> String {
    format!("{:.2}", kb as f64 / 1048576.0)
}

/// The geometric mean of `xs` (none when empty).
pub fn geomean(xs: &[f64]) -> Option<f64> {
    if xs.is_empty() {
        return None;
    }
    Some((xs.iter().map(|x| x.ln()).sum::<f64>() / xs.len() as f64).exp())
}

impl Report {
    /// The summary table and totals, computed from the packages' runs (FR7).
    pub fn markdown(&self) -> String {
        let mut s = format!(
            "# Corpus run: {} ({} packages)\n\n- started {}\n- reference: {}\n- slean: {}\n- machine: {}\n- builds: LEAN_NUM_THREADS={}{}, {} round(s) per side\n\n",
            self.tier,
            self.packages.len(),
            self.started_utc,
            self.reference,
            self.slean.as_deref().unwrap_or("(not run)"),
            self.machine,
            self.jobs,
            self.cpus
                .as_ref()
                .map(|c| format!(", CPUs {c}"))
                .unwrap_or_default(),
            self.rounds
        );
        if self.out_of_the_box {
            s.push_str("Out of the box (spec 040 FR78): slean ran with its own defaults (no SLEAN_* settings: native `.slean` files, the CDN and the proof-term cache as shipped), so its outputs are its own; each verdict says whether **Lean's results match** (exit status, failing targets, every module's messages, and every module the reference built was built on slean).\n\n");
        }
        s.push_str("| package | category | verdict | ref exit | slean exit | jobs | outputs | modules same/different/not built | ref wall | slean wall | other CPUs busy ref/slean | speedup | ref CPU÷wall | slean CPU÷wall | ref RSS GB | slean RSS GB | ref no-op | slean no-op | no-op speedup | ref Ginstr | slean Ginstr | setup-file ref/slean | edit ref/slean |\n|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|\n");
        let mut counts: std::collections::BTreeMap<&str, usize> = Default::default();
        let mut speedups = vec![];
        let mut pars: Vec<(f64, f64)> = vec![];
        let mut noop_speedups = vec![];
        let mut setup_speedups = vec![];
        let mut edit_speedups = vec![];
        let mut instr_ratios = vec![];
        for p in &self.packages {
            *counts.entry(p.verdict.as_str()).or_default() += 1;
            let r = best(&p.reference);
            let sl = best(&p.slean);
            let exit = |x: Option<&SideRun>| {
                x.map(|x| match x.exit.code() {
                    Some(c) => c.to_string(),
                    None => x.exit.to_string(),
                })
                .unwrap_or_else(|| "-".into())
            };
            let outputs = match (r, sl) {
                (Some(r), Some(sl)) => {
                    let same = r
                        .outputs
                        .iter()
                        .filter(|(k, h)| sl.outputs.get(*k) == Some(*h))
                        .count();
                    let all = r
                        .outputs
                        .keys()
                        .chain(sl.outputs.keys())
                        .collect::<std::collections::BTreeSet<_>>()
                        .len();
                    format!("{same}/{all}")
                }
                (Some(r), None) => r.outputs.len().to_string(),
                _ => "-".into(),
            };
            let speedup = p.speedup();
            if let Some(x) = speedup {
                speedups.push(x);
                // The cores each side kept busy, for the same agreeing packages (FR6).
                if let (Some(a), Some(b)) = (r.and_then(parallelism), sl.and_then(parallelism)) {
                    pars.push((a, b));
                }
            }
            let noop_speedup = p.noop_speedup();
            if let Some(x) = noop_speedup {
                noop_speedups.push(x);
            }
            let ginstr = |x: Option<&SideRun>| {
                x.and_then(|x| x.usage.instructions)
                    .map(|i| format!("{:.1}", i as f64 / 1e9))
                    .unwrap_or_else(|| "-".into())
            };
            if let Some(x) = p.instr_ratio() {
                instr_ratios.push(x);
            }
            let noop = |x: Option<&SideRun>| {
                x.and_then(|x| x.noop.as_ref())
                    .map(|n| secs(n.usage.wall_s))
                    .unwrap_or_else(|| "-".into())
            };
            // spec 031 FR85: the probes' wall times, reference/slean.
            let probe = |f: fn(&LakeProbes) -> &ProbeRun| {
                let side = |x: Option<&SideRun>| {
                    x.and_then(|x| x.probes.as_ref())
                        .map(|p| secs(f(p).usage.wall_s))
                        .unwrap_or_else(|| "-".into())
                };
                format!("{}/{}", side(r), side(sl))
            };
            let setup_of: fn(&LakeProbes) -> &ProbeRun = |p| &p.setup_file;
            let edit_of: fn(&LakeProbes) -> &ProbeRun = |p| &p.edit;
            if let Some(x) = p.probe_speedup(setup_of) {
                setup_speedups.push(x);
            }
            if let Some(x) = p.probe_speedup(edit_of) {
                edit_speedups.push(x);
            }
            s.push_str(&format!(
                "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
                p.label(),
                p.category,
                p.verdict.as_str(),
                exit(r),
                exit(sl),
                r.and_then(|r| r.log.jobs)
                    .map(|j| j.to_string())
                    .unwrap_or_else(|| "-".into()),
                outputs,
                p.modules.as_ref().map_or("-".into(), Modules::counts),
                r.map(|r| secs(r.usage.wall_s))
                    .unwrap_or_else(|| "-".into()),
                sl.map(|r| secs(r.usage.wall_s))
                    .unwrap_or_else(|| "-".into()),
                [r, sl]
                    .map(|r| match r.and_then(|r| r.usage.others) {
                        Some(others) => format!("{:.1}", others.busy),
                        None => "-".into(),
                    })
                    .join(" / "),
                speedup
                    .map(|x| format!("{x:.2}x"))
                    .unwrap_or_else(|| "-".into()),
                r.and_then(parallelism)
                    .map(|x| format!("{x:.1}"))
                    .unwrap_or_else(|| "-".into()),
                sl.and_then(parallelism)
                    .map(|x| format!("{x:.1}"))
                    .unwrap_or_else(|| "-".into()),
                r.map(|r| gb(r.usage.max_rss_kb))
                    .unwrap_or_else(|| "-".into()),
                sl.map(|r| gb(r.usage.max_rss_kb))
                    .unwrap_or_else(|| "-".into()),
                noop(r),
                noop(sl),
                noop_speedup
                    .map(|x| format!("{x:.2}x"))
                    .unwrap_or_else(|| "-".into()),
                ginstr(r),
                ginstr(sl),
                probe(setup_of),
                probe(edit_of),
            ));
        }
        let slow = self.packages.iter().map(|p| (p.label(), p.too_slow()));
        for (label, slow) in slow.filter(|(_, slow)| !slow.is_empty()) {
            s.push_str(&format!(
                "\nMore than twice stock Lean's time (spec 040 FR104) in {label}: {}\n",
                slow.join("; ")
            ));
        }
        let beside: Vec<String> = self.packages.iter().flat_map(|p| p.beside()).collect();
        if !beside.is_empty() {
            s.push_str(&format!(
                "\n**These times are no measurement** (spec 004 FR7), and no speedup below that has them in it: {}\n",
                beside.join("; ")
            ));
        }
        s.push_str("\nVerdicts: ");
        s.push_str(
            &counts
                .iter()
                .map(|(k, v)| format!("{v} {k}"))
                .collect::<Vec<_>>()
                .join(", "),
        );
        s.push('\n');
        // spec 040 FR122: agreement says nothing of these, or only of a part of them.
        let in_part = |p: &&PackageResult| p.verdict == Verdict::NotAllTested;
        let in_part: Vec<&str> = (self.packages.iter().filter(in_part))
            .map(|p| p.name.as_str())
            .collect();
        if !in_part.is_empty() {
            let (n, names) = (in_part.len(), in_part.join(", "));
            s.push_str(&format!("\nNot tested whole, for lack of something on this machine or in the project: {n}, {names}\n"));
        }
        if let Some(g) = geomean(&speedups) {
            s.push_str(&format!(
                "\nGeometric mean speedup over the {} agreeing packages (reference wall / slean wall, best run per side): {g:.3}x\n",
                speedups.len()
            ));
        }
        if !pars.is_empty() {
            // A wall-time speedup is per machine; when the sides keep different numbers of cores
            // busy (a scheduler that fans out past the run's job count), it is not per core.
            let mean =
                |f: fn(&(f64, f64)) -> f64| pars.iter().map(f).sum::<f64>() / pars.len() as f64;
            s.push_str(&format!(
                "\nCores kept busy (CPU ÷ wall, best run per side) over those packages: reference {:.1}, slean {:.1} on average (at most {:.1}); a speedup measured with more cores busy is per machine, not per core: the instruction ratio below is the per-work measure.\n",
                mean(|p| p.0),
                mean(|p| p.1),
                pars.iter().map(|p| p.1).fold(0.0, f64::max)
            ));
        }
        if let Some(g) = geomean(&noop_speedups) {
            s.push_str(&format!(
                "\nGeometric mean no-op rebuild speedup over the {} agreeing packages (what Lake itself costs: loading, planning, checking traces): {g:.3}x\n",
                noop_speedups.len()
            ));
        }
        if let Some(g) = geomean(&setup_speedups) {
            s.push_str(&format!(
                "\nGeometric mean `lake setup-file` speedup over the {} agreeing packages probed (what an editor waits for when it opens a file, spec 031 FR85): {g:.3}x\n",
                setup_speedups.len()
            ));
        }
        if let Some(g) = geomean(&edit_speedups) {
            s.push_str(&format!(
                "\nGeometric mean one-line-edit rebuild speedup over the {} agreeing packages probed (spec 031 FR85): {g:.3}x\n",
                edit_speedups.len()
            ));
        }
        let rss: Vec<f64> = self.packages.iter().filter_map(|p| p.rss_ratio()).collect();
        if let Some(g) = geomean(&instr_ratios) {
            s.push_str(&format!(
                "\nGeometric mean user-space instruction ratio over the {} agreeing packages with counts (reference / slean, above 1: slean does less work; load-independent, FR19): {g:.3}x\n",
                instr_ratios.len()
            ));
        }
        if let Some(g) = geomean(&rss) {
            s.push_str(&format!(
                "\nGeometric mean peak RSS ratio over the {} agreeing packages (slean / reference, below 1: slean uses less memory): {g:.3}x\n",
                rss.len()
            ));
        }
        // FR17: agreeing packages slower than the reference or heavier than RSS_OUTLIER times it.
        let outliers: Vec<(&PackageResult, Vec<String>)> = self
            .packages
            .iter()
            .map(|p| (p, p.outliers()))
            .filter(|(_, w)| !w.is_empty())
            .collect();
        if outliers.is_empty() {
            if !rss.is_empty() || !speedups.is_empty() {
                let of = match beside.is_empty() {
                    true => "every agreeing package",
                    false => "every agreeing package whose times are a measurement",
                };
                s.push_str(&format!("\nPerformance outliers: none ({of} is at least as fast as the reference and within {RSS_OUTLIER}x its peak RSS).\n"));
            }
        } else {
            s.push_str(&format!(
                "\n## Performance outliers ({} agreeing package(s) slower than the reference or above {RSS_OUTLIER}x its peak RSS)\n\n",
                outliers.len()
            ));
            for (p, why) in outliers {
                s.push_str(&format!("- **{}**: {}\n", p.label(), why.join("; ")));
            }
        }
        if self.packages.iter().any(|p| p.reference_cached) {
            s.push_str("\nSome reference results come from an earlier run's cache (timed then, not interleaved): run with --rounds 3 for timing claims.\n");
        }
        let problems: Vec<&PackageResult> = self
            .packages
            .iter()
            .filter(|p| !p.problems.is_empty() || !p.notes.is_empty())
            .collect();
        if !problems.is_empty() {
            s.push_str("\n## Differences, failures and notes\n");
            for p in problems {
                s.push_str(&format!("\n### {} ({})\n\n", p.label(), p.verdict.as_str()));
                for l in p.problems.iter().chain(&p.olean_diffs).chain(&p.notes) {
                    s.push_str(&format!("- {}\n", l.replace('\n', " ⏎ ")));
                }
            }
        }
        s.push_str(&self.ab_markdown());
        s
    }

    /// FR23: the A/B experiment's table: per package, slean's best plain build against its best
    /// build with the A/B environment (wall, CPU, user-space instructions), and the geometric
    /// means of the plain/A-B ratios (above 1: the A/B environment is faster).
    pub fn ab_markdown(&self) -> String {
        if self.ab_env.is_empty() {
            return String::new();
        }
        let mut s = format!(
            "\n## A/B experiment (spec 040 FR83): slean plain vs `{}`\n\nEach package's slean builds alternate plain, A/B, plain, A/B … from the same prepared tree; the last round both modes ran counts (run 1 fills each mode's own caches, so later rounds are equally warm on both sides; a best run per mode could pair one mode's cold run with the other's warm one), and every round's instruction ratio is listed. Ratios are plain ÷ A/B (above 1: the A/B environment is faster).\n\n| package | A/B Lean results | plain wall | A/B wall | wall ratio | plain CPU | A/B CPU | CPU ratio | plain Ginstr | A/B Ginstr | instr ratio | instr ratio by round | load1 plain / A/B |\n|---|---|---|---|---|---|---|---|---|---|---|---|---|\n",
            self.ab_env.join(" ")
        );
        let (mut walls, mut cpus, mut instrs) = (vec![], vec![], vec![]);
        let cpu = |r: &SideRun| r.usage.user_s + r.usage.sys_s;
        for p in &self.packages {
            // The same round of both modes: the last one both ran.
            let rounds = p.slean.len().min(p.slean_ab.len());
            if rounds == 0 {
                continue;
            }
            let (a, b) = (&p.slean[rounds - 1], &p.slean_ab[rounds - 1]);
            let ratio = |x: f64, y: f64| if y > 0.0 { x / y } else { 0.0 };
            let (w, c) = (ratio(a.usage.wall_s, b.usage.wall_s), ratio(cpu(a), cpu(b)));
            let instr_ratio =
                |a: &SideRun, b: &SideRun| match (a.usage.instructions, b.usage.instructions) {
                    (Some(x), Some(y)) if y > 0 => Some(x as f64 / y as f64),
                    _ => None,
                };
            let i = instr_ratio(a, b);
            let by_round = p
                .slean
                .iter()
                .zip(&p.slean_ab)
                .map(|(a, b)| {
                    instr_ratio(a, b)
                        .map(|r| format!("{r:.2}x"))
                        .unwrap_or_else(|| "-".into())
                })
                .collect::<Vec<_>>()
                .join(", ");
            if w > 0.0 {
                walls.push(w);
            }
            if c > 0.0 {
                cpus.push(c);
            }
            instrs.extend(i);
            let ginstr = |r: &SideRun| {
                r.usage
                    .instructions
                    .map(|n| format!("{:.0}", n as f64 / 1e9))
                    .unwrap_or_else(|| "-".into())
            };
            let load = |r: &SideRun| {
                r.usage
                    .load1
                    .map(|l| format!("{l:.0}"))
                    .unwrap_or_else(|| "-".into())
            };
            s.push_str(&format!(
                "| {} | {} | {} | {} | {w:.2}x | {} | {} | {c:.2}x | {} | {} | {} | {by_round} | {} / {} |\n",
                p.label(),
                p.ab_verdict.map(|v| v.as_str()).unwrap_or("-"),
                secs(a.usage.wall_s),
                secs(b.usage.wall_s),
                secs(cpu(a)),
                secs(cpu(b)),
                ginstr(a),
                ginstr(b),
                i.map(|r| format!("{r:.2}x")).unwrap_or_else(|| "-".into()),
                load(a),
                load(b),
            ));
        }
        let geo = |v: &[f64]| {
            if v.is_empty() {
                "-".to_string()
            } else {
                format!(
                    "{:.3}x",
                    (v.iter().map(|x| x.ln()).sum::<f64>() / v.len() as f64).exp()
                )
            }
        };
        s.push_str(&format!(
            "\nGeometric means over {} package(s): wall {}, CPU {}, user-space instructions {}.\n",
            walls.len(),
            geo(&walls),
            geo(&cpus),
            geo(&instrs)
        ));
        s
    }
}

/// The machine's description for reports: CPU model, logical CPUs and memory.
pub fn machine() -> String {
    let model = std::fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|t| {
            t.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split_once(':'))
                .map(|(_, m)| m.trim().to_string())
        })
        .unwrap_or_else(|| "unknown CPU".into());
    let mem_gb = slean_base::mem::total() >> 30;
    format!("{model}, {} logical CPUs, {mem_gb} GB", cpus())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::corpus::compare::NormalizedLog;
    use slean_oracle::machine::Others;
    use slean_oracle::process::{Exit, Usage};

    fn run(wall: f64, faults: u64) -> SideRun {
        SideRun {
            exit: Exit::Code(0),
            usage: Usage {
                wall_s: wall,
                user_s: 0.0,
                sys_s: 0.0,
                max_rss_kb: 1048576,
                major_faults: faults,
                instructions: None,
                cycles: None,
                load1: None,
                others: None,
                pss_anon_kb: None,
            },
            log: NormalizedLog::default(),
            seconds: Default::default(),
            outputs: Default::default(),
            packs: None,
            noop: None,
            probes: None,
            programs: vec![],
            tree: None,
            work_resolved: None,
            stdout: "o".into(),
            stderr: "e".into(),
            started_unix: 0,
        }
    }

    /// spec 040 FR104: a target, or the package, that takes more than twice stock Lean's time and two
    /// seconds at least is named, each side's best round against the other's.
    #[test]
    fn what_takes_twice_as_long_is_named() {
        let took = |wall: f64, of: &[(&str, f64)]| {
            let mut r = run(wall, 0);
            r.seconds = of.iter().map(|(n, s)| (n.to_string(), *s)).collect();
            r
        };
        let stock = [
            took(9.0, &[("A", 1.0), ("B", 0.5), ("C", 3.0), ("D", 1.2)]),
            took(8.0, &[("A", 2.0), ("B", 0.5), ("C", 3.0)]),
        ];
        let slean = [
            took(20.0, &[("A", 9.0), ("B", 1.9), ("C", 6.0), ("Mine", 99.0)]),
            took(17.0, &[("A", 2.5), ("B", 1.9), ("C", 6.5), ("D", 3.6)]),
        ];
        let mut p: PackageResult = serde_json::from_value(serde_json::json!({
            "name": "a/b", "rev": "0", "verdict": "lean-match",
        }))
        .unwrap();
        (p.reference, p.slean) = (stock.to_vec(), slean.to_vec());
        let want = [
            "D: 3.6s against stock Lean's 1.2s",
            "A: 2.5s against stock Lean's 1.0s",
            "the package: 17.0s against stock Lean's 8.0s",
        ];
        assert_eq!(p.too_slow(), want);
    }

    /// spec 004 FR7: a report says of each build beside which something else kept the machine busy, and says nothing where nothing did.
    #[test]
    fn a_build_beside_other_work_says_so() {
        let beside = |busy: Option<f64>| {
            let mut r = run(8.0, 0);
            r.usage.others = busy.map(|busy| Others { busy, of: 176 });
            r
        };
        let mut p: PackageResult = serde_json::from_value(serde_json::json!({
            "name": "a/b", "rev": "0", "verdict": "lean-match",
        }))
        .unwrap();
        (p.reference, p.slean) = (vec![beside(Some(0.3))], vec![beside(None)]);
        assert!(p.beside().is_empty(), "{:?}", p.beside());
        assert_eq!(p.speedup(), Some(1.0));
        // A second build, faster and beside other work: it's named, and the first one counts.
        let mut second = beside(Some(170.0));
        second.usage.wall_s = 2.0;
        p.slean.push(second.clone());
        let said = p.beside();
        assert_eq!(said.len(), 1);
        assert_eq!(p.speedup(), Some(1.0));
        // Where there's no other build, its time is still what `too_slow` goes by, and no speedup is made of it.
        p.slean = vec![second];
        assert_eq!(best(&p.slean).unwrap().usage.wall_s, 2.0);
        assert_eq!(p.speedup(), None);
        p.slean[0].usage.wall_s = 17.0;
        assert_eq!(
            p.too_slow(),
            ["the package: 17.0s against stock Lean's 8.0s"]
        );
        assert!(
            said[0].contains("slean's build 2: something else kept"),
            "{said:?}"
        );
    }

    /// spec 040 FR69: the fastest run without major faults counts, and a speedup is reported only
    /// for packages whose builds agree.
    #[test]
    fn speedups_come_from_the_best_clean_runs_of_agreeing_packages() {
        let mut p = PackageResult {
            name: "a/b".into(),
            key: String::new(),
            rev: "0".repeat(40),
            category: String::new(),
            targets: vec![],
            verdict: Verdict::Identical,
            modules: None,
            problems: vec![],
            prepared: None,
            reference: vec![run(10.0, 0), run(8.0, 5000), run(9.0, 3)],
            reference_cached: false,
            slean: vec![run(4.5, 0), run(6.0, 0)],
            olean_diffs: vec![],
            slean_ab: vec![],
            ab_verdict: None,
            notes: vec![],
        };
        assert_eq!(best(&p.reference).unwrap().usage.wall_s, 9.0);
        assert_eq!(p.speedup(), Some(2.0));
        p.verdict = Verdict::Differs;
        assert_eq!(p.speedup(), None);
        let all_faulty = [run(3.0, 500), run(2.0, 900)];
        assert_eq!(best(&all_faulty).unwrap().usage.wall_s, 2.0);
    }

    /// spec 040 FR77: an agreeing package slower than the reference or above 1.25x its peak RSS
    /// is an outlier, named in the report's summary; a differing package is never one.
    #[test]
    fn outliers_are_agreeing_packages_slower_or_heavier_than_the_reference() {
        let with_rss = |wall: f64, rss_gb: u64| {
            let mut r = run(wall, 0);
            r.usage.max_rss_kb = rss_gb * 1048576;
            r
        };
        let p = |name: &str, r: SideRun, s: SideRun, verdict: Verdict| PackageResult {
            name: name.into(),
            key: String::new(),
            rev: "0".repeat(40),
            category: String::new(),
            targets: vec![],
            verdict,
            modules: None,
            problems: vec![],
            prepared: None,
            reference: vec![r],
            reference_cached: false,
            slean: vec![s],
            olean_diffs: vec![],
            slean_ab: vec![],
            ab_verdict: None,
            notes: vec![],
        };
        let slow = p(
            "a/slow",
            with_rss(10.0, 4),
            with_rss(20.0, 4),
            Verdict::Identical,
        );
        let heavy = p(
            "a/heavy",
            with_rss(10.0, 4),
            with_rss(5.0, 8),
            Verdict::SameFailure,
        );
        let fine = p(
            "a/fine",
            with_rss(10.0, 4),
            with_rss(5.0, 5),
            Verdict::Identical,
        );
        let differs = p(
            "a/differs",
            with_rss(10.0, 4),
            with_rss(40.0, 40),
            Verdict::Differs,
        );
        assert_eq!(slow.outliers().len(), 1);
        assert!(slow.outliers()[0].starts_with("speedup 0.50x"));
        assert_eq!(heavy.rss_ratio(), Some(2.0));
        assert!(heavy.outliers()[0].starts_with("peak RSS 2.00x"));
        assert!(fine.outliers().is_empty());
        assert!(differs.outliers().is_empty());
        let report = |packages: Vec<PackageResult>| Report {
            tier: "t".into(),
            manifest: "m".into(),
            reference: "r".into(),
            slean: None,
            jobs: 1,
            rounds: 1,
            cpus: None,
            machine: "x".into(),
            started_utc: "u".into(),
            out_of_the_box: false,
            ab_env: vec![],
            packages,
        };
        let md = report(vec![slow, heavy, fine.clone(), differs]).markdown();
        assert!(md.contains("## Performance outliers (2 agreeing package(s)"));
        assert!(md.contains("- **a/slow**: speedup 0.50x"));
        assert!(md.contains("- **a/heavy**: peak RSS 2.00x (reference 4.00 GB, slean 8.00 GB)"));
        assert!(!md.contains("**a/fine**"));
        assert!(md.contains("Geometric mean peak RSS ratio over the 3 agreeing packages"));
        assert!(
            report(vec![fine])
                .markdown()
                .contains("Performance outliers: none")
        );
    }

    /// spec 040 FR79: counted instructions give each agreeing package its ref/slean instruction
    /// ratio and the report its geometric mean; uncounted or differing packages have none.
    #[test]
    fn instruction_ratios_come_from_counted_agreeing_runs() {
        let counted = |wall: f64, instr: Option<u64>| {
            let mut r = run(wall, 0);
            r.usage.instructions = instr;
            r
        };
        let p = |r: SideRun, s: SideRun, verdict: Verdict| PackageResult {
            name: "a/b".into(),
            key: String::new(),
            rev: "0".repeat(40),
            category: String::new(),
            targets: vec![],
            verdict,
            modules: None,
            problems: vec![],
            prepared: None,
            reference: vec![r],
            reference_cached: false,
            slean: vec![s],
            olean_diffs: vec![],
            slean_ab: vec![],
            ab_verdict: None,
            notes: vec![],
        };
        let lean_match = p(
            counted(10.0, Some(300_000_000_000)),
            counted(5.0, Some(100_000_000_000)),
            Verdict::LeanMatch,
        );
        assert_eq!(lean_match.instr_ratio(), Some(3.0));
        assert_eq!(lean_match.speedup(), Some(2.0));
        assert_eq!(
            p(
                counted(10.0, Some(3)),
                counted(5.0, None),
                Verdict::Identical
            )
            .instr_ratio(),
            None
        );
        assert_eq!(
            p(
                counted(10.0, Some(3)),
                counted(5.0, Some(1)),
                Verdict::LeanDiffers
            )
            .instr_ratio(),
            None
        );
        let md = Report {
            tier: "t".into(),
            manifest: "m".into(),
            reference: "r".into(),
            slean: None,
            jobs: 1,
            rounds: 1,
            cpus: None,
            machine: "x".into(),
            started_utc: "u".into(),
            out_of_the_box: true,
            ab_env: vec![],
            packages: vec![lean_match],
        }
        .markdown();
        assert!(md.contains("Out of the box (spec 040 FR78)"));
        assert!(md.contains("| 300.0 | 100.0 |"));
        assert!(md.contains("instruction ratio over the 1 agreeing packages with counts (reference / slean, above 1: slean does less work; load-independent, FR19): 3.000x"));
    }

    /// spec 040 FR70: the table and totals come from the runs; no hostname reaches the report.
    #[test]
    fn reports_are_computed_from_the_runs() {
        let p = |name: &str, r: f64, s: f64| PackageResult {
            name: name.into(),
            key: String::new(),
            rev: "0".repeat(40),
            category: "tactics".into(),
            targets: vec![],
            verdict: Verdict::Identical,
            modules: None,
            problems: vec![],
            prepared: None,
            reference: vec![run(r, 0)],
            reference_cached: false,
            slean: vec![run(s, 0)],
            olean_diffs: vec![],
            slean_ab: vec![],
            ab_verdict: None,
            notes: vec![],
        };
        let rep = Report {
            tier: "smoke".into(),
            manifest: "corpus/tier1.json".into(),
            reference: "Lean".into(),
            slean: Some("abc".into()),
            jobs: 12,
            rounds: 1,
            cpus: None,
            machine: machine(),
            started_utc: "2026-12-12T07:00:00Z".into(),
            out_of_the_box: false,
            ab_env: vec![],
            packages: vec![p("x/a", 10.0, 5.0), p("x/b", 10.0, 20.0)],
        };
        let md = rep.markdown();
        assert!(md.contains("| x/a | tactics | identical | 0 | 0 |"), "{md}");
        assert!(md.contains("2.00x") && md.contains("0.50x"), "{md}");
        assert!(md.contains("Geometric mean speedup over the 2 agreeing packages"));
        assert!(md.contains(": 1.000x"), "{md}");
        assert!(md.contains("Verdicts: 2 identical"));
        assert!(
            md.contains("| setup-file ref/slean | edit ref/slean |"),
            "{md}"
        );
        let host = std::fs::read_to_string("/proc/sys/kernel/hostname").unwrap_or_default();
        if !host.trim().is_empty() {
            assert!(!md.contains(host.trim()));
        }
        assert_eq!(geomean(&[]), None);
        assert_eq!(secs(125.0), "2m05s");
    }

    /// spec 040 FR122: the packages that lacked something are counted and named, and none otherwise.
    #[test]
    fn what_wasn_t_tested_is_named_in_the_summary() {
        let p = |name: &str, verdict| PackageResult {
            name: name.into(),
            key: String::new(),
            rev: "0".repeat(40),
            category: String::new(),
            targets: vec![],
            verdict,
            modules: None,
            problems: vec!["not tested, no `cargo` on this machine: e/lib.static".into()],
            prepared: None,
            reference: vec![run(1.0, 0)],
            reference_cached: false,
            slean: vec![run(1.0, 0)],
            olean_diffs: vec![],
            slean_ab: vec![],
            ab_verdict: None,
            notes: vec![],
        };
        let summary = |packages| {
            let rep = Report {
                tier: String::new(),
                manifest: String::new(),
                reference: String::new(),
                slean: None,
                jobs: 1,
                rounds: 1,
                cpus: None,
                machine: String::new(),
                started_utc: String::new(),
                out_of_the_box: true,
                ab_env: vec![],
                packages,
            };
            rep.markdown()
        };
        let md = summary(vec![
            p("x/whole", Verdict::LeanMatch),
            p("x/egg", Verdict::NotAllTested),
            p("x/smt", Verdict::NotAllTested),
        ]);
        assert!(
            md.contains("Verdicts: 1 lean-results-match, 2 not-all-tested"),
            "{md}"
        );
        assert!(md.contains("in the project: 2, x/egg, x/smt\n"), "{md}");
        assert!(!summary(vec![p("x/whole", Verdict::LeanMatch)]).contains("Not tested whole"));
    }

    /// spec 040 FR69: the report shows the cores each side kept busy (CPU ÷ wall) next to the
    /// wall times, and their averages over the agreeing packages, so a speedup earned by keeping
    /// more cores busy is not read as a per-core one (lean-us-law, Dec 15: 17.5x in wall with
    /// stock at 8.5 cores and slean at 92).
    #[test]
    fn cores_kept_busy_are_shown_next_to_wall_times() {
        let r = |wall: f64, cpu: f64| {
            let mut x = run(wall, 0);
            x.usage.user_s = cpu;
            x
        };
        let p = PackageResult {
            name: "x/law".into(),
            key: String::new(),
            rev: "0".repeat(40),
            category: String::new(),
            targets: vec![],
            verdict: Verdict::LeanMatch,
            modules: None,
            problems: vec![],
            prepared: None,
            reference: vec![r(3985.0, 33869.0)],
            reference_cached: false,
            slean: vec![r(228.0, 20921.0)],
            olean_diffs: vec![],
            slean_ab: vec![],
            ab_verdict: None,
            notes: vec![],
        };
        assert_eq!(parallelism(&run(10.0, 0)), None);
        let rep = Report {
            tier: "law".into(),
            manifest: "m.json".into(),
            reference: "Lean".into(),
            slean: Some("abc".into()),
            jobs: 8,
            rounds: 1,
            cpus: None,
            machine: machine(),
            started_utc: "2026-12-15T07:00:00Z".into(),
            out_of_the_box: true,
            ab_env: vec![],
            packages: vec![p],
        };
        let md = rep.markdown();
        assert!(md.contains("| 17.48x | 8.5 | 91.8 |"), "{md}");
        assert!(
            md.contains("reference 8.5, slean 91.8 on average (at most 91.8)"),
            "{md}"
        );
    }

    /// spec 040 FR83: the A/B table compares the same round of both modes (the last one both
    /// ran), never one mode's cold run 1 with the other's warm run 2, and lists every round's
    /// instruction ratio.
    #[test]
    fn ab_table_compares_runs_of_the_same_round() {
        let r = |wall: f64, ginstr: u64| {
            let mut x = run(wall, 0);
            x.usage.instructions = Some(ginstr * 1_000_000_000);
            x
        };
        let p = PackageResult {
            name: "x/a".into(),
            key: String::new(),
            rev: "0".repeat(40),
            category: String::new(),
            targets: vec![],
            verdict: Verdict::LeanMatch,
            modules: None,
            problems: vec![],
            prepared: None,
            reference: vec![r(100.0, 3000)],
            reference_cached: false,
            // TauCeti's Dec 15 shape: the A/B mode's cold run is its fastest by wall.
            slean: vec![r(65.0, 1711), r(50.0, 947)],
            olean_diffs: vec![],
            slean_ab: vec![r(49.0, 1781), r(56.0, 1115)],
            ab_verdict: Some(Verdict::LeanMatch),
            notes: vec![],
        };
        let rep = Report {
            tier: "smoke".into(),
            manifest: "m.json".into(),
            reference: "Lean".into(),
            slean: Some("abc".into()),
            jobs: 8,
            rounds: 1,
            cpus: None,
            machine: machine(),
            started_utc: "2026-12-15T07:00:00Z".into(),
            out_of_the_box: true,
            ab_env: vec!["SLEAN_TUNE=jit-threshold=2".into()],
            packages: vec![p],
        };
        let md = rep.ab_markdown();
        // Round 2 against round 2: 947 ÷ 1115 = 0.85, not 947 ÷ 1781 = 0.53.
        assert!(md.contains("| 947 | 1115 | 0.85x | 0.96x, 0.85x |"), "{md}");
        assert!(!md.contains("0.53x"), "{md}");
    }
}

#[cfg(test)]
mod noop_tests {
    use super::*;
    use crate::corpus::compare::NormalizedLog;
    use crate::corpus::prepare::NoopRun;
    use slean_oracle::process::{Exit, Usage};

    fn usage(wall: f64) -> Usage {
        Usage {
            wall_s: wall,
            user_s: 0.0,
            sys_s: 0.0,
            max_rss_kb: 0,
            major_faults: 0,
            instructions: None,
            cycles: None,
            load1: None,
            others: None,
            pss_anon_kb: None,
        }
    }

    fn run(noop: Option<f64>) -> SideRun {
        SideRun {
            exit: Exit::Code(0),
            usage: usage(10.0),
            log: NormalizedLog::default(),
            seconds: Default::default(),
            outputs: Default::default(),
            packs: None,
            noop: noop.map(|w| NoopRun {
                exit: Exit::Code(0),
                usage: usage(w),
                jobs: Some(3),
                changed: vec![],
            }),
            probes: noop.map(|w| LakeProbes {
                file: "A.lean".into(),
                setup_file: ProbeRun {
                    exit: Exit::Code(0),
                    usage: usage(w / 2.0),
                },
                edit: ProbeRun {
                    exit: Exit::Code(0),
                    usage: usage(w * 2.0),
                },
            }),
            programs: vec![],
            tree: None,
            work_resolved: None,
            stdout: "o".into(),
            stderr: "e".into(),
            started_unix: 0,
        }
    }

    /// spec 040 FR71: the no-op rebuild's speedup comes from the fastest no-op of each side, for
    /// agreeing packages only.
    #[test]
    fn noop_rebuilds_are_timed_for_agreeing_packages() {
        let mut p = PackageResult {
            name: "a/b".into(),
            key: "k".into(),
            rev: "0".repeat(40),
            category: String::new(),
            targets: vec![],
            verdict: Verdict::Identical,
            modules: None,
            problems: vec![],
            prepared: None,
            reference: vec![run(Some(4.0)), run(Some(3.0))],
            reference_cached: false,
            slean: vec![run(Some(1.5)), run(None)],
            olean_diffs: vec![],
            slean_ab: vec![],
            ab_verdict: None,
            notes: vec![],
        };
        assert_eq!(p.noop_speedup(), Some(2.0));
        // spec 031 FR85: the probes' speedups the same way.
        assert_eq!(p.probe_speedup(|p| &p.setup_file), Some(2.0));
        assert_eq!(p.probe_speedup(|p| &p.edit), Some(2.0));
        p.verdict = Verdict::Differs;
        assert_eq!(p.noop_speedup(), None);
        assert_eq!(p.probe_speedup(|p| &p.edit), None);
    }
}
