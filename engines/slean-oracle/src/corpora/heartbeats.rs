//! Per-command heartbeat parity: exact per-command heartbeats are the default-mode
//! compatibility contract (they decide every `maxHeartbeats` error). On a fixed sample (every
//! 20th file of Lean's tests/elab plus four kernel-heavy ones, lean-bench's core programs, the
//! Rust ports' own test files in `corpora/ports`, and the runtime track's probe; with `--full`
//! every file of tests/elab, spec 040 FR115), each side
//! runs `data/heartbeat-driver.lean` with `lean --run` (slean as `lean`): it
//! elaborates the file command by command (`Lean.Elab.Frontend.processCommand`, `Elab.async`
//! off) and prints `<line> <command kind> <heartbeats>` per command, then the command's
//! messages. The probe (`data/heartbeat-probe.lean`) runs as a plain file: each of its `#hb t`
//! commands logs `heartbeats: <n>`.
//!
//! Some commands' heartbeats vary from run to run in the release itself (Lean charges some
//! task work to the main thread depending on timing, even with `Elab.async` off), so each side
//! runs every file [`RUNS`] times. On a command whose heartbeats are the same in every
//! reference run, slean charging more in any run is reported as an overcharge; charging less is
//! reported too, per file and in the aggregate. The corpus never fails: heartbeat parity is
//! deferred until after the port (spec 040 FR8; spec 001 FR5, DEC-6). A command
//! that varies in the reference is reported, not failed, when the ranges the two sides were
//! seen in neither overlap nor lie within the larger spread of each other.
//! Messages are compared when the reference's runs agree on them. Both sides run
//! with `LEAN_BACKTRACE=0`, since a panic's backtrace (the native stack) differs between
//! implementations by construction, and with the same environment variables (slean's extra
//! ones too), since code that reads the whole environment charges heartbeats per variable.

use super::{Corpus, Options, Prepared};
use crate::corpus::{Ctx, Item, ItemResult, Mode, Status, Task};
use crate::fetch;
use crate::hash::KeyBuilder;
use crate::process::{self, Exit, Spec, Usage};
use crate::toolchain;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub struct Heartbeats;

const DRIVER: &str = include_str!("../../data/heartbeat-driver.lean");
const PROBE: &str = include_str!("../../data/heartbeat-probe.lean");

/// Runs of each file on each side.
pub const RUNS: usize = 5;

/// Files of tests/elab that wait for a proof that is elaborated beside them. The driver elaborates with `Elab.async` off,
/// so that stock Lean and slean wait there for ever.
const WAITS_FOR_A_PROOF_BESIDE: &[&str] = &["asyncThmExportedInfo.lean"];

/// Kernel-heavy tests of tests/elab added to the sample.
const KERNEL_FILES: &[&str] = &[
    "decideTacticKernel.lean",
    "kernel_maxheartbeats.lean",
    "kernelMaxRecDepth.lean",
    "finFoldKernelReduce.lean",
];

/// One file and the `lean` arguments that elaborate it.
#[derive(Clone, Debug)]
pub struct HeartbeatsTask {
    pub dir: PathBuf,
    pub args: Vec<String>,
    pub inputs: Vec<PathBuf>,
    pub timeout: Duration,
    /// spec 040 FR115: a file that only `--full` takes, which runs once on each side unless that names a command.
    pub beyond_the_sample: bool,
}

/// One run's output.
#[derive(Serialize, Deserialize, Clone, Debug)]
struct Run {
    exit: Exit,
    output: String,
    usage: Usage,
    declined: Option<String>,
}

fn run(
    ctx: &Ctx,
    item: &Item,
    t: &HeartbeatsTask,
    slean_side: bool,
    n: usize,
) -> Result<Run, String> {
    let (bin, side_id) = crate::corpus::cmd_side(ctx, slean_side)?;
    // slean's extra environment goes to both sides: code that reads the whole environment
    // (`IO.getEnv` maps, e.g. tests/elab/async_systems_info.lean) charges heartbeats for every
    // variable, so both sides must have the same ones (the release ignores SLEAN_*).
    let extra: Vec<(String, String)> = ctx
        .slean
        .as_ref()
        .map(|s| s.env.clone())
        .unwrap_or_default();
    let mut k = KeyBuilder::new("heartbeats");
    k.u64(1).hash(side_id).str(&item.id).u64(n as u64);
    for a in &t.args {
        k.str(a);
    }
    for (key, v) in &extra {
        k.str(key).str(v);
    }
    for i in &t.inputs {
        k.str(&i.to_string_lossy()).hash(ctx.file_hash(i)?);
    }
    let key = k.finish().hex();
    let ns = if slean_side {
        "slean-heartbeats"
    } else {
        "reference-heartbeats"
    };
    if let Some(r) = ctx.cache.get::<Run>(ns, &key) {
        return Ok(r);
    }
    let mut path = std::ffi::OsString::from(&bin);
    if let Some(p) = std::env::var_os("PATH") {
        path.push(":");
        path.push(p);
    }
    let mut spec = toolchain::clean_env(Spec::new(bin.join("lean"), &t.dir))
        .args(&t.args)
        .env("PATH", path)
        .env("LEAN_BACKTRACE", "0")
        .timeout(t.timeout);
    for (key, v) in &extra {
        spec = spec.env(key, v);
    }
    let log = ctx.log(ns, &format!("{}-{n}", item.id));
    std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
    let o = process::run(&spec, &log)?;
    let output = String::from_utf8_lossy(&std::fs::read(&log).unwrap_or_default()).to_string();
    let r = Run {
        exit: o.exit,
        declined: if slean_side {
            crate::slean::decline_reason(o.exit.code(), &output, true)
        } else {
            None
        },
        output,
        usage: o.usage,
    };
    if o.may_be_kept() {
        ctx.cache.put(ns, &key, &r)?;
    }
    Ok(r)
}

/// A command of an output: its line, kind, heartbeats and the messages after it.
#[derive(Clone, Debug, PartialEq)]
struct Command {
    line: String,
    kind: String,
    heartbeats: i64,
    messages: String,
}

/// The commands of a driver's (`<line> <kind> <n>`) or the probe's (`heartbeats: <n>`) output;
/// what comes before the first command is its header's messages.
fn parse(output: &str) -> (String, Vec<Command>) {
    let (mut header, mut cmds) = (String::new(), Vec::<Command>::new());
    for l in output.lines() {
        let words: Vec<&str> = l.split(' ').collect();
        let cmd = if let Some(n) = l.strip_prefix("heartbeats: ").and_then(|n| n.parse().ok()) {
            Some(((cmds.len() + 1).to_string(), "#hb".to_string(), n))
        } else if words.len() == 3 && words[0].parse::<u64>().is_ok() {
            words[2]
                .parse()
                .ok()
                .map(|n| (words[0].to_string(), words[1].to_string(), n))
        } else {
            None
        };
        match (cmd, cmds.last_mut()) {
            (Some((line, kind, heartbeats)), _) => cmds.push(Command {
                line,
                kind,
                heartbeats,
                messages: String::new(),
            }),
            (None, Some(c)) => {
                c.messages.push_str(l);
                c.messages.push('\n');
            }
            (None, None) => {
                header.push_str(l);
                header.push('\n');
            }
        }
    }
    (header, cmds)
}

/// Distinct values with their counts: `16832 ×5`, `100, 104 ×2`.
fn tally(values: &[i64]) -> String {
    let mut v = values.to_vec();
    v.sort();
    let mut out: Vec<String> = vec![];
    let mut i = 0;
    while i < v.len() {
        let n = v[i..].iter().take_while(|x| **x == v[i]).count();
        out.push(if n > 1 {
            format!("{} ×{n}", v[i])
        } else {
            v[i].to_string()
        });
        i += n;
    }
    out.join(", ")
}

/// The comparison of slean's runs with the reference's.
#[derive(Debug, Default)]
struct Comparison {
    /// What fails the item: slean charging more than the reference on a command stable over
    /// the reference's runs, commands or messages that differ (spec 040 FR8).
    problems: Vec<String>,
    /// Commands that vary in the reference and whose slean range lies apart from it: reported.
    notes: Vec<String>,
    /// Commands stable in the reference that slean charged less (allowed, reported): how many,
    /// the largest and the summed shortfall.
    under: usize,
    under_max: i64,
    under_total: i64,
    /// Commands whose heartbeats vary from run to run on either side, and the largest spread.
    varying: usize,
    spread: i64,
}

fn compare(reference: &[Run], slean: &[Run]) -> Comparison {
    let refs: Vec<(String, Vec<Command>)> = reference.iter().map(|r| parse(&r.output)).collect();
    let sls: Vec<(String, Vec<Command>)> = slean.iter().map(|r| parse(&r.output)).collect();
    let mut problems = vec![];
    let mut notes = vec![];
    let (mut under, mut under_max, mut under_total) = (0usize, 0i64, 0i64);
    let base = &refs[0].1;
    let mut varying = 0;
    let mut spread = 0;
    for (i, c) in base.iter().enumerate() {
        let column: Vec<&Command> = refs.iter().filter_map(|r| r.1.get(i)).collect();
        let (lo, hi) = column.iter().fold((i64::MAX, i64::MIN), |(lo, hi), x| {
            (lo.min(x.heartbeats), hi.max(x.heartbeats))
        });
        let mut values = vec![];
        let mut message_diff = None;
        let mut message_runs = 0;
        for (j, s) in sls.iter().enumerate() {
            let Some(sc) = s.1.get(i) else {
                problems.push(format!(
                    "slean run {} stops after {} commands; the reference has line {} `{}` next",
                    j + 1,
                    s.1.len(),
                    c.line,
                    c.kind
                ));
                return Comparison {
                    problems,
                    notes,
                    varying,
                    spread,
                    ..Default::default()
                };
            };
            if (&sc.line, &sc.kind) != (&c.line, &c.kind) {
                problems.push(format!(
                    "slean run {} elaborates line {} `{}` where the reference has line {} `{}`",
                    j + 1,
                    sc.line,
                    sc.kind,
                    c.line,
                    c.kind
                ));
                return Comparison {
                    problems,
                    notes,
                    varying,
                    spread,
                    ..Default::default()
                };
            }
            if !column
                .iter()
                .any(|x| crate::normalize::same_messages(&x.messages, &sc.messages))
            {
                message_runs += 1;
                message_diff.get_or_insert_with(|| {
                    crate::normalize::line_diff(&c.messages, &sc.messages, 12)
                });
            }
            values.push(sc.heartbeats);
        }
        // The rule (spec 040 FR8, spec 001 FR5): on a command whose heartbeats are the same in
        // every reference run, slean charging more in any run is an overcharge (reported:
        // the corpus is report-only); charging less is reported. A command that varies in the reference (task
        // work charged to the main thread depending on timing) is only reported when slean's
        // range neither overlaps the reference's nor lies within the larger of the two spreads.
        let (slo, shi) = values
            .iter()
            .fold((i64::MAX, i64::MIN), |(a, b), x| (a.min(*x), b.max(*x)));
        let ref_values: Vec<i64> = column.iter().map(|x| x.heartbeats).collect();
        let stable = column.len() > 1 && hi == lo;
        let gap = (lo - shi).max(slo - hi).max(0);
        // Stable in the reference: slean may charge less, never more (spec 040 FR8, spec 001
        // FR5); varying: compared with the observed range and reported. (One run of the reference, of a file beyond the
        // sample, says nothing of what is stable: spec 040 FR115 goes by the counts alone.)
        let (agree, over) = if column.len() < 2 {
            (true, false)
        } else if stable {
            (shi <= lo, shi > lo)
        } else {
            (gap <= (hi - lo).max(shi - slo), false)
        };
        if stable && slo < lo {
            under += 1;
            under_max = under_max.max(lo - slo);
            under_total += lo - slo;
        }
        if !agree {
            let reference = if stable {
                format!("reference {lo} in all {} runs", column.len())
            } else {
                format!(
                    "varies in the reference over {} runs: {}",
                    column.len(),
                    tally(&ref_values)
                )
            };
            let delta = if stable {
                format!(" (+{} at most)", shi - lo)
            } else {
                String::new()
            };
            let line = format!(
                "line {} `{}`: {reference}; slean {}{delta}",
                c.line,
                c.kind,
                tally(&values)
            );
            if over {
                problems.push(line);
            } else {
                notes.push(line);
            }
        }
        if hi > lo || shi > slo {
            varying += 1;
            spread = spread.max(hi - lo).max(shi - slo);
        }
        // Messages: when the reference's runs print the same, some slean run must print it too;
        // messages that differ between reference runs (random bytes, timings) are not compared.
        let reference_agrees = column
            .iter()
            .all(|x| crate::normalize::same_messages(&x.messages, &c.messages));
        if reference_agrees
            && message_runs == sls.len()
            && let Some(d) = message_diff
        {
            problems.push(format!(
                "line {} `{}`: messages differ in all {} slean runs (- reference, + slean):\n{d}",
                c.line,
                c.kind,
                sls.len()
            ));
        }
    }
    for (j, s) in sls.iter().enumerate() {
        if s.1.len() > base.len() {
            problems.push(format!(
                "slean run {} elaborates {} commands, the reference {}",
                j + 1,
                s.1.len(),
                base.len()
            ));
        }
    }
    Comparison {
        problems,
        notes,
        varying,
        spread,
        under,
        under_max,
        under_total,
    }
}

/// Runs the file [`RUNS`] times on each side and compares; one beyond the sample once, if that names no command
/// ([`runs_again`]).
pub fn check(ctx: &Ctx, item: &Item, t: &HeartbeatsTask) -> Result<ItemResult, String> {
    let mut runs = RUNS;
    if t.beyond_the_sample {
        let first = run(ctx, item, t, false, 0)?;
        let names = |s: &Run| !s.exit.limit() && s.declined.is_none() && runs_again(&first, s);
        let again =
            !first.exit.limit() && ctx.slean.is_some() && names(&run(ctx, item, t, true, 0)?);
        runs = if again { RUNS } else { 1 };
    }
    let mut reference = vec![];
    for n in 0..runs {
        reference.push(run(ctx, item, t, false, n)?);
    }
    let exits: Vec<Exit> = reference.iter().map(|r| r.exit).collect();
    let mut res = ItemResult {
        reference_ok: Some(exits.iter().all(|e| *e == exits[0]) && !exits[0].limit()),
        reference_usage: Some(reference[0].usage),
        ..ItemResult::new(&item.id, Mode::Elab)
    };
    let (_, rcmds) = parse(&reference[0].output);
    if rcmds.is_empty() {
        res.reference_ok = Some(false);
        res.reference_detail = format!(
            "the reference printed no command ({}): {}",
            exits[0],
            crate::slean::truncate(reference[0].output.trim(), 600)
        );
    } else if res.reference_ok != Some(true) {
        res.reference_detail = format!("the reference's runs end differently: {exits:?}");
    }
    let Some(_) = &ctx.slean else {
        return Ok(res);
    };
    let mut slean = vec![];
    for n in 0..runs {
        let s = run(ctx, item, t, true, n)?;
        if let Some(reason) = &s.declined {
            res.status = Status::Declined;
            res.decline_reason = Some(reason.clone());
            res.slean_usage = Some(s.usage);
            return Ok(res);
        }
        if s.exit.limit() {
            res.status = Status::Timeout;
            return Ok(res);
        }
        slean.push(s);
    }
    res.slean_usage = Some(slean[0].usage);
    let Comparison {
        mut problems,
        notes,
        varying,
        spread,
        under,
        under_max,
        under_total,
    } = compare(&reference, &slean);
    if slean.iter().any(|s| s.exit != exits[0]) {
        problems.insert(
            0,
            format!(
                "slean ends with {:?}, the reference with {}",
                slean.iter().map(|s| s.exit).collect::<Vec<_>>(),
                exits[0]
            ),
        );
    }
    let variation = if runs == 1 {
        "one run on each side, which has no command that charges over 1.2 times Lean's".to_string()
    } else if varying > 0 {
        format!(
            "{varying} of {} commands vary from run to run over {runs} runs per side (by up to {spread})",
            rcmds.len()
        )
    } else {
        format!(
            "all {} commands are stable in the reference over {runs} runs",
            rcmds.len()
        )
    };
    // spec 040 FR8: report-only until heartbeat parity is taken up after the port (spec 001
    // FR5, DEC-6): overcharges on reference-stable commands, other differences, undercharges,
    // the ratios and the exact share are reported. spec 040 FR90: a command charging more than
    // twice Lean's heartbeats fails the file.
    let ratios = Ratios::of(&reference, &slean);
    let over = over_twice(&reference, &slean);
    let more = over_a_fifth(&reference, &slean);
    res.status = if over.is_empty() {
        Status::Pass
    } else {
        Status::Fail
    };
    let n = problems.len();
    problems.truncate(4);
    let mut lines = vec![ratios.line(), variation];
    if !over.is_empty() {
        lines.insert(
            0,
            format!(
                "{} command(s) charge more than twice Lean's heartbeats (spec 040 FR90): {}",
                over.len(),
                over.iter().take(4).cloned().collect::<Vec<_>>().join("; ")
            ),
        );
    }
    if n > 0 {
        lines.push(format!(
            "{n} difference(s) reported (heartbeat parity is deferred until after the port):"
        ));
    }
    lines.extend(problems);
    if n > 4 {
        lines.push(format!("… {} more", n - 4));
    }
    // spec 040 FR115: the commands of some size that charge more than 1.2 times Lean's, which
    // the aggregate lists with the file's name (reported, not failing).
    if !more.is_empty() {
        lines.push(format!("{MORE_PREFIX}{}", more.join("; ")));
    }
    // Charging less than Lean on a stable command is allowed, and reported (the aggregate sums
    // this line).
    if runs > 1 {
        lines.push(format!(
            "{UNDER_PREFIX}{under} (by up to {under_max}, {under_total} in total)"
        ));
    }
    if !notes.is_empty() {
        lines.push(format!(
            "{} command(s) varying in the reference with slean's range apart from it (reported, not failing): {}",
            notes.len(),
            notes.iter().take(2).cloned().collect::<Vec<_>>().join("; ")
        ));
    }
    res.detail = lines.join("\n");
    Ok(res)
}

/// spec 040 FR90: the heartbeats of Lean's from which slean's have to stay under twice as many: for a command that takes fewer it's
/// twice this, a ten-thousandth of what `maxHeartbeats` lets a command take. (The first `open` of a file takes 1,700 to 5,750 in Lean and up
/// to 14,048 in slean on Lean 4.33.1 and 4.34.1, with either Lean's 200 million as far away; the search that this rule was made for took
/// 97 times Lean's.)
pub const OVER_TWICE_FLOOR: i64 = 10_000;

/// spec 040 FR90: the commands of one file where slean's median heartbeats over its runs pass
/// twice Lean's median (and [`OVER_TWICE_FLOOR`]'s double), each `line L `kind`: slean S, Lean R
/// (×X)` (vjeux, Dec 20 16:45 PT, relayed by the coordinator: a 97× repeated instance search on
/// a tiny file would have hit 200000 on a user's larger one).
fn over_twice(reference: &[Run], slean: &[Run]) -> Vec<String> {
    let over = medians(reference, slean).into_iter();
    over.filter(|(_, r, s)| *s > 2 * (*r).max(OVER_TWICE_FLOOR))
        .map(|(c, r, s)| {
            format!(
                "line {} `{}`: slean {s}, Lean {r} (×{:.1})",
                c.line,
                c.kind,
                s as f64 / r.max(1) as f64
            )
        })
        .collect()
}

/// The commands that slean's runs have where Lean's first run has them, each with the medians of its heartbeats over
/// Lean's runs and over slean's.
fn medians(reference: &[Run], slean: &[Run]) -> Vec<(Command, i64, i64)> {
    let median = |mut v: Vec<i64>| {
        v.sort();
        v[v.len() / 2]
    };
    let commands =
        |runs: &[Run]| -> Vec<Vec<Command>> { runs.iter().map(|r| parse(&r.output).1).collect() };
    let (refs, sls) = (commands(reference), commands(slean));
    let mut out = vec![];
    for (i, c) in refs[0].iter().enumerate() {
        let r = refs.iter().filter_map(|x| x.get(i));
        let s = sls
            .iter()
            .filter_map(|x| x.get(i))
            .filter(|x| (&x.line, &x.kind) == (&c.line, &c.kind));
        let s: Vec<i64> = s.map(|x| x.heartbeats).collect();
        if !s.is_empty() {
            let r = median(r.map(|x| x.heartbeats).collect());
            out.push((c.clone(), r, median(s)));
        }
    }
    out
}

/// spec 040 FR115: the heartbeats of slean's median from which a command counts as one of some size: a thousand of
/// `maxHeartbeats`' units, which count thousands (half a percent of the default limit).
pub const OVER_A_FIFTH_FLOOR: i64 = 1_000_000;

/// spec 040 FR115: what an item's detail line of the commands charging over 1.2 times Lean's starts with.
const MORE_PREFIX: &str =
    "commands of a million heartbeats or more that charge over 1.2 times Lean's: ";

/// spec 040 FR115: the commands of one file whose median heartbeats over slean's runs are at least [`OVER_A_FIFTH_FLOOR`]
/// and more than 1.2 times the median over Lean's, each `line L `kind`: slean S, Lean R (×X)` (the coordinator, Dec 24
/// 2026: two of the 925 commands of that size in tests/elab did, one of them refusing under `maxHeartbeats` 4600 to 7000
/// a proof that stock Lean accepts).
fn over_a_fifth(reference: &[Run], slean: &[Run]) -> Vec<String> {
    let over = medians(reference, slean).into_iter();
    // (`s > 1.2 r`, in integers)
    over.filter(|(_, r, s)| *s >= OVER_A_FIFTH_FLOOR && 5 * s > 6 * r)
        .map(|(c, r, s)| {
            format!(
                "line {} `{}`: slean {s}, Lean {r} (×{:.2})",
                c.line,
                c.kind,
                s as f64 / r.max(1) as f64
            )
        })
        .collect()
}

/// spec 040 FR115: whether a file that ran once on each side has a command to name, so that it runs as often as the
/// sample's files, whose medians a run beside others' work doesn't move.
fn runs_again(reference: &Run, slean: &Run) -> bool {
    let (r, s) = (std::slice::from_ref(reference), std::slice::from_ref(slean));
    !over_twice(r, s).is_empty() || !over_a_fifth(r, s).is_empty()
}

/// spec 040 FR115: the commands of every item that charge over 1.2 times Lean's (from the items' detail lines), each
/// `×X file: line L `kind`: slean S, Lean R`, the largest quotient first.
fn more_than_a_fifth(results: &[ItemResult]) -> Vec<String> {
    let mut all: Vec<(f64, String)> = vec![];
    for r in results {
        let Some(rest) = r.detail.lines().find_map(|l| l.strip_prefix(MORE_PREFIX)) else {
            continue;
        };
        for entry in rest.split("; ") {
            let Some((what, ratio)) = entry.rsplit_once(" (×") else {
                continue;
            };
            let Ok(x) = ratio.trim_end_matches(')').parse::<f64>() else {
                continue;
            };
            all.push((x, format!("×{x:.2} {}: {what}", r.id)));
        }
    }
    all.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    all.into_iter().map(|(_, l)| l).collect()
}

/// Per-command heartbeat ratios of slean to Lean in one file (medians over each side's runs).
#[derive(Default, Debug, PartialEq)]
pub struct Ratios {
    pub commands: usize,
    pub exact: usize,
    pub within_1: usize,
    pub within_5: usize,
    pub lean_total: i64,
    pub slean_total: i64,
    /// The command farthest from Lean: (relative deviation, line, kind).
    pub worst: Option<(f64, String, String)>,
}

impl Ratios {
    fn of(reference: &[Run], slean: &[Run]) -> Ratios {
        let mut out = Ratios::default();
        for (c, r, s) in medians(reference, slean) {
            out.commands += 1;
            out.lean_total += r;
            out.slean_total += s;
            let dev = if r == 0 {
                if s == 0 { 0.0 } else { 1.0 }
            } else {
                (s - r) as f64 / r as f64
            };
            if s == r {
                out.exact += 1;
            }
            if dev.abs() <= 0.01 {
                out.within_1 += 1;
            }
            if dev.abs() <= 0.05 {
                out.within_5 += 1;
            }
            if out.worst.as_ref().is_none_or(|w| dev.abs() > w.0.abs()) {
                out.worst = Some((dev, c.line.clone(), c.kind.clone()));
            }
        }
        out
    }

    /// `heartbeats against Lean: N commands, E exact, A within ±1%, B within ±5%, total ×R;
    /// largest deviation +D% (line L `kind`)`: the first line of each item's detail, which
    /// [`aggregate`] reads back.
    fn line(&self) -> String {
        let total = if self.lean_total > 0 {
            self.slean_total as f64 / self.lean_total as f64
        } else {
            1.0
        };
        let worst = match &self.worst {
            Some((d, line, kind)) if *d != 0.0 => {
                format!(
                    "; largest deviation {:+.1}% (line {line} `{kind}`)",
                    d * 100.0
                )
            }
            _ => String::new(),
        };
        format!(
            "heartbeats against Lean: {} commands, {} exact, {} within ±1%, {} within ±5%, total ×{total:.4} ({} vs {}){worst}",
            self.commands,
            self.exact,
            self.within_1,
            self.within_5,
            self.slean_total,
            self.lean_total
        )
    }

    fn parse_line(line: &str) -> Option<Ratios> {
        let rest = line.strip_prefix("heartbeats against Lean: ")?;
        let num = |s: &str| s.trim().split(' ').next()?.parse::<i64>().ok();
        let parts: Vec<&str> = rest.split(", ").collect();
        let totals = rest.split('(').nth(1)?.split(')').next()?;
        let (s, l) = totals.split_once(" vs ")?;
        Some(Ratios {
            commands: num(parts.first()?)? as usize,
            exact: num(parts.get(1)?)? as usize,
            within_1: num(parts.get(2)?)? as usize,
            within_5: num(parts.get(3)?)? as usize,
            slean_total: s.trim().parse().ok()?,
            lean_total: l.trim().parse().ok()?,
            worst: None,
        })
    }
}

/// The ratios over every item of a heartbeats report, one line.
/// The start of an item detail's line about undercharged stable commands.
const UNDER_PREFIX: &str = "stable commands slean charges less (allowed): ";

/// `(count, largest, total)` from an item detail's undercharge line.
fn parse_under(detail: &str) -> Option<(usize, i64, i64)> {
    let rest = detail.lines().find_map(|l| l.strip_prefix(UNDER_PREFIX))?;
    let (n, rest) = rest.split_once(" (by up to ")?;
    let (max, rest) = rest.split_once(", ")?;
    let total = rest.strip_suffix(" in total)")?;
    Some((n.parse().ok()?, max.parse().ok()?, total.parse().ok()?))
}

pub fn aggregate(results: &[ItemResult]) -> String {
    let mut t = Ratios::default();
    let mut items = 0;
    let (mut under, mut under_files, mut under_max, mut under_total) = (0usize, 0usize, 0i64, 0i64);
    for r in results {
        if let Some(x) = r.detail.lines().next().and_then(Ratios::parse_line) {
            items += 1;
            t.commands += x.commands;
            t.exact += x.exact;
            t.within_1 += x.within_1;
            t.within_5 += x.within_5;
            t.lean_total += x.lean_total;
            t.slean_total += x.slean_total;
        }
        if let Some((n, m, s)) = parse_under(&r.detail) {
            under += n;
            under_files += (n > 0) as usize;
            under_max = under_max.max(m);
            under_total += s;
        }
    }
    let pct = |k: usize| {
        if t.commands == 0 {
            0.0
        } else {
            100.0 * k as f64 / t.commands as f64
        }
    };
    let more = more_than_a_fifth(results);
    let more = if more.is_empty() {
        format!(
            "\nno command of {OVER_A_FIFTH_FLOOR} heartbeats or more charges over 1.2 times Lean's (spec 040 FR115)"
        )
    } else {
        format!(
            "\n{} command(s) of {OVER_A_FIFTH_FLOOR} heartbeats or more charge over 1.2 times Lean's (spec 040 FR115):\n  {}",
            more.len(),
            more.join("\n  ")
        )
    };
    format!(
        "heartbeats against Lean over {items} files: {} commands; exact {} ({:.1}%), within ±1% {} ({:.1}%), within ±5% {} ({:.1}%); total slean/Lean ×{:.4}; stable commands charged less (allowed): {under} in {under_files} files, by up to {under_max}, {under_total} in total{more}",
        t.commands,
        t.exact,
        pct(t.exact),
        t.within_1,
        pct(t.within_1),
        t.within_5,
        pct(t.within_5),
        if t.lean_total > 0 {
            t.slean_total as f64 / t.lean_total as f64
        } else {
            1.0
        }
    )
}

fn item(
    id: String,
    dir: &Path,
    args: Vec<String>,
    inputs: Vec<PathBuf>,
    beyond_the_sample: bool,
) -> Item {
    Item {
        id,
        task: Task::Heartbeats(HeartbeatsTask {
            dir: dir.to_path_buf(),
            args,
            inputs,
            timeout: Duration::from_secs(1200),
            beyond_the_sample,
        }),
        cost: 10.0,
        serial: false,
    }
}

impl Corpus for Heartbeats {
    fn name(&self) -> &'static str {
        "heartbeats"
    }

    fn description(&self) -> &'static str {
        "per-command heartbeat parity on a fixed sample (tests/elab, lean-bench, the runtime probe)"
    }

    fn prepare(&self, ctx: &Ctx, opts: &Options) -> Result<Prepared, String> {
        // Main-thread heartbeats depend on task timing: refuse a busy machine (other jobs
        // shift which tasks the main thread picks up while it waits).
        let ncpu = crate::machine::cpus();
        let load = crate::machine::refuse_if_busy(
            "per-command heartbeats depend on task timing,",
            "so this run would not be valid",
            opts.busy_ok,
        )?;
        let limit = crate::machine::busy_limit(ncpu);
        let lean4 = ctx.work.join("src").join("lean4");
        fetch::git_checkout(
            super::lean_tests::URL,
            super::lean_tests::REV,
            &lean4,
            &ctx.logs,
        )?;
        let lb = ctx.work.join("src").join("lean-bench");
        fetch::git_checkout(
            super::lean_bench::URL,
            super::lean_bench::REV,
            &lb,
            &ctx.logs,
        )?;
        let dir = ctx.work.join("heartbeats");
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let driver = dir.join("heartbeat-driver.lean");
        crate::cache::write_atomic(&driver, DRIVER.as_bytes())?;
        let probe = dir.join("heartbeat-probe.lean");
        crate::cache::write_atomic(&probe, PROBE.as_bytes())?;
        let mut items = vec![item(
            "probe".into(),
            &dir,
            vec!["heartbeat-probe.lean".into()],
            vec![probe.clone()],
            false,
        )];
        // The sample: every 20th file of tests/elab (run in its directory: some read files next
        // to them), every one with `--full` (spec 040 FR115), and lean-bench's core programs.
        // Each with its name and whether it's beyond the sample.
        let mut files: Vec<(String, PathBuf, bool)> = vec![];
        let mut elab: Vec<PathBuf> = std::fs::read_dir(lean4.join("tests").join("elab"))
            .map_err(|e| e.to_string())?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "lean"))
            .collect();
        elab.sort();
        for (k, p) in elab.iter().enumerate() {
            let name = p.file_name().unwrap().to_string_lossy().to_string();
            let sampled = k % 20 == 0 || KERNEL_FILES.contains(&name.as_str());
            let waits = WAITS_FOR_A_PROOF_BESIDE.contains(&name.as_str());
            if (sampled || opts.full) && !waits {
                files.push((format!("tests/elab/{name}"), p.clone(), !sampled));
            }
        }
        // Kernel-heavy tests (the kernel track's choice), unless the sample has them already.
        for name in KERNEL_FILES {
            let id = format!("tests/elab/{name}");
            if !files.iter().any(|(i, ..)| *i == id) {
                files.push((id, lean4.join("tests").join("elab").join(name), false));
            }
        }
        let mut core: Vec<PathBuf> = std::fs::read_dir(lb.join("core"))
            .map_err(|e| e.to_string())?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "lean"))
            .collect();
        core.sort();
        for p in core {
            let name = p.file_name().unwrap().to_string_lossy().to_string();
            files.push((format!("lean-bench/core/{name}"), p, false));
        }
        // The ports' own test files (`corpora/ports`): each exercises a ported module's code.
        let ports_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("corpora")
            .join("ports");
        let mut ports: Vec<PathBuf> = std::fs::read_dir(&ports_dir)
            .map_err(|e| format!("{}: {e}", ports_dir.display()))?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "lean"))
            .collect();
        ports.sort();
        for p in ports {
            let name = p.file_name().unwrap().to_string_lossy().to_string();
            files.push((format!("ports/{name}"), p, false));
        }
        let mut prelude = vec![];
        for (id, file, beyond) in files {
            if !opts.selects(&id) {
                continue;
            }
            let text = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
            // The driver imports Lean; a `prelude` file builds its own environment.
            if text.lines().any(|l| l.trim() == "prelude") {
                prelude.push(id);
                continue;
            }
            items.push(item(
                id,
                file.parent().unwrap(),
                vec![
                    "--run".into(),
                    driver.to_string_lossy().to_string(),
                    file.file_name().unwrap().to_string_lossy().to_string(),
                ],
                vec![driver.clone(), file.clone()],
                beyond,
            ));
        }
        items.retain(|i| opts.selects(&i.id));
        let mut notes = vec![
            format!(
                "every file runs {RUNS} times on each side: report-only (heartbeat parity is deferred until after the port; spec 040 FR8): overcharges on commands whose heartbeats are the same in every reference run, undercharges, and commands varying in the reference whose slean range lies apart from it are reported, and a file fails only where a command charges more than twice Lean's (spec 040 FR90)"
            ),
            match load {
                Some(l) => format!(
                    "1-minute load at the start: {l:.2} on {ncpu} CPUs{}",
                    if l > limit {
                        " (busy: --busy-ok, so the results may show timing noise)"
                    } else {
                        ""
                    }
                ),
                None => "load average unknown (no /proc/loadavg)".to_string(),
            },
        ];
        if opts.full {
            notes.push(format!(
                "with --full (spec 040 FR115), a file of tests/elab beyond the sample runs once on each side, and {RUNS} times where that names a command; left out, as stock Lean and slean wait there for ever with `Elab.async` off: {}",
                WAITS_FOR_A_PROOF_BESIDE.join(", ")
            ));
        }
        if !prelude.is_empty() {
            notes.push(format!(
                "left out, `prelude` files (they do not import Init): {}",
                prelude.join(", ")
            ));
        }
        Ok(Prepared {
            items,
            script_tree: None,
            notes,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_of(output: &str) -> Run {
        Run {
            exit: Exit::Code(0),
            output: output.into(),
            usage: Usage {
                wall_s: 0.0,
                user_s: 0.0,
                sys_s: 0.0,
                max_rss_kb: 0,
                major_faults: 0,
                instructions: None,
                cycles: None,
                load1: None,
                others: None,
                pss_anon_kb: None,
            },
            declined: None,
        }
    }

    /// spec 001 FR9: a varying command is compared with the reference's observed range, a
    /// stable one exactly.
    #[test]
    fn stable_commands_exact_varying_within_range() {
        let r1 = run_of("1 decl 100\n2 eval 50\n4\n3 eoi 5\n");
        let r2 = run_of("1 decl 100\n2 eval 52\n4\n3 eoi 5\n");
        // Within the reference's range on the varying command: parity.
        let c = compare(
            &[r1.clone(), r2.clone()],
            &[run_of("1 decl 100\n2 eval 51\n4\n3 eoi 5\n")],
        );
        assert!(c.problems.is_empty() && c.notes.is_empty(), "{c:?}");
        assert_eq!((c.varying, c.spread), (1, 2));
        // A stable command off by 4 fails.
        let c = compare(
            &[r1.clone(), r2.clone()],
            &[run_of("1 decl 104\n2 eval 51\n4\n3 eoi 5\n")],
        );
        assert_eq!(
            c.problems,
            vec!["line 1 `decl`: reference 100 in all 2 runs; slean 104 (+4 at most)".to_string()]
        );
        // Run-to-run noise: within the spread of a varying command (no common value) is parity;
        // far outside is reported, not failed; a message must match some reference run's.
        let c = compare(
            &[r1.clone(), r2.clone()],
            &[run_of("1 decl 100\n2 eval 53\n4\n3 eoi 5\n")],
        );
        assert!(c.problems.is_empty() && c.notes.is_empty(), "{c:?}");
        let c = compare(
            &[r1.clone(), r2.clone()],
            &[run_of("1 decl 100\n2 eval 80\n4\n3 eoi 5\n")],
        );
        assert!(c.problems.is_empty(), "{c:?}");
        assert_eq!(
            c.notes,
            vec![
                "line 2 `eval`: varies in the reference over 2 runs: 50, 52; slean 80".to_string()
            ]
        );
        let c = compare(&[r1, r2], &[run_of("1 decl 100\n2 eval 52\n5\n3 eoi 5\n")]);
        assert_eq!(c.problems.len(), 1, "{c:?}");
        assert!(
            c.problems[0].contains("messages differ in all 1 slean runs"),
            "{c:?}"
        );
        assert_eq!(tally(&[3, 1, 3]), "1, 3 ×2");
        // The probe's lines.
        let (_, cmds) = parse("heartbeats: 12134\nheartbeats: 50052\n");
        assert_eq!(cmds.len(), 2);
        assert_eq!((cmds[1].kind.as_str(), cmds[1].heartbeats), ("#hb", 50052));
        // The informational ratios, and their round trip through an item's detail.
        let r = Ratios::of(
            &[run_of("1 decl 100\n2 eval 50\n")],
            &[run_of("1 decl 104\n2 eval 50\n")],
        );
        assert_eq!((r.commands, r.exact, r.within_1, r.within_5), (2, 1, 1, 2));
        assert_eq!(
            Ratios::parse_line(&r.line()).map(|x| (
                x.commands,
                x.exact,
                x.slean_total,
                x.lean_total
            )),
            Some((2, 1, 154, 150))
        );
        assert!(
            r.line()
                .ends_with("largest deviation +4.0% (line 1 `decl`)"),
            "{}",
            r.line()
        );
    }

    /// spec 040 FR90: a command whose median heartbeats over slean's runs pass twice Lean's median
    /// fails its file, named with both counts; exactly twice, a tiny command under the floor's
    /// double, and a command charging less pass (positive controls).
    #[test]
    fn a_command_charging_more_than_twice_leans_heartbeats_fails() {
        let runs = |text: &str| -> Vec<Run> { (0..5).map(|_| run_of(text)).collect() };
        let reference = runs("1 decl 50000\n2 instance 300\n3 eval 90000\n");
        assert!(
            over_twice(
                &reference,
                &runs("1 decl 100000\n2 instance 300\n3 eval 90000\n")
            )
            .is_empty()
        );
        assert!(
            over_twice(
                &reference,
                &runs("1 decl 50000\n2 instance 19000\n3 eval 1000\n")
            )
            .is_empty()
        );
        let over = over_twice(
            &reference,
            &runs("1 decl 4850000\n2 instance 21000\n3 eval 90000\n"),
        );
        assert_eq!(
            over,
            vec![
                "line 1 `decl`: slean 4850000, Lean 50000 (×97.0)".to_string(),
                "line 2 `instance`: slean 21000, Lean 300 (×70.0)".to_string()
            ]
        );
        // The median of slean's runs: one slow run alone does not fail it.
        let mut once = runs("1 decl 50000\n2 instance 300\n3 eval 90000\n");
        once[2] = run_of("1 decl 900000\n2 instance 300\n3 eval 90000\n");
        assert!(over_twice(&reference, &once).is_empty());
    }

    /// spec 040 FR115: a command that charges a million heartbeats or more and over 1.2 times Lean's is listed, with its
    /// file, the largest quotient first; exactly 1.2 times, one under the million, and one charging less are not (positive
    /// controls).
    #[test]
    fn commands_charging_over_a_fifth_more_are_listed() {
        let runs = |text: &str| -> Vec<Run> { (0..5).map(|_| run_of(text)).collect() };
        let reference = runs(
            "618 in 4511000\n76 decl 790000\n46 guard 1000000\n36 in 1732000\n9 decl 700000\n",
        );
        let slean = runs(
            "618 in 7386000\n76 decl 1038000\n46 guard 1200000\n36 in 1700000\n9 decl 999999\n",
        );
        let more = over_a_fifth(&reference, &slean);
        assert_eq!(
            more,
            vec![
                "line 618 `in`: slean 7386000, Lean 4511000 (×1.64)".to_string(),
                "line 76 `decl`: slean 1038000, Lean 790000 (×1.31)".to_string(),
            ]
        );
        let other = over_a_fifth(
            &runs("1 decl 2000000\n2 eval 3000\n"),
            &runs("1 decl 2800000\n2 eval 9000\n"),
        );
        assert_eq!(
            other,
            vec!["line 1 `decl`: slean 2800000, Lean 2000000 (×1.40)".to_string()]
        );
        let item = |id: &str, more: &[String]| ItemResult {
            id: id.into(),
            mode: Mode::Elab,
            status: Status::Pass,
            detail: format!(
                "heartbeats against Lean: …\n{MORE_PREFIX}{}",
                more.join("; ")
            ),
            decline_reason: None,
            reference_ok: Some(true),
            reference_detail: String::new(),
            reference_verdict: None,
            reference_usage: None,
            slean_usage: None,
            other_proofs: vec![],
            reference_varies: None,
            limits_apart: vec![],
            known_apart: vec![],
            wrong_questions: vec![],
        };
        let have = item("tests/elab/simpHave.lean", &more);
        let listed = more_than_a_fifth(&[item("tests/elab/b.lean", &other), have.clone()]);
        assert_eq!(
            listed,
            [
                "×1.64 tests/elab/simpHave.lean: line 618 `in`: slean 7386000, Lean 4511000",
                "×1.40 tests/elab/b.lean: line 1 `decl`: slean 2800000, Lean 2000000",
                "×1.31 tests/elab/simpHave.lean: line 76 `decl`: slean 1038000, Lean 790000",
            ]
        );
        assert!(aggregate(&[have]).contains(
            "\n2 command(s) of 1000000 heartbeats or more charge over 1.2 times Lean's (spec 040 FR115):\n  ×1.64 tests/elab/simpHave.lean"
        ));
        assert!(
            aggregate(&[item("tests/elab/c.lean", &[])])
                .contains("\nno command of 1000000 heartbeats or more")
        );
    }

    /// spec 040 FR115: a file beyond the sample, which ran once on each side, runs as often as the sample's files where that
    /// run has a command over 1.2 times Lean's and of a million heartbeats, or over twice Lean's; and one run of stock
    /// Lean's says nothing of which commands are stable.
    #[test]
    fn a_file_beyond_the_sample_runs_again_where_it_names_a_command() {
        let once = run_of("1 decl 2000000\n2 eval 30000\n");
        assert!(!runs_again(&once, &once));
        assert!(!runs_again(
            &once,
            &run_of("1 decl 2400000\n2 eval 60000\n")
        ));
        assert!(runs_again(&once, &run_of("1 decl 2400001\n2 eval 30000\n")));
        assert!(runs_again(&once, &run_of("1 decl 2000000\n2 eval 60001\n")));
        let more = run_of("1 decl 2000001\n2 eval 2999\n");
        let c = compare(std::slice::from_ref(&once), std::slice::from_ref(&more));
        assert!(
            c.problems.is_empty() && c.notes.is_empty() && c.under == 0,
            "{c:?}"
        );
        let said = run_of("1 decl 2000000\nanother message\n2 eval 30000\n");
        let c = compare(&[once], &[said]);
        assert_eq!(c.problems.len(), 1, "{c:?}");
    }

    /// spec 040 FR8, the controls: one heartbeat more on a command that is stable over
    /// the reference's runs is reported as an overcharge, in every slean run or in one of them
    /// (the corpus is report-only, so the file still passes); one heartbeat
    /// less passes and is reported; the exact value passes.
    #[test]
    fn a_one_heartbeat_overcharge_on_a_stable_command_is_reported() {
        let reference: Vec<Run> = (0..5)
            .map(|_| run_of("1 decl 6218\n2 decl 5987\n"))
            .collect();
        let same: Vec<Run> = (0..5)
            .map(|_| run_of("1 decl 6218\n2 decl 5987\n"))
            .collect();
        assert!(compare(&reference, &same).problems.is_empty());
        let plus_one: Vec<Run> = (0..5)
            .map(|_| run_of("1 decl 6218\n2 decl 5988\n"))
            .collect();
        let c = compare(&reference, &plus_one);
        assert_eq!(
            c.problems,
            vec![
                "line 2 `decl`: reference 5987 in all 5 runs; slean 5988 ×5 (+1 at most)"
                    .to_string()
            ]
        );
        let mut once = same.clone();
        once[3] = run_of("1 decl 6217\n2 decl 5987\n");
        // One heartbeat less, in one run: allowed (spec 001 FR5), reported.
        let c = compare(&reference, &once);
        assert!(c.problems.is_empty(), "{c:?}");
        assert_eq!((c.under, c.under_max, c.under_total), (1, 1, 1));
        // One more in one run fails.
        let mut once_more = same.clone();
        once_more[2] = run_of("1 decl 6219\n2 decl 5987\n");
        let c = compare(&reference, &once_more);
        assert_eq!(c.problems.len(), 1, "{c:?}");
        assert!(
            c.problems[0].starts_with("line 1 `decl`: reference 6218 in all 5 runs"),
            "{c:?}"
        );
        assert_eq!(
            parse_under(&format!("x\n{UNDER_PREFIX}3 (by up to 25, 61 in total)\n")),
            Some((3, 25, 61))
        );
    }
}
