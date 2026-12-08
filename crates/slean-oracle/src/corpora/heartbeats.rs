//! Per-command heartbeat parity: exact per-command heartbeats are the default-mode
//! compatibility contract (they decide every `maxHeartbeats` error). On a fixed sample (every
//! 20th file of Lean's tests/elab plus four kernel-heavy ones, lean-bench's core programs, and the
//! runtime track's probe),
//! each side runs `data/heartbeat-driver.lean` with `lean --run` (slean as `lean`): it
//! elaborates the file command by command (`Lean.Elab.Frontend.processCommand`, `Elab.async`
//! off) and prints `<line> <command kind> <heartbeats>` per command, then the command's
//! messages. The probe (`data/heartbeat-probe.lean`) runs as a plain file: each of its `#hb t`
//! commands logs `heartbeats: <n>`.
//!
//! Some commands' heartbeats vary from run to run in the release itself (Lean charges some
//! task work to the main thread depending on timing, even with `Elab.async` off), so each side
//! runs every file [`RUNS`] times. A command whose heartbeats never vary on either side must
//! have the same on both; otherwise the ranges the two sides were seen in must overlap or lie
//! within the larger spread of each other (a command stable over five runs can still vary in
//! the next five: the release against itself passes this rule, 187/187, and fails stricter
//! ones). Messages are compared when the reference's runs agree on them. Both sides run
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
    if r.exit != Exit::Timeout {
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

/// The comparison of slean's runs with the reference's: problems, one per command (none:
/// parity), and how many commands vary in the reference, with their largest spread.
fn compare(reference: &[Run], slean: &[Run]) -> (Vec<String>, usize, i64) {
    let refs: Vec<(String, Vec<Command>)> = reference.iter().map(|r| parse(&r.output)).collect();
    let sls: Vec<(String, Vec<Command>)> = slean.iter().map(|r| parse(&r.output)).collect();
    let mut problems = vec![];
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
                return (problems, varying, spread);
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
                return (problems, varying, spread);
            }
            if !column.iter().any(|x| x.messages == sc.messages) {
                message_runs += 1;
                message_diff.get_or_insert_with(|| {
                    crate::normalize::line_diff(&c.messages, &sc.messages, 12)
                });
            }
            values.push(sc.heartbeats);
        }
        // The rule, checked on the release against itself (5 runs each): heartbeats that never
        // vary on either side must be equal; otherwise (run-to-run noise: a command stable over
        // five runs can still vary in the next five) the ranges the two sides were seen in must
        // overlap or lie within the larger of the two spreads of each other.
        let (slo, shi) = values
            .iter()
            .fold((i64::MAX, i64::MIN), |(a, b), x| (a.min(*x), b.max(*x)));
        let ref_values: Vec<i64> = column.iter().map(|x| x.heartbeats).collect();
        let constant = hi == lo && shi == slo;
        let gap = (lo - shi).max(slo - hi).max(0);
        let agree = if constant {
            lo == slo
        } else {
            gap <= (hi - lo).max(shi - slo)
        };
        if !agree {
            let reference = if hi == lo {
                format!("reference {lo} in all {} runs", column.len())
            } else {
                format!(
                    "varies in the reference over {} runs: {}",
                    column.len(),
                    tally(&ref_values)
                )
            };
            let delta = if constant {
                format!(" ({:+})", values[0] - lo)
            } else {
                String::new()
            };
            problems.push(format!(
                "line {} `{}`: {reference}; slean {}{delta}",
                c.line,
                c.kind,
                tally(&values)
            ));
        }
        if hi > lo || shi > slo {
            varying += 1;
            spread = spread.max(hi - lo).max(shi - slo);
        }
        // Messages: when the reference's runs print the same, some slean run must print it too;
        // messages that differ between reference runs (random bytes, timings) are not compared.
        let reference_agrees = column.iter().all(|x| x.messages == c.messages);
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
    (problems, varying, spread)
}

/// Runs the file [`RUNS`] times on each side and compares.
pub fn check(ctx: &Ctx, item: &Item, t: &HeartbeatsTask) -> Result<ItemResult, String> {
    let mut reference = vec![];
    for n in 0..RUNS {
        reference.push(run(ctx, item, t, false, n)?);
    }
    let exits: Vec<Exit> = reference.iter().map(|r| r.exit).collect();
    let mut res = ItemResult {
        id: item.id.clone(),
        mode: Mode::Elab,
        status: Status::NotRun,
        detail: String::new(),
        decline_reason: None,
        reference_ok: Some(exits.iter().all(|e| *e == exits[0]) && exits[0] != Exit::Timeout),
        reference_detail: String::new(),
        reference_verdict: None,
        reference_usage: Some(reference[0].usage),
        slean_usage: None,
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
    for n in 0..RUNS {
        let s = run(ctx, item, t, true, n)?;
        if let Some(reason) = &s.declined {
            res.status = Status::Declined;
            res.decline_reason = Some(reason.clone());
            res.slean_usage = Some(s.usage);
            return Ok(res);
        }
        if s.exit == Exit::Timeout {
            res.status = Status::Timeout;
            return Ok(res);
        }
        slean.push(s);
    }
    res.slean_usage = Some(slean[0].usage);
    let (mut problems, varying, spread) = compare(&reference, &slean);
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
    let variation = if varying > 0 {
        format!(
            "{varying} of {} commands vary from run to run over {RUNS} runs per side (by up to {spread})",
            rcmds.len()
        )
    } else {
        format!(
            "all {} commands are stable in the reference over {RUNS} runs",
            rcmds.len()
        )
    };
    if problems.is_empty() {
        res.status = Status::Pass;
        res.detail = variation;
    } else {
        res.status = Status::Fail;
        let n = problems.len();
        problems.truncate(8);
        res.detail = format!(
            "{}{}\n{variation}",
            problems.join("\n"),
            if n > 8 {
                format!("\n… {} more", n - 8)
            } else {
                String::new()
            }
        );
    }
    Ok(res)
}

fn item(id: String, dir: &Path, args: Vec<String>, inputs: Vec<PathBuf>) -> Item {
    Item {
        id,
        task: Task::Heartbeats(HeartbeatsTask {
            dir: dir.to_path_buf(),
            args,
            inputs,
            timeout: Duration::from_secs(1200),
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
        )];
        // The sample: every 20th file of tests/elab (run in its directory: some read files next
        // to them), and lean-bench's core programs.
        let mut files: Vec<(String, PathBuf)> = vec![];
        let mut elab: Vec<PathBuf> = std::fs::read_dir(lean4.join("tests").join("elab"))
            .map_err(|e| e.to_string())?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "lean"))
            .collect();
        elab.sort();
        for p in elab.iter().step_by(20) {
            let name = p.file_name().unwrap().to_string_lossy().to_string();
            files.push((format!("tests/elab/{name}"), p.clone()));
        }
        // Kernel-heavy tests (the kernel track's choice), unless the sample has them already.
        for name in KERNEL_FILES {
            let id = format!("tests/elab/{name}");
            if !files.iter().any(|(i, _)| *i == id) {
                files.push((id, lean4.join("tests").join("elab").join(name)));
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
            files.push((format!("lean-bench/core/{name}"), p));
        }
        let mut prelude = vec![];
        for (id, file) in files {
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
            ));
        }
        items.retain(|i| opts.selects(&i.id));
        let mut notes = vec![format!(
            "every file runs {RUNS} times on each side: commands stable in the reference must match exactly, commands that vary there must stay within its range"
        )];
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
            },
            declined: None,
        }
    }

    #[test]
    fn stable_commands_exact_varying_within_range() {
        let r1 = run_of("1 decl 100\n2 eval 50\n4\n3 eoi 5\n");
        let r2 = run_of("1 decl 100\n2 eval 52\n4\n3 eoi 5\n");
        // Within the reference's range on the varying command: parity.
        let (p, varying, spread) = compare(
            &[r1.clone(), r2.clone()],
            &[run_of("1 decl 100\n2 eval 51\n4\n3 eoi 5\n")],
        );
        assert!(p.is_empty(), "{p:?}");
        assert_eq!((varying, spread), (1, 2));
        // A stable command off by 4.
        let (p, _, _) = compare(
            &[r1.clone(), r2.clone()],
            &[run_of("1 decl 104\n2 eval 51\n4\n3 eoi 5\n")],
        );
        assert_eq!(
            p,
            vec!["line 1 `decl`: reference 100 in all 2 runs; slean 104 (+4)".to_string()]
        );
        // Run-to-run noise: within the spread of a varying command (no common value) is parity,
        // far outside is not; a message must match some reference run's.
        let (p, _, _) = compare(
            &[r1.clone(), r2.clone()],
            &[run_of("1 decl 100\n2 eval 53\n4\n3 eoi 5\n")],
        );
        assert!(p.is_empty(), "{p:?}");
        let (p, _, _) = compare(
            &[r1.clone(), r2.clone()],
            &[run_of("1 decl 100\n2 eval 80\n4\n3 eoi 5\n")],
        );
        assert_eq!(
            p,
            vec![
                "line 2 `eval`: varies in the reference over 2 runs: 50, 52; slean 80".to_string()
            ]
        );
        let (p, _, _) = compare(&[r1, r2], &[run_of("1 decl 100\n2 eval 52\n5\n3 eoi 5\n")]);
        assert_eq!(p.len(), 1, "{p:?}");
        assert!(
            p[0].contains("messages differ in all 1 slean runs"),
            "{p:?}"
        );
        assert_eq!(tally(&[3, 1, 3]), "1, 3 ×2");
        // The probe's lines.
        let (_, cmds) = parse("heartbeats: 12134\nheartbeats: 50052\n");
        assert_eq!(cmds.len(), 2);
        assert_eq!((cmds[1].kind.as_str(), cmds[1].heartbeats), ("#hb", 50052));
    }
}
