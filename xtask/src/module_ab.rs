//! `cargo xtask module-ab` (spec 005 FR10): an A/B of toolchains or settings on a project's
//! modules, each compiled on its own as Lake compiles it (`lean -R ./. <flags> -o … -i … <file>`,
//! the project's built imports on `LEAN_PATH`). Every configuration compiles every module (in
//! parallel), its messages, exit code and every output file kept, and the outputs of each compared
//! pair must be equal; with `--runs`, the modules are then compiled again one at a time, round
//! after round, the configurations' order reversed every other round (spec 005 FR9), for wall
//! time, `instructions:u` (where the machine counts them) and peak memory, the best of the runs
//! that read nothing from disk (spec 005 FR1, FR2).
use crate::util::{self, Args};
use slean_oracle::perf::Best;
use slean_oracle::process::{self as oproc, Usage};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  module-ab --project DIR --modules FILE --tc NAME=BIN[@ARG]... [--flags FILE]
      [--lean-path PATH] [--compare A,B]... [--compare-messages A,B]... [--runs N]
      [--timed FILE] [--jobs N] [--out DIR] [--timeout SECS]
      Compiles each module of FILE (one dotted name per line) with each configuration as Lake
      does: from DIR, `BIN -R ./. <the flags of --flags FILE> <the configuration's flags> -o …
      -i … <the module's file>`, LEAN_PATH from --lean-path (else `lake env` in DIR),
      SLEAN_PROOF_CACHE=0 and SLEAN_IMAGES=0 (a configuration's `@SLEAN_IMAGES=1` turns images
      back on). A configuration's `@-…` parts are extra flags, its `@K=V` parts
      environment variables. Every pair --compare names must agree on every module: exit code,
      messages and every output file, byte for byte (the first difference of each is shown);
      --compare-messages A,B compares exit codes and messages only (another toolchain's output
      files may differ in form). With --runs N, the modules of --timed FILE (default: all) are
      compiled again one at a time, N rounds, the configurations' order reversed every other
      round; the best run without major page faults is reported (wall time, instructions:u,
      peak RSS), with each compared pair's geometric mean. Run a configuration twice under two
      names for an A/A control. Outputs under --out (default target/module-ab), and the report
      in its report.md.";

/// One configuration: a compiler, its extra flags and environment variables.
#[derive(Debug, PartialEq)]
struct Tc {
    name: String,
    bin: PathBuf,
    flags: Vec<String>,
    env: Vec<(String, String)>,
}

/// `NAME=BIN[@ARG]...`: an `@-…` part is a flag, an `@K=V` part an environment variable.
fn parse_tc(spec: &str) -> Result<Tc, String> {
    let (name, rest) = spec
        .split_once('=')
        .ok_or_else(|| format!("--tc {spec}: not NAME=BIN[@ARG]..."))?;
    let mut parts = rest.split('@');
    let bin = PathBuf::from(parts.next().unwrap_or_default());
    if name.is_empty() || bin.as_os_str().is_empty() {
        return Err(format!("--tc {spec}: not NAME=BIN[@ARG]..."));
    }
    let (mut flags, mut env) = (Vec::new(), Vec::new());
    for p in parts {
        if p.starts_with('-') {
            flags.push(p.to_string());
        } else if let Some((k, v)) = p.split_once('=') {
            env.push((k.to_string(), v.to_string()));
        } else {
            return Err(format!("--tc {spec}: `{p}` is neither a flag nor K=V"));
        }
    }
    Ok(Tc {
        name: name.to_string(),
        bin,
        flags,
        env,
    })
}

/// The configurations' order in timed round `round` (spec 005 FR9): as given in even rounds,
/// reversed in odd ones, so that no configuration always runs right after another.
fn round_order(configs: usize, round: usize) -> Vec<usize> {
    let mut v: Vec<usize> = (0..configs).collect();
    if round % 2 == 1 {
        v.reverse();
    }
    v
}

struct Setup {
    project: PathBuf,
    lean_path: String,
    flags: Vec<String>,
    timeout: Duration,
    perf: bool,
}

/// Compiles `module` with `tc` into `dir` (emptied first): its outputs, `out.txt` (standard
/// output and error), `rc`; returns the run's measurements.
fn compile(s: &Setup, tc: &Tc, module: &str, dir: &Path) -> Result<Usage, String> {
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let file = format!("{}.lean", module.replace('.', "/"));
    let mut spec = oproc::Spec::new(&tc.bin, &s.project)
        .args(&s.flags)
        .args(&tc.flags)
        .arg("-o")
        .arg(dir.join("m.olean"))
        .arg("-i")
        .arg(dir.join("m.ilean"))
        .arg(file)
        .env("LEAN_PATH", &s.lean_path)
        .env("SLEAN_PROOF_CACHE", "0")
        // images off unless the configuration sets them: the oracle's runner kills each job's
        // process group, image savers included, so one toolchain may find images saved earlier
        // outside it and another none (spec 005 FR10)
        .env("SLEAN_IMAGES", "0")
        .env_remove("LEAN_SYSROOT")
        .timeout(s.timeout);
    for (k, v) in &tc.env {
        spec = spec.env(k, v);
    }
    spec.perf = s.perf;
    let out = oproc::run(&spec, &dir.join("out.txt"))?;
    let _ = std::fs::remove_file(dir.join("out.perf"));
    let rc = out
        .exit
        .code()
        .map_or_else(|| out.exit.to_string(), |c| c.to_string());
    std::fs::write(dir.join("rc"), format!("{rc}\n")).map_err(|e| e.to_string())?;
    Ok(out.usage)
}

/// The files of `dir`, by name (sorted).
fn files(dir: &Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(dir)
        .map(|r| {
            r.flatten()
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    v.sort();
    v
}

/// The first difference between two configurations' outputs of one module (only `rc` and
/// `out.txt` when `messages_only`), if any.
fn first_difference(a: &Path, b: &Path, messages_only: bool) -> Option<String> {
    let (fa, fb) = if messages_only {
        let v = vec!["out.txt".to_string(), "rc".to_string()];
        (v.clone(), v)
    } else {
        (files(a), files(b))
    };
    if fa != fb {
        return Some(format!("output files {fa:?} vs {fb:?}"));
    }
    for f in &fa {
        let (x, y) = (
            std::fs::read(a.join(f)).unwrap_or_default(),
            std::fs::read(b.join(f)).unwrap_or_default(),
        );
        if x == y {
            continue;
        }
        if f == "out.txt" || f == "rc" {
            let (x, y) = (String::from_utf8_lossy(&x), String::from_utf8_lossy(&y));
            let line = x
                .lines()
                .zip(y.lines())
                .find(|(p, q)| p != q)
                .map(|(p, q)| format!(": `{}` vs `{}`", clip(p), clip(q)))
                .unwrap_or_else(|| {
                    format!(": {} vs {} lines", x.lines().count(), y.lines().count())
                });
            return Some(format!("{f}{line}"));
        }
        let at = x
            .iter()
            .zip(&y)
            .position(|(p, q)| p != q)
            .unwrap_or(x.len().min(y.len()));
        return Some(format!(
            "{f}: {} vs {} bytes, first difference at {at}",
            x.len(),
            y.len()
        ));
    }
    None
}

fn clip(s: &str) -> String {
    s.chars().take(120).collect::<String>().replace('`', "'")
}

/// Whether `perf stat` can run here (it may still count nothing: then instructions are absent).
fn perf_available() -> bool {
    std::process::Command::new("perf")
        .args(["stat", "-x,", "-e", "instructions:u", "true"])
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// The geometric mean of `ratios` as a signed percentage, `-` for none.
fn geomean_pct(ratios: &[f64]) -> String {
    if ratios.is_empty() {
        return "-".to_string();
    }
    let l: f64 = ratios.iter().map(|r| r.ln()).sum::<f64>() / ratios.len() as f64;
    format!("{:+.1}%", (l.exp() - 1.0) * 100.0)
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let with_values = [
        "project",
        "modules",
        "tc",
        "flags",
        "lean-path",
        "compare",
        "compare-messages",
        "runs",
        "timed",
        "jobs",
        "out",
        "timeout",
    ];
    let args = Args::parse(args, &with_values)?;
    args.check(&with_values)
        .map_err(|e| format!("{e}\n{USAGE}"))?;
    let project = PathBuf::from(args.value("project").ok_or(USAGE)?);
    let read_list = |f: &str| -> Result<Vec<String>, String> {
        Ok(std::fs::read_to_string(f)
            .map_err(|e| format!("{f}: {e}"))?
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(str::to_string)
            .collect())
    };
    let modules = read_list(args.value("modules").ok_or(USAGE)?)?;
    let values = |key: &str| -> Vec<String> {
        args.flags
            .iter()
            .filter(|(k, _)| k == key)
            .filter_map(|(_, v)| v.clone())
            .collect()
    };
    let tcs: Vec<Tc> = values("tc")
        .iter()
        .map(|s| parse_tc(s))
        .collect::<Result<_, _>>()?;
    if tcs.is_empty() {
        return Err(USAGE.to_string());
    }
    let flags: Vec<String> = match args.value("flags") {
        Some(f) => std::fs::read_to_string(f)
            .map_err(|e| format!("{f}: {e}"))?
            .split_whitespace()
            .map(str::to_string)
            .collect(),
        None => vec!["-R".into(), "./.".into()],
    };
    let lean_path = match args.value("lean-path") {
        Some(p) => p.to_string(),
        None => {
            let o = std::process::Command::new("lake")
                .args(["env", "printenv", "LEAN_PATH"])
                .current_dir(&project)
                .output()
                .map_err(|e| format!("lake env: {e}"))?;
            String::from_utf8_lossy(&o.stdout).trim().to_string()
        }
    };
    let out = args
        .value("out")
        .map_or_else(|| util::repo_root().join("target/module-ab"), PathBuf::from);
    let timeout: u64 = args.value("timeout").map_or(Ok(2400), |v| {
        v.parse().map_err(|_| format!("--timeout: {v}"))
    })?;
    let setup = Setup {
        project,
        lean_path,
        flags,
        timeout: Duration::from_secs(timeout),
        perf: perf_available(),
    };
    let index = |n: &str| -> Result<usize, String> {
        tcs.iter()
            .position(|t| t.name == n)
            .ok_or_else(|| format!("--compare: no configuration {n}"))
    };
    // (a, b, messages only)
    let mut pairs: Vec<(usize, usize, bool)> = Vec::new();
    for (key, only) in [("compare", false), ("compare-messages", true)] {
        for v in values(key) {
            let (a, b) = v.split_once(',').ok_or(format!("--{key} {v}: not A,B"))?;
            pairs.push((index(a)?, index(b)?, only));
        }
    }
    let jobs = util::jobs(&args);
    // Every configuration on every module, in parallel.
    let work: Vec<(usize, &String)> = (0..tcs.len())
        .flat_map(|t| modules.iter().map(move |m| (t, m)))
        .collect();
    let started = Instant::now();
    eprintln!("module-ab: {} compilations ({jobs} jobs)", work.len());
    let results = util::par_map(&work, jobs, |(t, m)| {
        let r = compile(&setup, &tcs[*t], m, &out.join(&tcs[*t].name).join(m));
        if let Err(e) = &r {
            eprintln!("module-ab: {} {m}: {e}", tcs[*t].name);
        }
        r
    });
    let failed = results.iter().filter(|r| r.is_err()).count();
    eprintln!(
        "module-ab: compiled in {:.0} s ({failed} could not run)",
        started.elapsed().as_secs_f64()
    );
    let rc = |t: usize, m: &str| {
        std::fs::read_to_string(out.join(&tcs[t].name).join(m).join("rc"))
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|_| "?".into())
    };
    let mut report = String::new();
    let mut differing = failed;
    for &(a, b, only) in &pairs {
        let (an, bn) = (&tcs[a].name, &tcs[b].name);
        let diffs: Vec<String> = modules
            .iter()
            .filter_map(|m| {
                first_difference(&out.join(an).join(m), &out.join(bn).join(m), only)
                    .map(|d| format!("- {m}: {d}"))
            })
            .collect();
        let errors = |t: usize| modules.iter().filter(|m| rc(t, m) != "0").count();
        report.push_str(&format!(
            "{an} vs {bn}{}: {} of {} modules identical (nonzero exit: {an} {}, {bn} {})\n",
            if only {
                " (messages and exit codes)"
            } else {
                ""
            },
            modules.len() - diffs.len(),
            modules.len(),
            errors(a),
            errors(b)
        ));
        for d in &diffs {
            report.push_str(d);
            report.push('\n');
        }
        differing += diffs.len();
    }
    let runs: usize = args
        .value("runs")
        .map_or(Ok(0), |v| v.parse().map_err(|_| format!("--runs: {v}")))?;
    if runs > 0 {
        let timed = match args.value("timed") {
            Some(f) => read_list(f)?,
            None => modules.clone(),
        };
        let mut usages: BTreeMap<(usize, &str), Vec<Usage>> = BTreeMap::new();
        for round in 0..runs {
            for m in &timed {
                for t in round_order(tcs.len(), round) {
                    let dir = out.join("timed").join(&tcs[t].name).join(m);
                    let u = compile(&setup, &tcs[t], m, &dir)?;
                    eprintln!(
                        "module-ab: round {} {m} {}: {:.2} s{}",
                        round + 1,
                        tcs[t].name,
                        u.wall_s,
                        u.instructions.map_or(String::new(), |i| format!(
                            ", {:.2} G instr",
                            i as f64 / 1e9
                        ))
                    );
                    usages.entry((t, m.as_str())).or_default().push(u);
                }
            }
        }
        let best = |t: usize, m: &str| usages.get(&(t, m)).and_then(|u| Best::of(u));
        for &(a, b, _) in &pairs {
            let (an, bn) = (&tcs[a].name, &tcs[b].name);
            report.push_str(&format!(
                "\n| module (best of {runs}) | wall {an} | wall {bn} | Δ wall | instr {an} | Δ instr | peak RSS {an} | peak RSS {bn} |\n|---|--:|--:|--:|--:|--:|--:|--:|\n"
            ));
            let (mut walls, mut instrs) = (Vec::new(), Vec::new());
            let (mut total_a, mut total_b) = (0.0, 0.0);
            for m in &timed {
                let (Some(x), Some(y)) = (best(a, m), best(b, m)) else {
                    report.push_str(&format!(
                        "| {m} | every run of one side read from disk (major page faults) | | | | | | |\n"
                    ));
                    continue;
                };
                let di = if x.instructions > 0 && y.instructions > 0 {
                    let r = y.instructions as f64 / x.instructions as f64;
                    instrs.push(r);
                    format!(
                        "{:.2} G | {:+.1}%",
                        x.instructions as f64 / 1e9,
                        (r - 1.0) * 100.0
                    )
                } else {
                    "- | -".to_string()
                };
                walls.push(y.wall_s / x.wall_s);
                total_a += x.wall_s;
                total_b += y.wall_s;
                report.push_str(&format!(
                    "| {m} | {:.2} s | {:.2} s | {:+.1}% | {di} | {} MiB | {} MiB |\n",
                    x.wall_s,
                    y.wall_s,
                    (y.wall_s / x.wall_s - 1.0) * 100.0,
                    x.max_rss_kb / 1024,
                    y.max_rss_kb / 1024
                ));
            }
            report.push_str(&format!(
                "| total | {total_a:.1} s | {total_b:.1} s | geomean {} | | geomean {} | | |\n",
                geomean_pct(&walls),
                geomean_pct(&instrs)
            ));
        }
    }
    println!("{report}");
    std::fs::write(out.join("report.md"), &report).map_err(|e| e.to_string())?;
    if differing > 0 {
        return Err(format!(
            "module-ab: {differing} module outputs differ or could not be compiled"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 005 FR10: a configuration is a compiler with its flags and environment variables.
    #[test]
    fn module_ab_parses_configurations() {
        let tc =
            parse_tc("sl=/tc/bin/lean@SLEAN_TUNE=whnf-memo-limited=1@-DmaxHeartbeats=400").unwrap();
        assert_eq!(tc.name, "sl");
        assert_eq!(tc.bin, PathBuf::from("/tc/bin/lean"));
        assert_eq!(tc.flags, vec!["-DmaxHeartbeats=400".to_string()]);
        assert_eq!(
            tc.env,
            vec![("SLEAN_TUNE".to_string(), "whnf-memo-limited=1".to_string())]
        );
        assert!(parse_tc("noequals").is_err());
        assert!(parse_tc("a=/bin/lean@bare").is_err());
        assert!(parse_tc("=/bin/lean").is_err());
    }

    /// spec 005 FR9, FR10: timed rounds reverse the configurations' order every other round.
    #[test]
    fn module_ab_rounds_alternate_the_order() {
        assert_eq!(round_order(2, 0), vec![0, 1]);
        assert_eq!(round_order(2, 1), vec![1, 0]);
        assert_eq!(round_order(3, 2), vec![0, 1, 2]);
        assert_eq!(round_order(3, 3), vec![2, 1, 0]);
    }

    /// spec 005 FR10: two configurations' outputs must be equal byte for byte; the first
    /// difference is named (messages and exit codes only, when asked).
    #[test]
    fn module_ab_shows_the_first_difference() {
        let root = std::env::temp_dir().join(format!("module-ab-test-{}", std::process::id()));
        let (a, b) = (root.join("a"), root.join("b"));
        for d in [&a, &b] {
            std::fs::create_dir_all(d).unwrap();
            std::fs::write(d.join("rc"), "0\n").unwrap();
            std::fs::write(d.join("out.txt"), "warning: x\n").unwrap();
            std::fs::write(d.join("m.olean"), [1u8, 2, 3, 4]).unwrap();
        }
        assert_eq!(first_difference(&a, &b, false), None);
        std::fs::write(b.join("m.olean"), [1u8, 2, 9, 4]).unwrap();
        assert_eq!(
            first_difference(&a, &b, false).as_deref(),
            Some("m.olean: 4 vs 4 bytes, first difference at 2")
        );
        assert_eq!(first_difference(&a, &b, true), None);
        std::fs::write(b.join("out.txt"), "error: y\n").unwrap();
        assert_eq!(
            first_difference(&a, &b, true).as_deref(),
            Some("out.txt: `warning: x` vs `error: y`")
        );
        std::fs::write(b.join("m.ilean"), "x").unwrap();
        assert!(
            first_difference(&a, &b, false)
                .unwrap()
                .starts_with("output files")
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn module_ab_geomean() {
        assert_eq!(geomean_pct(&[]), "-");
        assert_eq!(geomean_pct(&[1.1, 1.1]), "+10.0%");
    }
}
