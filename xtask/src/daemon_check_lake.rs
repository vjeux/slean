//! `cargo xtask daemon-check --lake`: `lake build` through the warm daemon against cold runs, and
//! its no-op time (spec 030 FR19).

use crate::util::{Args, repo_root};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str = "  daemon-check --lake [--slean BIN] [--modules N] [--runs K]
      Checks `lake build` through the warm daemon against cold runs (spec 030 FR19) in a
      generated workspace configured by lakefile.toml: a library of N modules (default 32), each
      importing the one before, over a path dependency. Two copies go through the same steps,
      one with cold runs, one with SLEAN_DAEMON=1 (a daemon of its own, removed at the end): the
      first build, a no-op, an edited module, a type error and its fix, a library added in
      lakefile.toml, a module target, a missing target, a verbose no-op. Exit codes, stdout and
      stderr (each copy's directory as `<ws>`) must be byte-identical, and every served step
      after the first must have gone to the daemon. Then K no-op builds (default 10) each: cold
      (the native path), served, and SLEAN_LAKE_NATIVE=0 (Lake's port end to end); prints the
      best and median times. BIN is a slean toolchain's lake (default
      target/slean-toolchain/bin/lake).
";

/// One run's outcome: exit code, stdout and stderr (the workspace's directory as `<ws>`).
#[derive(Debug, PartialEq)]
struct Outcome {
    code: i32,
    out: String,
    err: String,
}

struct Ctx {
    lake: PathBuf,
    sockets: PathBuf,
    requests: PathBuf,
}

/// How a run reaches `lake build`.
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Cold,
    Served,
    /// `SLEAN_LAKE_NATIVE=0`: Lake's port end to end.
    Port,
}

impl Ctx {
    fn command(&self, dir: &Path, args: &[&str], mode: Mode) -> Command {
        let mut cmd = Command::new(&self.lake);
        cmd.args(args)
            .current_dir(dir)
            .env("SLEAN_DAEMON_DIR", &self.sockets)
            .env("SLEAN_DAEMON_IDLE", "300")
            .env("SLEAN_DAEMON_LOG", &self.requests)
            .env_remove("SLEAN_DAEMON")
            .env_remove("SLEAN_LAKE_NATIVE")
            .stdin(Stdio::null());
        match mode {
            Mode::Cold => {}
            Mode::Served => {
                cmd.env("SLEAN_DAEMON", "1");
            }
            Mode::Port => {
                cmd.env("SLEAN_LAKE_NATIVE", "0");
            }
        }
        cmd
    }

    fn run(&self, dir: &Path, args: &[&str], mode: Mode) -> Result<(Outcome, Duration), String> {
        let t = Instant::now();
        let o = self
            .command(dir, args, mode)
            .output()
            .map_err(|e| format!("{}: {e}", self.lake.display()))?;
        let took = t.elapsed();
        let ws = dir.display().to_string();
        let norm = |b: &[u8]| without_times(&String::from_utf8_lossy(b).replace(&ws, "<ws>"));
        Ok((
            Outcome {
                code: o.status.code().unwrap_or(-1),
                out: norm(&o.stdout),
                err: norm(&o.stderr),
            },
            took,
        ))
    }
}

/// What a step compares of an output: its lines with Lake's job counters (`[69/74]`) blanked,
/// sorted. Jobs that run in parallel finish, and are reported, in any order, cold or served.
fn comparable(text: &str) -> Vec<String> {
    let mut lines: Vec<String> = text.lines().map(without_counter).collect();
    lines.sort();
    lines
}

/// A monitor line with its job counter (`[69/74]`) as `[_/74]`.
fn without_counter(line: &str) -> String {
    match line.find('[') {
        Some(i) => {
            let digits = line[i + 1..]
                .find(|c: char| !c.is_ascii_digit())
                .unwrap_or(line.len() - i - 1);
            if digits > 0 && line[i + 1 + digits..].starts_with('/') {
                format!("{}[_{}", &line[..i], &line[i + 1 + digits..])
            } else {
                line.to_string()
            }
        }
        None => line.to_string(),
    }
}

/// `text` with the durations Lake's monitor prints (`(257ms)`, `(1.2s)`) as `(<time>)`.
fn without_times(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find('(') {
        out.push_str(&rest[..i]);
        let after = &rest[i + 1..];
        let digits = after
            .find(|c: char| !(c.is_ascii_digit() || c == '.'))
            .unwrap_or(after.len());
        let unit = ["ms)", "s)"]
            .into_iter()
            .find(|u| after[digits..].starts_with(u));
        match unit {
            Some(u) if digits > 0 => {
                out.push_str("(<time>)");
                rest = &after[digits + u.len()..];
            }
            _ => {
                out.push('(');
                rest = after;
            }
        }
    }
    out.push_str(rest);
    out
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    if let Some(p) = path.parent() {
        std::fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    std::fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

fn module(i: usize) -> String {
    let import = if i == 1 {
        "import Dep".to_string()
    } else {
        format!("import Bench.M{}", i - 1)
    };
    let prev = if i == 1 {
        "f0".to_string()
    } else {
        format!("f{}", i - 1)
    };
    format!(
        "{import}\n\ndef f{i} : Nat := {prev} + 1\n\ntheorem f{i}_pos : 0 < f{i} := Nat.succ_pos _\n"
    )
}

const LAKEFILE: &str = "name = \"bench\"\ndefaultTargets = [\"Bench\"]\n\n[[require]]\nname = \"dep\"\npath = \"dep\"\n\n[[lean_lib]]\nname = \"Bench\"\n";

/// The generated workspace in `dir`: `Bench` (modules `Bench.M1`..`Bench.M<n>`) over `dep`.
fn generate(dir: &Path, n: usize) -> Result<(), String> {
    write(&dir.join("lakefile.toml"), LAKEFILE)?;
    let roots: String = (1..=n).map(|i| format!("import Bench.M{i}\n")).collect();
    write(&dir.join("Bench.lean"), &roots)?;
    for i in 1..=n {
        write(&dir.join(format!("Bench/M{i}.lean")), &module(i))?;
    }
    write(
        &dir.join("dep/lakefile.toml"),
        "name = \"dep\"\n\n[[lean_lib]]\nname = \"Dep\"\n",
    )?;
    write(&dir.join("dep/Dep.lean"), "def f0 : Nat := 0\n")
}

/// A step: what it changes in a copy (`dir`, the module count), then `lake`'s arguments.
type Edit = fn(&Path, usize) -> Result<(), String>;

fn no_edit(_: &Path, _: usize) -> Result<(), String> {
    Ok(())
}

fn edit_module(dir: &Path, n: usize) -> Result<(), String> {
    let k = n.div_ceil(2);
    let text = module(k) + &format!("\ntheorem f{k}_self : f{k} = f{k} := rfl\n");
    write(&dir.join(format!("Bench/M{k}.lean")), &text)
}

fn break_module(dir: &Path, n: usize) -> Result<(), String> {
    let k = n.div_ceil(2);
    let text = module(k) + "\ndef broken : Nat := \"not a number\"\n";
    write(&dir.join(format!("Bench/M{k}.lean")), &text)
}

fn add_library(dir: &Path, n: usize) -> Result<(), String> {
    write(
        &dir.join("Extra.lean"),
        &format!("import Bench.M{n}\n\ndef extra : Nat := f{n}\n"),
    )?;
    let lakefile = LAKEFILE.replace(
        "defaultTargets = [\"Bench\"]",
        "defaultTargets = [\"Bench\", \"Extra\"]",
    ) + "\n[[lean_lib]]\nname = \"Extra\"\n";
    write(&dir.join("lakefile.toml"), &lakefile)
}

const STEPS: &[(&str, Edit, &[&str])] = &[
    ("first build", no_edit, &["build"]),
    ("no-op", no_edit, &["build"]),
    ("edited module", edit_module, &["build"]),
    ("type error", break_module, &["build"]),
    ("fixed", edit_module, &["build"]),
    ("library added", add_library, &["build"]),
    ("module target", no_edit, &["build", "Bench.M1"]),
    ("missing target", no_edit, &["build", "Nope"]),
    ("verbose no-op", no_edit, &["build", "-v"]),
    ("no-op again", no_edit, &["build"]),
];

fn stats(mut v: Vec<Duration>) -> String {
    v.sort();
    let best = v.first().copied().unwrap_or_default();
    let median = v.get(v.len() / 2).copied().unwrap_or_default();
    format!(
        "best {:.3} s, median {:.3} s",
        best.as_secs_f64(),
        median.as_secs_f64()
    )
}

pub fn run(args: &Args) -> Result<(), String> {
    let num = |name: &str, default: usize| -> Result<usize, String> {
        args.value(name)
            .map(|v| v.parse::<usize>().map_err(|_| format!("--{name}: {v}")))
            .unwrap_or(Ok(default))
    };
    let n = num("modules", 32)?.max(1);
    let runs = num("runs", 10)?.max(1);
    let lake = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    let scratch = repo_root().join("target/daemon-check-lake");
    let _ = std::fs::remove_dir_all(&scratch);
    let ctx = Ctx {
        lake,
        sockets: scratch.join("sockets"),
        requests: scratch.join("requests.jsonl"),
    };
    let (cold, served) = (scratch.join("cold"), scratch.join("served"));
    generate(&cold, n)?;
    generate(&served, n)?;
    let result = check(&ctx, &cold, &served, n, runs);
    // The daemon exits once its socket is gone.
    let _ = std::fs::remove_dir_all(&ctx.sockets);
    result
}

fn check(ctx: &Ctx, cold: &Path, served: &Path, n: usize, runs: usize) -> Result<(), String> {
    let mut failures = Vec::new();
    for (i, (name, edit, args)) in STEPS.iter().enumerate() {
        edit(cold, n)?;
        edit(served, n)?;
        let (c, tc) = ctx.run(cold, args, Mode::Cold)?;
        let (s, ts) = ctx.run(served, args, Mode::Served)?;
        let same = c.code == s.code
            && comparable(&c.out) == comparable(&s.out)
            && comparable(&c.err) == comparable(&s.err);
        println!(
            "{:>2}. {name:<16} lake {:<16} exit {} {}  cold {:.3} s, served {:.3} s",
            i + 1,
            args.join(" "),
            c.code,
            match (c == s, same) {
                (true, _) => "same",
                (false, true) => "same (jobs in another order)",
                (false, false) => "DIFFERENT",
            },
            tc.as_secs_f64(),
            ts.as_secs_f64()
        );
        if !same {
            let dir = cold.parent().unwrap_or(cold).join(format!("step{}", i + 1));
            write(&dir.join("cold.out"), &c.out)?;
            write(&dir.join("cold.err"), &c.err)?;
            write(&dir.join("served.out"), &s.out)?;
            write(&dir.join("served.err"), &s.err)?;
            failures.push(format!(
                "step {} ({name}): exit {} vs {}; texts in {}",
                i + 1,
                c.code,
                s.code,
                dir.display()
            ));
        }
    }
    // Every served step but the first (no manifest yet) went to the daemon.
    let log = std::fs::read_to_string(&ctx.requests).unwrap_or_default();
    let routed: Vec<serde_json::Value> = log
        .lines()
        .filter_map(|l| serde_json::from_str(l).ok())
        .collect();
    let paths: Vec<String> = routed
        .iter()
        .map(|r| r["stats"]["path"].as_str().unwrap_or("?").to_string())
        .collect();
    println!(
        "routed to the daemon: {} of {} steps ({})",
        routed.len(),
        STEPS.len(),
        paths.join(", ")
    );
    if routed.len() != STEPS.len() - 1 {
        failures.push(format!(
            "{} served steps reached the daemon, expected {}",
            routed.len(),
            STEPS.len() - 1
        ));
    }
    if !failures.is_empty() {
        return Err(format!("daemon-check --lake:\n  {}", failures.join("\n  ")));
    }
    // No-op timings.
    let mut times = Vec::new();
    for (label, dir, mode) in [
        ("cold (native path)", cold, Mode::Cold),
        ("served (SLEAN_DAEMON=1)", served, Mode::Served),
        ("SLEAN_LAKE_NATIVE=0", cold, Mode::Port),
    ] {
        let mut v = Vec::new();
        for _ in 0..runs {
            let (o, t) = ctx.run(dir, &["build"], mode)?;
            if o.code != 0 {
                return Err(format!("{label}: no-op build exited {}: {}", o.code, o.err));
            }
            v.push(t);
        }
        times.push(format!("  {label:<24} {}", stats(v)));
    }
    println!(
        "no-op `lake build`, {n} modules, {runs} runs:\n{}",
        times.join("\n")
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 030 FR19: served and cold builds are compared without the durations Lake's monitor
    /// prints, which no two runs share, and without the order in which parallel jobs finish.
    #[test]
    fn monitor_durations_are_not_compared() {
        assert_eq!(
            without_times("✔ [3/71] Built Dep (257ms)\n✔ [5/71] Built M (1.2s)\n(x) (12) (3m)"),
            "✔ [3/71] Built Dep (<time>)\n✔ [5/71] Built M (<time>)\n(x) (12) (3m)"
        );
        // Jobs reported in another order, their counters with them.
        assert_eq!(
            comparable(
                "ℹ [69/74] Replayed Bench\nℹ [71/74] Replayed Extra\nBuild completed successfully (74 jobs).\n"
            ),
            comparable(
                "ℹ [69/74] Replayed Extra\nℹ [71/74] Replayed Bench\nBuild completed successfully (74 jobs).\n"
            )
        );
        assert_ne!(
            comparable("✔ [1/2] Built A\n"),
            comparable("✔ [1/2] Built B\n")
        );
    }
}
