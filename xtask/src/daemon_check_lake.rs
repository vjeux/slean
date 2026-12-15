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
      (the native path), served, and SLEAN_OFF=lake-native (Lake's port end to end); prints the
      best and median times. BIN is a slean toolchain's lake (default
      target/slean-toolchain/bin/lake).
  daemon-check --lake --custom [--slean BIN] [--reference LAKE]
      Checks slean's `lake build` against Lean's (--reference, default /bin/lake)
      in a generated `lakefile.lean` workspace whose library `needs` a custom `target` (spec 031
      FR20), and through the warm daemon (SLEAN_DAEMON=1, spec 030 FR19): each in its own copy
      through the same steps (first build, no-op, `-v` no-op, the target's input edited under
      `--no-build`, then built, no-op again). Exit codes, stdout and stderr (each copy's directory
      as `<ws>`, durations aside, lines in any order) must be identical, and the no-op steps must
      have run natively (SLEAN_LOG=lake-native); a library no step builds needs a target that
      writes on every fetch, which must never run.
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
    /// `SLEAN_OFF=lake-native`: Lake's port end to end.
    Port,
}

impl Ctx {
    fn command(&self, dir: &Path, args: &[&str], mode: Mode) -> Command {
        let mut cmd = Command::new(&self.lake);
        cmd.args(args)
            .current_dir(dir)
            .env(
                "SLEAN_TUNE",
                crate::util::list_env(
                    "SLEAN_TUNE",
                    &[
                        format!("daemon-dir={}", self.sockets.display()),
                        "daemon-idle-secs=300".into(),
                    ],
                ),
            )
            .env(
                "SLEAN_LOG",
                crate::util::list_env(
                    "SLEAN_LOG",
                    &[format!("daemon={}", self.requests.display())],
                ),
            )
            .env_remove("SLEAN_DAEMON")
            .env_remove("SLEAN_OFF")
            .stdin(Stdio::null());
        match mode {
            Mode::Cold => {}
            Mode::Served => {
                cmd.env("SLEAN_DAEMON", "1");
            }
            Mode::Port => {
                cmd.env("SLEAN_OFF", "lake-native");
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

/// A monitor line with its job counter (`[69/74]`) as `[_/_]`: Lake's total grows as jobs register,
/// slean's native report knows it from the start.
fn without_counter(line: &str) -> String {
    let Some(i) = line.find('[') else {
        return line.to_string();
    };
    let rest = &line[i + 1..];
    let k = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    let Some(after) = rest[k..].strip_prefix('/') else {
        return line.to_string();
    };
    let n = after
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(after.len());
    if k == 0 || n == 0 || !after[n..].starts_with(']') {
        return line.to_string();
    }
    format!("{}[_/_]{}", &line[..i], &after[n + 1..])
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
        ("SLEAN_OFF=lake-native", cold, Mode::Port),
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

// ----- `--custom`: a custom target a library needs (spec 031 FR20)

const CUSTOM_LAKEFILE: &str = "import Lake\nopen Lake DSL System\n\npackage custom\n\ninput_file data where\n  path := \"data.txt\"\n  text := true\n\n/-- A file made from `data.txt`, as ProofWidgets' `widgetJsAll` makes its JavaScript. -/\ntarget stamp pkg : FilePath := do\n  let src ← data.fetch\n  let out := pkg.dir / \"stamp.txt\"\n  buildFileAfterDep (text := true) out src fun srcFile => do\n    logInfo \"stamping\"\n    IO.FS.writeFile out (← IO.FS.readFile srcFile)\n\n/-- A target that writes on every fetch (as Lake's `targets` test's `caw`), for a library no build here\nneeds: probing it would write `mark.txt`. -/\ntarget mark pkg : Unit := do\n  IO.FS.writeFile (pkg.dir / \"mark.txt\") \"marked\"\n  return .nil\n\n@[default_target]\nlean_lib Custom where\n  needs := #[stamp]\n\nlean_lib Other where\n  needs := #[mark]\n";

/// The `--custom` workspace in `dir`: `Custom` (two modules) needs `stamp`, made from `data.txt`.
pub(crate) fn generate_custom(dir: &Path) -> Result<(), String> {
    write(&dir.join("lakefile.lean"), CUSTOM_LAKEFILE)?;
    write(&dir.join("data.txt"), "one\n")?;
    write(
        &dir.join("Custom.lean"),
        "import Custom.A\n\ndef b : Nat := a + 1\n",
    )?;
    write(&dir.join("Custom/A.lean"), "def a : Nat := 1\n")?;
    write(&dir.join("Other.lean"), "def o : Nat := 0\n")
}

/// Runs `lake <args>` (`lake` at `exe`) in `dir`, with `env` set: its outcome, and the last line
/// slean's native path logged (`native: …` or `delegated …`), if any.
fn run_lake(
    exe: &Path,
    dir: &Path,
    args: &[&str],
    log: &Path,
    env: &[(&str, String)],
    log_items: &[String],
) -> Result<(Outcome, String), String> {
    let _ = std::fs::remove_file(log);
    let o = Command::new(exe)
        .args(args)
        .current_dir(dir)
        .env_remove("SLEAN_DAEMON")
        .env_remove("SLEAN_OFF")
        .envs(env.iter().map(|(k, v)| (k, v)))
        .env(
            "SLEAN_LOG",
            crate::util::list_env(
                "SLEAN_LOG",
                &std::iter::once(format!("lake-native={}", log.display()))
                    .chain(log_items.iter().cloned())
                    .collect::<Vec<_>>(),
            ),
        )
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("{}: {e}", exe.display()))?;
    let ws = dir.display().to_string();
    // Each `lake` runs the `lean` beside it, and a job shows its time only past a threshold.
    let lean = exe.with_file_name("lean").display().to_string();
    let norm = |b: &[u8]| {
        without_times(
            &String::from_utf8_lossy(b)
                .replace(&ws, "<ws>")
                .replace(&lean, "<lean>"),
        )
        .replace(" (<time>)", "")
    };
    let path = std::fs::read_to_string(log)
        .unwrap_or_default()
        .lines()
        .last()
        .unwrap_or("")
        .to_string();
    Ok((
        Outcome {
            code: o.status.code().unwrap_or(-1),
            out: norm(&o.stdout),
            err: norm(&o.stderr),
        },
        path,
    ))
}

fn edit_data(dir: &Path) -> Result<(), String> {
    write(&dir.join("data.txt"), "two\n")
}

fn keep(_: &Path) -> Result<(), String> {
    Ok(())
}

/// `--custom` (spec 031 FR20): each step, whether slean must have built natively, its arguments.
const CUSTOM_STEPS: &[(&str, fn(&Path) -> Result<(), String>, bool, &[&str])] = &[
    ("first build", keep, false, &["build"]),
    ("no-op", keep, true, &["build"]),
    ("verbose no-op", keep, true, &["build", "-v"]),
    // Lake ends a stale `--no-build` with `IO.Process.exit 3`, which a daemon must not run.
    ("stale no-build", edit_data, false, &["build", "--no-build"]),
    ("input edited", keep, false, &["build"]),
    ("no-op again", keep, true, &["build"]),
];

pub fn run_custom(args: &Args) -> Result<(), String> {
    let lake = args
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("target/slean-toolchain/bin/lake"));
    let lake = std::path::absolute(&lake).map_err(|e| format!("{}: {e}", lake.display()))?;
    let reference = match args.value("reference") {
        Some(r) => PathBuf::from(r),
        None => PathBuf::from(
            std::env::var_os("LEAN_SYSROOT").ok_or("set LEAN_SYSROOT or pass --reference")?,
        )
        .join("bin/lake"),
    };
    let scratch = repo_root().join("target/daemon-check-lake-custom");
    let _ = std::fs::remove_dir_all(&scratch);
    let (ours, served, theirs) = (
        scratch.join("slean"),
        scratch.join("served"),
        scratch.join("lean"),
    );
    for dir in [&ours, &served, &theirs] {
        generate_custom(dir)?;
    }
    let log = scratch.join("native.log");
    let (sockets, requests) = (scratch.join("sockets"), scratch.join("requests.jsonl"));
    // The warm daemon (spec 030 FR19): a lakefile.lean workspace, Lake's probes in-process.
    let daemon_env = [
        ("SLEAN_DAEMON", "1".to_string()),
        (
            "SLEAN_TUNE",
            crate::util::list_env(
                "SLEAN_TUNE",
                &[
                    format!("daemon-dir={}", sockets.display()),
                    "daemon-idle-secs=300".into(),
                ],
            ),
        ),
    ];
    let daemon_log = [format!("daemon={}", requests.display())];
    let mut failures = Vec::new();
    for (i, (name, edit, native, step_args)) in CUSTOM_STEPS.iter().enumerate() {
        for dir in [&ours, &served, &theirs] {
            edit(dir)?;
        }
        let (s, path) = run_lake(&lake, &ours, step_args, &log, &[], &[])?;
        let (d, _) = run_lake(&lake, &served, step_args, &log, &daemon_env, &daemon_log)?;
        let (r, _) = run_lake(&reference, &theirs, step_args, &log, &[], &[])?;
        let same = |a: &Outcome| {
            a.code == r.code
                && comparable(&a.out) == comparable(&r.out)
                && comparable(&a.err) == comparable(&r.err)
        };
        let (cold_same, served_same) = (same(&s), same(&d));
        println!(
            "{:>2}. {name:<14} lake {:<10} exit {}  cold {}, served {}  slean: {}",
            i + 1,
            step_args.join(" "),
            s.code,
            if cold_same {
                "same as Lean's"
            } else {
                "DIFFERENT"
            },
            if served_same { "same" } else { "DIFFERENT" },
            if path.is_empty() { "?" } else { &path }
        );
        for (side, o, ok) in [("slean", &s, cold_same), ("served", &d, served_same)] {
            if !ok {
                let dir = scratch.join(format!("step{}", i + 1));
                write(&dir.join(format!("{side}.out")), &o.out)?;
                write(&dir.join(format!("{side}.err")), &o.err)?;
                write(&dir.join("lean.out"), &r.out)?;
                write(&dir.join("lean.err"), &r.err)?;
                failures.push(format!(
                    "step {} ({name}), {side}: texts in {}",
                    i + 1,
                    dir.display()
                ));
            }
        }
        if *native && !path.starts_with("native") {
            failures.push(format!("step {} ({name}): not native ({path})", i + 1));
        }
    }
    // The daemon served every step once the manifest existed: the no-ops natively, the edited
    // input through Lake's own build of the workspace it loaded (its probe stale).
    let log_text = std::fs::read_to_string(&requests).unwrap_or_default();
    let paths: Vec<String> = log_text
        .lines()
        .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .map(|r| r["stats"]["path"].as_str().unwrap_or("?").to_string())
        .collect();
    println!("served by the daemon: {}", paths.join(", "));
    if paths != ["native", "native", "lake", "native"] {
        failures.push(format!(
            "the daemon served {paths:?}, expected native, native, lake, native"
        ));
    }
    let _ = std::fs::remove_dir_all(&sockets);
    // No step built `Other`, so nothing may have fetched `mark` (spec 031 FR20: only the plan's
    // libraries are probed).
    for (side, dir) in [("slean", &ours), ("served", &served), ("Lean", &theirs)] {
        if dir.join("mark.txt").exists() {
            failures.push(format!(
                "{side}: mark.txt exists: a library no build needed was fetched"
            ));
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "daemon-check --lake --custom:\n  {}",
            failures.join("\n  ")
        ))
    }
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
