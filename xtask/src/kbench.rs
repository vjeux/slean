//! `cargo xtask kbench`: instructions, wall time and memory of slean's kernel against the
//! Lean Kernel Arena's checkers, on lean4export files, measured the way the arena measures
//! them (`perf stat` instructions of the whole process, wall time, maximum resident set).

use clap::Parser;
use slean_oracle::process::{self, Exit, Spec};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str =
    "  kbench --export FILE... [--checker NAME]... [--runs N] [--threads N] [--slean BIN]
      Check each export with each checker (slean and the arena's checkers), interleaved (every
      other run in reverse order), and print verdict, instructions, wall and CPU time and peak
      memory (best of N runs).
      `cargo xtask kbench --help` lists the options.
";

#[derive(Parser)]
#[command(
    name = "cargo xtask kbench",
    about = "Measure slean's kernel against the Lean Kernel Arena's checkers"
)]
struct KbenchArgs {
    /// lean4export NDJSON files to check.
    #[arg(long, required = true)]
    export: Vec<PathBuf>,
    /// Checkers: `slean`, `slean=BIN` (another slean binary, named by its file name; several
    /// compare builds), or an arena checker name (checkers/<name>.yaml). Default: slean.
    #[arg(long)]
    checker: Vec<String>,
    /// Runs per checker and export, interleaved; the fastest run is reported.
    #[arg(long, default_value_t = 1)]
    runs: u32,
    /// Kernel threads for slean (the arena's checkers use their own command lines).
    #[arg(long, default_value_t = 4)]
    threads: usize,
    /// The slean binary (default: target/release/slean of this checkout).
    #[arg(long)]
    slean: Option<PathBuf>,
    /// Extra arguments for `slean check`.
    #[arg(long, allow_hyphen_values = true)]
    slean_arg: Vec<String>,
    /// A checkout of the arena with its checkers built under _build/checkers/<name>/src.
    #[arg(long)]
    arena: Option<PathBuf>,
    /// Seconds before a run is stopped.
    #[arg(long, default_value_t = 3600)]
    timeout: u64,
    /// Where run logs go (default: a directory under the system's temporary directory).
    #[arg(long)]
    logs: Option<PathBuf>,
    /// Append one JSON object per measured run to this file.
    #[arg(long)]
    json: Option<PathBuf>,
}

/// How to run one checker on a file.
struct Checker {
    name: String,
    /// The program and its arguments; `$IN` is replaced by the export's path.
    argv: Vec<String>,
    cwd: PathBuf,
}

/// The `run:` command of an arena checker declaration: a plain scalar or a `|` block.
fn arena_run(yaml: &str) -> Option<String> {
    let mut lines = yaml.lines();
    while let Some(l) = lines.next() {
        let Some(rest) = l.strip_prefix("run:") else {
            continue;
        };
        let rest = rest.trim();
        if rest != "|" && rest != "|-" {
            return Some(rest.to_string());
        }
        let mut block = Vec::new();
        for l in lines.by_ref() {
            if l.starts_with(' ') || l.is_empty() {
                block.push(l.trim().to_string());
            } else {
                break;
            }
        }
        return Some(block.join("\n").trim().to_string());
    }
    None
}

fn arena_checker(arena: &Path, name: &str) -> Result<Checker, String> {
    let decl = arena.join("checkers").join(format!("{name}.yaml"));
    let yaml = std::fs::read_to_string(&decl).map_err(|e| format!("{}: {e}", decl.display()))?;
    let run = arena_run(&yaml).ok_or_else(|| format!("{}: no run command", decl.display()))?;
    let cwd = arena.join("_build/checkers").join(name).join("src");
    if !cwd.is_dir() {
        return Err(format!("{}: not built", cwd.display()));
    }
    // The arena runs the declared command with a shell, `$IN` set to the export.
    Ok(Checker {
        name: name.to_string(),
        argv: vec!["sh".into(), "-c".into(), run],
        cwd,
    })
}

fn slean_checker(name: &str, bin: &Path, threads: usize, extra: &[String]) -> Checker {
    let mut argv = vec![
        bin.display().to_string(),
        "check".into(),
        "$IN".into(),
        "-j".into(),
        threads.to_string(),
    ];
    argv.extend(extra.iter().cloned());
    Checker {
        name: name.to_string(),
        argv,
        cwd: std::env::temp_dir(),
    }
}

struct Measured {
    exit: Exit,
    instructions: Option<u64>,
    cycles: Option<u64>,
    wall: f64,
    cpu: f64,
    rss_kb: u64,
    last_line: String,
}

fn measure(
    c: &Checker,
    file: &Path,
    logs: &Path,
    run: u32,
    timeout: u64,
) -> Result<Measured, String> {
    let file = file
        .canonicalize()
        .map_err(|e| format!("{}: {e}", file.display()))?;
    let argv: Vec<String> = c
        .argv
        .iter()
        .map(|a| {
            if a == "$IN" {
                file.display().to_string()
            } else {
                a.clone()
            }
        })
        .collect();
    let mut spec = Spec::new(&argv[0], &c.cwd)
        .args(&argv[1..])
        .env("IN", &file)
        .timeout(Duration::from_secs(timeout));
    spec.perf = true;
    let stem = file
        .file_stem()
        .map_or_else(String::new, |s| s.to_string_lossy().into_owned());
    let out = logs.join(format!("{stem}.{}.{run}.out", c.name));
    let err = logs.join(format!("{stem}.{}.{run}.err", c.name));
    let o = process::run_split(&spec, &out, &err)?;
    let text = std::fs::read_to_string(&out).unwrap_or_default();
    let last_line = text
        .lines()
        .rev()
        .find(|l| !l.trim().is_empty())
        .unwrap_or("")
        .chars()
        .take(100)
        .collect();
    Ok(Measured {
        exit: o.exit,
        instructions: o.usage.instructions,
        cycles: o.usage.cycles,
        wall: o.usage.wall_s,
        cpu: o.usage.user_s + o.usage.sys_s,
        rss_kb: o.usage.max_rss_kb,
        last_line,
    })
}

fn verdict(e: Exit) -> &'static str {
    match e {
        Exit::Code(0) => "accepted",
        Exit::Code(1) => "rejected",
        Exit::Code(2) => "declined",
        Exit::Timeout => "timeout",
        Exit::Memory => "memory",
        _ => "error",
    }
}

pub const BUILD_USAGE: &str =
    "  kbench-build [--portable] [--pgo] [--kcheck] [--train FILE]... [--train-olean DIR]... [--out FILE]
      Build `slean` the way it is benchmarked: the `dist` profile (fat LTO, one codegen
      unit) for this machine's CPU (--portable: for the default target), in target/kbench
      (target/kbench-portable, target/kbench-pgo), and print its path (or copy it to FILE).
      --kcheck: build slean-kcheck instead (the kernel and reader alone: no Lean, elan or C++
      to build, as the Lean Kernel Arena builds a checker).
      --pgo: profile-guided, from slean-kcheck (the kernel and reader alone, which build
      with instrumentation) checking the --train exports and the .olean closure of `Lean`
      under each --train-olean directory (a toolchain's lib/lean, as macbench times on Apple
      Silicon); with neither, the arena's lean-bench exports (~/kb/arena/tests/lean-bench).
      Needs the llvm-tools rustup component.
";

/// `cargo xtask kbench-build`.
pub fn build(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut portable = false;
    let mut pgo = false;
    let mut kcheck = false;
    let mut train: Vec<PathBuf> = Vec::new();
    let mut train_olean: Vec<PathBuf> = Vec::new();
    let mut out: Option<PathBuf> = None;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--portable" => portable = true,
            "--pgo" => pgo = true,
            "--kcheck" => kcheck = true,
            "--train" => train.push(PathBuf::from(args.next().ok_or("--train needs a file")?)),
            "--train-olean" => train_olean.push(PathBuf::from(
                args.next().ok_or("--train-olean needs a directory")?,
            )),
            "--out" => out = Some(PathBuf::from(args.next().ok_or("--out needs a file")?)),
            s => return Err(format!("unknown argument {s}\n{BUILD_USAGE}")),
        }
    }
    let root = crate::util::repo_root();
    let target = root.join(match (portable, pgo) {
        (_, true) => "target/kbench-pgo",
        (true, false) => "target/kbench-portable",
        (false, false) => "target/kbench",
    });
    let mut flags = std::env::var("RUSTFLAGS").unwrap_or_default();
    if !portable {
        if !flags.is_empty() {
            flags.push(' ');
        }
        flags.push_str("-C target-cpu=native");
    }
    if pgo {
        let profile = pgo_profile(&root, &flags, &train, &train_olean)?;
        flags.push_str(&format!(" -Cprofile-use={}", profile.display()));
    }
    let (package, bin) = if kcheck {
        ("slean-kcheck", "dist/slean-kcheck")
    } else {
        ("slean-cli", "dist/slean")
    };
    cargo_dist(&root, package, &target, &flags)?;
    let bin = target.join(bin);
    match out {
        Some(o) => {
            std::fs::copy(&bin, &o).map_err(|e| format!("{}: {e}", o.display()))?;
            println!("{}", o.display());
        }
        None => println!("{}", bin.display()),
    }
    Ok(())
}

/// `cargo build --profile dist --no-default-features -p PACKAGE` into `target` with
/// `RUSTFLAGS=flags`.
fn cargo_dist(root: &Path, package: &str, target: &Path, flags: &str) -> Result<(), String> {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let status = std::process::Command::new(cargo)
        .current_dir(root)
        // The kernel alone: slean-cli's default `slean-runtime` links the whole Lean runtime.
        .args([
            "build",
            "--profile",
            "dist",
            "--no-default-features",
            "-p",
            package,
            "--target-dir",
        ])
        .arg(target)
        .env("RUSTFLAGS", flags)
        .status()
        .map_err(|e| format!("cargo: {e}"))?;
    if !status.success() {
        return Err(format!("cargo build -p {package} failed: {status}"));
    }
    Ok(())
}

/// The profile for `--pgo`: slean-kcheck built with instrumentation (into
/// target/kbench-pgo-gen), run on the training exports and .olean closures at 4 threads, its
/// counters merged.
fn pgo_profile(
    root: &Path,
    flags: &str,
    train: &[PathBuf],
    train_olean: &[PathBuf],
) -> Result<PathBuf, String> {
    let rustc_bin = std::env::var("RUSTC").unwrap_or_else(|_| {
        // Next to the cargo that runs xtask (rustup's proxies live side by side).
        std::env::var("CARGO")
            .map(|c| Path::new(&c).with_file_name("rustc").display().to_string())
            .unwrap_or_else(|_| "rustc".into())
    });
    let rustc = |args: &[&str]| -> Result<String, String> {
        let o = std::process::Command::new(&rustc_bin)
            .current_dir(root)
            .args(args)
            .output()
            .map_err(|e| format!("{rustc_bin}: {e}"))?;
        Ok(String::from_utf8_lossy(&o.stdout).trim().to_string())
    };
    let sysroot = rustc(&["--print", "sysroot"])?;
    let host = rustc(&["-vV"])?
        .lines()
        .find_map(|l| l.strip_prefix("host: ").map(str::to_string))
        .ok_or("rustc -vV names no host")?;
    let profdata = Path::new(&sysroot).join(format!("lib/rustlib/{host}/bin/llvm-profdata"));
    if !profdata.exists() {
        return Err(format!(
            "{} is missing: run `rustup component add llvm-tools`",
            profdata.display()
        ));
    }
    let train: Vec<PathBuf> = if train.is_empty() && !train_olean.is_empty() {
        Vec::new()
    } else if train.is_empty() {
        let dir = std::env::var_os("HOME")
            .map(PathBuf::from)
            .unwrap_or_default()
            .join("kb/arena/tests/lean-bench");
        let mut v: Vec<PathBuf> = std::fs::read_dir(&dir)
            .map_err(|e| {
                format!(
                    "{}: {e} (name training exports with --train)",
                    dir.display()
                )
            })?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "ndjson"))
            .collect();
        v.sort();
        v
    } else {
        train.to_vec()
    };
    if train.is_empty() && train_olean.is_empty() {
        return Err("no training exports".into());
    }
    let gen_dir = root.join("target/kbench-pgo-gen");
    let raw = gen_dir.join("profiles");
    let _ = std::fs::remove_dir_all(&raw);
    std::fs::create_dir_all(&raw).map_err(|e| format!("{}: {e}", raw.display()))?;
    let gen_flags = format!("{flags} -Cprofile-generate={}", raw.display());
    cargo_dist(root, "slean-kcheck", &gen_dir, &gen_flags)?;
    let kcheck = gen_dir.join("dist/slean-kcheck");
    for t in &train {
        eprintln!("kbench-build: training on {}", t.display());
        let status = std::process::Command::new(&kcheck)
            .arg(t)
            .args(["-j", "4"])
            .stdout(std::process::Stdio::null())
            .status()
            .map_err(|e| format!("{}: {e}", kcheck.display()))?;
        if !status.success() {
            return Err(format!("slean-kcheck {} failed: {status}", t.display()));
        }
    }
    for d in train_olean {
        eprintln!(
            "kbench-build: training on the .olean closure of Lean in {}",
            d.display()
        );
        let status = std::process::Command::new(&kcheck)
            .args(["check", "--olean", "--roots=Lean"])
            .arg(d)
            .args(["-j", "4"])
            .stdout(std::process::Stdio::null())
            .status()
            .map_err(|e| format!("{}: {e}", kcheck.display()))?;
        if !status.success() {
            return Err(format!("slean-kcheck on {} failed: {status}", d.display()));
        }
    }
    let merged = raw.join("merged.profdata");
    let status = std::process::Command::new(&profdata)
        .args(["merge", "-o"])
        .arg(&merged)
        .arg(&raw)
        .status()
        .map_err(|e| format!("{}: {e}", profdata.display()))?;
    if !status.success() {
        return Err(format!("llvm-profdata merge failed: {status}"));
    }
    Ok(merged)
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let a = KbenchArgs::try_parse_from(std::iter::once("kbench".to_string()).chain(args))
        .map_err(|e| e.to_string())?;
    let root = crate::util::repo_root();
    let home = std::env::var_os("HOME")
        .map(PathBuf::from)
        .unwrap_or_default();
    let arena = a.arena.clone().unwrap_or_else(|| home.join("kb/arena"));
    let slean = a
        .slean
        .clone()
        .unwrap_or_else(|| root.join("target/release/slean"));
    let names = if a.checker.is_empty() {
        vec!["slean".to_string()]
    } else {
        a.checker.clone()
    };
    let mut checkers = Vec::new();
    for n in &names {
        checkers.push(if n == "slean" {
            slean_checker("slean", &slean, a.threads, &a.slean_arg)
        } else if let Some(bin) = n.strip_prefix("slean=") {
            let bin = PathBuf::from(bin);
            let name = bin.file_name().map_or_else(
                || bin.display().to_string(),
                |f| f.to_string_lossy().into_owned(),
            );
            slean_checker(&name, &bin, a.threads, &a.slean_arg)
        } else {
            arena_checker(&arena, n)?
        });
    }
    let logs = a
        .logs
        .clone()
        .unwrap_or_else(|| std::env::temp_dir().join("slean-kbench"));
    std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
    println!(
        "| export | checker | verdict | instructions | cycles (least) | wall | CPU | peak RSS |\n|---|---|---|--:|--:|--:|--:|--:|"
    );
    for file in &a.export {
        let stem = file
            .file_stem()
            .map_or_else(String::new, |s| s.to_string_lossy().into_owned());
        let mut best: Vec<Option<Measured>> = checkers.iter().map(|_| None).collect();
        // The fewest cycles of any run: less noisy than the fastest run's wall time.
        let mut least_cycles: Vec<Option<u64>> = checkers.iter().map(|_| None).collect();
        for r in 0..a.runs {
            for i in round_order(r, checkers.len()) {
                let c = &checkers[i];
                let m = measure(c, file, &logs, r, a.timeout)?;
                if let Some(path) = &a.json {
                    let j = serde_json::json!({
                        "export": stem,
                        "checker": c.name,
                        "run": r,
                        "verdict": verdict(m.exit),
                        "instructions": m.instructions,
                        "cycles": m.cycles,
                        "wall_s": m.wall,
                        "cpu_s": m.cpu,
                        "max_rss_kb": m.rss_kb,
                    });
                    use std::io::Write;
                    let mut f = std::fs::OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open(path)
                        .map_err(|e| format!("{}: {e}", path.display()))?;
                    writeln!(f, "{j}").map_err(|e| e.to_string())?;
                }
                if let Some(cy) = m.cycles {
                    least_cycles[i] = Some(least_cycles[i].map_or(cy, |l| l.min(cy)));
                }
                let better = match &best[i] {
                    None => true,
                    Some(b) => m.wall < b.wall,
                };
                if better {
                    best[i] = Some(m);
                }
            }
        }
        for ((c, m), cy) in checkers.iter().zip(best).zip(least_cycles) {
            let m = m.expect("at least one run");
            let giga = |n: Option<u64>| {
                n.map_or_else(|| "-".to_string(), |n| format!("{:.2} G", n as f64 / 1e9))
            };
            let (instr, cycles) = (giga(m.instructions), giga(cy));
            println!(
                "| {stem} | {} | {} | {instr} | {cycles} | {:.2} s | {:.2} s | {:.2} GB |",
                c.name,
                verdict(m.exit),
                m.wall,
                m.cpu,
                m.rss_kb as f64 / 1e6,
            );
            if m.exit != Exit::Code(0) {
                eprintln!("  {} on {stem}: {}", c.name, m.last_line);
            }
        }
    }
    Ok(())
}

/// The order of the checkers in run `r` (spec 005 FR9): every other run in reverse. On a busy
/// machine the later of two back-to-back runs tends to be the faster (an A/A run of one
/// binary under two names gave the second 1.3% fewer cycles in 4 of 5 pairs, Dec 12), so a
/// fixed order would favour the last checker.
fn round_order(r: u32, n: usize) -> Vec<usize> {
    if r % 2 == 0 {
        (0..n).collect()
    } else {
        (0..n).rev().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::{arena_run, round_order};

    /// spec 005 FR9: every checker runs first in some round and last in another.
    #[test]
    fn kbench_alternates_the_order_of_the_checkers() {
        assert_eq!(round_order(0, 2), vec![0, 1]);
        assert_eq!(round_order(1, 2), vec![1, 0]);
        assert_eq!(round_order(2, 3), vec![0, 1, 2]);
        assert_eq!(round_order(3, 3), vec![2, 1, 0]);
    }

    #[test]
    fn run_commands() {
        assert_eq!(
            arena_run("name: x\nrun: target/release/nl-fast -q -j 4 \"$IN\"\nthreads: 4\n")
                .as_deref(),
            Some("target/release/nl-fast -q -j 4 \"$IN\"")
        );
        assert_eq!(
            arena_run("run: |\n  ./rpylean-c check \"$IN\"\nversion: 1\n").as_deref(),
            Some("./rpylean-c check \"$IN\"")
        );
    }
}
