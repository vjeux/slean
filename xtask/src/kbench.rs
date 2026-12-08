//! `cargo xtask kbench`: instructions, wall time and memory of slean's kernel against the
//! Lean Kernel Arena's checkers, on lean4export files, measured the way the arena measures
//! them (`perf stat` instructions of the whole process, wall time, maximum resident set).

use clap::Parser;
use slean_oracle::process::{self, Exit, Spec};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE: &str =
    "  kbench --export FILE... [--checker NAME]... [--runs N] [--threads N] [--slean BIN]
      Check each export with each checker (slean and the arena's checkers), interleaved, and
      print verdict, instructions, wall and CPU time and peak memory (best of N runs).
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
    /// Checkers: `slean`, or an arena checker name (checkers/<name>.yaml). Default: slean.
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

fn slean_checker(bin: &Path, threads: usize, extra: &[String]) -> Checker {
    let mut argv = vec![
        bin.display().to_string(),
        "check".into(),
        "$IN".into(),
        "-j".into(),
        threads.to_string(),
    ];
    argv.extend(extra.iter().cloned());
    Checker {
        name: "slean".into(),
        argv,
        cwd: std::env::temp_dir(),
    }
}

struct Measured {
    exit: Exit,
    instructions: Option<u64>,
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
        _ => "error",
    }
}

pub const BUILD_USAGE: &str = "  kbench-build [--portable] [--out FILE]
      Build `slean` the way it is benchmarked: the `dist` profile (fat LTO, one codegen
      unit) for this machine's CPU (--portable: for the default target), in target/kbench
      (target/kbench-portable), and print its path (or copy it to FILE).
";

/// `cargo xtask kbench-build`.
pub fn build(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut portable = false;
    let mut out: Option<PathBuf> = None;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--portable" => portable = true,
            "--out" => out = Some(PathBuf::from(args.next().ok_or("--out needs a file")?)),
            s => return Err(format!("unknown argument {s}\n{BUILD_USAGE}")),
        }
    }
    let root = crate::util::repo_root();
    let target = root.join(if portable {
        "target/kbench-portable"
    } else {
        "target/kbench"
    });
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let mut cmd = std::process::Command::new(cargo);
    cmd.current_dir(&root)
        .args([
            "build",
            "--profile",
            "dist",
            "-p",
            "slean-cli",
            "--target-dir",
        ])
        .arg(&target);
    if !portable {
        let mut flags = std::env::var("RUSTFLAGS").unwrap_or_default();
        if !flags.is_empty() {
            flags.push(' ');
        }
        flags.push_str("-C target-cpu=native");
        cmd.env("RUSTFLAGS", flags);
    }
    let status = cmd.status().map_err(|e| format!("cargo: {e}"))?;
    if !status.success() {
        return Err(format!("cargo build failed: {status}"));
    }
    let bin = target.join("dist/slean");
    match out {
        Some(o) => {
            std::fs::copy(&bin, &o).map_err(|e| format!("{}: {e}", o.display()))?;
            println!("{}", o.display());
        }
        None => println!("{}", bin.display()),
    }
    Ok(())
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
            slean_checker(&slean, a.threads, &a.slean_arg)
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
        "| export | checker | verdict | instructions | wall | CPU | peak RSS |\n|---|---|---|--:|--:|--:|--:|"
    );
    for file in &a.export {
        let stem = file
            .file_stem()
            .map_or_else(String::new, |s| s.to_string_lossy().into_owned());
        let mut best: Vec<Option<Measured>> = checkers.iter().map(|_| None).collect();
        for r in 0..a.runs {
            for (i, c) in checkers.iter().enumerate() {
                let m = measure(c, file, &logs, r, a.timeout)?;
                if let Some(path) = &a.json {
                    let j = serde_json::json!({
                        "export": stem,
                        "checker": c.name,
                        "run": r,
                        "verdict": verdict(m.exit),
                        "instructions": m.instructions,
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
                let better = match &best[i] {
                    None => true,
                    Some(b) => m.wall < b.wall,
                };
                if better {
                    best[i] = Some(m);
                }
            }
        }
        for (c, m) in checkers.iter().zip(best) {
            let m = m.expect("at least one run");
            let instr = m
                .instructions
                .map_or_else(|| "-".to_string(), |n| format!("{:.2} G", n as f64 / 1e9));
            println!(
                "| {stem} | {} | {} | {instr} | {:.2} s | {:.2} s | {:.2} GB |",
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

#[cfg(test)]
mod tests {
    use super::arena_run;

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
