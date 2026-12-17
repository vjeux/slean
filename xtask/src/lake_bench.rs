//! `cargo xtask lake-bench`: Lake's everyday costs in built workspaces, measured the same way by
//! everyone who cites them (spec 031 FR64): for each workspace and each toolchain, the best of N
//! runs of loading the workspace alone (`lake env true`), of `lake setup-file FILE` (what an
//! editor waits for when it opens FILE) and of a no-op `lake build`, in user-space instructions
//! (`perf stat -e instructions:u`, the child processes Lake starts included: load-independent) and
//! wall time.

use crate::util::Args;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

pub const USAGE: &str =
    "  lake-bench --toolchain DIR [--toolchain DIR] --workspace WS[=FILE] [--workspace ...]
             [--runs N]
      Measures Lake's everyday costs in already built workspaces (spec 031 FR64): for each
      workspace WS and toolchain DIR (holding bin/lake), two warm-up no-op builds (the first may
      save import images), then the best of N runs (default 5) of `lake env true` (the load
      alone), `lake setup-file FILE` (when FILE is given) and `lake build` (a no-op), each in
      user-space instructions (perf stat, Lake's child processes included) and wall time. With two
      toolchains, the second's ratios to the first's. No CDN (SLEAN_CDN=0); the XDG cache home and
      LEAN_NUM_THREADS are the caller's.
";

/// One measured command: its arguments after `lake`, and its column's name.
struct Probe {
    name: &'static str,
    args: Vec<String>,
}

/// The best of a probe's runs.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Best {
    pub instructions: u64,
    pub wall_ms: f64,
}

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["toolchain", "workspace", "runs"])?;
    args.check(&["toolchain", "workspace", "runs"])?;
    let toolchains: Vec<PathBuf> = values(&args, "toolchain").map(PathBuf::from).collect();
    let workspaces: Vec<(PathBuf, Option<String>)> =
        values(&args, "workspace").map(parse_workspace).collect();
    if toolchains.is_empty() || workspaces.is_empty() {
        return Err(format!("usage:\n{USAGE}"));
    }
    let runs: usize = match args.value("runs") {
        Some(n) => n.parse().map_err(|_| format!("--runs {n}: not a number"))?,
        None => 5,
    };
    let mut rows = Vec::new();
    for (ws, file) in &workspaces {
        let mut probes = vec![Probe {
            name: "env true",
            args: vec!["env".into(), "true".into()],
        }];
        if let Some(f) = file {
            probes.push(Probe {
                name: "setup-file",
                args: vec!["setup-file".into(), f.clone()],
            });
        }
        probes.push(Probe {
            name: "no-op",
            args: vec!["build".into()],
        });
        for tc in &toolchains {
            let lake = tc.join("bin").join("lake");
            for _ in 0..2 {
                measure(&lake, ws, &["build".to_string()])?;
            }
            for p in &probes {
                let mut best: Option<Best> = None;
                for _ in 0..runs.max(1) {
                    let b = measure(&lake, ws, &p.args)?;
                    best = Some(match best {
                        None => b,
                        Some(o) => Best {
                            instructions: o.instructions.min(b.instructions),
                            wall_ms: o.wall_ms.min(b.wall_ms),
                        },
                    });
                }
                rows.push((ws.clone(), p.name, tc.clone(), best.expect("a run")));
            }
        }
    }
    print!("{}", table(&rows, &toolchains));
    Ok(())
}

fn values<'a>(args: &'a Args, name: &'a str) -> impl Iterator<Item = &'a str> + 'a {
    args.flags
        .iter()
        .filter(move |(k, _)| k == name)
        .filter_map(|(_, v)| v.as_deref())
}

/// `WS=FILE`: the workspace and the file `lake setup-file` opens; `WS` alone: no setup-file.
pub fn parse_workspace(s: &str) -> (PathBuf, Option<String>) {
    match s.split_once('=') {
        Some((ws, file)) => (PathBuf::from(ws), Some(file.to_string())),
        None => (PathBuf::from(s), None),
    }
}

/// `lake ARGS` in `ws` under `perf stat`: its user-space instructions (its children's included)
/// and wall time. A failing command fails the measurement.
fn measure(lake: &Path, ws: &Path, args: &[String]) -> Result<Best, String> {
    let start = Instant::now();
    let o = Command::new("perf")
        .args(["stat", "-x", ",", "-e", "instructions:u", "--"])
        .arg(lake)
        .args(args)
        .current_dir(ws)
        .env("SLEAN_CDN", "0")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .output()
        .map_err(|e| format!("perf stat: {e}"))?;
    let wall_ms = start.elapsed().as_secs_f64() * 1000.0;
    let err = String::from_utf8_lossy(&o.stderr);
    if !o.status.success() {
        return Err(format!(
            "{}: lake {} failed:\n{err}",
            ws.display(),
            args.join(" ")
        ));
    }
    let instructions = instructions_of(&err).ok_or_else(|| {
        format!(
            "{}: no instruction count in perf's output:\n{err}",
            ws.display()
        )
    })?;
    Ok(Best {
        instructions,
        wall_ms,
    })
}

/// The `instructions:u` count of `perf stat -x ,`'s output (its CSV line `count,,event,...`).
pub fn instructions_of(perf_stderr: &str) -> Option<u64> {
    perf_stderr.lines().find_map(|l| {
        let mut f = l.split(',');
        let count = f.next()?;
        let event = f.nth(1)?;
        event
            .starts_with("instructions")
            .then(|| count.trim().parse().ok())
            .flatten()
    })
}

/// The results as a Markdown table: one row per workspace and probe, per toolchain its
/// instructions and wall time, and with two toolchains the second's ratios to the first's.
pub fn table(rows: &[(PathBuf, &str, PathBuf, Best)], toolchains: &[PathBuf]) -> String {
    let mut out = String::from("| workspace | probe |");
    for (i, _) in toolchains.iter().enumerate() {
        out.push_str(&format!(" tc{} instr | tc{} wall |", i + 1, i + 1));
    }
    if toolchains.len() == 2 {
        out.push_str(" instr ratio | wall ratio |");
    }
    out.push('\n');
    out.push_str(
        &"|---".repeat(2 + 2 * toolchains.len() + if toolchains.len() == 2 { 2 } else { 0 }),
    );
    out.push_str("|\n");
    let mut keys: Vec<(&PathBuf, &str)> = Vec::new();
    for (ws, probe, _, _) in rows {
        if !keys.contains(&(ws, *probe)) {
            keys.push((ws, probe));
        }
    }
    for (ws, probe) in keys {
        let name = ws.file_name().map_or_else(
            || ws.display().to_string(),
            |n| n.to_string_lossy().into_owned(),
        );
        out.push_str(&format!("| {name} | {probe} |"));
        let bests: Vec<Option<Best>> = toolchains
            .iter()
            .map(|tc| {
                rows.iter()
                    .find(|(w, p, t, _)| w == ws && *p == probe && t == tc)
                    .map(|r| r.3)
            })
            .collect();
        for b in &bests {
            match b {
                Some(b) => out.push_str(&format!(
                    " {:.0}M | {:.0} ms |",
                    b.instructions as f64 / 1e6,
                    b.wall_ms
                )),
                None => out.push_str(" - | - |"),
            }
        }
        if let [Some(a), Some(b)] = bests[..] {
            out.push_str(&format!(
                " {:.3} | {:.3} |",
                b.instructions as f64 / a.instructions.max(1) as f64,
                b.wall_ms / a.wall_ms.max(f64::MIN_POSITIVE)
            ));
        }
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR64: perf's CSV line gives the count; a missing or unsupported counter gives none;
    /// `WS=FILE` names the setup-file probe's file.
    #[test]
    fn perf_counts_and_workspaces_parse() {
        assert_eq!(
            instructions_of("1606123456,,instructions:u,940000000,100.00,,\n"),
            Some(1_606_123_456)
        );
        assert_eq!(
            instructions_of("<not supported>,,instructions:u,0,0.00,,\n"),
            None
        );
        assert_eq!(instructions_of("12,,cycles:u,1,100.00,,\n"), None);
        assert_eq!(
            parse_workspace("/w/veil=Veil.lean"),
            (PathBuf::from("/w/veil"), Some("Veil.lean".to_string()))
        );
        assert_eq!(
            parse_workspace("/w/cedar"),
            (PathBuf::from("/w/cedar"), None)
        );
    }

    /// spec 031 FR64: one row per workspace and probe, each toolchain's instructions and wall time,
    /// and the second toolchain's ratios to the first's.
    #[test]
    fn the_table_compares_the_second_toolchain_with_the_first() {
        let (a, b) = (PathBuf::from("/a"), PathBuf::from("/b"));
        let ws = PathBuf::from("/w/veil");
        let best = |i: u64, w: f64| Best {
            instructions: i,
            wall_ms: w,
        };
        let rows = vec![
            (
                ws.clone(),
                "env true",
                a.clone(),
                best(2_000_000_000, 1000.0),
            ),
            (
                ws.clone(),
                "env true",
                b.clone(),
                best(1_000_000_000, 250.0),
            ),
        ];
        let t = table(&rows, &[a, b]);
        assert!(
            t.contains("| veil | env true | 2000M | 1000 ms | 1000M | 250 ms | 0.500 | 0.250 |"),
            "{t}"
        );
    }
}
