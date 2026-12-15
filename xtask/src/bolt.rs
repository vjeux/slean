//! `cargo xtask bolt` (an experiment: vjeux's ask, through the coordinator, Dec 14): LLVM BOLT on
//! a PGO toolchain's multi-call binary. The binary is instrumented (`llvm-bolt -instrument`),
//! trained on `--pgo`'s training set (every eighth file of lean4's tests/elab,
//! [`crate::stdlib::pgo_training_files`]) plus any `--extra` files, its profiles merged
//! (`merge-fdata`), and laid out again with them. BOLT rewrites a binary linked with its
//! relocations kept (`-Wl,--emit-relocs`), so that it can move functions.
use crate::util::{self, Args, repo_root};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

const USAGE: &str = "usage: cargo xtask bolt [--toolchain DIR] [--out DIR] [--llvm DIR] [--jobs N]
      [--extra FILE]... [--mathlib DIR] [--bolt-args 'ARGS'] [--reuse-profile]
  LLVM BOLT on a PGO toolchain's multi-call binary (default target/slean-pgo-toolchain, built
  with RUSTFLAGS='-C link-arg=-Wl,--emit-relocs'): instrumented, trained on --pgo's training set
  (every eighth file of lean4's tests/elab; each --extra file is elaborated too, from --mathlib's
  directory with its LEAN_PATH), its profiles merged, and optimized into --out (default
  target/slean-bolt-toolchain). --llvm names the directory holding llvm-bolt and merge-fdata
  (else PATH). --bolt-args replaces the optimization's options (default: -reorder-blocks=ext-tsp
  -reorder-functions=cdsort -split-functions -icf=1 -dyno-stats). --reuse-profile skips the
  instrumentation and training and optimizes with target/bolt/slean.fdata.";

const DEFAULT_OPTS: &str =
    "-reorder-blocks=ext-tsp -reorder-functions=cdsort -split-functions -icf=1 -dyno-stats";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let with_values = [
        "toolchain",
        "out",
        "llvm",
        "jobs",
        "extra",
        "mathlib",
        "bolt-args",
        "a",
        "b",
        "runs",
        "suite",
        "elab-bench",
    ];
    let args = Args::parse(args, &with_values)?;
    if args.positional.first().is_some_and(|p| p == "measure") {
        return measure_cmd(&args);
    }
    let mut known = with_values.to_vec();
    known.push("reuse-profile");
    args.check(&known).map_err(|e| format!("{e}\n{USAGE}"))?;
    let root = repo_root();
    let toolchain = args
        .value("toolchain")
        .map_or_else(|| root.join("target/slean-pgo-toolchain"), PathBuf::from);
    let out = args
        .value("out")
        .map_or_else(|| root.join("target/slean-bolt-toolchain"), PathBuf::from);
    let tool = |name: &str| {
        args.value("llvm")
            .map_or_else(|| PathBuf::from(name), |d| Path::new(d).join(name))
    };
    let lean = toolchain.join("bin/lean");
    if !lean.is_file() {
        return Err(format!("{}: missing\n{USAGE}", lean.display()));
    }
    let work = root.join("target/bolt");
    let fdata = work.join("slean.fdata");
    if !args.has("reuse-profile") {
        let raw = work.join("raw");
        let logs = work.join("logs");
        for d in [&raw, &logs] {
            let _ = std::fs::remove_dir_all(d);
            std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
        }
        let inst = work.join("slean.inst");
        let started = Instant::now();
        run(
            Command::new(tool("llvm-bolt"))
                .arg(&lean)
                .arg("-instrument")
                .arg(format!(
                    "-instrumentation-file={}",
                    raw.join("slean.fdata").display()
                ))
                .arg("-instrumentation-file-append-pid")
                .arg("-o")
                .arg(&inst),
            &work.join("instrument.log"),
        )?;
        eprintln!(
            "bolt: instrumented in {:.0}s",
            started.elapsed().as_secs_f64()
        );
        let gen_toolchain = root.join("target/slean-bolt-gen-toolchain");
        replace_binary(&toolchain, &gen_toolchain, &inst)?;
        let gen_lean = gen_toolchain.join("bin/lean");
        let tests = root.join("target/lean4/tests/elab");
        let files = crate::stdlib::pgo_training_files(&tests)?;
        let mut jobs: Vec<(PathBuf, String, Vec<(String, String)>)> = files
            .iter()
            .map(|f| (tests.clone(), f.clone(), Vec::new()))
            .collect();
        let extra: Vec<&str> = args
            .flags
            .iter()
            .filter(|(k, _)| k == "extra")
            .filter_map(|(_, v)| v.as_deref())
            .collect();
        if !extra.is_empty() {
            let mathlib = args
                .value("mathlib")
                .map(PathBuf::from)
                .ok_or("--extra needs --mathlib (its directory and LEAN_PATH)")?;
            let o = Command::new("lake")
                .args(["env", "printenv", "LEAN_PATH"])
                .current_dir(&mathlib)
                .output()
                .map_err(|e| format!("lake env: {e}"))?;
            let lean_path = String::from_utf8_lossy(&o.stdout).trim().to_string();
            for f in extra {
                jobs.push((
                    mathlib.clone(),
                    f.to_string(),
                    vec![("LEAN_PATH".to_string(), lean_path.clone())],
                ));
            }
        }
        let n = util::jobs(&args);
        eprintln!("bolt: training on {} files ({n} jobs)", jobs.len());
        let started = Instant::now();
        let outcomes = util::par_map(&jobs, n, |(dir, name, env)| {
            let mut spec = slean_oracle::process::Spec::new(&gen_lean, dir)
                .arg(name)
                .timeout(Duration::from_secs(600));
            for (k, v) in env {
                spec = spec.env(k, v);
            }
            let log = logs.join(format!("{}.log", name.replace('/', "_")));
            slean_oracle::process::run(&spec, &log)
        });
        let errors = outcomes.iter().filter(|o| o.is_err()).count();
        eprintln!(
            "bolt: trained in {:.0}s ({errors} runs could not start)",
            started.elapsed().as_secs_f64()
        );
        let profiles: Vec<PathBuf> = std::fs::read_dir(&raw)
            .map_err(|e| format!("{}: {e}", raw.display()))?
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|x| x == "fdata"))
            .collect();
        if profiles.is_empty() {
            return Err(format!("{}: no profiles written", raw.display()));
        }
        let merged = Command::new(tool("merge-fdata"))
            .args(&profiles)
            .output()
            .map_err(|e| format!("merge-fdata: {e}"))?;
        if !merged.status.success() {
            return Err(format!(
                "merge-fdata failed: {}",
                String::from_utf8_lossy(&merged.stderr)
            ));
        }
        std::fs::write(&fdata, &merged.stdout).map_err(|e| format!("{}: {e}", fdata.display()))?;
        eprintln!(
            "bolt: {} profiles merged into {} ({} bytes)",
            profiles.len(),
            fdata.display(),
            merged.stdout.len()
        );
    }
    let bolted = work.join("slean.bolt");
    let opts = args.value("bolt-args").unwrap_or(DEFAULT_OPTS);
    let started = Instant::now();
    run(
        Command::new(tool("llvm-bolt"))
            .arg(&lean)
            .arg("-o")
            .arg(&bolted)
            .arg(format!("-data={}", fdata.display()))
            .args(opts.split_whitespace()),
        &work.join("optimize.log"),
    )?;
    let size = |p: &Path| std::fs::metadata(p).map(|m| m.len()).unwrap_or(0);
    eprintln!(
        "bolt: optimized in {:.0}s: {} -> {} bytes ({})",
        started.elapsed().as_secs_f64(),
        size(&lean),
        size(&bolted),
        work.join("optimize.log").display()
    );
    replace_binary(&toolchain, &out, &bolted)?;
    eprintln!("bolt: toolchain {}", out.display());
    Ok(())
}

/// Runs `cmd`, its output in `log`; an error names the log.
fn run(cmd: &mut Command, log: &Path) -> Result<(), String> {
    let o = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    let mut text = o.stdout;
    text.extend_from_slice(&o.stderr);
    std::fs::write(log, &text).map_err(|e| format!("{}: {e}", log.display()))?;
    if o.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{cmd:?} failed ({}): see {}",
            o.status,
            log.display()
        ))
    }
}

/// `dst`: a copy of the toolchain `src` (hard links kept) whose multi-call binary, every file
/// sharing `bin/lean`'s inode, is `binary`.
fn replace_binary(src: &Path, dst: &Path, binary: &Path) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(dst);
    let status = Command::new("cp")
        .arg("-a")
        .arg(src)
        .arg(dst)
        .status()
        .map_err(|e| format!("cp: {e}"))?;
    if !status.success() {
        return Err(format!("cp -a {} {} failed", src.display(), dst.display()));
    }
    let ino = std::fs::metadata(dst.join("bin/lean"))
        .map_err(|e| format!("{}: {e}", dst.join("bin/lean").display()))?
        .ino();
    let staged = dst.join("bin/.slean-bolt");
    std::fs::copy(binary, &staged).map_err(|e| format!("{}: {e}", binary.display()))?;
    let mut links = Vec::new();
    same_inode(dst, ino, &mut links)?;
    for l in &links {
        std::fs::remove_file(l).map_err(|e| format!("{}: {e}", l.display()))?;
        std::fs::hard_link(&staged, l).map_err(|e| format!("{}: {e}", l.display()))?;
    }
    std::fs::remove_file(&staged).map_err(|e| format!("{}: {e}", staged.display()))?;
    eprintln!(
        "bolt: {} with {} names of the new binary",
        dst.display(),
        links.len()
    );
    Ok(())
}

/// The files under `dir` with inode `ino` (symlinks not followed).
fn same_inode(dir: &Path, ino: u64, out: &mut Vec<PathBuf>) -> Result<(), String> {
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        let ft = e.file_type().map_err(|e| e.to_string())?;
        if ft.is_dir() {
            same_inode(&e.path(), ino, out)?;
        } else if ft.is_file() && e.metadata().map_err(|e| e.to_string())?.ino() == ino {
            out.push(e.path());
        }
    }
    Ok(())
}

const MEASURE_USAGE: &str =
    "usage: cargo xtask bolt measure --a DIR --b DIR [--runs N] [--suite DIR]
      [--elab-bench DIR] [--out FILE] BENCH...
  A/B of two toolchains (`--a`, `--b`: their directories) on single-file benchmarks: a lean-bench
  benchmark of kind `lean` by name (its bench.toml's `path`, run in its directory under
  --suite, default ~/slean-psat/lean-bench/benchmarks) or `elab_bench/FILE` (lean4's
  tests/elab_bench, --elab-bench). One warm-up run each, then the toolchains alternate, N runs
  each (default 3); the run with the lowest wall time is reported, with its perf counters
  (cycles:u, instructions:u, L1-icache-load-misses, iTLB-load-misses). The proof cache is off
  (SLEAN_PROOF_CACHE=0), so that no run answers from an earlier one.";

const COUNTERS: [&str; 4] = [
    "cycles:u",
    "instructions:u",
    "L1-icache-load-misses",
    "iTLB-load-misses",
];

/// One run: wall seconds and the counters, in `COUNTERS` order.
#[derive(Clone, Debug)]
struct Run {
    wall: f64,
    counts: [f64; 4],
    ok: bool,
}

fn measure_one(lean: &Path, dir: &Path, file: &str, scratch: &Path) -> Result<Run, String> {
    let stat = scratch.join("perf-stat.csv");
    let started = Instant::now();
    let o = Command::new("perf")
        .args(["stat", "-x,", "-o"])
        .arg(&stat)
        .arg("-e")
        .arg(COUNTERS.join(","))
        .arg("--")
        .arg(lean)
        .arg(file)
        .current_dir(dir)
        .env("SLEAN_PROOF_CACHE", "0")
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SYSROOT")
        .output()
        .map_err(|e| format!("perf: {e}"))?;
    let wall = started.elapsed().as_secs_f64();
    let text = std::fs::read_to_string(&stat).map_err(|e| format!("{}: {e}", stat.display()))?;
    let mut counts = [f64::NAN; 4];
    for line in text.lines() {
        let cols: Vec<&str> = line.split(',').collect();
        if cols.len() < 3 {
            continue;
        }
        if let Some(i) = COUNTERS.iter().position(|c| *c == cols[2]) {
            counts[i] = cols[0].parse().unwrap_or(f64::NAN);
        }
    }
    Ok(Run {
        wall,
        counts,
        ok: o.status.success(),
    })
}

fn measure_cmd(args: &Args) -> Result<(), String> {
    let a = args
        .value("a")
        .map(PathBuf::from)
        .ok_or_else(|| MEASURE_USAGE.to_string())?;
    let b = args
        .value("b")
        .map(PathBuf::from)
        .ok_or_else(|| MEASURE_USAGE.to_string())?;
    let runs: usize = args
        .value("runs")
        .map_or(Ok(3), |v| v.parse().map_err(|_| format!("--runs: {v}")))?;
    let home = std::env::var("HOME").unwrap_or_default();
    let suite = args.value("suite").map_or_else(
        || Path::new(&home).join("slean-psat/lean-bench/benchmarks"),
        PathBuf::from,
    );
    let elab_bench = args.value("elab-bench").map_or_else(
        || repo_root().join("target/lean4/tests/elab_bench"),
        PathBuf::from,
    );
    let scratch = std::env::temp_dir().join(format!("slean-bolt-measure-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let mut rows = Vec::new();
    for name in args.positional.iter().skip(1) {
        let (dir, file) = match name.strip_prefix("elab_bench/") {
            Some(f) => (elab_bench.clone(), f.to_string()),
            None => {
                let dir = suite.join(name);
                let toml = std::fs::read_to_string(dir.join("bench.toml"))
                    .map_err(|e| format!("{}: {e}", dir.join("bench.toml").display()))?;
                let path = toml
                    .lines()
                    .find_map(|l| {
                        let l = l.trim();
                        l.strip_prefix("path").map(|r| {
                            r.trim_start_matches([' ', '='])
                                .trim_matches('"')
                                .to_string()
                        })
                    })
                    .ok_or_else(|| format!("{name}: no path in bench.toml"))?;
                (dir, path)
            }
        };
        let (la, lb) = (a.join("bin/lean"), b.join("bin/lean"));
        // Warm-up: each toolchain's import images, the page cache.
        measure_one(&la, &dir, &file, &scratch)?;
        measure_one(&lb, &dir, &file, &scratch)?;
        let (mut ra, mut rb) = (Vec::new(), Vec::new());
        for _ in 0..runs {
            ra.push(measure_one(&la, &dir, &file, &scratch)?);
            rb.push(measure_one(&lb, &dir, &file, &scratch)?);
        }
        let best = |rs: &[Run]| {
            rs.iter()
                .min_by(|x, y| x.wall.total_cmp(&y.wall))
                .cloned()
                .expect("a run")
        };
        let (ba, bb) = (best(&ra), best(&rb));
        eprintln!(
            "{name}: a {:.2}s b {:.2}s ({:+.1}%), cycles {:+.1}%, instructions {:+.1}%, icache {:+.1}%, itlb {:+.1}%{}",
            ba.wall,
            bb.wall,
            pct(ba.wall, bb.wall),
            pct(ba.counts[0], bb.counts[0]),
            pct(ba.counts[1], bb.counts[1]),
            pct(ba.counts[2], bb.counts[2]),
            pct(ba.counts[3], bb.counts[3]),
            if ra.iter().chain(&rb).all(|r| r.ok) {
                ""
            } else {
                " (a run failed)"
            }
        );
        rows.push((name.clone(), ba, bb));
    }
    let mut out = String::from(
        "| benchmark | wall a | wall b | Δ wall | cycles:u a | Δ cycles | instructions:u a | Δ instr | L1-icache misses a | Δ icache | iTLB misses a | Δ iTLB |\n|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|\n",
    );
    let mut logs = [0.0f64; 5];
    for (name, ba, bb) in &rows {
        out.push_str(&format!(
            "| {name} | {:.2} s | {:.2} s | {:+.1}% | {:.3e} | {:+.1}% | {:.3e} | {:+.1}% | {:.3e} | {:+.1}% | {:.3e} | {:+.1}% |\n",
            ba.wall,
            bb.wall,
            pct(ba.wall, bb.wall),
            ba.counts[0],
            pct(ba.counts[0], bb.counts[0]),
            ba.counts[1],
            pct(ba.counts[1], bb.counts[1]),
            ba.counts[2],
            pct(ba.counts[2], bb.counts[2]),
            ba.counts[3],
            pct(ba.counts[3], bb.counts[3]),
        ));
        logs[0] += (bb.wall / ba.wall).ln();
        for i in 0..4 {
            logs[i + 1] += (bb.counts[i] / ba.counts[i]).ln();
        }
    }
    let n = rows.len().max(1) as f64;
    let g = |l: f64| ((l / n).exp() - 1.0) * 100.0;
    out.push_str(&format!(
        "| geomean | | | {:+.1}% | | {:+.1}% | | {:+.1}% | | {:+.1}% | | {:+.1}% |\n",
        g(logs[0]),
        g(logs[1]),
        g(logs[2]),
        g(logs[3]),
        g(logs[4])
    ));
    println!("{out}");
    if let Some(f) = args.value("out") {
        std::fs::write(f, &out).map_err(|e| format!("{f}: {e}"))?;
    }
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// `b` relative to `a`, in percent.
fn pct(a: f64, b: f64) -> f64 {
    (b / a - 1.0) * 100.0
}
