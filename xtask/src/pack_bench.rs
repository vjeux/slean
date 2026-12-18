//! `cargo xtask pack-bench` (spec 017 DEC-9): the benchmark of every use case for the slean pack
//! that vjeux asked for (Dec 17: "a proper benchmark for all the common use cases", every
//! tradeoff shown). Each scenario runs with each configuration on the same machine:
//! - `stock`: Lean v4.36.0 (elan's toolchain) on its `.olean` files;
//! - `slean`: slean's toolchain (`cargo xtask slean`) on the same `.olean` files;
//! - `pack`: the same slean binary on package packs (`cargo xtask pack-convert` of the core and of
//!   every package, merged by `pack-package`: the core's `lib/lean/core.slean`, each package's
//!   `<pkg>.package.slean`; spec 017 FR53, FR54), each module built from the pack's rows;
//!   Both run every `lean` by itself (`SLEAN_INTERNAL_NO_FORK_SERVER`: a platform without
//!   `fork`'s path);
//! - `slean + server`, `pack + server`: the same on Linux's own path, each `lean FILE.lean` forked
//!   from the fork server of the configuration's environment (spec 042 FR4); its cells add the
//!   CPU time and peak memory of the forked process, which `perf stat` of the `lean` that asked
//!   for it does not count. Scenarios that run no `lean FILE.lean` (1, 6, 7, 10) are as without
//!   the server.
//!
//! Every row reports wall time, `instructions:u`, `instructions:k` and peak RSS (`perf stat` of
//! the command, its children included; RSS from `wait4`), and the disk each configuration holds.
//! A scenario a configuration cannot run is printed as "n/a" with the reason, never left out.

use crate::lsp_replay::Lsp;
use crate::repl_serve_mem::{process_mem, process_tree};
use serde_json::json;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const USAGE: &str =
    "  pack-bench --mathlib DIR [--runs N] [--work DIR] [--only 1,...,10] [--configs stock,...]
      [--slean-release A]
      spec 017 DEC-9: the slean pack's benchmark of every use case (vjeux, Dec 17): scenarios
      (2) warm `import Lean` / `import Mathlib`, (3) a one-file `lean -o` (write cost, size,
      reload), (7) the stock `.olean` edge (foreign `.olean` files read cold, `SLEAN_OLEAN=1`
      export), each with stock Lean v4.36.0, slean, slean on package packs, and both with the
      fork server: wall, instructions:u, instructions:k, peak RSS, and disk. DIR is a Lake
      workspace's `.lake/packages` holding mathlib and its dependencies, built (`.olean`
      files); the packs are made once under the work directory (default
      target/pack-bench). Scenario (1): the download of the core and of the packages (stock and
      slean: their module files as one tar of zstd -19; the pack: one compact package pack) and
      its unpack (with --slean-release, slean's core is that release archive's `.store.slean`);
      (5) five of Mathlib's files elaborated again; (6) the language server with five
      `import Mathlib` files open (ready time, Pss and Rss of its processes); (4) eight `lean` at
      once on Mathlib files (a parallel build's workers; 4, 5 and 9 with slean's proof-term
      cache off); (8) a no-op `lake build`, then one
      after a 1-file edit, in a project requiring Mathlib (its packages copied from DIR, with
      DIR's workspace's lake-manifest.json); (9) 100 proof checks in one `lean`; (10) the
      kernel checking every declaration of the core and of Mathlib's closure, standalone (stock:
      `leanchecker --fresh`; slean: `kcheck --olean` over the `.olean` files; the pack: `kcheck
      --olean --pack` over the core's package pack and a package pack of Mathlib's whole
      closure, its expression rows read in place), on RAYON_NUM_THREADS threads (default 24).
";

/// spec 042 FR4: the environment of a fork server configuration: a runtime directory of its own
/// under `work` (its server's socket), and the log its runs' usage goes to.
fn server_env(work: &Path, n: &str) -> Vec<(String, String)> {
    vec![
        (
            "XDG_RUNTIME_DIR".into(),
            work.join(format!("run-{n}")).to_string_lossy().into_owned(),
        ),
        (
            "SLEAN_LOG".into(),
            format!("zygote={}", work.join(format!("zygote-{n}.log")).display()),
        ),
    ]
}

/// The path of a platform without `fork` (spec 042 FR4): every `lean` runs by itself.
fn no_server() -> Vec<(String, String)> {
    vec![("SLEAN_INTERNAL_NO_FORK_SERVER".into(), "1".into())]
}

/// Whether a configuration runs its files forked from a fork server.
fn served(c: &Config) -> bool {
    c.name.ends_with("+ server")
}

/// Stops the fork servers the configurations' runs started (their sockets under `work`'s
/// runtime directories), by their pids.
fn stop_servers(work: &Path) {
    let Ok(procs) = std::fs::read_dir("/proc") else {
        return;
    };
    for p in procs.flatten() {
        let Ok(pid) = p.file_name().to_string_lossy().parse::<i32>() else {
            continue;
        };
        let Ok(cmd) = std::fs::read(p.path().join("cmdline")) else {
            continue;
        };
        let args: Vec<String> = cmd
            .split(|&b| b == 0)
            .map(|a| String::from_utf8_lossy(a).into_owned())
            .collect();
        let ours = args.iter().any(|a| a == "--slean-worker-zygote")
            && args
                .iter()
                .any(|a| Path::new(a).starts_with(work) && a.ends_with(".sock"));
        if ours {
            let _ = Command::new("kill").arg(pid.to_string()).status();
        }
    }
}

/// One measured run.
#[derive(Clone, Copy, Debug, Default)]
struct Run {
    wall_s: f64,
    instr_u: u64,
    instr_k: u64,
    rss_mb: f64,
    /// A fork server configuration's run: the CPU seconds (user, system) and peak MB of the
    /// process forked for it (spec 042 FR4, its `lean`'s `SLEAN_LOG=zygote`).
    forked: Option<(f64, f64, f64)>,
}

/// A configuration: a `lean` binary and the search path it imports from.
struct Config {
    name: &'static str,
    lean: PathBuf,
    lean_path: Vec<PathBuf>,
    env: Vec<(String, String)>,
    /// Why it cannot run, when it cannot.
    missing: Option<String>,
}

/// `perf stat -x,`'s count of `event`.
fn count_of(perf: &str, event: &str) -> Option<u64> {
    perf.lines().find_map(|l| {
        let mut f = l.split(',');
        let count = f.next()?;
        let ev = f.nth(1)?;
        (ev == event).then(|| count.trim().parse().ok()).flatten()
    })
}

/// Runs `lean ARGS` of `c` in `dir` under `perf stat`: wall, instructions and peak RSS.
fn measure(
    c: &Config,
    dir: &Path,
    args: &[String],
    extra_env: &[(&str, &str)],
) -> Result<Run, String> {
    let lp = std::env::join_paths(&c.lean_path).map_err(|e| e.to_string())?;
    let mut env: Vec<(String, String)> =
        vec![("LEAN_PATH".into(), lp.to_string_lossy().into_owned())];
    env.extend(c.env.iter().cloned());
    env.extend(
        extra_env
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string())),
    );
    measure_program(c.name, &c.lean, dir, args, &env)
}

/// Runs `program ARGS` in `dir` under `perf stat` (its children counted): wall, instructions
/// and peak RSS.
fn measure_program(
    name: &str,
    program: &Path,
    dir: &Path,
    args: &[String],
    env: &[(String, String)],
) -> Result<Run, String> {
    use wait4::Wait4;
    let mut cmd = Command::new("perf");
    // A run past the limit is stopped and reported as such.
    cmd.args([
        "stat",
        "-x,",
        "-e",
        "instructions:u,instructions:k",
        "--",
        "timeout",
    ])
    .arg(LIMIT_S.to_string())
    .arg(program)
    .args(args)
    .current_dir(dir)
    .env_remove("SLEAN_OLEAN")
    .env_remove("SLEAN_TUNE")
    .stdin(Stdio::null())
    .stdout(Stdio::null())
    .stderr(Stdio::piped());
    for (k, v) in env {
        cmd.env(k, v);
    }
    // spec 042 FR4: a fork server configuration's `lean` logs what the process forked for the
    // run used; what it logs during this run is read after it.
    let zygote_log = env.iter().find_map(|(k, v)| {
        (k == "SLEAN_LOG")
            .then(|| v.split(',').find_map(|a| a.strip_prefix("zygote=")))
            .flatten()
            .map(PathBuf::from)
    });
    let log_at = zygote_log
        .as_ref()
        .and_then(|p| std::fs::metadata(p).ok())
        .map_or(0, |m| m.len());
    let start = Instant::now();
    let mut child = cmd.spawn().map_err(|e| format!("perf stat: {e}"))?;
    let mut err = String::new();
    if let Some(mut s) = child.stderr.take() {
        use std::io::Read;
        let _ = s.read_to_string(&mut err);
    }
    let usage = child.wait4().map_err(|e| format!("wait4: {e}"))?;
    let wall_s = start.elapsed().as_secs_f64();
    if usage.status.code() == Some(124) {
        return Err(format!("over {LIMIT_S} s"));
    }
    if !usage.status.success() {
        return Err(format!(
            "{} {} {}: {}\n{}",
            name,
            program
                .file_name()
                .map_or(String::new(), |f| f.to_string_lossy().into_owned()),
            args.join(" "),
            usage.status,
            err.lines().rev().take(12).collect::<Vec<_>>().join("\n")
        ));
    }
    let forked = zygote_log.and_then(|p| {
        let text = std::fs::read(&p).ok()?;
        let text = String::from_utf8_lossy(text.get(log_at as usize..)?).into_owned();
        // "worker used U s user, S s system, peak K KB"
        let line = text.lines().rev().find(|l| l.contains("worker used "))?;
        let nums: Vec<f64> = line
            .split(|c: char| !(c.is_ascii_digit() || c == '.'))
            .filter_map(|w| w.parse().ok())
            .collect();
        match nums[..] {
            [u, k, kb, ..] => Some((u, k, kb / 1024.0)),
            _ => None,
        }
    });
    Ok(Run {
        wall_s,
        instr_u: count_of(&err, "instructions:u").unwrap_or(0),
        instr_k: count_of(&err, "instructions:k").unwrap_or(0),
        rss_mb: usage.rusage.maxrss as f64 / (1024.0 * 1024.0),
        forked,
    })
}

/// A run's time limit, in seconds.
const LIMIT_S: u64 = 900;

/// The median run (by wall time) of `n` runs after one warm-up run; the warm-up alone when it
/// takes over a minute (every run of it would).
fn warm(
    c: &Config,
    dir: &Path,
    args: &[String],
    env: &[(&str, &str)],
    n: usize,
) -> Result<Run, String> {
    median_of(n, &|| measure(c, dir, args, env))
}

/// The median run (by wall time) of `n` runs of `f` after one warm-up run; the warm-up alone when
/// it takes over a minute (every run of it would).
fn median_of(n: usize, f: &dyn Fn() -> Result<Run, String>) -> Result<Run, String> {
    let first = f()?;
    if first.wall_s > 60.0 {
        return Ok(first);
    }
    let mut runs = (0..n.max(1)).map(|_| f()).collect::<Result<Vec<_>, _>>()?;
    runs.sort_by(|a, b| a.wall_s.total_cmp(&b.wall_s));
    Ok(runs[runs.len() / 2])
}

/// The bytes of the module files under `p`: `.olean` and its parts, or module packs.
fn module_bytes(p: &Path) -> u64 {
    const EXTS: [&str; 6] = [
        ".olean",
        ".olean.server",
        ".olean.private",
        ".ir",
        ".ir.sig",
        ".slean",
    ];
    let mut total = 0;
    let mut stack = vec![p.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let path = e.path();
            let name = e.file_name().to_string_lossy().into_owned();
            match e.file_type() {
                Ok(t) if t.is_dir() => stack.push(path),
                Ok(t) if t.is_file() && EXTS.iter().any(|x| name.ends_with(x)) => {
                    total += e.metadata().map(|m| m.len()).unwrap_or(0)
                }
                _ => {}
            }
        }
    }
    total
}

fn du(p: &Path) -> u64 {
    let mut total = 0;
    let mut stack = vec![p.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            if let Ok(m) = std::fs::metadata(&d) {
                total += m.len();
            }
            continue;
        };
        for e in rd.flatten() {
            let path = e.path();
            match e.file_type() {
                Ok(t) if t.is_dir() => stack.push(path),
                Ok(t) if t.is_file() => total += e.metadata().map(|m| m.len()).unwrap_or(0),
                _ => {}
            }
        }
    }
    total
}

/// `cargo xtask pack-convert FROM TO` in a child process: a measured command's peak RSS starts at
/// its parent's high-water mark (Linux carries it across fork and exec), so the conversion's
/// memory must never be this process's (perf-db, Dec 17).
fn convert_in_child(from: &Path, to: &Path) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let s = Command::new(exe)
        .arg("pack-convert")
        .arg(from)
        .arg(to)
        .status()
        .map_err(|e| format!("pack-convert: {e}"))?;
    if s.success() {
        Ok(())
    } else {
        Err(format!(
            "pack-convert {} {}: {s}",
            from.display(),
            to.display()
        ))
    }
}

/// `cargo xtask pack-package DIR OUT` in a child process (its memory never this process's), then
/// the module packs under `DIR` removed: `OUT` alone holds the modules.
fn package_in_child(dir: &Path, out: &Path) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let tmp = out.with_extension("tmp");
    let s = Command::new(exe)
        .arg("pack-package")
        .arg(dir)
        .arg(&tmp)
        .status()
        .map_err(|e| format!("pack-package: {e}"))?;
    if !s.success() {
        return Err(format!("pack-package {}: {s}", dir.display()));
    }
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).map_err(|e| e.to_string())?.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "slean") {
                std::fs::remove_file(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            }
        }
    }
    std::fs::rename(&tmp, out).map_err(|e| format!("{}: {e}", out.display()))
}

/// The packages of a Lake workspace's `.lake/packages`, mathlib last, each `lib/lean` dir.
fn package_libs(packages: &Path) -> Vec<(String, PathBuf)> {
    let mut out = Vec::new();
    if let Ok(rd) = std::fs::read_dir(packages) {
        let mut names: Vec<String> = rd
            .flatten()
            .filter_map(|e| e.file_name().to_str().map(str::to_owned))
            .collect();
        names.sort_by_key(|n| (n == "mathlib", n.clone()));
        for n in names {
            let lib = packages.join(&n).join(".lake/build/lib/lean");
            if lib.is_dir() {
                out.push((n, lib));
            }
        }
    }
    out
}

/// A table row's cell: the run, or why there is none.
fn cell(r: &Result<Run, String>) -> String {
    match r {
        Ok(r) => {
            let mut c = format!(
                "{:.2} s, {:.2} G u, {:.2} G k, {:.0} MB",
                r.wall_s,
                r.instr_u as f64 / 1e9,
                r.instr_k as f64 / 1e9,
                r.rss_mb
            );
            if let Some((u, k, mb)) = r.forked {
                c.push_str(&format!(
                    "; forked: {u:.2} s user, {k:.2} s system, {mb:.0} MB"
                ));
            }
            c
        }
        Err(e) => format!(
            "n/a ({})",
            e.lines()
                .next()
                .unwrap_or("")
                .chars()
                .take(60)
                .collect::<String>()
        ),
    }
}

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let (mut mathlib, mut runs, mut work, mut only, mut slean_release, mut only_configs) = (
        None,
        3usize,
        root.join("target/pack-bench"),
        None,
        None,
        None::<String>,
    );
    while let Some(a) = args.next() {
        match a.as_str() {
            "--mathlib" => mathlib = args.next().map(PathBuf::from),
            "--runs" => runs = args.next().and_then(|s| s.parse().ok()).unwrap_or(runs),
            "--work" => work = args.next().map(PathBuf::from).unwrap_or(work),
            "--only" => only = args.next(),
            "--slean-release" => slean_release = args.next().map(PathBuf::from),
            "--configs" => only_configs = args.next(),
            _ => return Err(format!("pack-bench: unknown argument {a}\n{USAGE}")),
        }
    }
    let packages = mathlib.ok_or_else(|| format!("pack-bench: --mathlib DIR\n{USAGE}"))?;
    let want = |s: &str| only.as_deref().is_none_or(|o| o.split(',').any(|x| x == s));
    std::fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    let home = std::env::var_os("HOME")
        .map(PathBuf::from)
        .unwrap_or_default();
    let stock_tc = home.join(".elan/toolchains/leanprover--lean4---v4.36.0");
    let slean_tc = root.join("target/slean-toolchain");
    let libs = package_libs(&packages);
    if libs.is_empty() {
        return Err(format!(
            "{}: no package with a .lake/build/lib/lean",
            packages.display()
        ));
    }
    // The pack toolchain: slean's binary copied (its library is found beside it) and its library
    // as module packs; every package's library as module packs.
    let pack_tc = work.join("pack-toolchain");
    let pack_libs = work.join("pack-libs");
    // spec 017 FR53, FR54: the core as one package pack (`lib/lean/core.slean`), each package's
    // library as its own (`<pkg>.package.slean`): module packs converted, merged, then removed.
    if !pack_tc.join("lib/lean/core.slean").is_file() {
        let _ = std::fs::remove_dir_all(&pack_tc);
        let src_lib =
            std::fs::canonicalize(slean_tc.join("lib/lean")).map_err(|e| e.to_string())?;
        let lib = pack_tc.join("lib/lean");
        convert_in_child(&src_lib, &lib)?;
        package_in_child(&lib, &lib.join("core.slean"))?;
    }
    // The binary is slean's current one, copied each run.
    std::fs::create_dir_all(pack_tc.join("bin")).map_err(|e| e.to_string())?;
    let bin = std::fs::canonicalize(slean_tc.join("bin/lean"))
        .map_err(|e| format!("{}: {e}", slean_tc.display()))?;
    let _ = std::fs::remove_file(pack_tc.join("bin/lean"));
    std::fs::copy(&bin, pack_tc.join("bin/lean")).map_err(|e| e.to_string())?;
    for (n, lib) in &libs {
        let dest = pack_libs.join(n);
        let pkg = dest.join(format!("{n}.package.slean"));
        if !pkg.is_file() {
            let _ = std::fs::remove_dir_all(&dest);
            convert_in_child(lib, &dest)?;
            package_in_child(&dest, &pkg)?;
        }
    }
    let olean_path: Vec<PathBuf> = libs.iter().map(|(_, l)| l.clone()).collect();
    let pack_path: Vec<PathBuf> = libs.iter().map(|(n, _)| pack_libs.join(n)).collect();
    let cache = |n: &str| {
        vec![(
            "XDG_CACHE_HOME".to_string(),
            work.join(format!("cache-{n}"))
                .to_string_lossy()
                .into_owned(),
        )]
    };
    let configs = [
        Config {
            name: "stock",
            lean: stock_tc.join("bin/lean"),
            lean_path: olean_path.clone(),
            env: vec![],
            missing: (!stock_tc.join("bin/lean").is_file()).then(|| "no elan v4.36.0".into()),
        },
        Config {
            name: "slean",
            lean: slean_tc.join("bin/lean"),
            lean_path: olean_path.clone(),
            env: [cache("slean"), no_server()].concat(),
            missing: (!slean_tc.join("bin/lean").exists()).then(|| "run cargo xtask slean".into()),
        },
        Config {
            name: "pack (package packs)",
            lean: pack_tc.join("bin/lean"),
            lean_path: pack_path.clone(),
            env: [cache("pack"), no_server()].concat(),
            missing: None,
        },
        // spec 042 FR4: each `lean FILE.lean` forked from the fork server of the configuration's
        // environment (a runtime directory of its own, its runs' usage logged), started by its
        // first run.
        Config {
            name: "slean + server",
            lean: slean_tc.join("bin/lean"),
            lean_path: olean_path.clone(),
            env: [cache("slean"), server_env(&work, "slean")].concat(),
            missing: (!slean_tc.join("bin/lean").exists()).then(|| "run cargo xtask slean".into()),
        },
        Config {
            name: "pack + server",
            lean: pack_tc.join("bin/lean"),
            lean_path: pack_path.clone(),
            env: [cache("pack"), server_env(&work, "pack")].concat(),
            missing: None,
        },
    ];
    // `--configs stock,slean`: the others skipped (their cells say so).
    let mut configs = configs;
    if let Some(list) = &only_configs {
        for c in configs.iter_mut() {
            if c.missing.is_none() && !list.split(',').any(|n| c.name.starts_with(n)) {
                c.missing = Some("skipped: --configs".into());
            }
        }
    }
    let mut table = String::from("| scenario | ");
    table.push_str(
        &configs
            .iter()
            .map(|c| c.name)
            .collect::<Vec<_>>()
            .join(" | "),
    );
    table.push_str(" |\n|---|");
    table.push_str(&"---|".repeat(configs.len()));
    table.push('\n');
    // The scenarios that run no `lean FILE.lean` (the download, the language server, the stock
    // `.olean` edge, the kernel's check) are as without the fork server.
    let unserved = ["1.", "6.", "7.", "10."];
    let row = |label: &str, f: &dyn Fn(&Config) -> Result<Run, String>| -> String {
        let cells: Vec<String> = configs
            .iter()
            .map(|c| match &c.missing {
                Some(m) => format!("n/a ({m})"),
                None if served(c) && unserved.iter().any(|p| label.starts_with(p)) => {
                    "n/a (as without the server)".into()
                }
                None => cell(&f(c)),
            })
            .collect();
        println!("{label}: {}", cells.join(" | "));
        format!("| {label} | {} |\n", cells.join(" | "))
    };
    if want("1") {
        table.push_str(&scenario_1(
            &work,
            &configs,
            &row,
            &stock_tc.join("lib/lean"),
            &slean_tc.join("lib/lean"),
            &pack_tc.join("lib/lean"),
            &packages,
            &libs,
            &pack_libs,
            slean_release.as_deref(),
            runs,
        )?);
    }
    if want("2") {
        for (label, text) in [
            ("2. warm `import Lean`", "import Lean\n"),
            ("2. warm `import Mathlib`", "import Mathlib\n"),
        ] {
            let d = work.join("s2");
            std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
            let file = d.join("Bench.lean");
            std::fs::write(&file, text).map_err(|e| e.to_string())?;
            table.push_str(&row(label, &|c| {
                warm(c, &d, &["Bench.lean".into()], &[], runs)
            }));
        }
    }
    if want("3") {
        // A one-file compile of a Mathlib-sized module under its own name: written, then imported.
        let src = packages.join("mathlib/Mathlib/Order/Basic.lean");
        let text = std::fs::read_to_string(&src).map_err(|e| format!("{}: {e}", src.display()))?;
        let d = work.join("s3");
        std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
        std::fs::write(d.join("BenchMod.lean"), &text).map_err(|e| e.to_string())?;
        std::fs::write(d.join("Reload.lean"), "import BenchMod\n").map_err(|e| e.to_string())?;
        let out = |c: &Config| {
            if c.name == "stock" {
                "BenchMod.olean"
            } else {
                "BenchMod.slean"
            }
        };
        let tune = |c: &Config| {
            if c.name.starts_with("pack") {
                "slean-writer=pack"
            } else {
                ""
            }
        };
        table.push_str(&row("3. `lean -o` Mathlib.Order.Basic", &|c| {
            let env: Vec<(&str, &str)> = if tune(c).is_empty() {
                vec![]
            } else {
                vec![("SLEAN_TUNE", tune(c))]
            };
            measure(
                c,
                &d,
                &["-o".into(), out(c).into(), "BenchMod.lean".into()],
                &env,
            )
        }));
        let mut sizes = String::new();
        for c in &configs {
            if c.missing.is_some() {
                continue;
            }
            let env: Vec<(&str, &str)> = if tune(c).is_empty() {
                vec![]
            } else {
                vec![("SLEAN_TUNE", tune(c))]
            };
            let r = measure(
                c,
                &d,
                &["-o".into(), out(c).into(), "BenchMod.lean".into()],
                &env,
            );
            let size: u64 = std::fs::read_dir(&d)
                .map(|rd| {
                    rd.flatten()
                        .filter(|e| {
                            let n = e.file_name().to_string_lossy().into_owned();
                            n.starts_with("BenchMod.") && !n.ends_with(".lean")
                        })
                        .map(|e| e.metadata().map(|m| m.len()).unwrap_or(0))
                        .sum()
                })
                .unwrap_or(0);
            sizes.push_str(&format!(
                "{}: {:.2} MB{}; ",
                c.name,
                size as f64 / 1e6,
                if r.is_err() { " (failed)" } else { "" }
            ));
            let mut c2 = Config {
                name: c.name,
                lean: c.lean.clone(),
                lean_path: c.lean_path.clone(),
                env: c.env.clone(),
                missing: None,
            };
            c2.lean_path.insert(0, d.clone());
            let reload = warm(&c2, &d, &["Reload.lean".into()], &[], runs);
            sizes.push_str(&format!("reload {}; ", cell(&reload)));
            // the module's files go before the next configuration writes its own
            if let Ok(rd) = std::fs::read_dir(&d) {
                for e in rd.flatten() {
                    let n = e.file_name().to_string_lossy().into_owned();
                    if n.starts_with("BenchMod.") && !n.ends_with(".lean") {
                        let _ = std::fs::remove_file(e.path());
                    }
                }
            }
        }
        table.push_str(&format!("| 3. output size, reload | {sizes} |\n"));
        println!("3. output size, reload: {sizes}");
    }
    if want("4") {
        table.push_str(&scenario_4(&work, &row, &packages, runs)?);
    }
    if want("5") {
        table.push_str(&scenario_5(&work, &row, &packages, runs)?);
    }
    if want("6") {
        table.push_str(&scenario_6(&configs));
    }
    if want("8") {
        table.push_str(&scenario_8(&work, &row, &packages, runs)?);
    }
    if want("9") {
        table.push_str(&scenario_9(&work, &row, runs)?);
    }
    if want("10") {
        table.push_str(&scenario_10(
            &work, &configs, &row, &stock_tc, &slean_tc, &pack_tc, &libs,
        )?);
    }
    if want("7") {
        // Foreign `.olean` files read cold: a fresh cache directory, so slean walks every region
        // (spec 017 FR22) on its first import.
        let d = work.join("s7");
        std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
        std::fs::write(d.join("Bench.lean"), "import Mathlib\n").map_err(|e| e.to_string())?;
        table.push_str(&row("7. cold `import Mathlib` (fresh cache)", &|c| {
            let fresh = work.join(format!(
                "cache-cold-{}-{}",
                c.name.replace(' ', "_"),
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&fresh);
            let r = measure(
                c,
                &d,
                &["Bench.lean".into()],
                &[("XDG_CACHE_HOME", fresh.to_string_lossy().as_ref())],
            );
            let _ = std::fs::remove_dir_all(&fresh);
            r
        }));
        // `SLEAN_OLEAN=1` export of a module (stock writes `.olean` anyway).
        std::fs::write(
            d.join("BenchMod.lean"),
            std::fs::read_to_string(packages.join("mathlib/Mathlib/Order/Basic.lean"))
                .map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        table.push_str(&row("7. `SLEAN_OLEAN=1 lean -o X.olean`", &|c| {
            measure(
                c,
                &d,
                &["-o".into(), "BenchMod.olean".into(), "BenchMod.lean".into()],
                &[("SLEAN_OLEAN", "1")],
            )
        }));
    }
    // The module files each configuration reads (the core's and the packages'), and the caches
    // its runs above left (regions, import images, proofs).
    let mb = |b: u64| format!("{:.0} MB", b as f64 / 1e6);
    let olean_core = module_bytes(&stock_tc.join("lib/lean"));
    let olean_pkgs: u64 = olean_path.iter().map(|p| module_bytes(p)).sum();
    let pack_core = module_bytes(&pack_tc.join("lib/lean"));
    let pack_pkgs = module_bytes(&pack_libs);
    table.push_str(&format!(
        "| disk: module files (core + packages) + caches | {} + {} | {} + {} + caches {} | {} + {} + caches {} | as slean | as the pack |\n",
        mb(olean_core),
        mb(olean_pkgs),
        mb(module_bytes(&slean_tc.join("lib/lean"))),
        mb(olean_pkgs),
        mb(du(&work.join("cache-slean"))),
        mb(pack_core),
        mb(pack_pkgs),
        mb(du(&work.join("cache-pack"))),
    ));
    println!("\n{table}");
    std::fs::write(work.join("table.md"), &table).map_err(|e| e.to_string())?;
    stop_servers(&work);
    Ok(())
}

/// The module part files under `lib`, relative to it and sorted: what a library ships.
fn module_part_files(lib: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![PathBuf::new()];
    while let Some(rel) = stack.pop() {
        let Ok(rd) = std::fs::read_dir(lib.join(&rel)) else {
            continue;
        };
        for e in rd.flatten() {
            let r = rel.join(e.file_name());
            let n = e.file_name().to_string_lossy().into_owned();
            match std::fs::metadata(e.path()) {
                Ok(m) if m.is_dir() => stack.push(r),
                Ok(m)
                    if m.is_file()
                        && [
                            ".olean",
                            ".olean.server",
                            ".olean.private",
                            ".ir",
                            ".ir.sig",
                        ]
                        .iter()
                        .any(|s| n.ends_with(s)) =>
                {
                    out.push(r)
                }
                _ => {}
            }
        }
    }
    out.sort();
    out
}

/// `files` (relative to `base`) as one tar of zstd -19 at `out`, made once.
fn tar_zst(base: &Path, files: &[PathBuf], out: &Path) -> Result<(), String> {
    if out.is_file() {
        return Ok(());
    }
    let list = out.with_extension("list");
    let text: String = files.iter().map(|f| format!("{}\n", f.display())).collect();
    std::fs::write(&list, text).map_err(|e| format!("{}: {e}", list.display()))?;
    let tmp = out.with_extension("part");
    let st = Command::new("tar")
        .arg("--dereference")
        .arg("-C")
        .arg(base)
        .args(["-I", "zstd -19 -T0", "-cf"])
        .arg(&tmp)
        .arg("-T")
        .arg(&list)
        .status()
        .map_err(|e| format!("tar: {e}"))?;
    if !st.success() {
        return Err(format!("tar of {}: {st}", base.display()));
    }
    std::fs::rename(&tmp, out).map_err(|e| e.to_string())
}

/// Scenario 1 (perf-db): what a user downloads and unpacks for the core's library and for
/// Mathlib's with its dependencies. Stock and slean ship module files, measured as one tar of
/// zstd -19 (as Lean's release archives and Mathlib's cache compress them) unpacked by `tar`;
/// the pack ships one compact package pack (spec 017 FR52, FR53) unpacked by `pack-unpack`
/// (this xtask's build). The cold first import after it is scenario 7's.
#[allow(clippy::too_many_arguments)]
fn scenario_1(
    work: &Path,
    configs: &[Config],
    row: &dyn Fn(&str, &dyn Fn(&Config) -> Result<Run, String>) -> String,
    stock_lib: &Path,
    slean_lib: &Path,
    pack_core: &Path,
    packages: &Path,
    libs: &[(String, PathBuf)],
    pack_libs: &Path,
    slean_release: Option<&Path>,
    runs: usize,
) -> Result<String, String> {
    let d = work.join("s1");
    std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
    // What slean's release archive ships for the core (spec 017 FR45: one value store, read as it
    // is, whose first import fills the region cache: scenario 7), when one is given.
    let store = match slean_release {
        Some(archive) => {
            let out = d.join("slean-release");
            let store = out.join("core.store.slean");
            if !store.is_file() {
                std::fs::create_dir_all(&out).map_err(|e| e.to_string())?;
                let st = Command::new("tar")
                    .arg("-C")
                    .arg(&out)
                    .args(["-I", "zstd", "-xf"])
                    .arg(archive)
                    .args([
                        "--wildcards",
                        "--strip-components=3",
                        "*/lib/lean/.store.slean",
                    ])
                    .status()
                    .map_err(|e| format!("tar: {e}"))?;
                if !st.success() {
                    return Err(format!("{}: no lib/lean/.store.slean", archive.display()));
                }
                std::fs::rename(out.join(".store.slean"), &store).map_err(|e| e.to_string())?;
            }
            Some(store)
        }
        None => None,
    };
    // The downloads, each made once.
    let stock_core = d.join("stock-core.tar.zst");
    tar_zst(stock_lib, &module_part_files(stock_lib), &stock_core)?;
    let slean_core = d.join("slean-core.tar.zst");
    tar_zst(slean_lib, &module_part_files(slean_lib), &slean_core)?;
    let olean_pkgs = d.join("packages.tar.zst");
    let mut files = Vec::new();
    for (_, lib) in libs {
        let rel = lib.strip_prefix(packages).map_err(|e| e.to_string())?;
        files.extend(module_part_files(lib).into_iter().map(|f| rel.join(f)));
    }
    tar_zst(packages, &files, &olean_pkgs)?;
    let pack = |from: &Path, name: &str| -> Result<PathBuf, String> {
        let compact = d.join(format!("{name}.cspk"));
        if !compact.is_file() {
            // In a process of its own: a child's peak RSS starts at its parent's (Linux keeps the
            // mm's high-water mark across fork and exec), so this process stays small for the
            // rows measured after it.
            let exe = std::env::current_exe().map_err(|e| e.to_string())?;
            let st = Command::new(exe)
                .arg("pack-package")
                .arg(from)
                .arg(d.join(format!("{name}.slean")))
                .arg("--compact")
                .arg(&compact)
                .status()
                .map_err(|e| format!("pack-package: {e}"))?;
            if !st.success() {
                return Err(format!("pack-package of {}: {st}", from.display()));
            }
        }
        Ok(compact)
    };
    let pack_core_c = pack(pack_core, "pack-core")?;
    let pack_pkgs_c = pack(pack_libs, "pack-packages")?;
    let size = |p: &Path| std::fs::metadata(p).map(|m| m.len()).unwrap_or(0) as f64 / 1e6;
    let mut out = String::new();
    for (what, stock, slean, packed) in [
        ("core", &stock_core, &slean_core, &pack_core_c),
        (
            "Mathlib + dependencies",
            &olean_pkgs,
            &olean_pkgs,
            &pack_pkgs_c,
        ),
    ] {
        let cells: Vec<String> = configs
            .iter()
            .map(|c| match &c.missing {
                Some(m) => format!("n/a ({m})"),
                None if c.name == "stock" => format!("{:.1} MB", size(stock)),
                None if c.name == "slean" => match (&store, what) {
                    (Some(s), "core") => format!(
                        "{:.1} MB (its release's `.store.slean`; as module files {:.1} MB)",
                        size(s),
                        size(slean)
                    ),
                    _ => format!("{:.1} MB", size(slean)),
                },
                None => format!("{:.1} MB (compact package pack)", size(packed)),
            })
            .collect();
        println!("1. download, {what}: {}", cells.join(" | "));
        out.push_str(&format!(
            "| 1. download, {what} | {} |\n",
            cells.join(" | ")
        ));
        let unpack = |c: &Config| -> Result<Run, String> {
            if c.name == "slean" && what == "core" && store.is_some() {
                return Err(
                    "none: read as it is, its first import fills the region cache (7)".into(),
                );
            }
            let dest = d.join(format!("unpack-{}", c.name.replace(' ', "_")));
            let (program, args): (PathBuf, Vec<String>) = if c.name.starts_with("pack") {
                (
                    std::env::current_exe().map_err(|e| e.to_string())?,
                    vec![
                        "pack-unpack".into(),
                        packed.to_string_lossy().into_owned(),
                        "lib.slean".into(),
                    ],
                )
            } else {
                let archive = if c.name == "stock" { stock } else { slean };
                (
                    PathBuf::from("tar"),
                    vec![
                        "-I".into(),
                        "zstd".into(),
                        "-xf".into(),
                        archive.to_string_lossy().into_owned(),
                    ],
                )
            };
            // Each run unpacks into an empty directory.
            let r = median_of(runs, &|| {
                let _ = std::fs::remove_dir_all(&dest);
                std::fs::create_dir_all(&dest).map_err(|e| e.to_string())?;
                measure_program(c.name, &program, &dest, &args, &[])
            });
            let _ = std::fs::remove_dir_all(&dest);
            r
        };
        out.push_str(&row(
            &format!("1. unpack, {what} (`tar`; the pack: `pack-unpack` of this xtask's build)"),
            &unpack,
        ));
    }
    Ok(out)
}

/// Scenario 5 (perf-db): the elaboration hot path: a sample of Mathlib's own files elaborated
/// again (`lean FILE`, each importing what it imports), one run each, summed: wall,
/// instructions, and the largest peak RSS.
fn scenario_5(
    work: &Path,
    row: &dyn Fn(&str, &dyn Fn(&Config) -> Result<Run, String>) -> String,
    packages: &Path,
    runs: usize,
) -> Result<String, String> {
    let sample = [
        "Mathlib/Order/Basic.lean",
        "Mathlib/Algebra/Group/Basic.lean",
        "Mathlib/Logic/Equiv/Defs.lean",
        "Mathlib/Data/Nat/Prime/Basic.lean",
        "Mathlib/Topology/Basic.lean",
    ];
    let d = work.join("s5");
    std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
    let mut files = Vec::new();
    for (i, f) in sample.iter().enumerate() {
        let src = packages.join("mathlib").join(f);
        if let Ok(text) = std::fs::read_to_string(&src) {
            let name = format!("Sample{i}.lean");
            std::fs::write(d.join(&name), text).map_err(|e| e.to_string())?;
            files.push(name);
        }
    }
    if files.is_empty() {
        return Err(format!("{}: none of the sample", packages.display()));
    }
    let label = format!("5. elaborate {} Mathlib files (sum)", files.len());
    Ok(row(&label, &|c| {
        // Warm: the median of `runs` rounds after one (the caches a first run fills, filled).
        median_of(runs, &|| {
            let mut total = Run::default();
            for f in &files {
                let r = measure(c, &d, std::slice::from_ref(f), NO_PROOF_CACHE)?;
                total.wall_s += r.wall_s;
                total.instr_u += r.instr_u;
                total.instr_k += r.instr_k;
                total.rss_mb = total.rss_mb.max(r.rss_mb);
            }
            Ok(total)
        })
    }))
}

/// Scenario 6 (perf-db): the language server with five files open that `import Mathlib` (five
/// editor tabs; `ide_measure`, spec 042): the time until every file's `#check` answered,
/// and then the memory of the server and its workers (Pss and Rss summed over its processes).
fn scenario_6(configs: &[Config]) -> String {
    let cells: Vec<String> = configs
        .iter()
        .map(|c| {
            if let Some(m) = &c.missing {
                return format!("n/a ({m})");
            }
            if served(c) {
                return "n/a (as without the server)".into();
            }
            let lp = match std::env::join_paths(&c.lean_path) {
                Ok(p) => p.to_string_lossy().into_owned(),
                Err(e) => return format!("n/a ({e})"),
            };
            let mut env = vec![("LEAN_PATH".to_string(), lp)];
            env.extend(c.env.iter().cloned());
            // Warm: one session first (the caches a first import fills, filled).
            let _ = ide_measure(&c.lean, &env, 5, "import Mathlib", None, false);
            match ide_measure(&c.lean, &env, 5, "import Mathlib", None, false) {
                Ok(m) => format!(
                    "ready {:.1} s, Pss {} MiB, Rss {} MiB, {} processes",
                    m.ready_s,
                    m.pss_kib / 1024,
                    m.rss_kib / 1024,
                    m.processes
                ),
                Err(e) => format!(
                    "n/a ({})",
                    e.lines()
                        .next()
                        .unwrap_or("")
                        .chars()
                        .take(60)
                        .collect::<String>()
                ),
            }
        })
        .collect();
    println!("6. LSP, five `import Mathlib` files: {}", cells.join(" | "));
    format!(
        "| 6. LSP, five `import Mathlib` files | {} |\n",
        cells.join(" | ")
    )
}

/// Scenario 4 (perf-db): a parallel build's workers: eight `lean` processes at once, each
/// elaborating one of Mathlib's files (what `lake build -j 8` runs once its dependencies are
/// built), timed until the last exits: wall, the instructions of all eight, and the sum of their
/// peak RSS (the memory a parallel build needs when nothing is shared between its workers).
fn scenario_4(
    work: &Path,
    row: &dyn Fn(&str, &dyn Fn(&Config) -> Result<Run, String>) -> String,
    packages: &Path,
    runs: usize,
) -> Result<String, String> {
    let sample = [
        "Mathlib/Order/Basic.lean",
        "Mathlib/Algebra/Group/Basic.lean",
        "Mathlib/Logic/Equiv/Defs.lean",
        "Mathlib/Data/Nat/Prime/Basic.lean",
        "Mathlib/Topology/Basic.lean",
        "Mathlib/Order/Lattice.lean",
        "Mathlib/Data/Set/Basic.lean",
        "Mathlib/Algebra/Ring/Basic.lean",
    ];
    let d = work.join("s4");
    std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
    let mut files = Vec::new();
    for (i, f) in sample.iter().enumerate() {
        let src = packages.join("mathlib").join(f);
        if let Ok(text) = std::fs::read_to_string(&src) {
            let name = format!("Worker{i}.lean");
            std::fs::write(d.join(&name), text).map_err(|e| e.to_string())?;
            files.push(name);
        }
    }
    let label = format!(
        "4. {} `lean` at once (a `lake build -j {}`'s workers; RSS summed)",
        files.len(),
        files.len()
    );
    Ok(row(&label, &|c| {
        median_of(runs, &|| eight_at_once(c, &d, &files))
    }))
}

/// Scenario 4's round: every file of `files` elaborated at once, one `lean` each.
fn eight_at_once(c: &Config, d: &Path, files: &[String]) -> Result<Run, String> {
    let start = Instant::now();
    let runs: Vec<Result<Run, String>> = std::thread::scope(|s| {
        let hs: Vec<_> = files
            .iter()
            .map(|f| s.spawn(|| measure(c, d, std::slice::from_ref(f), NO_PROOF_CACHE)))
            .collect();
        hs.into_iter()
            .map(|h| {
                h.join()
                    .unwrap_or_else(|_| Err("a worker thread panicked".into()))
            })
            .collect()
    });
    let mut total = Run {
        wall_s: start.elapsed().as_secs_f64(),
        ..Run::default()
    };
    for r in runs {
        let r = r?;
        total.instr_u += r.instr_u;
        total.instr_k += r.instr_k;
        total.rss_mb += r.rss_mb;
    }
    Ok(total)
}

/// Scenario 9 (perf-db): one process checking many proofs: a file with `import Mathlib` and 100
/// short theorems (`THEOREMS`, each under 100 / 60 names), elaborated by one
/// `lean`: what a prover harness's batch costs (the import once, then the checks); warm, the
/// median of the rounds after a warm-up.
fn scenario_9(
    work: &Path,
    row: &dyn Fn(&str, &dyn Fn(&Config) -> Result<Run, String>) -> String,
    runs: usize,
) -> Result<String, String> {
    let d = work.join("s9");
    std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
    let mut text = String::from("import Mathlib\n\n");
    let theorems = THEOREMS;
    for i in 0..100 {
        let t = theorems[i % theorems.len()];
        // `theorem tNN ...` under a name of its own
        let named = t.replacen("theorem ", &format!("theorem c{i}_"), 1);
        text.push_str(&named);
        text.push_str("\n\n");
    }
    std::fs::write(d.join("Checks.lean"), text).map_err(|e| e.to_string())?;
    Ok(row(
        "9. 100 proof checks in one `lean` (`import Mathlib` once)",
        &|c| {
            median_of(runs, &|| {
                measure(c, &d, &["Checks.lean".into()], NO_PROOF_CACHE)
            })
        },
    ))
}

/// Scenario 10 (spec 017 FR55): the kernel checking every declaration of the core (`Lake`'s
/// closure) and of Mathlib's closure, standalone, on RAYON_NUM_THREADS threads (default 24):
/// stock's `leanchecker --fresh` (one thread: its replay), slean's `kcheck --olean` over the
/// `.olean` files, and the pack's `kcheck --olean --pack` over the core's package pack and over
/// one package pack of Mathlib's whole closure (made once under the work directory), whose
/// expression rows the kernel reads in place.
#[allow(clippy::too_many_arguments)]
fn scenario_10(
    work: &Path,
    configs: &[Config],
    row: &dyn Fn(&str, &dyn Fn(&Config) -> Result<Run, String>) -> String,
    stock_tc: &Path,
    slean_tc: &Path,
    pack_tc: &Path,
    libs: &[(String, PathBuf)],
) -> Result<String, String> {
    let threads = std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "24".into());
    let d = work.join("s10");
    std::fs::create_dir_all(&d).map_err(|e| e.to_string())?;
    // The pack toolchain's `kcheck`: its `lean`, run under that name.
    let kcheck = pack_tc.join("bin/kcheck");
    if !kcheck.exists() {
        crate::util::symlink_any(Path::new("lean"), &kcheck).map_err(|e| e.to_string())?;
    }
    let closure = work.join("closure.slean");
    if configs
        .iter()
        .any(|c| c.name.starts_with("pack") && c.missing.is_none())
        && !closure.is_file()
    {
        let mods = work.join("closure-modules");
        let _ = std::fs::remove_dir_all(&mods);
        let core = std::fs::canonicalize(slean_tc.join("lib/lean")).map_err(|e| e.to_string())?;
        convert_in_child(&core, &mods)?;
        for (_, lib) in libs {
            convert_in_child(lib, &mods)?;
        }
        package_in_child(&mods, &closure)?;
        std::fs::remove_dir_all(&mods).map_err(|e| e.to_string())?;
    }
    let stock_lib = stock_tc.join("lib/lean");
    let slean_lib = std::fs::canonicalize(slean_tc.join("lib/lean")).map_err(|e| e.to_string())?;
    let lean_path = |dirs: &[&Path]| -> Result<Vec<(String, String)>, String> {
        let lp = std::env::join_paths(dirs).map_err(|e| e.to_string())?;
        Ok(vec![(
            "LEAN_PATH".into(),
            lp.to_string_lossy().into_owned(),
        )])
    };
    let mut out = String::new();
    for (label, module, roots, pack) in [
        (
            "10. kernel check, the core",
            "Lake",
            "Init,Std,Lean,Lake",
            pack_tc.join("lib/lean/core.slean"),
        ),
        (
            "10. kernel check, Mathlib's closure",
            "Mathlib",
            "Mathlib",
            closure.clone(),
        ),
    ] {
        out.push_str(&row(label, &|c| {
            if c.name == "stock" {
                let mut dirs: Vec<&Path> = vec![&stock_lib];
                if module == "Mathlib" {
                    dirs.extend(libs.iter().map(|(_, l)| l.as_path()));
                }
                measure_program(
                    c.name,
                    &stock_tc.join("bin/leanchecker"),
                    &d,
                    &["--fresh".into(), module.into()],
                    &lean_path(&dirs)?,
                )
            } else if c.name.starts_with("pack") {
                measure_program(
                    c.name,
                    &kcheck,
                    &d,
                    &[
                        "--olean".into(),
                        format!("--pack={}", pack.display()),
                        "-j".into(),
                        threads.clone(),
                    ],
                    &[],
                )
            } else {
                let mut args = vec![
                    "--olean".into(),
                    format!("--roots={roots}"),
                    slean_lib.to_string_lossy().into_owned(),
                ];
                if module == "Mathlib" {
                    args.extend(libs.iter().map(|(_, l)| l.to_string_lossy().into_owned()));
                }
                args.extend(["-j".into(), threads.clone()]);
                measure_program(c.name, &c.lean.with_file_name("kcheck"), &d, &args, &[])
            }
        }));
    }
    Ok(out)
}

/// The Lake binary of a configuration: its `lean`'s.
fn lake_of(c: &Config) -> PathBuf {
    c.lean.with_file_name("lake")
}

/// Scenario 8 (perf-db): an incremental `lake build` in a project that requires Mathlib: one
/// library whose module imports Mathlib, its packages a copy (reflinked) of the benchmark's own,
/// built once; then a no-op `lake build` (every module's trace checked), and a rebuild after an
/// edit of the one module (its import and its elaboration again). One project per
/// configuration, so that no configuration's traces are another's.
fn scenario_8(
    work: &Path,
    row: &dyn Fn(&str, &dyn Fn(&Config) -> Result<Run, String>) -> String,
    packages: &Path,
    runs: usize,
) -> Result<String, String> {
    let manifest = packages
        .parent()
        .and_then(|lake| lake.parent())
        .map(|p| p.join("lake-manifest.json"))
        .filter(|m| m.is_file())
        .ok_or_else(|| format!("{}: no lake-manifest.json beside it", packages.display()))?;
    let project = |c: &Config| -> Result<PathBuf, String> {
        let p = work
            .join("s8")
            .join(c.name.replace([' ', '(', ')', ','], "_"));
        // Built once: its module's `.olean` (Lean's, `SLEAN_OLEAN=1`) or `.slean` (slean's native
        // build).
        let lib = p.join(".lake/build/lib/lean/Bench");
        if lib.join("Basic.olean").is_file() || lib.join("Basic.slean").is_file() {
            return Ok(p);
        }
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(p.join(".lake")).map_err(|e| e.to_string())?;
        std::fs::create_dir_all(p.join("Bench")).map_err(|e| e.to_string())?;
        let st = Command::new("cp")
            .args(["-a", "--reflink=auto"])
            .arg(packages)
            .arg(p.join(".lake/packages"))
            .status()
            .map_err(|e| format!("cp: {e}"))?;
        if !st.success() {
            return Err(format!("copying {}: {st}", packages.display()));
        }
        // The workspace's manifest, its root package renamed (the packages' entries as they are).
        let text = std::fs::read_to_string(&manifest).map_err(|e| e.to_string())?;
        let mut m: serde_json::Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
        m["name"] = serde_json::Value::String("bench".into());
        std::fs::write(
            p.join("lake-manifest.json"),
            serde_json::to_string_pretty(&m).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())?;
        std::fs::write(
            p.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\n\nrequire mathlib from git\n  \"https://github.com/leanprover-community/mathlib4.git\" @ \"v4.36.0\"\n\npackage bench\n\n@[default_target] lean_lib Bench\n",
        )
        .map_err(|e| e.to_string())?;
        std::fs::write(p.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")
            .map_err(|e| e.to_string())?;
        std::fs::write(p.join("Bench.lean"), "import Bench.Basic\n").map_err(|e| e.to_string())?;
        std::fs::write(p.join("Bench/Basic.lean"), basic(0)).map_err(|e| e.to_string())?;
        // The one module built once (Mathlib's modules are up to date), within the time limit:
        // a toolchain that would rebuild the packages cannot run this scenario.
        measure_program(c.name, &lake_of(c), &p, &["build".into()], &c.env).map_err(|e| {
            println!("8. {}'s first build failed:\n{e}", c.name);
            format!("its first build: {}", e.lines().next().unwrap_or_default())
        })?;
        Ok(p)
    };
    fn basic(edit: usize) -> String {
        format!(
            "import Mathlib\n\ntheorem bench_edit_{edit} (a b : ℕ) : a + b = b + a := by omega\n"
        )
    }
    let no_op = row(
        "8. no-op `lake build` (a project requiring Mathlib)",
        &|c| {
            if c.name.starts_with("pack") {
                return Err("Lake reads no module packs yet".into());
            }
            let p = project(c)?;
            median_of(runs, &|| {
                measure_program(c.name, &lake_of(c), &p, &["build".into()], &c.env)
            })
        },
    );
    let edit = row("8. `lake build` after a 1-file edit", &|c| {
        if c.name.starts_with("pack") {
            return Err("Lake reads no module packs yet".into());
        }
        let p = project(c)?;
        let k = std::cell::Cell::new(0usize);
        let r = median_of(runs, &|| {
            k.set(k.get() + 1);
            std::fs::write(p.join("Bench/Basic.lean"), basic(k.get()))
                .map_err(|e| e.to_string())?;
            measure_program(c.name, &lake_of(c), &p, &["build".into()], &c.env)
        });
        let _ = std::fs::write(p.join("Bench/Basic.lean"), basic(0));
        r
    });
    Ok(format!("{no_op}{edit}"))
}

/// What an elaboration row runs under: slean's proof-term cache off (spec 017 FR48: on by default
/// in batch elaboration), so that a warm round checks its proofs again rather than finding them
/// cached; stock Lean has no such cache and ignores it.
const NO_PROOF_CACHE: &[(&str, &str)] = &[("SLEAN_PROOF_CACHE", "0")];

// The language server's memory with K files open (formerly `xtask ide-mem`) and the short
// theorems scenario 9 checks (formerly `xtask repl bench`'s): benchmarks of the whole toolchain
// now live in vjeux/lean-bench (its lsp-open-mathlib and repl-mathlib).

/// The theorems of the `theorems` workloads: short goals across Mathlib's usual tactics.
const THEOREMS: &[&str] = &[
    "theorem t01 (a b : ℕ) : a + b = b + a := by omega",
    "theorem t02 (a b c : ℕ) : a * (b + c) = a * b + a * c := by ring",
    "theorem t03 (x : ℝ) (h : 0 < x) : 0 < x ^ 2 := by positivity",
    "theorem t04 (x y : ℝ) (h : x < y) : x < y + 1 := by linarith",
    "theorem t05 : (2 : ℝ) + 2 = 4 := by norm_num",
    "theorem t06 (n : ℕ) (h : n % 2 = 1) : n ≠ 0 := by omega",
    "theorem t07 (x : ℝ) : x ^ 2 - 2 * x + 1 ≥ 0 := by nlinarith [sq_nonneg (x - 1)]",
    "theorem t08 (s t : Set ℕ) : s ∩ t ⊆ s := Set.inter_subset_left",
    "theorem t09 (l : List ℕ) : (l ++ []).length = l.length := by simp",
    "theorem t10 (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩",
    "theorem t11 (a b : ℤ) (h : a = b) : a + 1 = b + 1 := by rw [h]",
    "theorem t12 : Nat.Prime 97 := by norm_num",
    "theorem t13 (x : ℝ) (hx : 2 ≤ x) : 4 ≤ x ^ 2 := by nlinarith",
    "theorem t14 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb",
    "theorem t15 (f : ℕ → ℕ) (hf : ∀ n, f n = n + 1) : f 3 = 4 := by simp [hf]",
    "theorem t16 : (Finset.range 10).sum id = 45 := by decide",
    "theorem t17 (a : ℤ) : a ^ 2 ≥ 0 := by positivity",
    "theorem t18 (x y : ℝ) (h₁ : x + y = 10) (h₂ : x - y = 2) : x = 6 := by linarith",
    "theorem t19 (n : ℕ) : n * 2 % 2 = 0 := by omega",
    "theorem t20 (a b : ℚ) (h : a < b) : (a + b) / 2 < b := by linarith",
    "theorem t21 (x : ℝ) (h : x ^ 2 = 4) (hx : 0 < x) : x = 2 := by nlinarith [sq_nonneg (x - 2), sq_nonneg (x + 2)]",
    "theorem t22 (a b c : ℝ) : a * b * c = c * b * a := by ring",
    "theorem t23 (z : ℂ) : z + 0 = z := by simp",
    "theorem t24 (n : ℕ) (hn : 0 < n) : 1 ≤ n := hn",
    "theorem t25 (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x",
    "theorem t26 (a b : ℕ) (h : a ≤ b) : a < b + 1 := by omega",
    "theorem t27 (x : ℝ) (h : 0 ≤ x) : Real.sqrt (x ^ 2) = x := Real.sqrt_sq h",
    "theorem t28 (l : List ℕ) : l.reverse.reverse = l := by simp",
    "theorem t29 (p : Prop) : p ∨ ¬p := em p",
    "theorem t30 (a b : ℝ) (hab : a < b) : ¬ (b < a) := by linarith",
    "theorem t31 (x : ℝ) (hx : 0 < x) : x / x = 1 := div_self (ne_of_gt hx)",
    "theorem t32 (m n : ℕ) (h : m ∣ n) (hn : n ∣ m) : m = n := Nat.dvd_antisymm h hn",
    "theorem t33 (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring",
    "theorem t34 (s : Finset ℕ) (h : s = {1, 2, 3}) : s.card = 3 := by subst h; rfl",
    "theorem t35 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < x * y + x := by positivity",
    "theorem t36 : (7 : ℤ) ∣ 49 := by norm_num",
    "theorem t37 (n : ℕ) : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n",
    "theorem t38 (a b : ℕ) (h₁ : a + b = 7) (h₂ : a = 3) : b = 4 := by omega",
    "theorem t39 (x : ℝ) (h : 3 * x + 2 = 11) : x = 3 := by linarith",
    "theorem t40 (f : ℝ → ℝ) (hf : ∀ x, f x = 2 * x) : f 5 = 10 := by rw [hf]; norm_num",
    "theorem t41 (A B : Set ℕ) (h : A ⊆ B) (x : ℕ) (hx : x ∈ A) : x ∈ B := h hx",
    "theorem t42 (a : ℝ) (h : a ^ 2 = 0) : a = 0 := by nlinarith [sq_nonneg a]",
    "theorem t43 (n : ℕ) (h : 3 ≤ n) : 9 ≤ n ^ 2 := by nlinarith",
    "theorem t44 (a b : ℝ) (h : a = 2 * b) (hb : b = 3) : a = 6 := by subst hb; linarith",
    "theorem t45 (q : ℚ) (h : 2 * q = 1) : q = 1 / 2 := by linarith",
    "theorem t46 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)",
    "theorem t47 (x : ℕ) (h : x + 3 = 5) : x = 2 := by omega",
    "theorem t48 (a b c : ℝ) (h₁ : a < b) (h₂ : b < c) : a < c := lt_trans h₁ h₂",
    "theorem t49 (s : Set ℝ) (hs : s = Set.Icc 0 1) : (1 / 2 : ℝ) ∈ s := by subst hs; constructor <;> norm_num",
    "theorem t50 (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring",
    "theorem t51 (x y : ℤ) (h : x - y = 3) (h' : x + y = 7) : x = 5 := by omega",
    "theorem t52 (a : ℝ) (ha : 1 < a) : 0 < Real.log a := Real.log_pos ha",
    "theorem t53 (x : ℝ) : |x| ≥ 0 := abs_nonneg x",
    "theorem t54 (a b : ℝ) (h : |a - b| < 1) : a < b + 1 := by linarith [le_abs_self (a - b)]",
    "theorem t55 (n : ℕ) (hn : n % 4 = 3) : n % 2 = 1 := by omega",
    "theorem t56 (z : ℂ) (h : z = 1 + Complex.I) : z.re = 1 := by subst h; simp",
    "theorem t57 (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x) = x := Real.exp_log hx",
    "theorem t58 (a b : ℕ) : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b",
    "theorem t59 (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := fun hp => hqr (hpq hp)",
    "theorem t60 (x : ℝ) (h₀ : x ≠ 0) : x ^ 2 > 0 := by positivity",
];

/// What [`measure`] found: the time until every file's `#check` answered, the processes then,
/// and their memory (KiB).
struct IdeMem {
    ready_s: f64,
    processes: usize,
    pss_kib: u64,
    rss_kib: u64,
}

/// The language server `bin` (its environment `env`: `LEAN_PATH`, ...) with `files` files open
/// that each import `header`, measured once every file's `#check` answered.
fn ide_measure(
    bin: &std::path::Path,
    env: &[(String, String)],
    files: usize,
    header: &str,
    stagger: Option<u64>,
    verbose: bool,
) -> Result<IdeMem, String> {
    let dir = std::env::temp_dir().join(format!("slean-ide-mem-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let log = dir.join("server.log");
    let mut lsp = Lsp::start(bin, &[], &dir, env, Some(&log))?;
    let timeout = Duration::from_secs(600);
    lsp.initialize(&dir, timeout)?;
    let start = Instant::now();
    let mut uris = BTreeSet::new();
    let mut done = BTreeSet::new();
    for i in 0..files {
        // `--stagger S`: the first file alone, then the others S seconds after its #check answered
        // (the zygote imports a header after the first worker did; spec 042 FR2).
        if i == 1
            && let Some(s) = stagger
        {
            wait_checked(
                &mut lsp,
                &uris,
                &mut done,
                Instant::now() + timeout,
                verbose,
            )?;
            std::thread::sleep(Duration::from_secs(s));
        }
        let path = dir.join(format!("F{i}.lean"));
        let text = format!("{header}\n#check ({i} : Nat)\n");
        std::fs::write(&path, &text).map_err(|e| format!("{}: {e}", path.display()))?;
        let uri = format!("file://{}", path.display());
        lsp.notify(
            "textDocument/didOpen",
            json!({"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}),
        )?;
        uris.insert(uri);
    }
    // Every file's `#check` answered: its header imported and its command elaborated.
    wait_checked(
        &mut lsp,
        &uris,
        &mut done,
        Instant::now() + timeout,
        verbose,
    )?;
    let ready = start.elapsed();
    // Let the workers' background tasks settle before measuring.
    std::thread::sleep(Duration::from_secs(3));
    let server = lsp.pid();
    let tree = process_tree(server);
    let (mut pss, mut rss) = (0u64, 0u64);
    let mut kinds: std::collections::BTreeMap<&str, (usize, u64, u64)> = Default::default();
    for &p in &tree {
        let m = process_mem(p);
        pss += m.pss;
        rss += m.rss;
        let cmdline = std::fs::read(format!("/proc/{p}/cmdline")).unwrap_or_default();
        let has = |a: &[u8]| cmdline.split(|&b| b == 0).any(|x| x == a);
        let kind = if p == lsp.pid() {
            "server"
        } else if has(b"--slean-worker-zygote") {
            "zygote"
        } else if has(b"--worker") {
            "worker or shim"
        } else {
            "forked worker"
        };
        if verbose {
            println!(
                "  pid {p} {kind}: Pss {} MiB, private {} MiB",
                m.pss / 1024,
                m.private / 1024
            );
        }
        let e = kinds.entry(kind).or_default();
        e.0 += 1;
        e.1 += m.pss;
        e.2 += m.private;
    }
    for (k, (n, p, private)) in &kinds {
        println!(
            "  {k}: {n} process(es), Pss {} MiB, private {} MiB",
            p / 1024,
            private / 1024
        );
    }
    println!(
        "ide-mem: {files} files ({header:?}), {} processes, ready in {:.1} s: Pss {} MiB, Rss {} MiB",
        tree.len(),
        ready.as_secs_f64(),
        pss / 1024,
        rss / 1024,
    );
    let _ = lsp.shutdown(Duration::from_secs(30));
    let _ = std::fs::remove_dir_all(&dir);
    Ok(IdeMem {
        ready_s: ready.as_secs_f64(),
        processes: tree.len(),
        pss_kib: pss,
        rss_kib: rss,
    })
}

/// Reads the server's messages until every file of `uris` not in `done` had its `#check`
/// answered (an information diagnostic), adding them to `done`; an error diagnostic is an error.
fn wait_checked(
    lsp: &mut Lsp,
    uris: &BTreeSet<String>,
    done: &mut BTreeSet<String>,
    deadline: Instant,
    verbose: bool,
) -> Result<(), String> {
    while done.len() < uris.len() {
        let v = lsp.next(deadline)?;
        if verbose {
            eprintln!(
                "ide-mem: {}",
                v.to_string().chars().take(300).collect::<String>()
            );
        }
        if v["method"] == "textDocument/publishDiagnostics" {
            let uri = v["params"]["uri"].as_str().unwrap_or_default().to_string();
            let diags = v["params"]["diagnostics"]
                .as_array()
                .cloned()
                .unwrap_or_default();
            if let Some(e) = diags.iter().find(|d| d["severity"] == 1) {
                return Err(format!("{uri}: {}", e["message"]));
            }
            if diags.iter().any(|d| d["severity"] == 3) && uris.contains(&uri) {
                done.insert(uri);
            }
        }
    }
    Ok(())
}
