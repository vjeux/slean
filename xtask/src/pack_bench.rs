//! `cargo xtask pack-bench` (spec 017 DEC-9): the benchmark of every use case for the slean pack
//! that vjeux asked for (Dec 17: "a proper benchmark for all the common use cases", every
//! tradeoff shown). Each scenario runs with each configuration on the same machine:
//! - `stock`: Lean v4.36.0 (elan's toolchain) on its `.olean` files;
//! - `slean`: slean's toolchain (`cargo xtask slean`) on the same `.olean` files;
//! - `pack`: the same slean binary on module packs (`cargo xtask pack-convert` of the core and of
//!   every package: spec 017 FR50), read through the stock adapter (P1a: every imported module
//!   written back to regions as it is read);
//! - `pack-lazy`: P1b's lazy fields, "n/a" until it is built.
//!
//! Every row reports wall time, `instructions:u`, `instructions:k` and peak RSS (`perf stat` of
//! the command, its children included; RSS from `wait4`), and the disk each configuration holds.
//! A scenario a configuration cannot run is printed as "n/a" with the reason, never left out.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

pub const USAGE: &str = "  pack-bench --mathlib DIR [--runs N] [--work DIR] [--only 2,3,7]
      spec 017 DEC-9: the slean pack's benchmark of every use case (vjeux, Dec 17): scenarios
      (2) warm `import Lean` / `import Mathlib`, (3) a one-file `lean -o` (write cost, size,
      reload), (7) the stock `.olean` edge (foreign `.olean` files read cold, `SLEAN_OLEAN=1`
      export), each with stock Lean v4.36.0, slean, slean on module packs (P1a) and P1b (n/a
      until built): wall, instructions:u, instructions:k, peak RSS, and disk. DIR is a Lake
      workspace's `.lake/packages` holding mathlib and its dependencies, built (`.olean`
      files); the packs are made once under the work directory (default
      target/pack-bench). Scenarios 1, 4, 5 and 6 are listed as not measured yet.
";

/// One measured run.
#[derive(Clone, Copy, Debug, Default)]
struct Run {
    wall_s: f64,
    instr_u: u64,
    instr_k: u64,
    rss_mb: f64,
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
    use wait4::Wait4;
    let lp = std::env::join_paths(&c.lean_path).map_err(|e| e.to_string())?;
    let mut cmd = Command::new("perf");
    // A run past the limit is stopped and reported as such (P1a's eager import of Mathlib).
    cmd.args([
        "stat",
        "-x,",
        "-e",
        "instructions:u,instructions:k",
        "--",
        "timeout",
    ])
    .arg(LIMIT_S.to_string())
    .arg(&c.lean)
    .args(args)
    .current_dir(dir)
    .env("LEAN_PATH", lp)
    .env_remove("SLEAN_OLEAN")
    .env_remove("SLEAN_TUNE")
    .stdin(Stdio::null())
    .stdout(Stdio::null())
    .stderr(Stdio::piped());
    for (k, v) in &c.env {
        cmd.env(k, v);
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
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
            "{} lean {}: {}\n{}",
            c.name,
            args.join(" "),
            usage.status,
            err.lines().rev().take(12).collect::<Vec<_>>().join("\n")
        ));
    }
    Ok(Run {
        wall_s,
        instr_u: count_of(&err, "instructions:u").unwrap_or(0),
        instr_k: count_of(&err, "instructions:k").unwrap_or(0),
        rss_mb: usage.rusage.maxrss as f64 / (1024.0 * 1024.0),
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
    let first = measure(c, dir, args, env)?;
    if first.wall_s > 60.0 {
        return Ok(first);
    }
    let mut runs = (0..n.max(1))
        .map(|_| measure(c, dir, args, env))
        .collect::<Result<Vec<_>, _>>()?;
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
        Ok(r) => format!(
            "{:.2} s, {:.2} G u, {:.2} G k, {:.0} MB",
            r.wall_s,
            r.instr_u as f64 / 1e9,
            r.instr_k as f64 / 1e9,
            r.rss_mb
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
}

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let root = crate::util::repo_root();
    let (mut mathlib, mut runs, mut work, mut only) =
        (None, 3usize, root.join("target/pack-bench"), None);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--mathlib" => mathlib = args.next().map(PathBuf::from),
            "--runs" => runs = args.next().and_then(|s| s.parse().ok()).unwrap_or(runs),
            "--work" => work = args.next().map(PathBuf::from).unwrap_or(work),
            "--only" => only = args.next(),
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
    if !pack_tc.join("lib/lean/Init.slean").is_file() {
        let _ = std::fs::remove_dir_all(&pack_tc);
        let src_lib =
            std::fs::canonicalize(slean_tc.join("lib/lean")).map_err(|e| e.to_string())?;
        convert_in_child(&src_lib, &pack_tc.join("lib/lean"))?;
    }
    // The binary is slean's current one, copied each run.
    std::fs::create_dir_all(pack_tc.join("bin")).map_err(|e| e.to_string())?;
    let bin = std::fs::canonicalize(slean_tc.join("bin/lean"))
        .map_err(|e| format!("{}: {e}", slean_tc.display()))?;
    let _ = std::fs::remove_file(pack_tc.join("bin/lean"));
    std::fs::copy(&bin, pack_tc.join("bin/lean")).map_err(|e| e.to_string())?;
    for (n, lib) in &libs {
        let dest = pack_libs.join(n);
        if !dest.is_dir() {
            convert_in_child(lib, &dest)?;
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
            env: cache("slean"),
            missing: (!slean_tc.join("bin/lean").exists()).then(|| "run cargo xtask slean".into()),
        },
        Config {
            name: "pack (P1, eager)",
            lean: pack_tc.join("bin/lean"),
            lean_path: pack_path.clone(),
            env: cache("pack"),
            missing: None,
        },
        Config {
            name: "pack-lazy (P1b)",
            lean: PathBuf::new(),
            lean_path: vec![],
            env: vec![],
            missing: Some("P1b not built".into()),
        },
    ];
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
    let row = |label: &str, f: &dyn Fn(&Config) -> Result<Run, String>| -> String {
        let cells: Vec<String> = configs
            .iter()
            .map(|c| match &c.missing {
                Some(m) => format!("n/a ({m})"),
                None => cell(&f(c)),
            })
            .collect();
        println!("{label}: {}", cells.join(" | "));
        format!("| {label} | {} |\n", cells.join(" | "))
    };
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
        "| disk: module files (core + packages) + caches | {} + {} | {} + {} + caches {} | {} + {} + caches {} | n/a |\n",
        mb(olean_core),
        mb(olean_pkgs),
        mb(module_bytes(&slean_tc.join("lib/lean"))),
        mb(olean_pkgs),
        mb(du(&work.join("cache-slean"))),
        mb(pack_core),
        mb(pack_pkgs),
        mb(du(&work.join("cache-pack"))),
    ));
    for s in [
        "1. download + unpack + cold first run",
        "4. parallel `lake build` of real repositories",
        "5. elaboration hot path (lean-bench, Mathlib sample)",
        "6. LSP / REPL with 5 Mathlib tabs",
    ] {
        table.push_str(&format!("| {s} | not measured yet |\n"));
    }
    println!("\n{table}");
    std::fs::write(work.join("table.md"), &table).map_err(|e| e.to_string())?;
    Ok(())
}
