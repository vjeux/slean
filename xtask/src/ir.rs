//! `cargo xtask ir-tests`: Lean's interpreter tests, run with slean-ir's interpreter.

use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

use slean_ir::harness::{Outcome, Tools, run_pile};

pub const USAGE: &str =
    "  ir-tests --lean-src <lean4 checkout> [--pile compile] [--filter TEXT] [--jobs N] [--no-native] [--jit] [--aot] [--hot] [--verbose]
      Run the interpreted half of a Lean test pile (default tests/compile: each test's `main`
      under `lean --run`) with slean-ir instead of Lean's interpreter, against the expected
      outputs. Lean v4.36.0 elaborates the tests ($LEAN_SYSROOT or `lean --print-prefix`).
      --no-native interprets everything but externs and initializers (prefer_native false).
      --jit compiles each test's own functions with Cranelift before running them; --aot
      compiles each test's module to a shared library first (slean-ir aot --file) and runs
      `main` from it; --hot compiles each function just in time at its first interpreted call
      (SLEAN_JIT=1, SLEAN_JIT_THRESHOLD=1).
  ir-heartbeats --slean <slean binary> [--reference <release lean>] [--jobs N] [--runs N] [--timeout SECS] [--verbose] [PATH...]
      Elaborate each Lean file under PATH (default: crates/slean-ir/tests/heartbeats, commands
      that run the interpreter) command by command with slean-ir's interpreter and
      with Lean's C++ one (SLEAN_IR_CPP=1, same binary), and compare the heartbeats of every
      command (crates/slean-ir/tests/lean/HbDriver.lean): maxHeartbeats limits depend on them.
      Each mode runs N times (default 3); commands whose heartbeats vary between runs of one mode
      (thread timing) are counted apart, and --reference runs a release `lean` (with its own
      library) N times to tell whether those vary there too. Panic backtraces are off
      (LEAN_BACKTRACE=0): they demangle the native stack, which differs between the
      interpreters. Uses $LEAN_PATH.
";

pub fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut lean_src = None;
    let mut pile = "compile".to_string();
    let mut filter = None;
    let mut jobs = std::thread::available_parallelism().map_or(8, |n| n.get());
    let mut verbose = false;
    let mut no_native = false;
    let mut jit = false;
    let mut aot = false;
    let mut hot = false;
    while let Some(a) = args.next() {
        let mut val = || args.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--lean-src" => lean_src = Some(PathBuf::from(val()?)),
            "--pile" => pile = val()?,
            "--filter" => filter = Some(val()?),
            "--jobs" => jobs = val()?.parse().map_err(|e| format!("--jobs: {e}"))?,
            "--verbose" => verbose = true,
            "--no-native" => no_native = true,
            "--jit" => jit = true,
            "--aot" => aot = true,
            "--hot" => hot = true,
            _ => return Err(format!("unknown argument {a}\n{USAGE}")),
        }
    }
    let lean_src = lean_src.ok_or_else(|| format!("--lean-src is required\n{USAGE}"))?;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let st = Command::new(cargo)
        .args(["build", "--release", "-p", "slean-ir"])
        .current_dir(&root)
        .status()
        .map_err(|e| e.to_string())?;
    if !st.success() {
        return Err("building slean-ir failed".to_string());
    }
    let toolchain = slean_ir::abi::toolchain_dir()?;
    let tools = Tools {
        lean: toolchain.join("bin").join("lean"),
        slean_ir: root.join("target").join("release").join("slean-ir"),
        sysroot: toolchain.clone(),
        run_args: [no_native.then_some("--no-native"), jit.then_some("--jit")]
            .into_iter()
            .flatten()
            .map(str::to_string)
            .collect(),
        aot,
        run_env: if hot {
            vec![
                ("SLEAN_JIT".to_string(), "1".to_string()),
                ("SLEAN_JIT_THRESHOLD".to_string(), "1".to_string()),
            ]
        } else {
            Vec::new()
        },
        tmp: std::env::temp_dir().join(format!("slean-ir-tests-{}", std::process::id())),
        timeout: Duration::from_secs(300),
    };
    let dir = lean_src.join("tests").join(&pile);
    let results = run_pile(&dir, &tools, filter.as_deref(), jobs);
    let _ = std::fs::remove_dir_all(&tools.tmp);
    let (mut pass, mut not_interp, mut fail) = (0, 0, 0);
    for (name, o) in &results {
        match o {
            Outcome::Pass => {
                pass += 1;
                if verbose {
                    println!("PASS {name}");
                }
            }
            Outcome::NotInterpreted => not_interp += 1,
            Outcome::Fail(msg) => {
                fail += 1;
                let msg: String = msg.lines().take(40).collect::<Vec<_>>().join("\n    ");
                println!("FAIL {name}\n    {msg}");
            }
        }
    }
    println!(
        "tests/{pile}: {pass} passed, {fail} failed, {not_interp} not interpreted by Lean's suite ({} total)",
        results.len()
    );
    if fail > 0 {
        Err(format!("{fail} tests failed"))
    } else {
        Ok(())
    }
}

/// The Lean files at `p` (a file, or a directory searched recursively), sorted.
fn lean_files(p: &std::path::Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if p.is_dir() {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(p)
            .map_err(|e| format!("{}: {e}", p.display()))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .collect();
        entries.sort();
        for e in entries {
            lean_files(&e, out)?;
        }
    } else if p.extension().is_some_and(|e| e == "lean") {
        out.push(p.to_path_buf());
    }
    Ok(())
}

/// Runs `cmd` with a time limit; `None` when it timed out (and was killed).
fn output_with_timeout(
    mut cmd: Command,
    timeout: Duration,
) -> Result<Option<std::process::Output>, String> {
    use std::process::Stdio;
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    // Read the pipes on threads so that a child filling them cannot block.
    let mut so = child.stdout.take().unwrap();
    let mut se = child.stderr.take().unwrap();
    let t_out = std::thread::spawn(move || {
        let mut v = Vec::new();
        let _ = std::io::Read::read_to_end(&mut so, &mut v);
        v
    });
    let t_err = std::thread::spawn(move || {
        let mut v = Vec::new();
        let _ = std::io::Read::read_to_end(&mut se, &mut v);
        v
    });
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break Some(s);
        }
        if start.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let stdout = t_out.join().unwrap_or_default();
    let stderr = t_err.join().unwrap_or_default();
    Ok(status.map(|status| std::process::Output {
        status,
        stdout,
        stderr,
    }))
}

/// Which program elaborates a file in [`heartbeats_of`].
#[derive(Clone, Copy)]
enum HbMode<'a> {
    /// slean with slean-ir's interpreter.
    Rust(&'a std::path::Path),
    /// slean with Lean's C++ interpreter (`SLEAN_IR_CPP=1`).
    Cpp(&'a std::path::Path),
    /// A release `lean`, with its own library.
    Reference(&'a std::path::Path),
}

fn heartbeats_of(
    mode: HbMode,
    driver: &std::path::Path,
    file: &std::path::Path,
    timeout: Duration,
) -> Result<Result<String, String>, String> {
    let (bin, cpp) = match mode {
        HbMode::Rust(b) | HbMode::Reference(b) => (b, false),
        HbMode::Cpp(b) => (b, true),
    };
    let mut cmd = Command::new(bin);
    cmd.arg("--run").arg(driver).arg(file);
    // A panic's backtrace demangles the native stack with Lean code, and the two interpreters'
    // stacks differ.
    cmd.env("LEAN_BACKTRACE", "0");
    // Set in every mode, with values of one length: Lean code can read the process environment.
    cmd.env("SLEAN_IR_CPP", if cpp { "1" } else { "0" });
    if let HbMode::Reference(lean) = mode {
        // The release's own library: `findSysroot` asks the `lean` on PATH, whichever it is.
        if let Some(lib) = lean.parent().and_then(|bin| bin.parent()) {
            cmd.env("LEAN_PATH", lib.join("lib/lean"));
        }
    }
    if let Some(dir) = file.parent() {
        cmd.current_dir(dir);
    }
    Ok(match output_with_timeout(cmd, timeout)? {
        None => Err("timed out".to_string()),
        Some(o) if !o.status.success() => Err(format!(
            "exit {}: {}",
            o.status,
            String::from_utf8_lossy(&o.stderr)
                .lines()
                .next()
                .unwrap_or("")
        )),
        Some(o) => Ok(String::from_utf8_lossy(&o.stdout).into_owned()),
    })
}

/// The outcome of comparing one file's per-command heartbeats.
enum HbOutcome {
    Compared(HbCounts),
    Differ(String),
    /// The driver failed or timed out in both modes alike.
    Skipped(String),
}

/// Per-command counts of one file (or of all files).
#[derive(Default, Clone, Copy)]
struct HbCounts {
    /// Commands with the same heartbeats in every run of both interpreters.
    same: usize,
    /// Commands whose heartbeats vary between runs of one interpreter...
    vary: usize,
    /// ... of which the release `lean` varies too (with `--reference`)...
    vary_reference: usize,
    /// ... and of which the release `lean` is stable.
    vary_only_slean: usize,
}

impl std::ops::AddAssign for HbCounts {
    fn add_assign(&mut self, o: HbCounts) {
        self.same += o.same;
        self.vary += o.vary;
        self.vary_reference += o.vary_reference;
        self.vary_only_slean += o.vary_only_slean;
    }
}

/// A run's `(line, heartbeats)` pairs, one per command.
fn parse_heartbeats(s: &str) -> Vec<(String, String)> {
    s.lines()
        .map(|l| {
            let (a, b) = l.split_once(' ').unwrap_or((l, ""));
            (a.to_string(), b.to_string())
        })
        .collect()
}

/// The distinct heartbeats of command `i` over `runs`.
fn values(runs: &[Vec<(String, String)>], i: usize) -> std::collections::BTreeSet<&str> {
    runs.iter().map(|r| r[i].1.as_str()).collect()
}

fn compare_heartbeats(
    slean: &std::path::Path,
    reference: Option<&std::path::Path>,
    driver: &std::path::Path,
    file: &std::path::Path,
    timeout: Duration,
    runs: usize,
    report: &mut Vec<String>,
) -> Result<HbOutcome, String> {
    // Each mode runs `runs` times: some commands' heartbeats depend on thread timing (work that
    // runs on this thread or another); only commands stable in both modes are compared, and the
    // release `lean` tells whether a varying command varies there too.
    let mut rust = Vec::new();
    let mut cpp = Vec::new();
    let mut refr = Vec::new();
    for _ in 0..runs.max(1) {
        rust.push(heartbeats_of(HbMode::Rust(slean), driver, file, timeout)?);
        cpp.push(heartbeats_of(HbMode::Cpp(slean), driver, file, timeout)?);
        if let Some(r) = reference {
            refr.push(heartbeats_of(HbMode::Reference(r), driver, file, timeout)?);
        }
    }
    let (rust, cpp): (Vec<String>, Vec<String>) = match (
        rust.into_iter().collect::<Result<Vec<_>, _>>(),
        cpp.into_iter().collect::<Result<Vec<_>, _>>(),
    ) {
        (Ok(r), Ok(c)) => (r, c),
        (Err(r), Err(c)) => {
            return Ok(HbOutcome::Skipped(format!("slean-ir: {r}; C++: {c}")));
        }
        (Err(r), Ok(_)) => return Ok(HbOutcome::Differ(format!("slean-ir failed ({r}), C++ ran"))),
        (Ok(_), Err(c)) => return Ok(HbOutcome::Differ(format!("C++ failed ({c}), slean-ir ran"))),
    };
    let rust: Vec<_> = rust.iter().map(|s| parse_heartbeats(s)).collect();
    let cpp: Vec<_> = cpp.iter().map(|s| parse_heartbeats(s)).collect();
    let lines = |v: &[(String, String)]| v.iter().map(|p| p.0.clone()).collect::<Vec<_>>();
    let first = lines(&cpp[0]);
    if let Some(r) = rust.iter().chain(&cpp).find(|r| lines(r) != first) {
        return Ok(HbOutcome::Differ(format!(
            "different commands: {} with one run, {} with another",
            r.len(),
            first.len()
        )));
    }
    // The release runs, when they elaborate the same commands.
    let refr: Vec<_> = refr
        .into_iter()
        .filter_map(|r| r.ok())
        .map(|s| parse_heartbeats(&s))
        .collect();
    let refr_ok =
        !refr.is_empty() && refr.len() == runs.max(1) && refr.iter().all(|r| lines(r) == first);
    let mut c = HbCounts::default();
    for (i, line) in first.iter().enumerate() {
        let (rv, cv) = (values(&rust, i), values(&cpp, i));
        if rv.len() > 1 || cv.len() > 1 {
            c.vary += 1;
            if refr_ok {
                if values(&refr, i).len() > 1 {
                    c.vary_reference += 1;
                } else {
                    c.vary_only_slean += 1;
                    report.push(format!(
                        "VARIES-ONLY-IN-SLEAN {}:{line}: slean-ir {rv:?}, C++ {cv:?}, release {:?}",
                        file.display(),
                        values(&refr, i)
                    ));
                }
            }
        } else if rv != cv {
            return Ok(HbOutcome::Differ(format!(
                "line {line}: slean-ir {:?}, C++ {:?}",
                rv.first().unwrap(),
                cv.first().unwrap()
            )));
        } else {
            c.same += 1;
        }
    }
    Ok(HbOutcome::Compared(c))
}

pub fn heartbeats(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut slean = None;
    let mut reference = None;
    let mut jobs = std::thread::available_parallelism().map_or(8, |n| n.get());
    let mut timeout = Duration::from_secs(120);
    let mut verbose = false;
    let mut runs = 3;
    let mut paths = Vec::new();
    while let Some(a) = args.next() {
        let mut val = || args.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--slean" => slean = Some(PathBuf::from(val()?)),
            "--reference" => reference = Some(PathBuf::from(val()?)),
            "--jobs" => jobs = val()?.parse().map_err(|e| format!("--jobs: {e}"))?,
            "--timeout" => {
                timeout =
                    Duration::from_secs(val()?.parse().map_err(|e| format!("--timeout: {e}"))?)
            }
            "--verbose" => verbose = true,
            "--runs" => runs = val()?.parse().map_err(|e| format!("--runs: {e}"))?,
            _ if a.starts_with("--") => return Err(format!("unknown argument {a}\n{USAGE}")),
            _ => paths.push(PathBuf::from(a)),
        }
    }
    let canon = |p: PathBuf| std::fs::canonicalize(&p).map_err(|e| format!("{}: {e}", p.display()));
    let slean = canon(slean.ok_or_else(|| format!("--slean is required\n{USAGE}"))?)?;
    let reference = reference.map(canon).transpose()?;
    let driver = canon(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../crates/slean-ir/tests/lean/HbDriver.lean"),
    )?;
    let mut files = Vec::new();
    if paths.is_empty() {
        // slean-ir's own suite of interpreter-heavy commands.
        paths.push(
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../crates/slean-ir/tests/heartbeats"),
        );
    }
    for p in &paths {
        lean_files(&canon(p.clone())?, &mut files)?;
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..jobs.max(1) {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(f) = files.get(i) else { break };
                    let mut report = Vec::new();
                    let r = compare_heartbeats(
                        &slean,
                        reference.as_deref(),
                        &driver,
                        f,
                        timeout,
                        runs,
                        &mut report,
                    );
                    results.lock().unwrap().push((f.clone(), r, report));
                }
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_by(|a, b| a.0.cmp(&b.0));
    let (mut compared, mut differ, mut skipped) = (0, 0, 0);
    let mut total = HbCounts::default();
    for (f, r, report) in &results {
        for line in report {
            println!("{line}");
        }
        match r {
            Ok(HbOutcome::Compared(c)) => {
                compared += 1;
                total += *c;
                if verbose {
                    println!(
                        "SAME {} ({} commands compared, {} vary between runs)",
                        f.display(),
                        c.same,
                        c.vary
                    );
                }
            }
            Ok(HbOutcome::Differ(why)) => {
                differ += 1;
                println!("DIFFER {}: {why}", f.display());
            }
            Ok(HbOutcome::Skipped(why)) => {
                skipped += 1;
                if verbose {
                    println!("SKIPPED {}: {why}", f.display());
                }
            }
            Err(e) => {
                differ += 1;
                println!("ERROR {}: {e}", f.display());
            }
        }
    }
    println!(
        "ir-heartbeats: {compared} files with identical heartbeats on {} commands; {} more commands vary between runs of one interpreter{}; {differ} files differ, {skipped} skipped (the driver fails in both modes), of {}",
        total.same,
        total.vary,
        if reference.is_some() {
            format!(
                " ({} of them vary in the release lean too, {} only in slean)",
                total.vary_reference, total.vary_only_slean
            )
        } else {
            String::new()
        },
        results.len()
    );
    if differ > 0 {
        Err(format!("{differ} files differ"))
    } else {
        Ok(())
    }
}
