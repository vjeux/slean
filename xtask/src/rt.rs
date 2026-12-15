//! `cargo xtask rt-tests`: Lean's compiled tests (`tests/compile`, `tests/compile_bench`) linked
//! against slean-rt.
//!
//! For each test, as Lean's `tests/compile/run_test.sh` does: the reference `lean` (v4.36.0)
//! compiles the file to C, the C is compiled against slean's `lean.h` and linked with Lean's
//! prebuilt `libInit.a`/`libStd.a` and slean-rt, and the binary's output (stdout and stderr
//! together) and exit code are checked against the expected ones. `--runtime lean` links Lean's own
//! runtime and headers instead (the control: it must reproduce the expected outputs).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use crate::util::{Args, par_map, repo_root};

pub const USAGE: &str =
    "  rt-tests --lean-src <lean4 checkout> [--pile compile|compile_bench | --dir DIR] [--filter TEXT]
           [--runtime slean|lean] [--bench] [--jobs N] [--verbose] [--keep DIR] [--update-expected]
      Compile each test of a Lean test pile with Lean v4.36.0 to C, link it with slean-rt
      (or Lean's own runtime with --runtime lean) and Lean's prebuilt Init/Std, and check its
      output and exit code like Lean's suite. --bench uses the benchmark sizes. --dir runs the
      .lean files of another directory (slean-rt's own: crates/slean-rt/tests/lean).
      --update-expected (with --runtime lean only) writes each test's .out.expected from the
      output of Lean's own runtime.
";

#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Pass,
    /// Lean's suite does not compile this test (`.no_compile` / `.no_compile_test`).
    NotCompiled,
    /// The test imports `Lean`, whose C++ half (libleancpp) needs Lean's own runtime.
    NeedsLeanCpp,
    Fail(String),
}

#[derive(Default, Debug)]
struct Init {
    env: BTreeMap<String, Option<String>>,
    args: Vec<String>,
    lean_args: Vec<String>,
    leanc_args: Vec<String>,
    exit: Option<String>,
    max_stack: bool,
}

fn parse_words(s: &str) -> Result<Vec<String>, String> {
    let s = s.trim();
    let inner = s
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| format!("unsupported array syntax `{s}`"))?;
    Ok(inner.split_whitespace().map(str::to_string).collect())
}

/// Parses the constructs Lean's test piles use in `.init.sh` files; anything else is an error.
fn parse_init(path: &Path, bench: bool) -> Result<Init, String> {
    let mut init = Init::default();
    let Ok(text) = std::fs::read_to_string(path) else {
        return Ok(init);
    };
    // `None` outside `if`; `Some(active)` inside `if [[ -n $TEST_BENCH ]]; then ... fi`.
    let mut in_if: Option<bool> = None;
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "if [[ -n $TEST_BENCH ]]; then" {
            in_if = Some(bench);
            continue;
        }
        if line == "fi" && in_if.is_some() {
            in_if = None;
            continue;
        }
        if in_if == Some(false) {
            continue;
        }
        if let Some(var) = line.strip_prefix("unset ") {
            init.env.insert(var.trim().to_string(), None);
        } else if let Some(kv) = line.strip_prefix("export ") {
            let (k, v) = kv
                .split_once('=')
                .ok_or_else(|| format!("{}: unsupported line `{line}`", path.display()))?;
            init.env.insert(k.to_string(), Some(v.to_string()));
        } else if let Some(v) = line.strip_prefix("TEST_EXIT=") {
            init.exit = Some(v.to_string());
        } else if let Some(v) = line.strip_prefix("TEST_ARGS=") {
            init.args = parse_words(v)?;
        } else if let Some(v) = line.strip_prefix("TEST_LEAN_ARGS=") {
            init.lean_args = parse_words(v)?;
        } else if let Some(v) = line.strip_prefix("TEST_LEANC_ARGS=") {
            init.leanc_args = parse_words(v)?;
        } else if line.starts_with("TEST_LEANI_ARGS=") || line.starts_with("TEST_REPEAT") {
            // interpreter-only, or benchmark measurement settings
        } else if line == "set_stack_size_to_maximum" {
            init.max_stack = true;
        } else {
            return Err(format!("{}: unsupported line `{line}`", path.display()));
        }
    }
    Ok(init)
}

fn with_suffix(p: &Path, suffix: &str) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push(suffix);
    PathBuf::from(s)
}

/// `normalize_measurements`: `measurement: NAME VALUE [UNIT]` loses its value.
fn normalize(out: &str) -> String {
    let mut r = String::new();
    for line in out.split_inclusive('\n') {
        let body = line.trim_end_matches('\n');
        let parts: Vec<&str> = body.split(' ').collect();
        if parts.first() == Some(&"measurement:")
            && (parts.len() == 3 || parts.len() == 4)
            && parts[1..].iter().all(|p| !p.is_empty())
        {
            r.push_str(&format!("measurement: {} ...", parts[1]));
            if line.ends_with('\n') {
                r.push('\n');
            }
        } else {
            r.push_str(line);
        }
    }
    r
}

#[cfg(unix)]
#[repr(C)]
struct RLimit {
    cur: u64,
    max: u64,
}

#[cfg(unix)]
unsafe extern "C" {
    fn kill(pid: i32, sig: i32) -> i32;
    fn getrlimit(resource: i32, rlim: *mut RLimit) -> i32;
    fn setrlimit(resource: i32, rlim: *const RLimit) -> i32;
}

#[cfg(unix)]
const RLIMIT_STACK: i32 = 3;

/// Runs `cmd` with stdout and stderr together, returns (exit code, output); kills it after `timeout`.
fn run_capture(
    mut cmd: Command,
    out: &Path,
    timeout: Duration,
    max_stack: bool,
) -> Result<(i32, String), String> {
    let f = std::fs::File::create(out).map_err(|e| e.to_string())?;
    let f2 = f.try_clone().map_err(|e| e.to_string())?;
    // `ulimit -S -s 8192` (tests/util.sh), or the hard limit for `set_stack_size_to_maximum`.
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        // SAFETY: only async-signal-safe calls between fork and exec.
        unsafe {
            cmd.pre_exec(move || {
                let mut l = RLimit { cur: 0, max: 0 };
                getrlimit(RLIMIT_STACK, &mut l);
                l.cur = if max_stack {
                    l.max
                } else {
                    (8192 * 1024).min(l.max)
                };
                setrlimit(RLIMIT_STACK, &l);
                Ok(())
            });
        }
    }
    #[cfg(not(unix))]
    let _ = max_stack;
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(f)
        .stderr(f2)
        .spawn()
        .map_err(|e| format!("spawn {cmd:?}: {e}"))?;
    let pid = child.id() as i32;
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(child.wait());
    });
    let code = match rx.recv_timeout(timeout) {
        Ok(Ok(st)) => {
            #[cfg(unix)]
            {
                use std::os::unix::process::ExitStatusExt;
                st.code().unwrap_or_else(|| 128 + st.signal().unwrap_or(0))
            }
            #[cfg(not(unix))]
            {
                st.code().unwrap_or(1)
            }
        }
        Ok(Err(e)) => return Err(e.to_string()),
        Err(_) => {
            #[cfg(unix)]
            // SAFETY: signalling our own child.
            unsafe {
                kill(pid, 9);
            }
            #[cfg(windows)]
            {
                let _ = Command::new("taskkill")
                    .args(["/PID", &pid.to_string(), "/T", "/F"])
                    .status();
            }
            return Err(format!("timed out after {}s", timeout.as_secs()));
        }
    };
    let text =
        String::from_utf8_lossy(&std::fs::read(out).map_err(|e| e.to_string())?).into_owned();
    Ok((code, text))
}

struct Ctx {
    pile: PathBuf,
    toolchain: PathBuf,
    runtime_slean: bool,
    rt_lib: PathBuf,
    include: PathBuf,
    tmp: PathBuf,
    bench: bool,
    timeout: Duration,
    update_expected: bool,
}

fn run_tool(cmd: &mut Command, what: &str) -> Result<(), String> {
    let out = cmd.output().map_err(|e| format!("{what}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{what} failed:\n{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

fn imports_lean(src: &str) -> bool {
    src.lines().any(|l| {
        let mut l = l.trim();
        for p in ["public ", "private ", "meta "] {
            l = l.strip_prefix(p).unwrap_or(l);
        }
        l == "import Lean"
            || l.starts_with("import Lean.")
            || l == "import Lake"
            || l.starts_with("import Lake.")
    })
}

fn run_test(ctx: &Ctx, file: &str) -> Outcome {
    let test = ctx.pile.join(file);
    // Excluded from testing (or benchmarking) by Lean's suite.
    if with_suffix(&test, if ctx.bench { ".no_bench" } else { ".no_test" }).exists() {
        return Outcome::NotCompiled;
    }
    if with_suffix(&test, ".no_compile").exists() || with_suffix(&test, ".no_compile_test").exists()
    {
        if !with_suffix(&test, ".do_compile_test").exists()
            && !with_suffix(&test, ".do_compile").exists()
        {
            return Outcome::NotCompiled;
        }
    }
    match run_test_core(ctx, file, &test) {
        Ok(o) => o,
        Err(e) => Outcome::Fail(e),
    }
}

fn run_test_core(ctx: &Ctx, file: &str, test: &Path) -> Result<Outcome, String> {
    let src = std::fs::read_to_string(test).map_err(|e| e.to_string())?;
    let needs_cpp = imports_lean(&src);
    if needs_cpp && ctx.runtime_slean {
        return Ok(Outcome::NeedsLeanCpp);
    }
    let init = parse_init(&with_suffix(test, ".init.sh"), ctx.bench)?;
    let work = ctx.tmp.join(file);
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    run_hook(ctx, test, ".before.sh")?;
    let c_file = work.join("test.c");
    let lean = ctx.toolchain.join("bin").join("lean");
    let mut cmd = Command::new(&lean);
    cmd.arg(format!("--c={}", c_file.display()))
        .arg("-Dcompiler.postponeCompile=false")
        .args(&init.lean_args)
        .arg(file)
        .current_dir(&ctx.pile);
    run_tool(&mut cmd, "lean -c")?;
    let exe = work.join("test.out");
    let lib = ctx.toolchain.join("lib").join("lean");
    if ctx.runtime_slean {
        let obj = work.join("test.o");
        let mut cc = Command::new("clang");
        cc.args(["-c", "-O3", "-DNDEBUG", "-fPIC"])
            .arg("-I")
            .arg(&ctx.include)
            .arg(&c_file)
            .arg("-o")
            .arg(&obj);
        run_tool(&mut cc, "clang -c")?;
        let mut ld = Command::new("clang");
        ld.arg("-o")
            .arg(&exe)
            .arg(&obj)
            .args(&init.leanc_args)
            .arg(format!("-L{}", lib.display()))
            .arg("-lStd")
            .arg("-Wl,--start-group")
            .arg("-lInit")
            .arg(&ctx.rt_lib)
            .arg("-Wl,--end-group")
            .args(["-lm", "-lpthread", "-ldl", "-lrt"]);
        run_tool(&mut ld, "link")?;
    } else {
        let mut leanc = Command::new(ctx.toolchain.join("bin").join("leanc"));
        leanc
            .args(["-O3", "-DNDEBUG", "-o"])
            .arg(&exe)
            .args(&init.leanc_args)
            .arg(&c_file);
        run_tool(&mut leanc, "leanc")?;
    }
    let mut run = Command::new(&exe);
    run.args(&init.args).current_dir(&ctx.pile);
    // Tests may run `lean` (as Lean's suite, with the toolchain first on PATH).
    let path = std::env::var("PATH").unwrap_or_default();
    run.env(
        "PATH",
        format!("{}:{path}", ctx.toolchain.join("bin").display()),
    );
    for (k, v) in &init.env {
        match v {
            Some(v) => run.env(k, v),
            None => run.env_remove(k),
        };
    }
    let (code, out) = run_capture(run, &work.join("out.produced"), ctx.timeout, init.max_stack)?;
    let out = normalize(&out);
    if !ctx.bench && !with_suffix(test, ".out.ignored").exists() {
        if ctx.update_expected {
            std::fs::write(with_suffix(test, ".out.expected"), &out).map_err(|e| e.to_string())?;
        }
        let expected =
            std::fs::read_to_string(with_suffix(test, ".out.expected")).unwrap_or_default();
        let norm = |s: &str| s.replace("\r\n", "\n");
        if norm(&expected) != norm(&out) {
            return Ok(Outcome::Fail(format!(
                "unexpected output:\n--- expected\n{expected}--- produced\n{out}"
            )));
        }
    }
    let want = init.exit.as_deref().unwrap_or("0");
    let ok = if want == "nonzero" {
        code != 0
    } else {
        want.parse::<i32>().ok() == Some(code)
    };
    if !ok {
        return Ok(Outcome::Fail(format!(
            "expected exit code {want}, got {code}\n{out}"
        )));
    }
    run_hook(ctx, test, ".after.sh")?;
    Ok(Outcome::Pass)
}

fn toolchain_dir() -> Result<PathBuf, String> {
    if let Ok(p) = std::env::var("LEAN_SYSROOT") {
        return Ok(PathBuf::from(p));
    }
    let home = std::env::var("HOME").map_err(|e| e.to_string())?;
    let p = PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.36.0");
    if p.join("bin/lean").exists() {
        Ok(p)
    } else {
        Err(format!(
            "Lean v4.36.0 not found at {} (set LEAN_SYSROOT)",
            p.display()
        ))
    }
}

pub fn run(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(
        args,
        &[
            "lean-src", "pile", "dir", "filter", "runtime", "jobs", "keep",
        ],
    )?;
    args.check(&[
        "lean-src",
        "pile",
        "dir",
        "filter",
        "runtime",
        "jobs",
        "verbose",
        "bench",
        "keep",
        "update-expected",
    ])?;
    let lean_src = PathBuf::from(
        args.value("lean-src")
            .ok_or_else(|| format!("--lean-src is required\n{USAGE}"))?,
    );
    let dir = args.value("dir").map(PathBuf::from);
    let pile = match &dir {
        Some(d) => d
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default(),
        None => args.value("pile").unwrap_or("compile").to_string(),
    };
    let runtime_slean = match args.value("runtime").unwrap_or("slean") {
        "slean" => true,
        "lean" => false,
        r => return Err(format!("--runtime: unknown runtime {r}")),
    };
    let update_expected = args.has("update-expected");
    if update_expected && runtime_slean {
        return Err(
            "--update-expected takes expected outputs from Lean's runtime: add --runtime lean"
                .to_string(),
        );
    }
    let root = repo_root();
    if runtime_slean {
        let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
        let st = Command::new(cargo)
            .args([
                "build",
                "--release",
                "-p",
                "slean-rt-static",
                "--features",
                "abi",
            ])
            .current_dir(&root)
            .status()
            .map_err(|e| e.to_string())?;
        if !st.success() {
            return Err("building slean-rt-static failed".to_string());
        }
    }
    let tmp = match args.value("keep") {
        Some(d) => PathBuf::from(d),
        None => std::env::temp_dir().join(format!("slean-rt-tests-{}", std::process::id())),
    };
    let ctx = Ctx {
        pile: dir
            .clone()
            .unwrap_or_else(|| lean_src.join("tests").join(&pile)),
        toolchain: toolchain_dir()?,
        runtime_slean,
        rt_lib: root.join("target/release/libslean_rt_static.a"),
        include: root.join("crates/slean-rt/include"),
        tmp: tmp.clone(),
        bench: args.has("bench"),
        timeout: Duration::from_secs(600),
        update_expected,
    };
    let mut files: Vec<String> = if let Some(d) = &dir {
        std::fs::read_dir(d)
            .map_err(|e| format!("{}: {e}", d.display()))?
            .flatten()
            .filter_map(|e| e.file_name().into_string().ok())
            .filter(|n| n.ends_with(".lean"))
            .collect()
    } else {
        // Tests are the tracked `.lean` files: tests write scratch files (git-ignored) into the pile.
        let ls = Command::new("git")
            .arg("-C")
            .arg(&lean_src)
            .args(["ls-files", "--", &format!("tests/{pile}")])
            .output()
            .map_err(|e| format!("git ls-files: {e}"))?;
        if !ls.status.success() {
            return Err(format!("git ls-files failed in {}", lean_src.display()));
        }
        String::from_utf8_lossy(&ls.stdout)
            .lines()
            .filter_map(|l| {
                l.strip_prefix(&format!("tests/{pile}/"))
                    .map(str::to_string)
            })
            .filter(|n| n.ends_with(".lean") && !n.contains('/'))
            .collect()
    };
    files.retain(|n| args.value("filter").is_none_or(|f| n.contains(f)));
    files.sort();
    let results = par_map(&files, crate::util::jobs(&args), |f| run_test(&ctx, f));
    if args.value("keep").is_none() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    let (mut pass, mut not_compiled, mut needs_cpp, mut fail) = (0, 0, 0, 0);
    for (name, o) in files.iter().zip(&results) {
        match o {
            Outcome::Pass => {
                pass += 1;
                if args.has("verbose") {
                    println!("PASS {name}");
                }
            }
            Outcome::NotCompiled => not_compiled += 1,
            Outcome::NeedsLeanCpp => {
                needs_cpp += 1;
                if args.has("verbose") {
                    println!("NEEDS-LEANCPP {name}");
                }
            }
            Outcome::Fail(e) => {
                fail += 1;
                println!(
                    "FAIL {name}: {}",
                    e.lines().take(40).collect::<Vec<_>>().join("\n")
                );
            }
        }
    }
    println!(
        "{pile} ({} runtime): {pass} passed, {fail} failed, {needs_cpp} need Lean's C++ (import Lean), {not_compiled} not compiled by Lean's suite",
        if runtime_slean { "slean" } else { "Lean's" }
    );
    if fail > 0 {
        Err(format!("{fail} tests failed"))
    } else {
        Ok(())
    }
}

/// `run_before` / `run_after`: Lean's suite runs a test's `.before.sh` / `.after.sh` with bash in
/// the pile directory.
fn run_hook(ctx: &Ctx, test: &Path, suffix: &str) -> Result<(), String> {
    let hook = with_suffix(test, suffix);
    if !hook.exists() {
        return Ok(());
    }
    let path = std::env::var("PATH").unwrap_or_default();
    let mut cmd = Command::new("bash");
    cmd.arg("--").arg(&hook).current_dir(&ctx.pile).env(
        "PATH",
        format!("{}:{path}", ctx.toolchain.join("bin").display()),
    );
    run_tool(&mut cmd, &format!("{}", hook.display()))
}

pub const BENCH_USAGE: &str =
    "  rt-bench --lean-src <lean4 checkout> [--pile compile_bench] [--filter TEXT] [--runs N] [--keep DIR]
      Benchmark sizes of a Lean test pile, each program built twice from the same C (same
      clang and flags): linked with Lean v4.36.0's runtime and with slean-rt. Runs both
      interleaved N times (default 5) and reports median wall times and the ratio.
";

/// The C compiler flags `leanc` uses, plus `-O3 -DNDEBUG` as Lean's test suite does.
const LEANC_CFLAGS: &[&str] = &[
    "-O3",
    "-DNDEBUG",
    "-fstack-clash-protection",
    "-ffp-contract=off",
    "-fdata-sections",
    "-ffunction-sections",
    "-fPIC",
    "-fvisibility=hidden",
];

/// Compiles `c_file` against `include` and links it with Lean's runtime (`slean == false`) or
/// slean-rt, with the system clang in both cases.
fn build_variant(ctx: &Ctx, c_file: &Path, work: &Path, slean: bool) -> Result<PathBuf, String> {
    let name = if slean { "slean" } else { "lean" };
    let obj = work.join(format!("{name}.o"));
    let exe = work.join(format!("{name}.out"));
    let include = if slean {
        ctx.include.clone()
    } else {
        ctx.toolchain.join("include")
    };
    let mut cc = Command::new("clang");
    cc.arg("-c")
        .args(LEANC_CFLAGS)
        .arg("-I")
        .arg(&include)
        .arg(c_file)
        .arg("-o")
        .arg(&obj);
    run_tool(&mut cc, "clang -c")?;
    let t = &ctx.toolchain;
    let lib = t.join("lib").join("lean");
    let mut ld = Command::new("clang");
    ld.arg("-o")
        .arg(&exe)
        .arg(&obj)
        .arg(format!("-L{}", lib.display()))
        .arg("-lStd")
        .arg("-Wl,--start-group")
        .arg("-lInit");
    if slean {
        ld.arg(&ctx.rt_lib).arg("-Wl,--end-group");
    } else {
        ld.arg("-lleanrt").arg("-Wl,--end-group");
        for a in [
            "lean/libcadical.a",
            "libgmp.a",
            "libuv.a",
            "libssl.a",
            "libcrypto.a",
            "libc++.a",
            "libc++abi.a",
            "libunwind.a",
        ] {
            ld.arg(t.join("lib").join(a));
        }
    }
    ld.args(["-lm", "-lpthread", "-ldl", "-lrt"]);
    run_tool(&mut ld, "link")?;
    Ok(exe)
}

fn time_run(ctx: &Ctx, exe: &Path, init: &Init, out: &Path) -> Result<(Duration, String), String> {
    let mut run = Command::new(exe);
    run.args(&init.args).current_dir(&ctx.pile);
    for (k, v) in &init.env {
        match v {
            Some(v) => run.env(k, v),
            None => run.env_remove(k),
        };
    }
    let start = std::time::Instant::now();
    let (code, text) = run_capture(run, out, ctx.timeout, init.max_stack)?;
    let t = start.elapsed();
    if code != 0 && init.exit.is_none() {
        return Err(format!("exit code {code}: {text}"));
    }
    Ok((t, text))
}

pub fn bench(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["lean-src", "pile", "filter", "runs", "keep"])?;
    args.check(&["lean-src", "pile", "filter", "runs", "keep"])?;
    let lean_src = PathBuf::from(
        args.value("lean-src")
            .ok_or_else(|| format!("--lean-src is required\n{BENCH_USAGE}"))?,
    );
    let pile = args.value("pile").unwrap_or("compile_bench");
    let runs: usize = args
        .value("runs")
        .map(|r| r.parse().map_err(|e| format!("--runs: {e}")))
        .transpose()?
        .unwrap_or(5);
    let root = repo_root();
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
    let st = Command::new(cargo)
        .args([
            "build",
            "--release",
            "-p",
            "slean-rt-static",
            "--features",
            "abi",
        ])
        .current_dir(&root)
        .status()
        .map_err(|e| e.to_string())?;
    if !st.success() {
        return Err("building slean-rt-static failed".to_string());
    }
    let keep = args.value("keep").map(PathBuf::from);
    let tmp = keep.clone().unwrap_or_else(|| {
        std::env::temp_dir().join(format!("slean-rt-bench-{}", std::process::id()))
    });
    let ctx = Ctx {
        pile: lean_src.join("tests").join(pile),
        toolchain: toolchain_dir()?,
        runtime_slean: true,
        rt_lib: root.join("target/release/libslean_rt_static.a"),
        include: root.join("crates/slean-rt/include"),
        tmp: tmp.clone(),
        bench: true,
        timeout: Duration::from_secs(1800),
        update_expected: false,
    };
    let mut files: Vec<String> = std::fs::read_dir(&ctx.pile)
        .map_err(|e| e.to_string())?
        .flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|n| n.ends_with(".lean") && !n.starts_with("_tmp"))
        .filter(|n| args.value("filter").is_none_or(|f| n.contains(f)))
        .collect();
    files.sort();
    let mut ratios = Vec::new();
    println!(
        "{:<28} {:>12} {:>12} {:>8}",
        "benchmark", "lean (s)", "slean (s)", "ratio"
    );
    for file in &files {
        let test = ctx.pile.join(file);
        if with_suffix(&test, ".no_bench").exists() || with_suffix(&test, ".no_compile").exists() {
            continue;
        }
        let src = std::fs::read_to_string(&test).map_err(|e| e.to_string())?;
        if imports_lean(&src) || with_suffix(&test, ".before.sh").exists() {
            continue;
        }
        let res = (|| -> Result<(f64, f64), String> {
            let init = parse_init(&with_suffix(&test, ".init.sh"), true)?;
            let work = ctx.tmp.join(file);
            std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
            let c_file = work.join("test.c");
            let mut cmd = Command::new(ctx.toolchain.join("bin").join("lean"));
            cmd.arg(format!("--c={}", c_file.display()))
                .arg("-Dcompiler.postponeCompile=false")
                .args(&init.lean_args)
                .arg(file)
                .current_dir(&ctx.pile);
            run_tool(&mut cmd, "lean -c")?;
            let lean_exe = build_variant(&ctx, &c_file, &work, false)?;
            let slean_exe = build_variant(&ctx, &c_file, &work, true)?;
            let (mut tl, mut ts) = (Vec::new(), Vec::new());
            for _ in 0..runs {
                let (a, out_a) = time_run(&ctx, &lean_exe, &init, &work.join("lean.txt"))?;
                let (b, out_b) = time_run(&ctx, &slean_exe, &init, &work.join("slean.txt"))?;
                if normalize(&out_a) != normalize(&out_b) {
                    return Err(format!(
                        "outputs differ:\n--- lean\n{out_a}--- slean\n{out_b}"
                    ));
                }
                tl.push(a.as_secs_f64());
                ts.push(b.as_secs_f64());
            }
            tl.sort_by(f64::total_cmp);
            ts.sort_by(f64::total_cmp);
            Ok((tl[runs / 2], ts[runs / 2]))
        })();
        match res {
            Ok((l, s)) => {
                println!("{:<28} {:>12.3} {:>12.3} {:>8.3}", file, l, s, s / l);
                ratios.push(s / l);
            }
            Err(e) => println!(
                "{file}: error: {}",
                e.lines().take(10).collect::<Vec<_>>().join("\n")
            ),
        }
    }
    if keep.is_none() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    if !ratios.is_empty() {
        let geo = (ratios.iter().map(|r| r.ln()).sum::<f64>() / ratios.len() as f64).exp();
        println!(
            "geomean slean/lean over {} programs: {:.3}",
            ratios.len(),
            geo
        );
    }
    Ok(())
}

pub const GEN_APPLY_USAGE: &str = "  gen-apply [--check]
      Regenerate crates/slean-rt-core/src/apply_gen.rs (lean_apply_1 .. lean_apply_16, specialized
      per closure arity like Lean's script/apply.lean); --check fails if it is out of date.
";

pub const REGIONS_USAGE: &str = "  regions-archive [--when-cheap] DIR...
      Write DIR/.slean-regions for each library directory DIR (e.g. each entry of LEAN_PATH):
      the region files under it (.olean, .olean.server, .olean.private, .ir, .ir.sig), so that
      importing maps each region from one file (slean_olean::archive). --when-cheap: only a
      missing or stale archive, and only where the filesystem shares blocks or
      SLEAN_TUNE=region-archives=build (what builds run).
";

/// `cargo xtask regions-archive DIR...`
pub fn regions_archive(args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut dirs: Vec<String> = args.collect();
    let when_cheap = dirs.first().is_some_and(|a| a == "--when-cheap");
    if when_cheap {
        dirs.remove(0);
    }
    if dirs.is_empty() {
        return Err(format!("usage:\n{REGIONS_USAGE}"));
    }
    for d in dirs {
        let t = std::time::Instant::now();
        let s = if when_cheap {
            use slean_olean::archive::{Policy, refresh};
            match refresh(std::path::Path::new(&d), Policy::WhenCheap)? {
                Some(s) => s,
                None => {
                    println!("{d}: nothing to do (current, not cheap here, or being written)");
                    continue;
                }
            }
        } else {
            slean_olean::archive::build(std::path::Path::new(&d))?
        };
        println!(
            "{d}: {} regions ({} kept from the previous archive), {:.1} MB, {} skipped, in {:.2?}",
            s.regions,
            s.reused,
            s.bytes as f64 / 1e6,
            s.skipped,
            t.elapsed()
        );
    }
    Ok(())
}

/// The Rust source of `lean_apply_1` .. `lean_apply_16`, following the structure of the C++ that
/// Lean's `script/apply.lean` generates (`src/runtime/apply.cpp`).
fn apply_gen_source() -> String {
    const MAX: usize = 16;
    let mut s = String::new();
    s.push_str(
        "// Generated by `cargo xtask gen-apply`; do not edit. Same structure as the C++ that Lean's\n\
         // `script/apply.lean` generates (`src/runtime/apply.cpp`, Lean 4, Apache 2.0): an exact\n\
         // application calls the code pointer directly with the closure's fixed arguments.\n",
    );
    let seq = |n: usize, f: &dyn Fn(usize) -> String, sep: &str| {
        (0..n).map(f).collect::<Vec<_>>().join(sep)
    };
    for n in 1..=MAX {
        let decls = seq(n, &|i| format!("a{}: O", i + 1), ", ");
        let args = seq(n, &|i| format!("a{}", i + 1), ", ");
        let decs = seq(n, &|i| format!("lean_dec(a{});", i + 1), " ");
        let fx = if n < MAX {
            "            let fx = lean_closure_arg_cptr(f);\n"
        } else {
            ""
        };
        s.push_str(&format!(
            "\n#[abi]\npub unsafe extern \"C-unwind\" fn lean_apply_{n}(f: O, {decls}) -> O {{\n    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned\n    // (`lean_apply_{n}`'s contract). An exact application calls `f`'s code (arity up to 16: one\n    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or\n    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.\n    unsafe {{\n        if lean_is_scalar(f) {{\n            // `f` is an erased proof\n            {decs}\n            return f;\n        }}\n        let arity = lean_closure_arity(f) as usize;\n        let fixed = lean_closure_num_fixed(f) as usize;\n        if arity == fixed + {n} {{\n{fx}            if lean_is_exclusive(f) {{\n                match arity {{\n"
        ));
        for j in n..=MAX {
            let k = j - n;
            let loads = seq(k, &|i| format!("let x{i} = *fx.add({i}); "), "");
            let params = seq(k, &|i| format!("x{i}, "), "");
            s.push_str(&format!(
                "                    {j} => {{\n                        let func: F{j} = core::mem::transmute(lean_closure_fun(f));\n                        {loads}lean_free_small_object(f);\n                        return func({params}{args});\n                    }}\n"
            ));
        }
        s.push_str("                    _ => {}\n                }\n            } else {\n                match arity {\n");
        for j in n..=MAX {
            let k = j - n;
            let loads = seq(
                k,
                &|i| format!("let x{i} = *fx.add({i}); lean_inc(x{i}); "),
                "",
            );
            let params = seq(k, &|i| format!("x{i}, "), "");
            s.push_str(&format!(
                "                    {j} => {{\n                        let func: F{j} = core::mem::transmute(lean_closure_fun(f));\n                        {loads}lean_dec_ref(f);\n                        return func({params}{args});\n                    }}\n"
            ));
        }
        s.push_str(&format!(
            "                    _ => {{}}\n                }}\n            }}\n            apply_exact_big(f, &[{args}])\n        }} else if arity < fixed + {n} {{\n"
        ));
        if n >= 2 {
            s.push_str(&format!("            apply_oversat(f, &[{args}])\n"));
        } else {
            s.push_str("            lean_internal_panic_unreachable()\n");
        }
        s.push_str(&format!(
            "        }} else {{\n            fix_args(f, &[{args}])\n        }}\n    }}\n}}\n"
        ));
    }
    s
}

pub fn gen_apply(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &[])?;
    args.check(&["check"])?;
    let check = args.has("check");
    let path = repo_root().join("crates/slean-rt-core/src/apply_gen.rs");
    let src = apply_gen_source();
    if check {
        let cur = std::fs::read_to_string(&path).unwrap_or_default();
        if cur != src {
            return Err(format!(
                "{} is out of date: run `cargo xtask gen-apply`",
                path.display()
            ));
        }
        return Ok(());
    }
    std::fs::write(&path, src).map_err(|e| format!("{}: {e}", path.display()))?;
    println!("wrote {}", path.display());
    Ok(())
}
