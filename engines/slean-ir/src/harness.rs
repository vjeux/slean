//! Lean's `tests/compile` pile, interpreted by slean-ir.
//!
//! Lean runs each test of the pile twice: compiled, and interpreted with `lean --run`
//! (`tests/compile/run_test.sh`). This harness reproduces the interpreted half with slean-ir: the
//! reference `lean` elaborates the test into an `.olean` (printing the same messages `lean --run`
//! prints before running), then `slean-ir run` interprets its `main`. Output (stdout and stderr
//! together) and exit code are checked like `tests/util.sh` does.

use slean_base::part::Part;
use slean_base::sync::Mutex;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

/// The outcome of one test.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Pass,
    /// Lean's suite does not interpret this test (`.no_interpret` / `.no_interpret_test`).
    NotInterpreted,
    Fail(String),
}

/// What a test's `.init.sh` sets: the only constructs the pile uses.
#[derive(Default, Debug)]
struct Init {
    env: BTreeMap<String, Option<String>>,
    args: Vec<String>,
    leani_args: Vec<String>,
    exit: Option<String>,
    /// `set_stack_size_to_maximum`: raise the stack limit to the hard limit.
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

fn parse_init(path: &Path) -> Result<Init, String> {
    let mut init = Init::default();
    let Ok(text) = std::fs::read_to_string(path) else {
        return Ok(init);
    };
    // Lines inside `if [[ -n $TEST_BENCH ]]; then ... fi`: benchmark sizes, unset in tests.
    let mut in_bench_block = false;
    for line in text.lines() {
        let line = line.trim();
        if in_bench_block {
            if line == "fi" {
                in_bench_block = false;
            }
            continue;
        }
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if line == "if [[ -n $TEST_BENCH ]]; then" {
            in_bench_block = true;
        } else if line == "set_stack_size_to_maximum" {
            init.max_stack = true;
        } else if line.starts_with("TEST_REPEAT") {
            // Benchmark repetitions.
        } else if let Some(var) = line.strip_prefix("unset ") {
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
        } else if let Some(v) = line.strip_prefix("TEST_LEANI_ARGS=") {
            init.leani_args = parse_words(v)?;
        } else {
            return Err(format!("{}: unsupported line `{line}`", path.display()));
        }
    }
    Ok(init)
}

fn flag(test: &Path, suffix: &str) -> bool {
    let mut p = test.as_os_str().to_owned();
    p.push(suffix);
    Path::new(&p).exists()
}

fn with_suffix(test: &Path, suffix: &str) -> PathBuf {
    let mut p = test.as_os_str().to_owned();
    p.push(suffix);
    PathBuf::from(p)
}

#[cfg(unix)]
unsafe extern "C" {
    fn kill(pid: i32, sig: i32) -> i32;
    fn getrlimit(resource: i32, rlim: *mut [u64; 2]) -> i32;
    fn setrlimit(resource: i32, rlim: *const [u64; 2]) -> i32;
}

#[cfg(unix)]
const RLIMIT_STACK: i32 = 3;

/// `set_stack_size_to_maximum` for the child: soft stack limit = hard limit.
fn raise_stack_limit(cmd: &mut Command) {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        // SAFETY: only async-signal-safe calls between fork and exec.
        unsafe {
            cmd.pre_exec(|| {
                let mut lim = [0u64; 2];
                if getrlimit(RLIMIT_STACK, &mut lim) == 0 {
                    lim[0] = lim[1];
                    setrlimit(RLIMIT_STACK, &lim);
                }
                Ok(())
            });
        }
    }
    #[cfg(not(unix))]
    let _ = cmd;
}

/// Runs `cmd` with stdout and stderr appended to `out`, killing it after `timeout`.
fn run_capture(mut cmd: Command, out: &Path, timeout: Duration) -> Result<i32, String> {
    let f = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(out)
        .map_err(|e| e.to_string())?;
    let f2 = f.try_clone().map_err(|e| e.to_string())?;
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(f)
        .stderr(f2)
        .spawn()
        .map_err(|e| format!("spawn {cmd:?}: {e}"))?;
    #[cfg(unix)]
    {
        let pid = child.id() as i32;
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = tx.send(child.wait());
        });
        match rx.recv_timeout(timeout) {
            Ok(Ok(st)) => Ok(slean_base::exit_code::of(&st)),
            Ok(Err(e)) => Err(e.to_string()),
            Err(_) => {
                // SAFETY: signalling our own child.
                unsafe { kill(pid, 9) };
                Err(format!("timed out after {}s", timeout.as_secs()))
            }
        }
    }
    #[cfg(not(unix))]
    {
        let deadline = std::time::Instant::now() + timeout;
        loop {
            match child.try_wait() {
                Ok(Some(st)) => return Ok(slean_base::exit_code::of(&st)),
                Ok(None) => {
                    if std::time::Instant::now() >= deadline {
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err(format!("timed out after {}s", timeout.as_secs()));
                    }
                    std::thread::sleep(Duration::from_millis(20));
                }
                Err(e) => return Err(e.to_string()),
            }
        }
    }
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

/// Tools the harness runs.
pub struct Tools {
    pub lean: PathBuf,
    pub slean_ir: PathBuf,
    /// The reference toolchain, passed to `slean-ir` as `LEAN_SYSROOT` (test directories carry
    /// their own `lean-toolchain` files, which `lean --print-prefix` would follow).
    pub sysroot: PathBuf,
    /// Extra arguments of `slean-ir run` before the module (e.g. `--no-native`).
    pub run_args: Vec<String>,
    /// Compile each test's module ahead of time (`slean-ir aot --file`) and run it from the
    /// library (`slean-ir run --dynlib`).
    pub aot: bool,
    /// Extra environment of `slean-ir run` (e.g. `SLEAN_TUNE=jit-threshold=1` to compile every
    /// function just in time at its first run).
    pub run_env: Vec<(String, String)>,
    pub tmp: PathBuf,
    pub timeout: Duration,
}

/// Runs the test `file` of the pile in `dir`.
pub fn run_test(dir: &Path, file: &str, tools: &Tools) -> Outcome {
    match run_test_inner(dir, file, tools) {
        Ok(o) => o,
        Err(e) => Outcome::Fail(e),
    }
}

fn run_test_inner(dir: &Path, file: &str, tools: &Tools) -> Result<Outcome, String> {
    let test = dir.join(file);
    let interpret = if flag(&test, ".do_interpret_test") {
        true
    } else if flag(&test, ".no_interpret_test") {
        false
    } else if flag(&test, ".do_interpret") {
        true
    } else {
        !flag(&test, ".no_interpret")
    };
    if !interpret || flag(&test, ".no_test") || (tools.aot && flag(&test, ".no_aot")) {
        return Ok(Outcome::NotInterpreted);
    }
    // A test with its own shell hooks (`run_before`/`run_after`, compile_bench's
    // incr_header_load) is not run: slean's tools run no shell scripts (AGENTS.md).
    if flag(&test, ".before.sh") || flag(&test, ".after.sh") {
        return Ok(Outcome::NotInterpreted);
    }
    // Lean's tests keep their settings in `.init.sh`; slean's own (tests/jit) in `.init`, the same
    // lines in a file that is not a script.
    let init = if with_suffix(&test, ".init.sh").exists() {
        parse_init(&with_suffix(&test, ".init.sh"))?
    } else {
        parse_init(&with_suffix(&test, ".init"))?
    };
    let work = tools.tmp.join(file);
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let olean = Part::Olean.at(work.join("test"));
    let out = work.join("out");
    let _ = std::fs::remove_file(&out);
    let _ = std::fs::remove_file(&olean);
    // The variables Lean's test runner sets (`TEST_VARS` in tests/CMakeLists.txt), with the
    // reference toolchain as the build directory and first on `PATH`.
    let path = format!(
        "{}:{}",
        tools.sysroot.join("bin").display(),
        slean_base::env::PATH.text().unwrap_or_default()
    );
    let tests_dir = dir.parent().unwrap_or(dir).to_path_buf();
    let env = |cmd: &mut Command| {
        slean_base::toolchain::Toolchain::at(&tools.sysroot)
            .name_to(cmd)
            .current_dir(dir)
            .env_remove("LEAN_ABORT_ON_NONLINEAR")
            .env("PATH", &path)
            .env("TEST_DIR", &tests_dir)
            .env("SRC_DIR", tests_dir.join("..").join("src"))
            .env("BUILD_DIR", &tools.sysroot)
            .env("SCRIPT_DIR", tests_dir.join("..").join("script"));
        if init.max_stack {
            raise_stack_limit(cmd);
        }
        for (k, v) in &init.env {
            match v {
                Some(v) => cmd.env(k, v),
                None => cmd.env_remove(k),
            };
        }
    };
    let mut elab = Command::new(&tools.lean);
    elab.arg("-Dlinter.all=false")
        .args(&init.leani_args)
        .arg("-o")
        .arg(&olean)
        .arg(file);
    env(&mut elab);
    let mut code = run_capture(elab, &out, tools.timeout)?;
    let mut dynlib = Vec::new();
    if code == 0 && tools.aot {
        let lib = work.join("libtest.so");
        let mut aot = Command::new(&tools.slean_ir);
        aot.arg("aot")
            .arg("--jobs")
            .arg("1")
            .arg("--out")
            .arg(work.join("aot"))
            .arg("--lib")
            .arg(&lib)
            .arg("--file")
            .arg(&olean);
        env(&mut aot);
        let log = work.join("aot.log");
        if run_capture(aot, &log, tools.timeout)? != 0 {
            return Err(format!(
                "slean-ir aot failed:\n{}",
                std::fs::read_to_string(&log).unwrap_or_default()
            ));
        }
        dynlib = vec!["--dynlib".to_string(), lib.to_string_lossy().into_owned()];
    }
    if code == 0 {
        let mut run = Command::new(&tools.slean_ir);
        run.arg("run")
            .args(&tools.run_args)
            .args(&dynlib)
            .arg(&olean)
            .args(&init.args);
        env(&mut run);
        run.envs(tools.run_env.iter().map(|(k, v)| (k, v)));
        code = run_capture(run, &out, tools.timeout)?;
    }
    let produced = normalize(&std::fs::read_to_string(&out).map_err(|e| e.to_string())?);
    if !flag(&test, ".out.ignored") {
        let expected = std::fs::read_to_string(with_suffix(&test, ".out.expected"))
            .unwrap_or_default()
            .replace("\r\n", "\n");
        let produced = produced.replace("\r\n", "\n");
        if expected != produced {
            return Err(format!(
                "unexpected output\n--- expected\n{expected}\n--- produced\n{produced}"
            ));
        }
    }
    let ok = match init.exit.as_deref() {
        None => code == 0,
        Some("nonzero") => code != 0,
        Some(n) => n.parse::<i32>().ok() == Some(code),
    };
    if !ok {
        return Err(format!(
            "exit code {code}, expected {}",
            init.exit.as_deref().unwrap_or("0")
        ));
    }
    Ok(Outcome::Pass)
}

/// Runs every `.lean` test of the pile `dir` whose name contains `filter`, `jobs` at a time.
pub fn run_pile(
    dir: &Path,
    tools: &Tools,
    filter: Option<&str>,
    jobs: usize,
) -> Vec<(String, Outcome)> {
    let mut files: Vec<String> = std::fs::read_dir(dir)
        .map(|rd| {
            rd.filter_map(|e| e.ok())
                .map(|e| e.file_name().to_string_lossy().into_owned())
                .filter(|f| f.ends_with(".lean"))
                // `glob_except` in tests/CMakeLists.txt: transient files tests generate.
                .filter(|f| !f.starts_with("_tmp_"))
                .filter(|f| filter.is_none_or(|p| f.contains(p)))
                .collect()
        })
        .unwrap_or_default();
    files.sort();
    let queue = Mutex::new(files.into_iter());
    let results = Mutex::new(Vec::new());
    slean_base::sync::scope(|s| {
        for _ in 0..jobs.max(1) {
            s.spawn(|| {
                loop {
                    let Some(f) = queue.lock().unwrap().next() else {
                        break;
                    };
                    let o = run_test(dir, &f, tools);
                    results.lock().unwrap().push((f, o));
                }
            });
        }
    });
    let mut r = results.into_inner().unwrap();
    r.sort_by(|a, b| a.0.cmp(&b.0));
    r
}

#[cfg(test)]
mod tests {
    use super::normalize;

    #[test]
    fn measurements() {
        assert_eq!(
            normalize("a\nmeasurement: time 1.5 s\nmeasurement: x 3\nb"),
            "a\nmeasurement: time ...\nmeasurement: x ...\nb"
        );
    }
}
