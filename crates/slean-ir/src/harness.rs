//! Lean's `tests/compile` pile, interpreted by slean-ir.
//!
//! Lean runs each test of the pile twice: compiled, and interpreted with `lean --run`
//! (`tests/compile/run_test.sh`). This harness reproduces the interpreted half with slean-ir: the
//! reference `lean` elaborates the test into an `.olean` (printing the same messages `lean --run`
//! prints before running), then `slean-ir run` interprets its `main`. Output (stdout and stderr
//! together) and exit code are checked like `tests/util.sh` does.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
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
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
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

unsafe extern "C" {
    fn kill(pid: i32, sig: i32) -> i32;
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
    let pid = child.id() as i32;
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let _ = tx.send(child.wait());
    });
    match rx.recv_timeout(timeout) {
        Ok(Ok(st)) => Ok(st.code().unwrap_or(128 + 9)),
        Ok(Err(e)) => Err(e.to_string()),
        Err(_) => {
            // SAFETY: signalling our own child.
            unsafe { kill(pid, 9) };
            Err(format!("timed out after {}s", timeout.as_secs()))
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
    if !interpret {
        return Ok(Outcome::NotInterpreted);
    }
    for script in [".before.sh", ".after.sh"] {
        if flag(&test, script) {
            return Err(format!(
                "{script} hooks are not supported by the harness yet"
            ));
        }
    }
    let init = parse_init(&with_suffix(&test, ".init.sh"))?;
    let work = tools.tmp.join(file);
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;
    let olean = work.join("test.olean");
    let out = work.join("out");
    let _ = std::fs::remove_file(&out);
    let _ = std::fs::remove_file(&olean);
    let env = |cmd: &mut Command| {
        cmd.current_dir(dir)
            .env_remove("LEAN_ABORT_ON_NONLINEAR")
            .env("LEAN_SYSROOT", &tools.sysroot);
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
    if code == 0 {
        let mut run = Command::new(&tools.slean_ir);
        run.arg("run").arg(&olean).args(&init.args);
        env(&mut run);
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
                .filter(|f| filter.is_none_or(|p| f.contains(p)))
                .collect()
        })
        .unwrap_or_default();
    files.sort();
    let queue = Mutex::new(files.into_iter());
    let results = Mutex::new(Vec::new());
    std::thread::scope(|s| {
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
