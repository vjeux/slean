//! spec 040 FR95: the soundness corpus's packages, `tests/soundness/packages/<name>/`: what a single
//! `lean` run of a file cannot reach, a library `lean` loads or a module rebuilt between two runs.
//! Each is run through `lake` with slean and with stock Lean, and the two must give each check the
//! same verdict: the exit code, and the axioms its `#print axioms` lines name.
//!
//! A package is copied to a directory of its own and run in these steps:
//! 1. `lake build` of its default targets, which must succeed.
//! 2. Each `Warm*.lean`, [`WARM_RUNS`] times, by `lake env lean`, in a language server and, with
//!    slean, in its REPL: what a process that lives on then keeps. slean's run fails unless a session
//!    server is up by then, as a run without one checks nothing.
//! 3. The files of `after/` are copied over the package's, and `lake build` again.
//! 4. Each `Check*.lean`, by `lake env lean`, by `lake lean`, by `lake build` of its module, and in the
//!    language server and the REPL of step 2. Stock Lean comes without a REPL: slean's must agree with
//!    stock `lean`.

use crate::soundness_corpus::{CaseFailure, ToolchainBins, extract_axiom_lines};
use serde_json::{Value, json};
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// How often a `Warm*.lean` runs: an environment's first run starts its server and runs by itself.
const WARM_RUNS: usize = 3;

/// A check's verdict: how it ran, its exit code and its axioms.
#[derive(Debug, PartialEq, Eq)]
struct Verdict {
    check: String,
    code: i32,
    axioms: Vec<String>,
}

/// The packages of the corpus at `corpus_dir`, sorted by name.
pub(crate) fn package_dirs(corpus_dir: &Path) -> Vec<PathBuf> {
    let Ok(rd) = std::fs::read_dir(corpus_dir.join("packages")) else {
        return Vec::new();
    };
    let mut dirs: Vec<PathBuf> = rd
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    dirs
}

/// Runs the package `dir` with both toolchains in directories of its own under `tmp` and compares
/// their verdicts.
pub(crate) fn verify_package(
    slean: &ToolchainBins,
    stock: &ToolchainBins,
    dir: &Path,
    tmp: &Path,
) -> Result<(), CaseFailure> {
    let name = dir
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let run = |side: &str, tc: &ToolchainBins, ours: bool| {
        run_package(tc, dir, &tmp.join(format!("{name}-{side}")), ours)
            .map_err(|e| format!("{side}: {e}"))
    };
    let compare = || {
        let want = run("stock", stock, false)?;
        let got = run("slean", slean, true)?;
        let (want, got) = with_repl(want, got);
        differences(&want, &got)
    };
    compare().map_err(|reason| CaseFailure {
        name: format!("packages/{name}"),
        reason,
    })
}

/// `Err` with each check on which slean's verdicts differ from stock Lean's, or when there is none
/// to compare.
fn differences(want: &[Verdict], got: &[Verdict]) -> Result<(), String> {
    if want.is_empty() {
        return Err("no Check*.lean".into());
    }
    let differ: Vec<String> = want
        .iter()
        .zip(got)
        .filter(|(w, g)| w != g)
        .map(|(w, g)| {
            format!(
                "{}: stock exits {} with {:?}, slean {} with {:?}",
                w.check, w.code, w.axioms, g.code, g.axioms
            )
        })
        .collect();
    if !differ.is_empty() {
        return Err(differ.join("; "));
    }
    if want.len() != got.len() {
        return Err(format!(
            "{} checks with stock, {} with slean",
            want.len(),
            got.len()
        ));
    }
    Ok(())
}

/// The package's `<prefix>*.lean` files, sorted.
fn files(dir: &Path, prefix: &str) -> Result<Vec<String>, String> {
    let mut names: Vec<String> = std::fs::read_dir(dir)
        .map_err(|e| format!("read {}: {e}", dir.display()))?
        .filter_map(|e| e.ok()?.file_name().into_string().ok())
        .filter(|n| n.starts_with(prefix) && n.ends_with(".lean"))
        .collect();
    names.sort();
    Ok(names)
}

/// The steps of the package `dir` (see the module's documentation) in the new directory `work`;
/// `ours`: with slean, whose `Warm*.lean` runs must leave a session server, and whose REPL runs the
/// files too.
fn run_package(
    tc: &ToolchainBins,
    dir: &Path,
    work: &Path,
    ours: bool,
) -> Result<Vec<Verdict>, String> {
    let _ = std::fs::remove_dir_all(work);
    crate::util::copy_tree(dir, work)?;
    let after = work.join("after");
    let edits = after.is_dir().then(|| dir.join("after"));
    let _ = std::fs::remove_dir_all(&after);
    let runtime = Runtime::new()?;
    let env = Environment::new(tc, work, &runtime)?;
    let lake = |args: &[&str]| env.lake(work, args);
    let build = || match lake(&["build"])? {
        (0, _) => Ok(()),
        (code, out) => Err(format!("lake build exits {code}:\n{out}")),
    };
    build()?;
    let mut sessions = vec![Session::editor(tc, work, &env)?];
    if ours {
        sessions.push(Session::repl(work, &env)?);
    }
    let warm = files(work, "Warm")?;
    for f in &warm {
        for _ in 0..WARM_RUNS {
            let (code, out) = lake(&["env", "lean", f])?;
            if code != 0 {
                return Err(format!("{f} exits {code}:\n{out}"));
            }
            for s in &mut sessions {
                let (code, out) = s.run(work, f)?;
                if code != 0 {
                    return Err(format!("{f} has an error in the {}:\n{out}", s.name()));
                }
            }
        }
    }
    // Only Linux has the session server (spec 044 FR23).
    if ours && cfg!(target_os = "linux") && !warm.is_empty() && runtime.sockets().is_empty() {
        return Err("no session server took a run: the package checks nothing".into());
    }
    if let Some(edits) = edits {
        crate::util::copy_tree(&edits, work)?;
        build()?;
    }
    let checks = files(work, "Check")?;
    let verdict = |check: String, (code, out): (i32, String)| Verdict {
        check,
        code,
        axioms: axioms(&out),
    };
    let mut verdicts = Vec::new();
    for f in &checks {
        let module = f.trim_end_matches(".lean");
        verdicts.push(verdict(format!("{BY_LEAN}{f}"), lake(&["env", "lean", f])?));
        verdicts.push(verdict(format!("lake lean {f}"), lake(&["lean", f])?));
        verdicts.push(verdict(
            format!("lake build {module}"),
            lake(&["build", module])?,
        ));
    }
    for mut s in sessions {
        for f in &checks {
            let check = format!("{} {f}", s.name());
            verdicts.push(match s.run(work, f) {
                Ok(answer) => verdict(check, answer),
                // A worker that crashed is a verdict: the other checks still have theirs.
                Err(e) => Verdict {
                    check,
                    code: CRASHED,
                    axioms: vec![e],
                },
            });
        }
    }
    Ok(verdicts)
}

/// The exit code a check has when a signal ended its run, or its session ended: none of Lean's.
const CRASHED: i32 = 128;

/// How a check's verdict by `lean` itself is named, before the file.
const BY_LEAN: &str = "lake env lean ";

/// Stock Lean's verdicts `want`, with one for each of slean's REPL (`got`'s): the one of its `lean`, as
/// stock Lean comes without a REPL. In both, the axioms of `native_decide` have no numbers there.
fn with_repl(mut want: Vec<Verdict>, mut got: Vec<Verdict>) -> (Vec<Verdict>, Vec<Verdict>) {
    for g in &mut got {
        let Some(f) = g.check.strip_prefix("repl ") else {
            continue;
        };
        g.axioms = unnumbered(&g.axioms);
        let by_lean = format!("{BY_LEAN}{f}");
        if let Some(w) = want.iter().find(|w| w.check == by_lean) {
            want.push(Verdict {
                check: g.check.clone(),
                code: w.code,
                axioms: unnumbered(&w.axioms),
            });
        }
    }
    (want, got)
}

/// `axioms` without the numbers that end the names of `native_decide`'s: they say how the elaborator
/// ran, not what a declaration depends on (`ax_1_1` with `Elab.async`, which `lean` turns on and a REPL
/// does not; `ax_1`).
fn unnumbered(axioms: &[String]) -> Vec<String> {
    const AXIOM: &str = "._native.native_decide.ax";
    let numbers = |c: char| c == '_' || c.is_ascii_digit();
    axioms
        .iter()
        .map(|l| {
            let mut parts = l.split(AXIOM);
            let first = parts.next().unwrap_or_default().to_string();
            parts.fold(first, |l, rest| {
                l + AXIOM + rest.trim_start_matches(numbers)
            })
        })
        .collect()
}

/// The `#print axioms` lines of `out`, each from the declaration's name: `lake build` puts the
/// message's kind and place before it.
fn axioms(out: &str) -> Vec<String> {
    extract_axiom_lines(out)
        .into_iter()
        .map(|l| match l.find('\'') {
            Some(at) => l[at..].to_string(),
            None => l,
        })
        .collect()
}

/// What a toolchain's programs run with in a package: its programs first in `PATH`, and a cache and a
/// runtime directory of the run's own.
struct Environment {
    bin: PathBuf,
    vars: Vec<(String, String)>,
}

impl Environment {
    fn new(tc: &ToolchainBins, work: &Path, runtime: &Runtime) -> Result<Environment, String> {
        let bin = tc
            .lean
            .parent()
            .ok_or("lean has no directory")?
            .canonicalize()
            .map_err(|e| format!("{}: {e}", tc.lean.display()))?;
        let path = std::env::var("PATH").unwrap_or_default();
        let vars = [
            ("PATH", format!("{}:{path}", bin.display())),
            ("XDG_CACHE_HOME", work.join(".xdg").display().to_string()),
            ("XDG_RUNTIME_DIR", runtime.0.display().to_string()),
        ]
        .map(|(k, v)| (k.to_string(), v))
        .to_vec();
        Ok(Environment { bin, vars })
    }

    /// `lake` with `args` in `work`.
    fn command(&self, work: &Path, args: &[&str]) -> Command {
        let mut cmd = Command::new(self.bin.join("lake"));
        cmd.args(args)
            .current_dir(work)
            .envs(self.vars.iter().map(|(k, v)| (k, v)));
        for k in OUTSIDE {
            cmd.env_remove(k);
        }
        cmd
    }

    /// Runs `lake` with `args` in `work`: its exit code and its output.
    fn lake(&self, work: &Path, args: &[&str]) -> Result<(i32, String), String> {
        let out = self
            .command(work, args)
            .output()
            .map_err(|e| format!("{}: {e}", self.bin.join("lake").display()))?;
        let text = [&out.stdout, &out.stderr].map(|b| String::from_utf8_lossy(b).into_owned());
        let text = text.concat();
        match crate::soundness_corpus::two_verdicts(&text) {
            Some(l) => Err(l),
            None => Ok((out.status.code().unwrap_or(CRASHED), text)),
        }
    }
}

/// Variables of the caller's environment a package's runs go without.
const OUTSIDE: [&str; 3] = [
    "LEAN_PATH",
    "LEAN_SYSROOT",
    "SLEAN_INTERNAL_NO_SESSION_SERVER",
];

/// How long a session (the language server or the REPL) has for one file.
const SESSION_TIMEOUT: Duration = Duration::from_secs(120);

/// A process that lives across the package's edit: the language server, or the REPL.
enum Session {
    Editor(Box<crate::lsp_replay::Lsp>),
    Repl(Repl),
}

impl Session {
    /// The toolchain's language server for the package in `work`.
    fn editor(tc: &ToolchainBins, work: &Path, env: &Environment) -> Result<Session, String> {
        let mut lsp = crate::lsp_replay::Lsp::start(&tc.lean, &[], work, &env.vars, None)?;
        lsp.initialize(work, SESSION_TIMEOUT)?;
        Ok(Session::Editor(Box::new(lsp)))
    }

    /// The REPL beside the toolchain's `lake`, run by it.
    fn repl(work: &Path, env: &Environment) -> Result<Session, String> {
        let bin = env.bin.join("repl").display().to_string();
        Repl::start(env.command(work, &["env", &bin])).map(Session::Repl)
    }

    fn name(&self) -> &'static str {
        match self {
            Session::Editor(_) => "editor",
            Session::Repl(_) => "repl",
        }
    }

    /// Runs the file `f` of `work`: whether it has an error (1) or none (0), and its messages.
    fn run(&mut self, work: &Path, f: &str) -> Result<(i32, String), String> {
        let file = work.join(f);
        let text =
            std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        match self {
            Session::Editor(lsp) => {
                // Opened and closed, as an editor does: the next opening has a worker of its own.
                let uri = format!("file://{}", file.display());
                let since = std::time::Instant::now();
                lsp.notify(
                    "textDocument/didOpen",
                    json!({"textDocument": {
                        "uri": uri, "languageId": "lean4", "version": 1, "text": text,
                    }}),
                )?;
                let (_, diagnostics) = lsp.processed(&uri, 1, since, SESSION_TIMEOUT)?;
                lsp.notify(
                    "textDocument/didClose",
                    json!({"textDocument": {"uri": uri}}),
                )?;
                Ok(messages(&diagnostics, "message", |d| d["severity"] == 1))
            }
            Session::Repl(repl) => {
                let answer = repl.command(&text)?;
                Ok(messages(&answer["messages"], "data", |m| {
                    m["severity"] == "error"
                }))
            }
        }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        // (the REPL ends itself)
        if let Session::Editor(lsp) = self {
            lsp.kill();
        }
    }
}

/// The texts (the field `text`) of a list of messages, one a line, and 1 when one is an error.
fn messages(list: &Value, text: &str, error: impl Fn(&Value) -> bool) -> (i32, String) {
    let list = list.as_array().map(Vec::as_slice).unwrap_or_default();
    let out: Vec<&str> = list.iter().filter_map(|m| m[text].as_str()).collect();
    (i32::from(list.iter().any(error)), out.join("\n"))
}

/// The toolchain's REPL: a JSON command and an empty line in, a JSON answer and an empty line out.
struct Repl {
    child: std::process::Child,
    answers: std::sync::mpsc::Receiver<String>,
}

impl Repl {
    fn start(mut cmd: Command) -> Result<Repl, String> {
        use std::process::Stdio;
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("repl: {e}"))?;
        let out = child.stdout.take().ok_or("repl: no standard output")?;
        let (tx, answers) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut answer = String::new();
            for line in std::io::BufReader::new(out).lines().map_while(Result::ok) {
                if !line.trim().is_empty() {
                    answer.push_str(&line);
                    answer.push('\n');
                } else if !answer.is_empty() && tx.send(std::mem::take(&mut answer)).is_err() {
                    return;
                }
            }
        });
        Ok(Repl { child, answers })
    }

    fn command(&mut self, text: &str) -> Result<Value, String> {
        let stdin = self.child.stdin.as_mut().ok_or("repl: no standard input")?;
        writeln!(stdin, "{}\n", json!({ "cmd": text }))
            .and_then(|()| stdin.flush())
            .map_err(|e| format!("repl: {e}"))?;
        let answer = self
            .answers
            .recv_timeout(SESSION_TIMEOUT)
            .map_err(|e| format!("repl: no answer: {e}"))?;
        serde_json::from_str(&answer).map_err(|e| format!("repl: {e}: {answer}"))
    }
}

impl Drop for Repl {
    fn drop(&mut self) {
        // The end of its input ends it; it is not waited for longer than that takes.
        drop(self.child.stdin.take());
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// A run's own runtime directory (`XDG_RUNTIME_DIR`): its session servers are not counted among the
/// user's, which are few (`MAX_SERVERS`), and end with it.
struct Runtime(PathBuf);

impl Runtime {
    /// In `/tmp`, whatever `TMPDIR` says: a longer socket path falls back to the user's directory.
    fn new() -> Result<Runtime, String> {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let base = if cfg!(unix) {
            PathBuf::from("/tmp")
        } else {
            std::env::temp_dir()
        };
        let dir = base.join(format!("slean-packages-{}-{n}", std::process::id()));
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        Ok(Runtime(dir))
    }

    /// The sockets of its session servers that take a connection.
    fn sockets(&self) -> Vec<PathBuf> {
        let Ok(rd) = std::fs::read_dir(self.0.join("slean")) else {
            return Vec::new();
        };
        rd.filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "sock"))
            .filter(|p| crate::util::socket_ready(p))
            .collect()
    }
}

impl Drop for Runtime {
    fn drop(&mut self) {
        #[cfg(unix)]
        for sock in self.sockets() {
            if let Ok(mut c) = std::os::unix::net::UnixStream::connect(&sock) {
                let _ = writeln!(c, "{{\"shutdown\": true}}");
                let _ = std::io::BufReader::new(c).read_line(&mut String::new());
            }
        }
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verdict(check: &str, code: i32, axioms: &[&str]) -> Verdict {
        Verdict {
            check: check.into(),
            code,
            axioms: axioms.iter().map(|a| a.to_string()).collect(),
        }
    }

    /// spec 040 FR95: a proof only slean accepts is a difference, and so is a package without a
    /// check or a check only one side ran.
    #[test]
    fn a_package_s_verdicts_must_be_stock_lean_s() {
        let rejected = || {
            verdict(
                "lake build Check",
                1,
                &["'boom' depends on axioms: [sorryAx]"],
            )
        };
        assert_eq!(differences(&[rejected()], &[rejected()]), Ok(()));
        let accepted = verdict(
            "lake build Check",
            0,
            &["'boom' depends on axioms: [no._native.native_decide.ax_1_1]"],
        );
        let e = differences(&[rejected()], &[accepted]).unwrap_err();
        assert!(e.starts_with("lake build Check: stock exits 1"), "{e}");
        assert!(differences(&[], &[]).is_err());
        assert!(differences(&[rejected()], &[]).is_err());
    }

    /// spec 040 FR95: slean's REPL is held to stock `lean`'s verdicts, the numbers of `native_decide`'s
    /// axioms aside.
    #[test]
    fn a_repl_s_verdicts_are_lean_s_but_for_the_axioms_numbers() {
        let boom = |axiom: &str| format!("'boom' depends on axioms: [propext, {axiom}]");
        let run = |check: &str, axiom: &str| verdict(check, 0, &[boom(axiom).as_str()]);
        let one = "boom._native.native_decide.ax_1_1";
        let want = || vec![run("lake env lean C.lean", one)];
        let compared = |repl: &str| {
            let mut got = want();
            got.push(run("repl C.lean", repl));
            let (want, got) = with_repl(want(), got);
            differences(&want, &got)
        };
        assert_eq!(compared("boom._native.native_decide.ax_1"), Ok(()));
        assert!(compared("sorryAx").is_err());
        assert!(compared("bang._native.native_decide.ax_1").is_err());
    }

    /// spec 040 FR95: the axioms compared are the ones a declaration depends on, however `lean` or
    /// `lake` words the line before its name.
    #[test]
    fn axioms_are_read_from_lean_and_from_lake() {
        let want = vec!["'boom' depends on axioms: [sorryAx]".to_string()];
        assert_eq!(axioms("'boom' depends on axioms: [sorryAx]\n"), want);
        assert_eq!(
            axioms("info: Check.lean:5:0: 'boom' depends on axioms: [sorryAx]\n"),
            want
        );
    }
}
