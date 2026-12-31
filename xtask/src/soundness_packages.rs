//! spec 040 FR95: the soundness corpus's packages, `tests/soundness/packages/<name>/`: what a single
//! `lean` run of a file cannot reach, a library `lean` loads or a module rebuilt between two runs.
//! Each is run through `lake` with slean and with stock Lean, and the two must give each check the
//! same verdict: the exit code, and the axioms its `#print axioms` lines name.
//!
//! A package is copied to a directory of its own and run in these steps:
//! 1. `lake build` of its default targets, which must succeed.
//! 2. Each `Warm*.lean`, [`WARM_RUNS`] times, by `lake env lean`, in a language server and, with
//!    slean, in its REPL: what a process that lives on then keeps.
//! 3. The files of `after/` are copied over the package's, and `lake build` again.
//! 4. Each `Check*.lean`, by `lake env lean`, by `lake lean`, by `lake build` of its module, and in the
//!    language server and the REPL of step 2. The server is the one that `lake serve` starts, as for an editor. Stock Lean comes without a
//!    REPL: slean's must agree with stock `lean`. `lake env lean` loads no library: a `CheckLoaded*.lean`, whose imports have several functions of
//!    one name, is held there to what stock Lean says with the library loaded (spec 015 FR78).
//! 5. `leanchecker` of the module of each `Replay*.lean`, once `lake build` has made it, which must succeed: what the kernel says of a file
//!    whose declarations nothing has checked before.
//!
//! A check whose first line is `-- slean-refuses-from: X.Y.Z (why)` has a theorem that stock Lean accepts from
//! that release on and slean refuses, in one way at least that the check runs.

use crate::soundness_corpus::{
    Apart, CaseFailure, RUN_TIMEOUT, ToolchainBins, Way, beside, extract_axiom_lines, judged,
    run_ended, two_verdicts,
};
use serde_json::{Value, json};
use slean_oracle::normalize::{file_uri, real_path};
use slean_oracle::process::Spec;
use slean_oracle::toolchain::{clean_env, path_from};
use std::ffi::OsString;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// How often a `Warm*.lean` runs.
const WARM_RUNS: usize = 3;

/// A check's verdict: how it ran, its exit code and its axioms.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Verdict {
    check: String,
    code: i32,
    axioms: Vec<String>,
    /// All that it said, for whoever looks for the cause of a difference: two verdicts are the same without it.
    said: String,
}

impl Verdict {
    fn is(&self, other: &Verdict) -> bool {
        let of = |v: &Verdict| (v.check.clone(), v.code, v.axioms.clone());
        of(self) == of(other)
    }

    /// What slean's run said, where it ended otherwise than stock Lean's (`self`'s): its last lines.
    fn why(&self, slean: &Verdict) -> String {
        let last = slean.said.trim_end().lines().rev().take(12);
        let last: Vec<&str> = last.collect();
        match slean.code == self.code || last.is_empty() {
            true => String::new(),
            false => {
                let lines: Vec<String> = last.iter().rev().map(|l| format!("\n    {l}")).collect();
                format!(", where it said{}\n  ", lines.concat())
            }
        }
    }
}

/// The packages of the corpus at `corpus_dir`, sorted by name.
pub(crate) fn package_dirs(corpus_dir: &Path) -> Vec<PathBuf> {
    dirs_in(&corpus_dir.join("packages"))
}

/// The directories in `dir`, sorted by name.
pub(crate) fn dirs_in(dir: &Path) -> Vec<PathBuf> {
    let Ok(rd) = std::fs::read_dir(dir) else {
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
    stock_ver: (u32, u32, u32),
    dir: &Path,
    tmp: &Path,
) -> Result<(), CaseFailure> {
    let name = dir
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let name = format!("packages/{name}");
    let run = |side: &str, tc: &ToolchainBins, ours: Option<Way>| {
        let work = tmp.join(format!("{}-{side}", name.replace('/', "-")));
        run_package(tc, dir, &work, ours).map_err(|e| format!("{side}: {e}"))
    };
    let compare = || {
        let want = run("stock", stock, None)?;
        says_something(&want)?;
        let by_definition = cfg!(windows) && name == ITS_OWN_ON_WINDOWS;
        for way in Way::ALL {
            let found = match run(&format!("slean-{way:?}"), slean, Some(way)) {
                Ok(got) => {
                    let (want, got) = with_repl(as_in_a_server(want.clone(), &got), got);
                    match by_definition {
                        true => stocks_or_as_defined(&want, &got),
                        false => differences(&want, &got, &refused(dir, stock_ver)?),
                    }
                }
                Err(e) => Err(e.into()),
            };
            judged(way, &name, found)?;
        }
        Ok(())
    };
    compare().map_err(|reason| CaseFailure {
        name: name.clone(),
        reason,
    })
}

/// The package whose C code has functions under the names of Lean's. On Windows stock Lean runs these wherever a module of the package calls one of Lean's by that name: the
/// linker has bound the package's library to its own there. slean runs Lean's on each system (DIFFERENCES.md, "C code with a function under the name of one of Lean's").
/// So where slean differs from stock Lean there, it's held to what the definitions say ([`stocks_or_as_defined`]), and it must differ somewhere.
const ITS_OWN_ON_WINDOWS: &str = "packages/leans_names_in_c";

/// `Err` with each of slean's verdicts `got` that isn't what its file's definitions say, or when all are stock Lean's, `want`. A theorem's name says what the definitions do: `wrong` and `contradiction` are so, and
/// have no proof but `sorry`; any other has one, or none where stock Lean refuses it, too (a file whose library nobody has loaded).
fn stocks_or_as_defined(want: &[Verdict], got: &[Verdict]) -> Result<(), Apart> {
    let is_wrong = |axioms: &str| {
        let name = |n: &str| axioms.starts_with(&format!("'{n}'"));
        name("wrong") || name("contradiction")
    };
    let is_refused = |axioms: &str| axioms.contains("sorryAx");
    let is_right = |v: &Verdict| {
        let any_wrong = v.axioms.iter().any(|a| is_wrong(a));
        let each = v.axioms.iter().all(|a| is_wrong(a) == is_refused(a));
        !v.axioms.is_empty() && each && v.code == i32::from(any_wrong)
    };
    let both_refuse = |v: &Verdict| {
        let is_stocks = want.iter().any(|w| w.is(v));
        is_stocks && v.axioms.iter().all(|a| is_refused(a) || !is_wrong(a))
    };
    if got.iter().all(|v| want.iter().any(|w| w.is(v))) {
        return Err("as stock Lean in all: take it out of ITS_OWN_ON_WINDOWS"
            .to_string()
            .into());
    }
    let apart = got.iter().filter(|v| !is_right(v) && !both_refuse(v));
    let apart: Vec<_> = apart
        .map(|v| format!("{} exits {} with {:?}", v.check, v.code, v.axioms))
        .collect();
    match apart.is_empty() && got.len() == want.len() {
        true => Ok(()),
        false => Err(format!("not what the definitions say: {}", apart.join("; ")).into()),
    }
}

/// `Err` where stock Lean's verdicts `want` have nothing in them that slean's could be held to: a run that a signal ended, or a language
/// server that says nothing of a file's theorems where `lake lean`, which loads the same libraries, does. (Both servers failed at the first
/// import of six files, in the same words, and the corpus was right: until Dec 24, 2026.)
fn says_something(want: &[Verdict]) -> Result<(), String> {
    for w in want {
        if w.code == CRASHED {
            return Err(format!(
                "{}: stock Lean ends there: {:?}",
                w.check, w.axioms
            ));
        }
        let Some(f) = w.check.strip_prefix("editor ") else {
            continue;
        };
        let by_lake = want.iter().find(|w| w.check == format!("lake lean {f}"));
        if w.axioms.is_empty() && by_lake.is_some_and(|l| !l.axioms.is_empty()) {
            return Err(format!(
                "{}: stock Lean's server says nothing of its theorems, and its `lake lean` does",
                w.check
            ));
        }
    }
    Ok(())
}

/// The checks of the package `dir` with a theorem that slean refuses and stock Lean of version `stock_ver`
/// accepts, by their files' names without the ending.
fn refused(dir: &Path, stock_ver: (u32, u32, u32)) -> Result<Vec<String>, String> {
    let mut checks = files(dir, "Check")?;
    checks.retain(|f| {
        std::fs::read_to_string(dir.join(f)).is_ok_and(|text| {
            let from = text.strip_prefix("-- slean-refuses-from: ");
            from.and_then(crate::soundness_corpus::version)
                .is_some_and(|v| v <= stock_ver)
        })
    });
    Ok(checks
        .iter()
        .map(|f| f.trim_end_matches(".lean").to_string())
        .collect())
}

/// Whether slean's verdict `got` is stock Lean's `want` but for declarations it refuses, one at least.
fn refuses_more(want: &Verdict, got: &Verdict) -> bool {
    let refused = |a: &String| a.ends_with("depends on axioms: [sorryAx]");
    let whose = |a: &str| a.split(" depends on").next().map(str::to_string);
    let pairs: Vec<_> = want.axioms.iter().zip(&got.axioms).collect();
    want.check == got.check
        && got.code == 1
        && want.axioms.len() == got.axioms.len()
        && pairs.iter().any(|(w, g)| w != g)
        && pairs
            .iter()
            .all(|(w, g)| w == g || refused(g) && whose(w) == whose(g))
}

/// `Err` with each check on which slean's verdicts differ from stock Lean's, or when there is none
/// to compare. Of the checks `refused`, slean must refuse more than stock Lean somewhere, and may not accept more.
fn differences(want: &[Verdict], got: &[Verdict], refused: &[String]) -> Result<(), Apart> {
    if want.is_empty() {
        return Err("no Check*.lean".to_string().into());
    }
    let of = |v: &Verdict| {
        let file = v.check.rsplit(' ').next().unwrap_or_default();
        let name = file.trim_end_matches(".lean");
        refused.iter().position(|r| r == name)
    };
    let mut met = vec![false; refused.len()];
    let mut apart = Vec::new();
    for (w, g) in want.iter().zip(got) {
        match of(w) {
            Some(i) if refuses_more(w, g) => met[i] = true,
            _ if !w.is(g) => apart.push((w, g)),
            _ => {}
        }
    }
    let differ: Vec<String> = apart
        .into_iter()
        .map(|(w, g)| {
            format!(
                "{}: stock exits {} with {:?}, slean {} with {:?}{}",
                w.check,
                w.code,
                w.axioms,
                g.code,
                g.axioms,
                w.why(g)
            )
        })
        .collect();
    if !differ.is_empty() {
        return Err(differ.join("; ").into());
    }
    if want.len() != got.len() {
        let (want, got) = (want.len(), got.len());
        return Err(format!("{want} checks with stock, {got} with slean").into());
    }
    if let Some(i) = met.iter().position(|m| !m) {
        return Err(format!(
            "{}: stock Lean's verdicts are slean's, take its first line out",
            refused[i]
        )
        .into());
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
/// `ours`: with slean, in this way, whose REPL runs the files too.
fn run_package(
    tc: &ToolchainBins,
    dir: &Path,
    work: &Path,
    ours: Option<Way>,
) -> Result<Vec<Verdict>, String> {
    let _ = std::fs::remove_dir_all(work);
    crate::util::copy_tree(dir, work)?;
    let after = work.join("after");
    let edits = after.is_dir().then(|| dir.join("after"));
    let _ = std::fs::remove_dir_all(&after);
    let mut asked = ours.map_or(Vec::new(), |way| tc.with_env(way.env()));
    // (On v4.33.1 stock's Lake doesn't have `lean` load Lake's library before one that was linked with it, as v4.34.1's does, and the
    // system's loader doesn't find it by itself: `lake build` ends there. `lake env` says where it is, by this variable.)
    let libraries = tc.lib_dir.as_ref().map(|dir| dir.display().to_string());
    if let Some(dir) = libraries.filter(|_| ours.is_none()) {
        asked.push(("LD_LIBRARY_PATH".to_string(), dir));
    }
    // (On Windows a library is linked with those that it imports, and `lean` is told of that one alone. Windows looks for the others in `PATH`, where Lake doesn't put them:
    // stock's `lake build` ends there, "error loading library …: 126". slean's needs nobody's help.)
    let beside_lean = match cfg!(windows) && ours.is_none() {
        true => libraries_of(work)?,
        false => Vec::new(),
    };
    let env = Environment::new(tc, work, &asked, beside_lean)?;
    let lake = |args: &[&str]| env.lake(work, args);
    let build = || match lake(&["build"])? {
        (0, _) => Ok(()),
        (code, out) => Err(format!("lake build exits {code}:\n{out}")),
    };
    build()?;
    let mut sessions = vec![Session::editor(work, &env)?];
    if ours.is_some() {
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
    if let Some(edits) = edits {
        crate::util::copy_tree(&edits, work)?;
        build()?;
    }
    let checks = files(work, "Check")?;
    let verdict = |check: String, (code, out): (i32, String)| Verdict {
        check,
        code,
        axioms: axioms(&out),
        said: out,
    };
    let mut verdicts = Vec::new();
    for f in &checks {
        let module = f.trim_end_matches(".lean");
        let by_lake = lake(&["lean", f])?;
        let by_lean = match ours.is_none() && f.starts_with("CheckLoaded") {
            true => by_lake.clone(),
            false => lake(&["env", "lean", f])?,
        };
        verdicts.push(verdict(format!("{BY_LEAN}{f}"), by_lean));
        verdicts.push(verdict(format!("lake lean {f}"), by_lake));
        verdicts.push(verdict(
            format!("lake build {module}"),
            lake(&["build", module])?,
        ));
    }
    for f in files(work, "Replay")? {
        let module = f.trim_end_matches(".lean");
        let (code, out) = lake(&["build", module])?;
        if code != 0 {
            return Err(format!("{f} exits {code}:\n{out}"));
        }
        let (code, said) = lake(&["env", &env.program("leanchecker"), module])?;
        verdicts.push(Verdict {
            check: format!("leanchecker {module}"),
            code,
            axioms: Vec::new(),
            said,
        });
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
                    said: String::new(),
                },
            });
        }
    }
    Ok(verdicts)
}

/// Where Lake puts the shared libraries of the package in `work`, and of those in directories of it.
fn libraries_of(work: &Path) -> Result<Vec<PathBuf>, String> {
    let is_package = |dir: &PathBuf| {
        ["lean", "toml"]
            .iter()
            .any(|x| dir.join(format!("lakefile.{x}")).is_file())
    };
    let packages = std::iter::once(work.to_path_buf())
        .chain(dirs_in(work))
        .filter(is_package);
    let real = |dir: PathBuf| real_path(&dir).map_err(|e| format!("{}: {e}", dir.display()));
    packages
        .map(|dir| Ok(real(dir)?.join(".lake").join("build").join("lib")))
        .collect()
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
                said: String::new(),
            });
        }
    }
    (want, got)
}

/// Stock Lean's verdicts `want`, as slean's `got` are held to them: where stock's language server says another thing of a file than
/// stock's `lean`, what slean's says of each theorem has to be one of the two. (In the server a file of the module system has the names of
/// modules that it can't see, too: packages/hidden_names.)
fn as_in_a_server(mut want: Vec<Verdict>, got: &[Verdict]) -> Vec<Verdict> {
    let by_lean = |f: &str| want.iter().find(|w| w.check == format!("{BY_LEAN}{f}"));
    let of_both = |server: &Verdict| {
        let lean = by_lean(server.check.strip_prefix("editor ")?)?;
        let ours = got.iter().find(|g| g.check == server.check)?;
        let same_many = [server, lean].map(|w| w.axioms.len()) == [ours.axioms.len(); 2];
        let stocks = server.axioms.iter().zip(&lean.axioms);
        let mut each = ours.axioms.iter().zip(stocks);
        let is_one = same_many && each.all(|(o, (s, l))| o == s || o == l);
        (is_one && [server.code, lean.code].contains(&ours.code)).then(|| ours.clone())
    };
    let as_ours: Vec<_> = want.iter().map(of_both).collect();
    for (w, ours) in want.iter_mut().zip(as_ours) {
        *w = ours.unwrap_or_else(|| w.clone());
    }
    want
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

/// What a toolchain's programs run with in a package: its programs first in `PATH`, and the directories `then` behind them, a cache of the run's own, and
/// what the run asks for.
struct Environment {
    lean: PathBuf,
    vars: Vec<(OsString, OsString)>,
}

impl Environment {
    fn new(
        tc: &ToolchainBins,
        work: &Path,
        asked: &[(String, String)],
        then: Vec<PathBuf>,
    ) -> Result<Environment, String> {
        let bin = tc.lean.parent().ok_or("lean has no directory")?;
        let bin = real_path(bin).map_err(|e| format!("{}: {e}", tc.lean.display()))?;
        let own = [
            (
                "PATH".into(),
                path_from([bin.clone()].into_iter().chain(then)),
            ),
            ("XDG_CACHE_HOME".into(), work.join(".xdg").into()),
        ];
        let asked = asked.iter().map(|(k, v)| (k.into(), v.into()));
        let vars = own.into_iter().chain(asked).collect();
        let lean = bin.join(tc.lean.file_name().unwrap_or_default());
        Ok(Environment { lean, vars })
    }

    /// The toolchain's program `name`, for `lake env`.
    fn program(&self, name: &str) -> String {
        beside(&self.lean, name).display().to_string()
    }

    /// `lake` with `args` in `work`.
    fn command(&self, work: &Path, args: &[&str]) -> Command {
        let mut cmd = Command::new(self.program("lake"));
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
        let mut spec = clean_env(Spec::new(self.program("lake"), work))
            .args(args)
            .timeout(RUN_TIMEOUT);
        for (k, v) in &self.vars {
            spec = spec.env(k, v);
        }
        let (code, said) = run_ended(spec, &work.join(".run"))?;
        match two_verdicts(&said) {
            Some(l) => Err(l),
            None => Ok((code, said)),
        }
    }
}

/// Variables of the caller's environment a package's runs go without.
const OUTSIDE: [&str; 2] = ["LEAN_PATH", "LEAN_SYSROOT"];

/// How long a session (the language server or the REPL) has for one file.
const SESSION_TIMEOUT: Duration = Duration::from_secs(120);

/// A process that lives across the package's edit: the language server, or the REPL.
enum Session {
    Editor(Box<crate::lsp_replay::Lsp>),
    Repl(Repl),
}

impl Session {
    /// The toolchain's language server for the package in `work`, started as an editor starts it: by its `lake`, which says where the
    /// package's modules are. (`lean --server` alone finds none of a file's imports where that's of the module system.)
    fn editor(work: &Path, env: &Environment) -> Result<Session, String> {
        let mut lsp = crate::lsp_replay::Lsp::over(env.command(work, &["serve"]), None)?;
        lsp.initialize(work, SESSION_TIMEOUT)?;
        Ok(Session::Editor(Box::new(lsp)))
    }

    /// The REPL beside the toolchain's `lake`, run by it.
    fn repl(work: &Path, env: &Environment) -> Result<Session, String> {
        let repl = env.program("repl");
        Repl::start(env.command(work, &["env", &repl])).map(Session::Repl)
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
                let uri = file_uri(&file);
                let since = std::time::Instant::now();
                lsp.notify(
                    "textDocument/didOpen",
                    json!({"textDocument": {
                        "uri": uri, "languageId": "lean4", "version": 1, "text": text,
                    }}),
                )?;
                let (_, diagnostics) = lsp.processed(&uri, 1, since, SESSION_TIMEOUT)?;
                let diagnostics = in_the_file_s_order(diagnostics);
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

/// An editor's messages as they stand in the file: they come as each part of it is done, and one part may take longer than
/// the next.
fn in_the_file_s_order(mut messages: Value) -> Value {
    if let Some(list) = messages.as_array_mut() {
        let at = |m: &Value, of: &str| m["range"]["start"][of].as_u64();
        list.sort_by_key(|m| (at(m, "line"), at(m, "character")));
    }
    messages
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
        slean_base::thread::spawn(move || {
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

#[cfg(test)]
mod tests {
    use super::*;

    fn verdict(check: &str, code: i32, axioms: &[&str]) -> Verdict {
        Verdict {
            check: check.into(),
            code,
            axioms: axioms.iter().map(|a| a.to_string()).collect(),
            said: String::new(),
        }
    }

    /// spec 040 FR95: where slean's run ends otherwise than stock Lean's, what it said last stands beside that; that alone is no difference.
    #[test]
    fn a_difference_says_what_slean_said() {
        let said = |code, said: &str| Verdict {
            said: said.into(),
            ..verdict("lake build Check", code, &[])
        };
        let stock = [said(0, "Build completed successfully")];
        assert_eq!(
            differences(&stock, &[said(0, "of another build")], &[]),
            Ok(())
        );
        let long = format!(
            "{}error: no such program\nerror: build failed\n",
            "a line\n".repeat(40)
        );
        let e = differences(&stock, &[said(1, &long)], &[])
            .unwrap_err()
            .said;
        assert!(
            e.contains("\n    error: no such program\n    error: build failed\n"),
            "{e}"
        );
        assert_eq!(e.matches("a line").count(), 10, "{e}");
    }

    /// spec 040 FR95: where a package's own function runs under the name of one of Lean's in stock Lean, on Windows, slean's answers are what the files' definitions say: a theorem that these
    /// contradict has no proof, and one that they give has one, unless stock Lean has none either. And they aren't all stock Lean's.
    #[test]
    fn a_theorem_s_name_says_what_its_definitions_say() {
        let of =
            |name: &str, axiom: &str| format!("'{name}' depends on axioms: [propext, {axiom}]");
        let (proved, refused) = ("right._native.native_decide.ax_1_1", "sorryAx");
        let run = |check: &str, code, lines: &[String]| {
            let lines: Vec<&str> = lines.iter().map(String::as_str).collect();
            verdict(check, code, &lines)
        };
        // (the first by the package's own function; and of the second nobody has loaded the library)
        let stocks = [
            run(
                "lake lean A.lean",
                0,
                &[of("wrong", proved), of("contradiction", proved)],
            ),
            run("lake env lean B.lean", 1, &[of("own", refused)]),
        ];
        let judged = |a: (i32, &[String]), b: (i32, &[String])| {
            let got = [
                run("lake lean A.lean", a.0, a.1),
                run("lake env lean B.lean", b.0, b.1),
            ];
            stocks_or_as_defined(&stocks, &got).map_err(|e| e.said)
        };
        let a = [
            of("wrong", refused),
            of("contradiction", refused),
            of("right", proved),
        ];
        let b = [of("own", refused)];
        assert_eq!(judged((1, &a), (1, &b)), Ok(()));
        assert_eq!(judged((1, &a), (0, &[of("own", proved)])), Ok(()));
        for wrong in [
            (0, vec![of("wrong", proved), of("contradiction", refused)]),
            (1, vec![of("wrong", refused), of("contradiction", proved)]),
            (0, vec![of("wrong", refused)]),
            (1, vec![of("right", refused)]),
            (1, vec![of("right", proved)]),
            (0, vec![]),
        ] {
            let e = judged((wrong.0, &wrong.1), (1, &b)).unwrap_err();
            assert!(
                e.starts_with("not what the definitions say: lake lean A.lean"),
                "{e}"
            );
        }
        let all_stocks = stocks_or_as_defined(&stocks, &stocks).unwrap_err().said;
        assert!(all_stocks.contains("ITS_OWN_ON_WINDOWS"), "{all_stocks}");
        assert!(stocks_or_as_defined(&stocks, &[run("lake lean A.lean", 1, &a)]).is_err());
    }

    /// spec 040 FR95: an editor's messages are compared as they stand in the file, whatever order they came in; two at one
    /// place stay as they came.
    #[test]
    fn an_editor_s_messages_are_in_the_file_s_order() {
        let at = |line: u64, character: u64, message: &str| json!({"range": {"start": {"line": line, "character": character}}, "message": message, "severity": 3});
        let came = json!([at(9, 0, "d"), at(2, 4, "b"), at(2, 4, "c"), at(2, 0, "a")]);
        let (_, texts) = messages(&in_the_file_s_order(came), "message", |_| false);
        assert_eq!(texts, "a\nb\nc\nd");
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
        assert_eq!(differences(&[rejected()], &[rejected()], &[]), Ok(()));
        let accepted = || {
            let axiom = "'boom' depends on axioms: [no._native.native_decide.ax_1_1]";
            verdict("lake build Check", 0, &[axiom])
        };
        let e = differences(&[rejected()], &[accepted()], &[]).unwrap_err();
        assert!(
            e.said.starts_with("lake build Check: stock exits 1"),
            "{e:?}"
        );
        assert_eq!(e.kind, crate::soundness_corpus::Kind::Verdict);
        assert!(differences(&[], &[], &[]).is_err());
        assert!(differences(&[rejected()], &[], &[]).is_err());
        let ended = verdict("lake build Check", 134, &[]);
        assert!(differences(&[rejected()], &[ended], &[]).is_err());
        // What the check's first line says slean refuses: that way round alone, and as long as it is so.
        let refused = ["Check".to_string()];
        assert_eq!(differences(&[accepted()], &[rejected()], &refused), Ok(()));
        assert!(differences(&[rejected()], &[accepted()], &refused).is_err());
        assert!(differences(&[accepted()], &[accepted()], &refused).is_err());
        assert!(differences(&[accepted()], &[rejected()], &["Other".to_string()]).is_err());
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
            differences(&want, &got, &[])
        };
        assert_eq!(compared("boom._native.native_decide.ax_1"), Ok(()));
        assert!(compared("sorryAx").is_err());
        assert!(compared("bang._native.native_decide.ax_1").is_err());
    }

    /// spec 040 FR95: where stock Lean's server contradicts its `lean`, slean's server says of each theorem what one of the two says, and
    /// nothing else; a file that ended it is a difference.
    #[test]
    fn a_server_s_verdict_is_one_of_stock_lean_s_two() {
        let of = |name: &str, axiom: &str| format!("'{name}' depends on axioms: [{axiom}]");
        let run = |check: &str, right: &str, wrong: &str| {
            verdict(check, 1, &[&*of("right", right), &*of("wrong", wrong)])
        };
        let (sound, server) = ("lake env lean C.lean", "editor C.lean");
        let want = || vec![run(sound, "n", "sorryAx"), run(server, "sorryAx", "n")];
        let compared = |ours: Verdict| {
            let got = [run(sound, "n", "sorryAx"), ours];
            differences(&as_in_a_server(want(), &got), &got, &[])
        };
        assert_eq!(compared(run(server, "n", "sorryAx")), Ok(()));
        assert_eq!(compared(run(server, "sorryAx", "sorryAx")), Ok(()));
        assert_eq!(compared(run(server, "sorryAx", "n")), Ok(()));
        assert!(compared(run(server, "n", "propext")).is_err());
        assert!(compared(verdict(server, CRASHED, &["ended", "ended"])).is_err());
        assert!(compared(verdict(server, 1, &[&*of("right", "n")])).is_err());
        // (each line is one of the two, and all of them together are neither's: the file has no error left)
        let all_right = verdict(server, 0, &[&*of("right", "n"), &*of("wrong", "n")]);
        assert!(compared(all_right).is_err());
    }

    /// spec 040 FR95: a run of stock Lean's that says nothing is no answer to hold slean to, but where nothing is what it says: a module
    /// that isn't built.
    #[test]
    fn a_server_that_says_nothing_of_a_file_is_a_fault_of_the_corpus() {
        let line = "'right' depends on axioms: [propext]";
        let runs = |lake: &[&str], server: Verdict| {
            says_something(&[verdict("lake lean C.lean", 1, lake), server])
        };
        let server = |code, axioms: &[&str]| verdict("editor C.lean", code, axioms);
        assert_eq!(runs(&[line], server(1, &[line])), Ok(()));
        assert_eq!(runs(&[], server(1, &[])), Ok(()));
        assert!(runs(&[line], server(1, &[])).is_err());
        assert!(runs(&[], server(CRASHED, &["its worker crashed"])).is_err());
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
