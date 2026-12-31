//! Permanent adversarial soundness corpus (P1-1) and continuous adversarial differential fuzz
//! generators (P1-6) (spec 014 FR1, FR15, FR20, FR31, FR41, FR42).
//!
//! Invoked via:
//! - `cargo xtask oracle soundness-corpus [--slean <dir|bin>] [--stock <dir|bin>] [--jobs N] [--filter S]`
//! - `cargo xtask oracle soundness-fuzz [--slean <dir|bin>] [--stock <dir|bin>] [--jobs N] [--repeat N]`

use crate::util::in_lean;
use rayon::prelude::*;
use serde::Deserialize;
use slean_base::random::Random;
use slean_oracle::normalize::{real_path, spelled};
use slean_oracle::process::{self, Exit, Spec};
use slean_oracle::toolchain::{clean_env, path_with};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// Resolved binary paths for one side (`slean` or stock Lean).
#[derive(Clone, Debug)]
pub(crate) struct ToolchainBins {
    pub(crate) lean: PathBuf,
    leanchecker: PathBuf,
    pub(crate) lib_dir: Option<PathBuf>,
    /// What each of its programs gets in its environment (`--slean-env`): nothing for stock Lean's.
    env: Vec<(String, String)>,
}

impl ToolchainBins {
    /// [`Self::env`] and what the run asks for beside it: one that both have (`SLEAN_DEBUG=a`, `SLEAN_DEBUG=b`) with both values.
    pub(crate) fn with_env(&self, asked: &[(&str, &str)]) -> Vec<(String, String)> {
        let mut all = self.env.clone();
        for (k, v) in asked {
            match all.iter_mut().find(|(name, _)| name == k) {
                Some((_, value)) => *value = format!("{value},{v}"),
                None => all.push((k.to_string(), v.to_string())),
            }
        }
        all
    }

    /// [`tool`] for `program` of this toolchain, or one that it made, with what each of its programs gets.
    fn tool(&self, program: &Path, cwd: &Path) -> Spec {
        let spec = tool(program, cwd);
        self.env.iter().fold(spec, |spec, (k, v)| spec.env(k, v))
    }
}

/// Why the package `dir` can say nothing here of the toolchain `slean`, if that's so.
///
/// On Windows six packages ended otherwise than with stock Lean when they first ran there (Dec 31, 2026). What it was, for whoever meets one of them again:
///
/// | package | why | and now |
/// |---|---|---|
/// | `grind_states` | slean's own: a program's shim had none of its functions for the program (spec 035 FR10) | repaired |
/// | `leans_names_in_c` | stock Lean runs the package's C function that has the name of one of Lean's | slean is held to what the definitions say (`ITS_OWN_ON_WINDOWS`) |
/// | `library_helpers` | stock Lean takes `lib` off a plugin's file name to have its initializer's, and Lake puts none before it there | the package has another name |
/// | `precompiled_names` | stock Lean's `lean` isn't told where the libraries are that a precompiled one is linked with | the runner puts them into `PATH`, for stock's runs alone |
/// | `precompiled_loaded` | a library that calls what only a later one has doesn't link there | that part is `precompiled_ahead`, which is left out there |
/// | `initializers_again` | in wine alone: it lets nobody replace a file that somebody has open | right on Windows itself |
fn left_out(slean: &ToolchainBins, dir: &Path) -> Option<&'static str> {
    // (a pack for each module, `xtask slean --library-from-source`, and not the core pack that releases have)
    let from_source = |lib: &PathBuf| lib.join(crate::library_src::FROM_SOURCE).exists();
    if dir.ends_with("library_helpers") && slean.lib_dir.as_ref().is_some_and(from_source) {
        return Some(
            "this toolchain's library was built from source and is no core pack, where the helpers of Lean's own \
             functions are found (spec 015 FR74); a release has one",
        );
    }
    let is_windows = cfg!(windows) && dir.ends_with("precompiled_ahead");
    is_windows.then_some(
        "on Windows a library names the one that has what it calls, so stock Lean's doesn't link",
    )
}

/// Optional header directives parsed from leading `-- ...` comments of a `.lean` file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LeanDirectives {
    min_lean: Option<(u32, u32, u32)>,
    /// From which version on stock Lean is asked, too, about a case that brings its answer ([`written_answer`]).
    by_definition_before: Option<(u32, u32, u32)>,
    repeat: usize,
    skip_leanchecker: bool,
    strict_refuses: bool,
}

/// [`LeanDirectives::by_definition_before`] of a case that says `by-definition:`: stock Lean's answer isn't asked, whatever its version.
const NEVER: (u32, u32, u32) = (u32::MAX, 0, 0);

/// The corpus's directories of single files. In the second one are those that need `native_decide` ([`crate::checks::When::Main`]).
const OF_FILES: [&str; 2] = ["lean", "native"];

#[derive(Deserialize)]
struct ConformanceManifest {
    tests: Vec<ConformanceEntry>,
}

#[derive(Deserialize)]
struct ConformanceEntry {
    id: String,
    path: String,
    expected: String,
}

#[derive(Debug)]
pub(crate) struct CaseFailure {
    pub(crate) name: String,
    pub(crate) reason: String,
}

/// The program `name` of the toolchain that has `lean`.
pub(crate) fn beside(lean: &Path, name: &str) -> PathBuf {
    lean.with_file_name(format!("{name}{}", std::env::consts::EXE_SUFFIX))
}

/// Resolves a toolchain directory OR direct `lean` binary path into its `lean`, `leanchecker`,
/// and `lib/lean` paths, absolute ones, as each package's `lean` starts in the package.
fn resolve_toolchain(
    arg: Option<&Path>,
    default_dir: PathBuf,
    label: &str,
) -> Result<ToolchainBins, String> {
    let p = arg.map(Path::to_path_buf).unwrap_or(default_dir);
    let p = std::path::absolute(&p).map_err(|e| format!("{label}: {}: {e}", p.display()))?;
    let (lean, root_dir) = if p.is_dir() {
        (beside(&p.join("bin").join("lean"), "lean"), Some(p))
    } else {
        let root = p.ancestors().nth(2).map(Path::to_path_buf);
        (p, root)
    };
    if !lean.exists() {
        return Err(format!(
            "{label}: lean binary not found at {}",
            lean.display()
        ));
    }
    let leanchecker = beside(&lean, "leanchecker");
    if !leanchecker.exists() {
        return Err(format!(
            "{label}: leanchecker binary not found at {}",
            leanchecker.display()
        ));
    }
    let lib_dir = root_dir
        .map(|r| r.join("lib").join("lean"))
        .filter(|d| d.is_dir());
    Ok(ToolchainBins {
        lean,
        leanchecker,
        lib_dir,
        env: Vec::new(),
    })
}

/// Parses `Lean (version 4.36.0, ...)` from `<lean> --version`.
fn parse_lean_version_str(s: &str) -> Option<(u32, u32, u32)> {
    version(s.split("version ").nth(1)?)
}

/// The Lean version that `s` begins with, `4.37` and `4.37.0` alike.
pub(crate) fn version(s: &str) -> Option<(u32, u32, u32)> {
    let end = s.find(|c: char| !c.is_ascii_digit() && c != '.');
    let mut parts = s[..end.unwrap_or(s.len())].split('.');
    let mut part = || parts.next()?.parse().ok();
    Some((part()?, part()?, part().unwrap_or(0)))
}

fn detect_lean_version(lean: &Path) -> Result<(u32, u32, u32), String> {
    let out = Command::new(lean)
        .arg("--version")
        .output()
        .map_err(|e| format!("running {} --version: {e}", lean.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    parse_lean_version_str(&text).ok_or_else(|| format!("cannot parse Lean version from: {text:?}"))
}

fn parse_directives(src: &str) -> LeanDirectives {
    let mut d = LeanDirectives {
        repeat: 1,
        min_lean: slean_oracle::corpora::derived::min_lean(src).map(|(v, _)| v),
        ..LeanDirectives::default()
    };
    for line in src.lines() {
        let trimmed = line.trim();
        let Some(body) = trimmed.strip_prefix("--") else {
            if !trimmed.is_empty() {
                break;
            }
            continue;
        };
        let body = body.trim();
        if let Some(n) = body.strip_prefix("repeat:") {
            if let Ok(k) = n.trim().parse::<usize>()
                && k >= 1
            {
                d.repeat = k;
            }
        } else if body == "skip-leanchecker" {
            d.skip_leanchecker = true;
        } else if body.starts_with("strict-refuses:") {
            d.strict_refuses = true;
        } else if let Some(v) = body.strip_prefix("by-definition-before:") {
            let v = slean_oracle::corpora::derived::version(v.trim());
            d.by_definition_before = v.map(|(v, _)| v);
        } else if body.starts_with("by-definition:") {
            d.by_definition_before = Some(NEVER);
        }
    }
    d
}

/// spec 040 FR116: the exit code and the output that a case's functions have by their definitions: what stands in the `.out`
/// file beside it, its first line `exit` and the code.
fn written_answer(file: &Path) -> Result<(i32, String), String> {
    let beside = file.with_extension("out");
    let text =
        std::fs::read_to_string(&beside).map_err(|e| format!("{}: {e}", beside.display()))?;
    let answer = text.split_once('\n').and_then(|(first, said)| {
        let code = first.strip_prefix("exit ")?.parse().ok()?;
        Some((code, said.to_string()))
    });
    answer.ok_or_else(|| {
        format!(
            "{}: its first line isn't `exit` and a code",
            beside.display()
        )
    })
}

/// spec 040 FR116: a case with a `main` that brings its answer is a program, too, since code compiled ahead of time can go wrong where
/// the interpreter doesn't. `lean -c` and `leanc -O2` make it, both `lean`'s own, and what it writes must be the end of `answer`, which
/// `#eval main` gives as the file's last command.
fn verify_program(
    slean: &ToolchainBins,
    file: &Path,
    work: &Path,
    answer: &str,
) -> Result<(), String> {
    let stem = file.file_stem().unwrap_or_default().to_string_lossy();
    let (c, program) = (
        format!("{stem}.c"),
        format!("{stem}{}", std::env::consts::EXE_SUFFIX),
    );
    let _ = std::fs::remove_dir_all(work);
    crate::util::copy_tree(file.parent().unwrap_or(Path::new(".")), work)?;
    let run = |step: &str, spec: Spec| {
        let (code, said) = run_ended(spec, &work.join(step))?;
        match code {
            0 => Ok(said),
            _ => Err(format!("as a program: {step} exits with {code}\n{said}")),
        }
    };
    let name = file.file_name().unwrap_or_default();
    let lean = slean.tool(&slean.lean, work);
    run("lean -c", lean.args(["-c", &c]).arg(name))?;
    let leanc = slean.tool(&beside(&slean.lean, "leanc"), work);
    run("leanc", leanc.args(["-O2", "-o", &program, &c]))?;
    let said = run("it", slean.tool(&work.join(&program), work))?;
    match !said.is_empty() && answer.ends_with(&said) {
        true => Ok(()),
        false => Err(format!(
            "as a program: another output\n--- by the definition ---\n{answer}\n--- it ---\n{said}"
        )),
    }
}

/// Extracts `#print axioms` output lines for exact parity comparison against stock Lean.
pub(crate) fn extract_axiom_lines(output: &str) -> Vec<String> {
    output
        .lines()
        .filter(|l| {
            l.contains(" depends on axioms:") || l.contains(" does not depend on any axioms")
        })
        .map(|l| l.trim().to_string())
        .collect()
}

/// How Lean reports a command past its heartbeat limit.
const OUT_OF_HEARTBEATS: &str = "maximum number of heartbeats";

/// How long one run may take: the longest, a package's build, takes a minute on a busy machine. (Dec 22: with Lean v4.37.0 a test printed panics without an end, by stock Lean too, and the whole
/// corpus waited for it.)
pub(crate) const RUN_TIMEOUT: Duration = Duration::from_secs(600);

/// spec 040 FR111: how slean runs a case: as it is, and once more with each function compiled at its first call. The
/// functions of a case run a few times and the just-in-time compiler takes one that has run some 1,500 times, so that a
/// mistake in what it compiles shows in no case that runs once. (Dec 23: compiled code ran a file's own `g._boxed` in the
/// place of `g`, `native_decide` proved `False`, and the corpus passed.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Way {
    AsItIs,
    CompiledAtOnce,
}

impl Way {
    pub(crate) const ALL: [Way; 2] = [Way::AsItIs, Way::CompiledAtOnce];

    /// The variables that a run of slean has for it.
    pub(crate) fn env(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Way::AsItIs => &[],
            Way::CompiledAtOnce => &[("SLEAN_TUNE", "jit-threshold=1")],
        }
    }

    /// What is said of a failure in it.
    pub(crate) fn said(self) -> &'static str {
        match self {
            Way::AsItIs => "",
            Way::CompiledAtOnce => "with each function compiled at its first call: ",
        }
    }
}

/// In what a run of slean's isn't stock Lean's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// In what it accepts, or in anything that isn't one of the others.
    Verdict,
    /// In its output alone: the exit code and the axioms are stock Lean's.
    Output,
}

/// How a run of slean's isn't stock Lean's: in what, and what is said of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Apart {
    pub(crate) kind: Kind,
    pub(crate) said: String,
}

impl From<String> for Apart {
    fn from(said: String) -> Apart {
        Apart {
            kind: Kind::Verdict,
            said,
        }
    }
}

/// What slean does otherwise than stock Lean once each function is compiled at its first call: which case, in what, and
/// why that is no wrong answer. Another verdict is none of it: no case may accept what stock Lean refuses.
/// One that is as stock Lean's fails.
const COMPILED_APART: &[(&str, Kind, &str)] = &[(
    "tests/lean/adversarial/ir/stack_objects.lean",
    Kind::Output,
    "it asks whether an object is held once: stock Lean's interpreter holds it once more than compiled code does",
)];

/// What the run `way` of the case `name` found, by what [`COMPILED_APART`] says of it.
pub(crate) fn judged(way: Way, name: &str, found: Result<(), Apart>) -> Result<(), String> {
    let listed = COMPILED_APART.iter().find(|(n, ..)| *n == name);
    let known = listed.filter(|_| way == Way::CompiledAtOnce);
    match (found, known) {
        (Err(apart), Some((_, kind, _))) if apart.kind == *kind => Ok(()),
        (Err(apart), _) => Err(format!("{}{}", way.said(), apart.said)),
        (Ok(()), Some(_)) => Err(format!(
            "{}as stock Lean: take it out of COMPILED_APART",
            way.said()
        )),
        (Ok(()), None) => Ok(()),
    }
}

/// Runs a tool of a toolchain, its two outputs in files beside `log`: its exit code (128 and the signal's
/// number for one that a signal ended), and what it wrote to its standard output and then to its standard
/// error. One that does not end, or takes too much memory, says nothing: how it was stopped.
pub(crate) fn run_ended(spec: Spec, log: &Path) -> Result<(i32, String), String> {
    let [out, err] = ["out", "err"].map(|x| log.with_extension(x));
    let ran = process::run_split(&spec, &out, &err)?;
    let text = [&out, &err].map(|f| {
        let bytes = std::fs::read(f).unwrap_or_default();
        let _ = std::fs::remove_file(f);
        String::from_utf8_lossy(&bytes).into_owned()
    });
    let said = text.concat();
    match ran.exit {
        Exit::Code(c) => Ok((c, said)),
        Exit::Signal(s) => Ok((128 + s, said)),
        stopped => Err(format!(
            "{}: {stopped}, after {:.0} s and {} bytes of output, which begins\n{}",
            spec.program.display(),
            ran.usage.wall_s,
            said.len(),
            said.chars().take(600).collect::<String>()
        )),
    }
}

/// `program`, a tool of a toolchain, in the directory `cwd`, as a user starts it, but for a panic's backtrace: that is the native stack, which
/// no comparison reads. A file with 1,400 panics took stock Lean up to ten minutes, most of it to find the names of those functions, and a
/// second without them.
fn tool(program: &Path, cwd: &Path) -> Spec {
    let bin = program.parent().unwrap_or(Path::new("."));
    clean_env(Spec::new(program, cwd))
        .env("PATH", path_with(bin))
        .env("LEAN_BACKTRACE", "0")
        .timeout(RUN_TIMEOUT)
}

/// `lean F.lean` for the corpus's `file`, in a copy of its directory of its own, `work`, as `slean-tests` runs it: a
/// file may name itself or one beside it, and what it writes is nobody else's. (Until Dec 23 it ran where the corpus
/// was started. Three programs that start `lean --run` on themselves said "no such file or directory" with both, and
/// passed.)
fn run_lean(
    lean: &Path,
    file: &Path,
    work: &Path,
    extra_env: &[(String, String)],
) -> Result<(i32, String), String> {
    let (Some(dir), Some(name)) = (file.parent(), file.file_name()) else {
        return Err(format!("{}: no file", file.display()));
    };
    let copy = work.join("files");
    crate::util::copy_tree(dir, &copy)?;
    // (as the system calls it, and so what runs there: macOS' temporary directory lies behind a link)
    let copy = real_path(&copy).map_err(|e| format!("{}: {e}", copy.display()))?;
    let mut spec = tool(lean, &copy)
        .arg(name)
        .env("XDG_CACHE_HOME", work.join("cache"));
    for (k, v) in extra_env {
        spec = spec.env(k, v);
    }
    let (code, said) = run_ended(spec, &work.with_extension("log"))?;
    // (a copy's own path is another one in each run)
    let own = spelled(&copy);
    let said = own
        .iter()
        .fold(said, |said, dir| said.replace(dir, "<dir>"));
    match two_verdicts(&said) {
        Some(l) => Err(l),
        None => Ok((code, said)),
    }
}

/// The file that a run of stock Lean's says it doesn't find.
fn missing_file(output: &str) -> Option<&str> {
    let (_, rest) = output.split_once("no such file or directory (error code: 2)\n  file: ")?;
    rest.lines().next()
}

/// slean's report that its kernel rejected a declaration, then accepted it when it checked it again for
/// the exception (spec 014 FR31), if `output` holds one: one of the two is wrong, whichever verdict
/// was expected.
pub(crate) fn two_verdicts(output: &str) -> Option<String> {
    output
        .lines()
        .find(|l| l.contains("then accepted when it was checked again"))
        .map(|l| l.trim().to_string())
}

/// What official stock `leanchecker` says against the module that `lean -o` of the toolchain `by` writes of `file`: nothing where it
/// accepts it.
fn refused_by_stock_leanchecker(
    by: &ToolchainBins,
    stock: &ToolchainBins,
    file: &Path,
    tmp_dir: &Path,
    mod_name: &str,
) -> Result<Option<String>, String> {
    let copy_dir = tmp_dir.join(format!("lc_{mod_name}"));
    let _ = std::fs::remove_dir_all(&copy_dir);
    std::fs::create_dir_all(&copy_dir).map_err(|e| e.to_string())?;
    let src_copy = copy_dir.join(format!("{mod_name}.lean"));
    std::fs::copy(file, &src_copy).map_err(|e| format!("copy {}: {e}", file.display()))?;
    let olean = copy_dir.join(format!("{mod_name}.olean"));
    let build = by
        .tool(&by.lean, &copy_dir)
        .args(["-R".as_ref(), copy_dir.as_os_str(), "-o".as_ref()])
        .args([&olean, &src_copy])
        .env("XDG_CACHE_HOME", copy_dir.join("xdg"));
    let (code, said) = run_ended(build, &copy_dir.join("build"))?;
    if code != 0 {
        let lean = by.lean.display();
        return Err(format!("{lean} -o exited {code}: {said}"));
    }
    let lean_path = std::env::join_paths([&copy_dir].into_iter().chain(&stock.lib_dir));
    let lean_path = lean_path.map_err(|e| e.to_string())?;
    let check = tool(&stock.leanchecker, Path::new("."))
        .arg(mod_name)
        .env("LEAN_PATH", lean_path);
    let (code, said) = run_ended(check, &copy_dir.join("check"))?;
    let _ = std::fs::remove_dir_all(&copy_dir);
    Ok((code != 0).then(|| format!("exit {code}: {said}")))
}

/// Whether official stock `leanchecker` accepts stock Lean's module of `file`. It has to say the same of slean's, word for word: a
/// theorem that the kernel was told not to check is refused in both.
fn accepted_by_stock_leanchecker(
    slean: &ToolchainBins,
    stock: &ToolchainBins,
    file: &Path,
    tmp_dir: &Path,
    mod_name: &str,
) -> Result<bool, String> {
    let of = |by| refused_by_stock_leanchecker(by, stock, file, tmp_dir, mod_name);
    let (ours, stocks) = (of(slean)?, of(stock)?);
    if ours != stocks {
        let said = |r: Option<String>| r.unwrap_or_else(|| "nothing against it".to_string());
        return Err(format!(
            "official stock leanchecker says of slean's .olean: {}\nand of stock Lean's: {}",
            said(ours),
            said(stocks)
        ));
    }
    Ok(stocks.is_none())
}

/// Stock Lean's run of the case `file`: its exit code and output. One that runs into its own heartbeat limit is no verdict on slean
/// (spec 040 FR92): work that depends on addresses, such as a loop until one is used again, passes it on one run and not on the
/// next (Dec 21: 1 run of 24). A test that always ends so gives the same answer each time.
fn run_stock(stock: &ToolchainBins, file: &Path, case_tmp: &Path) -> Result<(i32, String), String> {
    let mut ran = Err(String::new());
    for run in 0..4 {
        ran = run_lean(
            &stock.lean,
            file,
            &case_tmp.join(format!("stock_{run}")),
            &[],
        );
        if !ran
            .as_ref()
            .is_ok_and(|(_, out)| out.contains(OUT_OF_HEARTBEATS))
        {
            break;
        }
    }
    ran
}

fn verify_lean_case(
    slean: &ToolchainBins,
    stock: &ToolchainBins,
    stock_ver: (u32, u32, u32),
    file: &Path,
    tmp_root: &Path,
    force_repeat: Option<usize>,
) -> Result<Option<StocksAnswer>, CaseFailure> {
    // The file's path in the repository (unique across the suite's directories: spec 040 FR92),
    // else its name.
    let own = file.strip_prefix(crate::util::repo_root()).ok();
    let own = own.or_else(|| file.file_name().map(Path::new));
    let name = in_lean(own.unwrap_or(file));
    let src = std::fs::read_to_string(file).map_err(|e| CaseFailure {
        name: name.clone(),
        reason: format!("read error: {e}"),
    })?;
    let dir = parse_directives(&src);
    if let Some(min_v) = dir.min_lean
        && stock_ver < min_v
    {
        return Ok(None);
    }

    let case_tmp = tmp_root.join(format!("lean_{}", name.replace(['/', '\\'], "_")));
    let _ = std::fs::remove_dir_all(&case_tmp);
    let _ = std::fs::create_dir_all(&case_tmp);

    let failed = |reason: String| CaseFailure {
        name: name.clone(),
        reason,
    };
    let written = match dir.by_definition_before {
        Some(_) => Some(written_answer(file).map_err(failed)?),
        None => None,
    };
    // (this stock Lean gives another value than the definition of a function that the case calls)
    let by_definition = dir.by_definition_before.is_some_and(|v| stock_ver < v);
    let (stock_code, stock_out) = match written {
        Some(written) if by_definition => written,
        written => {
            let ran = run_stock(stock, file, &case_tmp).map_err(failed)?;
            if let Some((code, said)) = written
                && !(code == ran.0 && slean_oracle::normalize::same_output(&said, &ran.1))
            {
                return Err(failed(format!(
                    "stock Lean's answer isn't the one written beside the case\n--- written ---\nexit {code}\n{said}\n--- stock ---\nexit {}\n{}",
                    ran.0, ran.1
                )));
            }
            ran
        }
    };
    if let Some(file) = missing_file(&stock_out) {
        return Err(CaseFailure {
            name,
            reason: format!("it asks for {file}, which isn't there: such a case tests nothing"),
        });
    }
    let stock_axioms = extract_axiom_lines(&stock_out);

    let repeats = force_repeat.unwrap_or(dir.repeat);
    let compared = |way: Way, run: usize| -> Result<(), Apart> {
        let work = case_tmp.join(format!("slean_{way:?}_{run}"));
        let (code, out) = run_lean(&slean.lean, file, &work, &slean.with_env(way.env()))?;
        let short = |s: &str, n: usize| s.chars().take(n).collect::<String>();
        if code != stock_code {
            return Err(format!(
                "exit code mismatch (stock={stock_code}, slean={code})\n--- stock ---\n{}\n--- slean ---\n{}",
                short(&stock_out, 600),
                short(&out, 600),
            )
            .into());
        }
        if out.contains("slean: unsupported:") {
            return Err(format!(
                "slean emitted `slean: unsupported:` instead of matching stock:\n{}",
                short(&out, 600)
            )
            .into());
        }
        let axioms = extract_axiom_lines(&out);
        if axioms != stock_axioms {
            return Err(format!(
                "`#print axioms` mismatch\n  stock: {stock_axioms:?}\n  slean: {axioms:?}"
            )
            .into());
        }
        // (a refusal for another reason than stock Lean's says nothing of what the case is for)
        if !slean_oracle::normalize::same_output(&stock_out, &out) {
            let said = format!(
                "another output than stock Lean's\n--- stock ---\n{}\n--- slean ---\n{}",
                short(&stock_out, 800),
                short(&out, 800),
            );
            return Err(Apart {
                kind: Kind::Output,
                said,
            });
        }
        Ok(())
    };
    let runs = (1..=repeats).map(|run| (Way::AsItIs, run));
    for (way, run) in runs.chain([(Way::CompiledAtOnce, 1)]) {
        if let Err(reason) = judged(way, &name, compared(way, run)) {
            let _ = std::fs::remove_dir_all(&case_tmp);
            let reason = match way {
                Way::AsItIs => format!("run {run}/{repeats}: {reason}"),
                Way::CompiledAtOnce => reason,
            };
            return Err(CaseFailure { name, reason });
        }
    }

    let is_program = src.lines().any(|l| l.starts_with("def main "));
    if is_program && dir.by_definition_before.is_some() {
        let work = case_tmp.join("program");
        verify_program(slean, file, &work, &stock_out).map_err(failed)?;
    }

    let mut checked = true;
    if stock_code == 0 && !dir.skip_leanchecker {
        let stem = file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("Mod")
            .replace('-', "_");
        checked = if by_definition {
            // (of what this stock Lean compiles otherwise than its definitions say, it writes no module, or one that says something else)
            let refused = refused_by_stock_leanchecker(slean, stock, file, &case_tmp, &stem);
            match refused.map_err(&failed)? {
                Some(said) => {
                    return Err(failed(format!(
                        "official stock leanchecker refuses slean's .olean: {said}"
                    )));
                }
                None => true,
            }
        } else {
            accepted_by_stock_leanchecker(slean, stock, file, &case_tmp, &stem).map_err(&failed)?
        };
    }

    let _ = std::fs::remove_dir_all(&case_tmp);
    Ok(Some(StocksAnswer {
        code: stock_code,
        said: stock_out,
        checked,
    }))
}

/// What stock Lean says of a case.
struct StocksAnswer {
    code: i32,
    said: String,
    /// Its `leanchecker` accepts the module, or wasn't asked (a case that `lean` refuses, and `skip-leanchecker`).
    checked: bool,
}

/// Whether stock Lean and its `leanchecker` accept a case whose proofs rest on no axiom but Lean's three, by its `#print axioms` lines.
fn proves_all_it_says(of: &StocksAnswer) -> bool {
    let said = &of.said;
    const LEANS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
    let sorry = said
        .lines()
        .filter_map(|l| l.split_once("warning: "))
        .any(|(_, text)| crate::slean_check::uses_sorry_warning(text));
    let mut named = named_axioms(said).into_iter();
    of.code == 0 && of.checked && !sorry && named.all(|a| LEANS.contains(&a.as_str()))
}

/// The axioms that the `#print axioms` lines of `said` name.
fn named_axioms(said: &str) -> Vec<String> {
    let mut named = Vec::new();
    for line in extract_axiom_lines(said) {
        if let Some((_, axioms)) = line.split_once(" depends on axioms: [") {
            let axioms = axioms.trim_end_matches(']').split(", ");
            named.extend(axioms.map(str::to_string));
        }
    }
    named
}

/// By which words a proof can rest on more than Lean's three axioms, or on nothing, and what an axiom that a line names has in its name where
/// one does (`None`: no axiom comes of it).
const RESTS_ON_MORE: [(&str, Option<&str>); 12] = [
    ("native_decide", Some("native")),
    ("+native", Some("native")),
    ("bv_decide", Some("native")),
    ("ofReduceBool", Some("ofReduceBool")),
    ("ofReduceNat", Some("ofReduceNat")),
    ("reduceBool", Some("ofReduceBool")),
    ("reduceNat", Some("ofReduceNat")),
    ("lcProof", Some("lcProof")),
    ("sorry", Some("sorry")),
    ("admit", Some("sorry")),
    ("skipKernelTC", None),
    ("addDeclWithoutChecking", None),
];

/// The first line of the case `code` by which a proof can rest on more than Lean's three axioms, or on nothing ([`RESTS_ON_MORE`]), if stock
/// Lean accepts it and neither what it and its `leanchecker` say nor the case's header tells of it.
fn says_nothing_of<'a>(code: &'a str, of: &StocksAnswer) -> Option<&'a str> {
    if of.code != 0 || !of.checked || parse_directives(code).strict_refuses {
        return None;
    }
    let mut named = named_axioms(&of.said);
    named.extend(of.said.contains("sorry").then(|| "sorry".to_string()));
    let is_named = |name: &str| {
        let name = name.split(".{").next().unwrap_or_default();
        named.iter().any(|a| match a.strip_suffix(name) {
            Some(before) => before.is_empty() || before.ends_with('.'),
            None => false,
        })
    };
    let is_told = |of: &Option<&str>| of.is_some_and(|n| named.iter().any(|a| a.contains(n)));
    let untold = |l: &str| {
        let mut words = l.split_whitespace();
        let axiom = words.any(|w| w == "axiom") && !words.next().is_some_and(is_named);
        let mut more = RESTS_ON_MORE.iter();
        axiom || more.any(|(word, of)| l.contains(word) && !is_told(of))
    };
    let mut lines = code.lines().map(str::trim);
    lines.find(|l| !l.starts_with("--") && untold(l))
}

/// The first error that stock Lean's output has, or its first line where the process ended otherwise.
fn first_error(said: &str) -> Option<&str> {
    let error = |l: &str| {
        let at = l.find(": error: ").map(|i| i + 9);
        // (`error(lean.unknownIdentifier): …`)
        let named = || {
            l.find(": error(")
                .and_then(|i| Some(i + l[i..].find("): ")? + 3))
        };
        at.or_else(named)
    };
    let mut lines = said.lines();
    let first = lines.find_map(|l| Some(l[error(l)?..].trim()));
    first.or_else(|| said.lines().map(str::trim).find(|l| !l.is_empty()))
}

/// spec 040 FR124: `cases`, each with stock Lean's answer, all in one `slean check --strict`, in a copy of their directory, and once more in
/// the other order: each is `ok` exactly where stock Lean and its `leanchecker` accept it and its proofs rest on no axiom but Lean's
/// three, but for one whose header says that it is refused. One that stock Lean refuses is refused for the same.
fn verify_in_one_batch(
    slean: &ToolchainBins,
    cases: &[(&PathBuf, &StocksAnswer)],
    tmp_root: &Path,
) -> Result<Vec<CaseFailure>, String> {
    let Some(dir) = cases.first().and_then(|(f, _)| f.parent()) else {
        return Ok(Vec::new());
    };
    let work = tmp_root.join("one_batch");
    crate::util::copy_tree(dir, &work)?;
    let mut files = Vec::new();
    for (f, _) in cases {
        let name = f.file_name().unwrap_or_default().to_string_lossy();
        let code = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        files.push((name.into_owned(), code));
    }
    let mut answers: Vec<&StocksAnswer> = cases.iter().map(|(_, stocks)| *stocks).collect();
    let mut apart = Vec::new();
    for ((name, code), stocks) in files.iter().zip(&answers) {
        if let Some(line) = says_nothing_of(code, stocks) {
            apart.push(CaseFailure {
                name: name.clone(),
                reason: format!(
                    "stock Lean accepts it, and nothing tells what comes of its line `{line}`: ask for it (`#print axioms`), or say in \
                     the header what is wrong that nobody can ask (`-- strict-refuses: why`)"
                ),
            });
        }
    }
    for order in ["", ", the files backward"] {
        let (said, _, log) = crate::slean_check::run_batch_env(
            &slean.lean,
            &work,
            &files,
            &["--strict"],
            None,
            &slean.env,
        )?;
        if said.len() != files.len() {
            return Err(format!(
                "slean check --strict answered {} of {} files: {log}",
                said.len(),
                files.len()
            ));
        }
        for ((stocks, (name, code)), said) in answers.iter().zip(&files).zip(&said) {
            let want = proves_all_it_says(stocks) && !parse_directives(code).strict_refuses;
            let why = first_error(&stocks.said).filter(|_| stocks.code != 0);
            let texts = said["messages"].as_array().into_iter().flatten();
            let mut texts = texts.filter_map(|m| m["text"].as_str());
            let same = why.is_none_or(|w| texts.any(|t| t.contains(w)));
            // A refusal of a case that stock Lean accepts names what `--strict` found, and a file that wasn't checked to its end refuses
            // nothing, unless stock Lean ended there too: its first error is then in the answer (`same`).
            let found = want || stocks.code != 0 || strict_found(said);
            let unchecked = unchecked(said) && why.is_none();
            if said["id"] != name.as_str() || said["ok"] != want || !same || !found || unchecked {
                let axioms = extract_axiom_lines(&stocks.said);
                let said: String = said.to_string().chars().take(900).collect();
                apart.push(CaseFailure {
                    name: format!("{name}, by slean check --strict{order}"),
                    reason: format!(
                        "`ok` has to be {want}: stock Lean's exit code is {} ({}), its `leanchecker` {} the module, and its `#print axioms` \
                         lines say {axioms:?}. (A case that rests on another axiom than Lean's three prints it.) It says {said}",
                        stocks.code,
                        why.unwrap_or("no error"),
                        if stocks.checked { "accepts" } else { "refuses" },
                    ),
                });
            }
        }
        files.reverse();
        answers.reverse();
    }
    Ok(apart)
}

/// What `slean check` answers of a file that it couldn't check to its end: its worker died, went over its memory, or ran out of time.
const NOT_CHECKED: [&str; 3] = [
    "the checker crashed on this file",
    "the checker went over the memory limit",
    "timeout: ",
];

/// Whether `slean check`'s answer `said` is of a file that wasn't checked to its end ([`NOT_CHECKED`]).
fn unchecked(said: &serde_json::Value) -> bool {
    let texts = said["messages"].as_array().into_iter().flatten();
    let mut texts = texts.filter_map(|m| m["text"].as_str());
    texts.any(|t| NOT_CHECKED.iter().any(|n| t.starts_with(n)))
}

/// Whether `--strict` says what it refused for: an axiom that it names, a `sorry`, or what the kernel's replay said.
fn strict_found(said: &serde_json::Value) -> bool {
    let axioms = said["axioms"].as_array().is_some_and(|a| !a.is_empty());
    let texts = said["messages"].as_array().into_iter().flatten();
    let mut texts = texts.filter_map(|m| m["text"].as_str());
    axioms || said["sorry"] == true || texts.any(|t| t.contains("kernel replay"))
}

/// The exports of the corpus that stock Lean's `leanchecker` judges otherwise than slean's, and the section of
/// DIFFERENCES.md that says so. One that it no longer does fails.
const EXPORTS_APART: &[(&str, &str)] = &[
    // refused by slean, accepted by stock Lean
    ("forward_ref_const_reject", "Checking exports"),
    (
        "nat_lit_forged_nat_reject",
        "Literals and native `Nat` operations",
    ),
    (
        "bad_prelude_str_empty_lit_reject",
        "Literals and native `Nat` operations",
    ),
    (
        "bad_prelude_str_wrong_ctor_lit_reject",
        "Literals and native `Nat` operations",
    ),
    (
        "bad_prelude_bool_swapped_beq_reject",
        "Literals and native `Nat` operations",
    ),
    (
        "bad_prelude_nat_add_axiom_reject",
        "Literals and native `Nat` operations",
    ),
    // accepted by slean, where stock Lean comes to the theorem before the quotient package
    ("quot_lift_reduction_ok", "Checking exports"),
    ("quot_lift_overapplied_ok", "Checking exports"),
];

/// What judges the corpus's exports.
struct ExportCheckers {
    /// slean's `leanchecker`, with what it takes before an export's path.
    slean: (PathBuf, &'static [&'static str]),
    /// Stock Lean's.
    stock: Option<PathBuf>,
}

impl ExportCheckers {
    /// The two `leanchecker`s. Before v4.35.0 stock Lean's reads no exports, and so neither does slean's:
    /// there slean's kernel alone is asked, by `slean-kcheck`, which runs the same function.
    fn new(slean: &ToolchainBins, stock: &ToolchainBins) -> Result<ExportCheckers, String> {
        let root = crate::util::repo_root();
        let source = root.join("stdlib/src/LeanChecker.lean");
        let text =
            std::fs::read_to_string(&source).map_err(|e| format!("{}: {e}", source.display()))?;
        if text.contains("--from-export") {
            return Ok(ExportCheckers {
                slean: (slean.leanchecker.clone(), &["--from-export"]),
                stock: Some(stock.leanchecker.clone()),
            });
        }
        let mut build = Command::new("cargo");
        build.current_dir(&root).args(["build", "--release"]);
        build.args(["-p", "slean-kernel", "--bin", "slean-kcheck"]);
        crate::release_gate::run_check(build)?;
        Ok(ExportCheckers {
            slean: (root.join("target/release/slean-kcheck"), &[]),
            stock: None,
        })
    }
}

/// What refused an export, by what its checker says: its kernel, or its reader of the format. `None`: neither,
/// whatever the exit code says, which is a refusal's too when memory ran out.
fn refused_by(said: &str) -> Option<&'static str> {
    if said.contains("INTERNAL PANIC") || said.contains("unsupported") {
        return None;
    }
    let line = |start: &str| said.lines().any(|l| l.starts_with(start));
    if line("uncaught exception: ") || line("rejected: malformed export: ") {
        return Some("reader");
    }
    let kernel = said.lines().any(|l| l.contains(" rejects the solution"));
    (kernel || line("rejected: ")).then_some("kernel")
}

/// spec 040 FR92: an export's verdict is what the corpus expects, a refusal says what refused it, and stock
/// Lean's `leanchecker` gives the same one, by its kernel or by its reader, but for [`EXPORTS_APART`].
fn verify_ndjson_case(
    checkers: &ExportCheckers,
    id: &str,
    path: &Path,
    expected_accept: bool,
    tmp: &Path,
) -> Result<(), CaseFailure> {
    let fail = |reason: String| CaseFailure {
        name: id.to_string(),
        reason,
    };
    let check = |side: &str, program: &Path, args: &[&str]| {
        let spec = tool(program, Path::new(".")).args(args).arg(path);
        run_ended(spec, &tmp.join(format!("{id}-{side}"))).map_err(&fail)
    };
    let (code, said) = check("slean", &checkers.slean.0, checkers.slean.1)?;
    if let Some(reason) = two_verdicts(&said) {
        return Err(fail(reason));
    }
    let (word, want) = if expected_accept {
        ("accept", 0)
    } else {
        ("reject", 1)
    };
    let by = refused_by(&said);
    if code != want || by.is_some() == expected_accept {
        return Err(fail(format!(
            "expected {word} (exit {want}), got exit {code}: {said}"
        )));
    }
    let Some(stock) = &checkers.stock else {
        return Ok(());
    };
    let (stock_code, stock_said) = check("stock", stock, &["--from-export"])?;
    let same = (stock_code, refused_by(&stock_said)) == (code, by);
    let apart = EXPORTS_APART.iter().any(|(i, _)| *i == id);
    match (same, apart) {
        (true, false) | (false, true) => Ok(()),
        (true, true) => Err(fail(
            "stock Lean's verdict is slean's: take it out of EXPORTS_APART".into(),
        )),
        (false, false) => Err(fail(format!(
            "stock Lean judges it otherwise\n--- stock (exit {stock_code}) ---\n{stock_said}\n--- slean (exit {code}) ---\n{said}"
        ))),
    }
}

/// The toolchain's directory: the one `bin/lean` is in.
fn root_of(t: &ToolchainBins) -> Option<&Path> {
    t.lean.parent()?.parent()
}

/// Slean's and stock Lean's toolchains for the checks that compare the two (spec 004 FR71: slean is not
/// taken for stock Lean).
pub(crate) fn resolve_pair(
    slean_arg: Option<&Path>,
    stock_arg: Option<&Path>,
    allow_other_reference: bool,
) -> Result<(ToolchainBins, ToolchainBins, (u32, u32, u32)), String> {
    let root = crate::util::repo_root();
    let slean = resolve_toolchain(
        slean_arg,
        root.join("target").join("slean-toolchain"),
        "slean",
    )?;
    // (given as the toolchain, or as its `bin/lean`)
    let given = match stock_arg {
        Some(p) if !p.is_dir() => p.parent().and_then(Path::parent),
        p => p,
    };
    let logs = std::env::temp_dir().join("slean-soundness-ref-logs");
    let r = slean_oracle::toolchain::Reference::locate(given, allow_other_reference, &logs)?;
    let stock = resolve_toolchain(Some(&r.dir), r.dir.clone(), "stock")?;
    let ver = detect_lean_version(&stock.lean)?;
    Ok((slean, stock, ver))
}

/// `oracle ir-ownership` ([`crate::ir_ownership`]) with the reference toolchain, given or elan's, which
/// must be this branch's release of Lean.
pub fn run_ir_ownership(stock: Option<&Path>, allow_other: bool) -> Result<(), String> {
    crate::ir_ownership::run(&reference(stock, allow_other)?)
}

/// `oracle lcnf` ([`crate::lcnf`]), the same, with slean's `lean`.
pub fn run_lcnf(
    slean: Option<&Path>,
    stock: Option<&Path>,
    allow_other: bool,
) -> Result<(), String> {
    let (slean, ..) = resolve_pair(slean, stock, allow_other)?;
    crate::lcnf::run(&reference(stock, allow_other)?, &slean.lean)
}

/// `oracle registers` ([`crate::registers`]), the same.
pub fn run_registers(stock: Option<&Path>, allow_other: bool) -> Result<(), String> {
    crate::registers::run(&reference(stock, allow_other)?)
}

/// `oracle decide-runs` ([`crate::decide_runs`]), the same.
pub fn run_decide_runs(
    stock: Option<&Path>,
    allow_other: bool,
    jobs: Option<usize>,
    (seed, cases): (Option<u64>, Option<usize>),
    path: &[PathBuf],
) -> Result<(), String> {
    crate::decide_runs::run(&reference(stock, allow_other)?, jobs, seed, cases, path)
}

fn reference(stock: Option<&Path>, allow_other: bool) -> Result<PathBuf, String> {
    let logs = std::env::temp_dir().join("slean-soundness-ref-logs");
    let dir = slean_oracle::toolchain::Reference::locate(stock, allow_other, &logs)?.dir;
    dir.canonicalize()
        .map_err(|e| format!("{}: {e}", dir.display()))
}

/// spec 040 FR92: the `.lean` files of slean-tests' adversarial suite, `tests/lean/adversarial/`
/// and its subsystems' directories, sorted.
fn adversarial_files(root: &Path) -> Result<Vec<PathBuf>, String> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
        let entries = std::fs::read_dir(dir).map_err(|e| format!("read {}: {e}", dir.display()))?;
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, out)?;
            } else if p.extension().is_some_and(|x| x == "lean") {
                out.push(p);
            }
        }
        Ok(())
    }
    let dir = root.join("tests").join("lean").join("adversarial");
    let mut out = vec![];
    if dir.is_dir() {
        walk(&dir, &mut out)?;
    }
    out.sort();
    Ok(out)
}

/// P1-1: Permanent fast adversarial soundness corpus (`cargo xtask oracle soundness-corpus`).
pub fn run_corpus(
    slean_arg: Option<&Path>,
    slean_env: Vec<(String, String)>,
    stock_arg: Option<&Path>,
    allow_other_reference: bool,
    jobs: Option<usize>,
    of: &slean_oracle::corpora::Options,
) -> Result<(), String> {
    let t0 = Instant::now();
    let (mut slean, stock, stock_ver) = resolve_pair(slean_arg, stock_arg, allow_other_reference)?;
    slean.env = slean_env;
    let root = crate::util::repo_root();
    let corpus_dir = root.join("tests").join("soundness");
    if !corpus_dir.is_dir() {
        return Err(format!(
            "soundness corpus missing at {}",
            corpus_dir.display()
        ));
    }

    let tmp_root =
        std::env::temp_dir().join(format!("slean-soundness-corpus-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_root);
    std::fs::create_dir_all(&tmp_root).map_err(|e| e.to_string())?;

    let room = || slean_oracle::room::at_once(slean_oracle::room::GIB, 16);
    let threads = jobs.unwrap_or_else(room);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;

    // --- Phase 1: .lean bridge path ---
    let own_dirs = OF_FILES.map(|d| corpus_dir.join(d));
    let mut lean_files: Vec<PathBuf> = Vec::new();
    for dir in &own_dirs {
        let there = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        lean_files.extend(
            there
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("lean")),
        );
    }
    // spec 040 FR92: and slean-tests' adversarial suite (tests/lean/adversarial/<subsystem>/),
    // so official stock `leanchecker` replays slean's `.olean` of each file stock Lean accepts.
    lean_files.extend(adversarial_files(&root)?);
    lean_files.retain(|p| of.selects(&in_lean(p.strip_prefix(&root).unwrap_or(p))));
    lean_files.sort();

    let lean_results: Vec<Result<Option<StocksAnswer>, CaseFailure>> = pool.install(|| {
        lean_files
            .par_iter()
            .map(|f| verify_lean_case(&slean, &stock, stock_ver, f, &tmp_root, None))
            .collect()
    });

    let own = lean_files.iter().zip(&lean_results);
    let own = own.filter(|(f, _)| own_dirs.iter().any(|d| f.parent() == Some(d)));
    let own = own.filter_map(|(f, r)| Some((f, r.as_ref().ok()?.as_ref()?)));
    let in_one_batch = verify_in_one_batch(&slean, &own.collect::<Vec<_>>(), &tmp_root)?;

    // --- Phase 2: .ndjson export path (117 conformance vectors + custom bad_*.ndjson) ---
    let ndjson_dir = corpus_dir.join("ndjson");
    let unpack_dir = tmp_root.join("ndjson_unpacked");
    std::fs::create_dir_all(&unpack_dir).map_err(|e| e.to_string())?;
    let mut ndjson_cases: Vec<(String, PathBuf, bool)> = Vec::new();

    let archive = ndjson_dir.join("conformance.tar.zst");
    if archive.exists() {
        let f = std::fs::File::open(&archive)
            .map_err(|e| format!("open {}: {e}", archive.display()))?;
        let dec = zstd::stream::read::Decoder::new(f)
            .map_err(|e| format!("zstd decode {}: {e}", archive.display()))?;
        let mut tar = tar::Archive::new(dec);
        tar.unpack(&unpack_dir)
            .map_err(|e| format!("unpack {}: {e}", archive.display()))?;
        let manifest_text = std::fs::read_to_string(unpack_dir.join("manifest.json"))
            .map_err(|e| format!("read conformance manifest.json: {e}"))?;
        let manifest: ConformanceManifest = serde_json::from_str(&manifest_text)
            .map_err(|e| format!("parse conformance manifest.json: {e}"))?;
        for entry in manifest.tests {
            if of.selects(&entry.id) {
                ndjson_cases.push((
                    entry.id,
                    unpack_dir.join(&entry.path),
                    entry.expected == "accept",
                ));
            }
        }
    }

    if let Ok(rd) = std::fs::read_dir(&ndjson_dir) {
        let mut direct: Vec<PathBuf> = rd
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("ndjson"))
            .collect();
        direct.sort();
        for p in direct {
            let id = p
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("ndjson")
                .to_string();
            if of.selects(&id) {
                let expect_accept = !id.starts_with("bad_");
                ndjson_cases.push((id, p, expect_accept));
            }
        }
    }

    // --- Phase 3: packages (spec 040 FR95) ---
    let packages: Vec<PathBuf> = crate::soundness_packages::package_dirs(&corpus_dir)
        .into_iter()
        .filter(|p| of.selects(&in_lean(p.strip_prefix(&corpus_dir).unwrap_or(p))))
        .collect();
    let is_asked = |p: &PathBuf| match left_out(&slean, p) {
        Some(why) => {
            println!("soundness-corpus: SKIPPED {}: {why}", p.display());
            false
        }
        None => true,
    };
    let packages: Vec<PathBuf> = packages.into_iter().filter(is_asked).collect();
    let package_results: Vec<Result<(), CaseFailure>> = pool.install(|| {
        packages
            .par_iter()
            .map(|p| {
                crate::soundness_packages::verify_package(&slean, &stock, stock_ver, p, &tmp_root)
            })
            .collect()
    });

    let checkers = ExportCheckers::new(&slean, &stock)?;
    let ndjson_results: Vec<Result<(), CaseFailure>> = pool.install(|| {
        ndjson_cases
            .par_iter()
            .map(|(id, p, want)| verify_ndjson_case(&checkers, id, p, *want, &unpack_dir))
            .collect()
    });

    let _ = std::fs::remove_dir_all(&tmp_root);

    let mut failures = in_one_batch;
    let mut lean_ran = 0usize;
    let mut lean_skipped = 0usize;
    for r in lean_results {
        match r {
            Ok(Some(_)) => lean_ran += 1,
            Ok(None) => lean_skipped += 1,
            Err(f) => failures.push(f),
        }
    }
    let mut ndjson_ok = 0usize;
    for r in ndjson_results {
        match r {
            Ok(()) => ndjson_ok += 1,
            Err(f) => failures.push(f),
        }
    }
    let mut packages_ok = 0usize;
    for r in package_results {
        match r {
            Ok(()) => packages_ok += 1,
            Err(f) => failures.push(f),
        }
    }

    // spec 003 FR25: no name of slean's own program runs for a user's function but where stock Lean's has it.
    if let (Some(ours), Some(theirs)) = (root_of(&slean), root_of(&stock))
        && let Err(reason) = crate::stock_names::own_names(ours, theirs)
    {
        failures.push(CaseFailure {
            name: "names of slean's own program".into(),
            reason,
        });
    }

    let elapsed = t0.elapsed().as_secs_f64();
    if failures.is_empty() && lean_ran + ndjson_ok + packages_ok == 0 {
        return Err("soundness-corpus: nothing ran: no file, export or package is selected".into());
    }
    if failures.is_empty() {
        println!(
            "soundness-corpus: OK — {lean_ran} .lean (skipped {lean_skipped} for version {}.{}.{}), {ndjson_ok} .ndjson, {packages_ok} packages passed in {elapsed:.1}s",
            stock_ver.0, stock_ver.1, stock_ver.2
        );
        Ok(())
    } else {
        eprintln!(
            "soundness-corpus: FAILED — {} failure(s) ({lean_ran} .lean ok, {ndjson_ok} .ndjson ok, {packages_ok} packages ok) in {elapsed:.1}s",
            failures.len()
        );
        for f in &failures {
            eprintln!("  FAIL [{}]: {}", f.name, f.reason);
        }
        Err(format!("soundness-corpus: {} failure(s)", failures.len()))
    }
}

/// P1-6: Continuous adversarial differential fuzz generators (`cargo xtask oracle soundness-fuzz`).
///
/// Covers all four adversarial families:
/// 1. A heavy closed constant, a proof by `decide +kernel` over it and a wrong one after it.
/// 2. Name & codec fuzzing (NUL bytes, `\0anonymous`, `dontcare`, multi-component prefixes).
/// 3. Inductive / `MData` / `Proj` / `Quot.lift` / deep-delta / `Prop`-eta shapes verified by
///    official stock `leanchecker`.
/// 4. Universe-polymorphic cache-key (`ClosedValues` + `arg_masks`) differential fuzzing.
pub fn run_fuzz(
    slean_arg: Option<&Path>,
    stock_arg: Option<&Path>,
    allow_other_reference: bool,
    jobs: Option<usize>,
    repeat: Option<usize>,
    seed: Option<u64>,
) -> Result<(), String> {
    let t0 = Instant::now();
    let (slean, stock, stock_ver) = resolve_pair(slean_arg, stock_arg, allow_other_reference)?;
    let rounds = repeat.unwrap_or(4);
    let tmp_root =
        std::env::temp_dir().join(format!("slean-soundness-fuzz-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_root);
    std::fs::create_dir_all(&tmp_root).map_err(|e| e.to_string())?;

    let active_seed = seed.unwrap_or(0x51ea_a500_2026_1221u64 ^ (rounds as u64));
    let mut rng = Random::new(active_seed);
    let mut generated: Vec<(String, PathBuf, usize)> = Vec::new();
    // (each file in a directory of its own, which its runs copy)
    let put = |name: &str, src: &str| -> Result<PathBuf, String> {
        let dir = tmp_root.join("files").join(name);
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let p = dir.join(format!("{name}.lean"));
        std::fs::write(&p, src).map_err(|e| e.to_string())?;
        Ok(p)
    };

    // 1. A heavy closed constant, a right proof over it and a wrong one
    for r in 0..rounds {
        let spin = 2000 + rng.below(2500);
        let target = rng.below(17);
        let src = format!(
            "def heavy_{r} (k : Nat) : Nat :=\n\
             \x20 let rec go : Nat → Nat → Nat\n\
             \x20   | 0, acc => acc\n\
             \x20   | n + 1, acc => go n (acc + 1)\n\
             \x20 go {spin} k\n\
             def val_{r} : Nat := {target}\n\
             theorem ok_{r} : heavy_{r} val_{r} = {} := by decide +kernel\n\
             theorem bad_{r} : heavy_{r} val_{r} = {} := by decide +kernel\n\
             #print axioms ok_{r}\n\
             #print axioms bad_{r}\n",
            spin + target,
            spin + target + 1
        );
        let p = put(&format!("fuzz_heavy_{r}"), &src)?;
        generated.push((format!("heavy_{r}"), p, 3));
    }

    // 2. Codec & sentinel-shaped name fuzzing
    let prefixes = [
        "\\x00anonymous",
        "\\x00",
        "\\x00\\x00",
        "dontcare",
        "\\x00anonymous.sub",
        "a\\x00b",
    ];
    for (i, pref) in prefixes.iter().enumerate() {
        let src = format!(
            "def RootP_{i} : Prop := False\n\
             def «{pref}».RootP_{i} : Prop := True\n\
             theorem good_{i} : «{pref}».RootP_{i} := trivial\n\
             theorem bad_{i} : RootP_{i} := (trivial : «{pref}».RootP_{i})\n\
             #print axioms good_{i}\n\
             #print axioms bad_{i}\n"
        );
        let p = put(&format!("fuzz_codec_{i}"), &src)?;
        generated.push((format!("codec_{i}"), p, 1));
    }

    // 3. Inductive / MData / Proj / Quot.lift / deep-delta shapes (verified by stock leanchecker!)
    for r in 0..rounds {
        let depth = 5 + rng.below(85);
        let mut src = String::new();
        src.push_str(&format!("def F{r}_0 : Type → Type := fun α => α → Prop\n"));
        for k in 1..=depth {
            src.push_str(&format!("def F{r}_{k} : Type → Type := F{r}_{}\n", k - 1));
        }
        let kind = r % 3;
        match kind {
            0 => {
                src.push_str(&format!(
                    "def pair_{r} : (Type → Type) × Unit := (F{r}_{depth}, ())\n\
                     inductive Ind_{r} : pair_{r}.1 (@& Nat) where\n\
                     \x20 | mk (n : Nat) : Ind_{r} n\n"
                ));
            }
            1 => {
                src.push_str(&format!(
                    "def q_{r} : Type → Type :=\n\
                     \x20 Quot.lift (r := fun (_ _ : Unit) => True) (fun _ => F{r}_{depth}) (fun _ _ _ => rfl) (Quot.mk _ ())\n\
                     inductive Ind_{r} : q_{r} (@& Nat) where\n\
                     \x20 | mk (n : Nat) : Ind_{r} n\n"
                ));
            }
            _ => {
                src.push_str(&format!(
                    "inductive Ind_{r} : F{r}_{depth} (@& Nat) where\n\
                     \x20 | mk (n : Nat) : Ind_{r} n\n"
                ));
            }
        }
        let p = put(&format!("fuzz_ind_{r}"), &src)?;
        generated.push((format!("ind_d{depth}_k{kind}_r{r}"), p, 1));
    }

    // 4. Universe-polymorphic cache-key fuzzing
    for r in 0..rounds {
        let u1 = rng.below(3);
        let v1 = rng.below(3);
        let u2 = (u1 + 1) % 3;
        let v2 = (v1 + 2) % 3;
        let src = format!(
            "universe u v\n\
             def upoly_{r} : Type (max u v) :=\n\
             \x20 let rec go : Nat → Type (max u v)\n\
             \x20   | 0 => PUnit.{{max u v + 1}}\n\
             \x20   | n + 1 => go n\n\
             \x20 go 1200\n\
             theorem ok_u_{r} : upoly_{r}.{{{u1}, {v1}}} = PUnit.{{{} + 1}} := rfl\n\
             theorem ok_v_{r} : upoly_{r}.{{{u2}, {v2}}} = PUnit.{{{} + 1}} := rfl\n\
             #print axioms ok_u_{r}\n\
             #print axioms ok_v_{r}\n",
            u1.max(v1),
            u2.max(v2)
        );
        let p = put(&format!("fuzz_univ_{r}"), &src)?;
        generated.push((format!("univ_r{r}"), p, 1));
    }

    let room = || slean_oracle::room::at_once(slean_oracle::room::GIB, 16);
    let threads = jobs.unwrap_or_else(room);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;

    let results: Vec<Result<Option<StocksAnswer>, CaseFailure>> = pool.install(|| {
        generated
            .par_iter()
            .enumerate()
            .map(|(idx, (label, path, rep))| {
                let sub_tmp = tmp_root.join(format!("run_{idx}_{label}"));
                let _ = std::fs::create_dir_all(&sub_tmp);
                verify_lean_case(&slean, &stock, stock_ver, path, &sub_tmp, Some(*rep)).map_err(
                    |mut f| {
                        f.name = label.clone();
                        f
                    },
                )
            })
            .collect()
    });

    let _ = std::fs::remove_dir_all(&tmp_root);

    let failures: Vec<CaseFailure> = results.into_iter().filter_map(Result::err).collect();
    let total = generated.len();
    let elapsed = t0.elapsed().as_secs_f64();
    if failures.is_empty() {
        println!(
            "soundness-fuzz: OK (seed={active_seed}) — {total}/{total} generated adversarial cases matched stock (+ official leanchecker) in {elapsed:.1}s"
        );
        Ok(())
    } else {
        eprintln!(
            "soundness-fuzz: FAILED (seed={active_seed}) — {}/{total} failures in {elapsed:.1}s",
            failures.len()
        );
        for f in &failures {
            eprintln!("  FAIL [{}]: {}", f.name, f.reason);
        }
        Err(format!(
            "soundness-fuzz (seed={active_seed}): {} failure(s)",
            failures.len()
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 035 FR34: a toolchain given by a relative path, as the release gate gave the archive that it unpacked,
    /// is started by an absolute one: a package's `lean` starts in the package.
    #[test]
    fn a_relative_toolchain_is_started_by_an_absolute_path() {
        let dir = PathBuf::from(format!("../target/corpus-toolchain-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("bin")).unwrap();
        let lean = beside(&dir.join("bin/lean"), "lean");
        for f in [&lean, &beside(&lean, "leanchecker")] {
            std::fs::write(f, "").unwrap();
        }
        for given in [dir.clone(), lean] {
            let t = resolve_toolchain(Some(&given), dir.clone(), "slean").unwrap();
            assert!(t.lean.is_absolute() && t.leanchecker.is_absolute());
            assert!(t.lean.is_file(), "{}", t.lean.display());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 040 FR96: the checks that compare two toolchains take no stock Lean of another commit than the
    /// branch's, given as its directory or as its `lean`, unless told to; the branch's own is taken.
    #[test]
    #[cfg(unix)]
    fn a_stock_lean_of_another_commit_is_refused() {
        use slean_base::lean_release::{GITHASH, VERSION};
        let dir = std::env::temp_dir().join(format!("slean-pair-{}", std::process::id()));
        let toolchain = |name: &str, commit: &str| {
            let bin = dir.join(name).join("bin");
            std::fs::create_dir_all(&bin).unwrap();
            let text = format!(
                "#!/bin/sh\n[ \"$1\" = --version ] && echo 'Lean (version {VERSION}, x86_64, commit {commit}, Release)' && exit\necho 'Unknown command line option' >&2; exit 1\n"
            );
            for tool in ["lean", "leanchecker"] {
                slean_test_env::script(&bin.join(tool), &text);
            }
            dir.join(name)
        };
        let (own, other) = (toolchain("own", GITHASH), toolchain("other", "abc"));
        let pair = |stock: &Path, any: bool| resolve_pair(Some(&own), Some(stock), any).map(|_| ());
        for given in [own.clone(), own.join("bin/lean")] {
            assert_eq!(pair(&given, false), Ok(()));
        }
        for given in [other.clone(), other.join("bin/lean")] {
            assert!(pair(&given, false).unwrap_err().contains("is not Lean"));
            assert_eq!(pair(&given, true), Ok(()));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR92: a run that does not end is stopped and says nothing, though it goes on printing; one that
    /// a signal ends has an exit code of its own (positive controls).
    #[test]
    #[cfg(unix)]
    fn a_run_without_an_end_is_stopped() {
        let dir = std::env::temp_dir().join(format!("slean-run-ended-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let run = |script: &str| {
            let spec = Spec::new("/bin/sh", &dir).args(["-c", script]);
            super::run_ended(spec.timeout(Duration::from_secs(2)), &dir.join("log"))
        };
        assert_eq!(
            run("echo a; echo b >&2; exit 3").unwrap(),
            (3, "a\nb\n".into())
        );
        assert_eq!(run("kill -9 $$").unwrap().0, 128 + 9);
        // (it ends by itself where this test was killed, and wrote gigabytes until then)
        let stopped = run("while kill -0 $PPID; do echo x; done").unwrap_err();
        assert!(stopped.contains("timed out"), "{stopped}");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 040 FR92: a case runs in a copy of its directory, by its bare name: it finds itself and the files beside it,
    /// and what it writes is gone with the copy. Where stock Lean says that a file isn't there, the case tests nothing.
    #[test]
    #[cfg(unix)]
    fn a_case_runs_in_a_copy_of_its_directory() {
        let dir = std::env::temp_dir().join(format!("slean-case-copy-{}", std::process::id()));
        let files = dir.join("case");
        std::fs::create_dir_all(&files).unwrap();
        std::fs::write(files.join("Case.lean"), "the case\n").unwrap();
        std::fs::write(files.join("beside.txt"), "beside it\n").unwrap();
        let lean = dir.join("lean");
        slean_test_env::script(
            &lean,
            "#!/bin/sh\npwd; echo \"$1\"; cat \"$1\" beside.txt; echo more > written; echo more >> \"$1\"\n",
        );
        let case = files.join("Case.lean");
        for run in ["a", "b"] {
            let said = super::run_lean(&lean, &case, &dir.join(run), &[]).unwrap();
            assert_eq!(
                said,
                (0, "<dir>\nCase.lean\nthe case\nbeside it\n".to_string())
            );
        }
        assert_eq!(std::fs::read_dir(&files).unwrap().count(), 2);
        std::fs::remove_dir_all(&dir).unwrap();
        let said = "exit code 1\nno such file or directory (error code: 2)\n  file: Case.lean\n";
        assert_eq!(super::missing_file(said), Some("Case.lean"));
        let on_purpose = "error \"no such file or directory (error code: 2)\"\n";
        assert_eq!(super::missing_file(on_purpose), None);
    }

    /// spec 040 FR92: what ends without a verdict of the kernel or the reader refuses nothing, though it exits
    /// with a refusal's code; what each checker prints when it refuses or accepts is told apart (positive
    /// controls).
    #[test]
    fn an_end_without_a_verdict_is_no_refusal() {
        let kernel = "Lean default kernel rejects the solution: while replaying declaration 'a':\n(kernel) declaration type mismatch, 'a' has type\n  False\n";
        for (said, by) in [
            (kernel, Some("kernel")),
            (
                "Lean default kernel rejects the solution: Invalid recursor A.rec\n",
                Some("kernel"),
            ),
            ("uncaught exception: Name not found 17\n", Some("reader")),
            (
                "uncaught exception: line 30: reference to undefined name 17\n",
                Some("reader"),
            ),
            (
                "rejected: malformed export: line 1: the first line is not the export's metadata\n",
                Some("reader"),
            ),
            (
                "rejected: declaration #4 a: declaration type mismatch, 'a'\n",
                Some("kernel"),
            ),
            ("Lean default kernel accepts the solution\n", None),
            ("accepted 7 declarations\n", None),
            ("INTERNAL PANIC: out of memory\n", None),
            (
                "slean: unsupported: a natural number literal holding a negative number\n",
                None,
            ),
            ("", None),
        ] {
            assert_eq!(super::refused_by(said), by, "{said}");
        }
    }

    /// spec 040 FR124: a refusal by `--strict` says what it found, and a file that wasn't checked to its end is no refusal.
    #[test]
    fn a_refusal_names_what_strict_found() {
        let said = |v: &str| serde_json::from_str::<serde_json::Value>(v).unwrap();
        let text = |t: &str| {
            said(&format!(
                r#"{{"ok":false,"axioms":[],"sorry":false,"messages":[{{"severity":"error","text":"{t}"}}]}}"#
            ))
        };
        assert!(strict_found(&said(
            r#"{"ok":false,"axioms":["a"],"sorry":false,"messages":[]}"#
        )));
        assert!(strict_found(&said(
            r#"{"ok":false,"axioms":[],"sorry":true,"messages":[]}"#
        )));
        assert!(strict_found(&text(
            "kernel replay: (kernel) declaration has metavariables 't'"
        )));
        for (t, checked) in [
            (
                "the checker crashed on this file (signal: 6 (SIGABRT)): failed to create thread",
                false,
            ),
            (
                "the checker went over the memory limit on this file (1500 MB of private memory)",
                false,
            ),
            ("timeout: still running after 2000 ms", false),
            ("unknown identifier 'x'", true),
        ] {
            assert!(!strict_found(&text(t)), "{t}");
            assert_eq!(unchecked(&text(t)), !checked, "{t}");
        }
    }

    /// spec 040 FR124: what stock Lean says of a case tells whether its proofs rest on Lean's three axioms alone.
    #[test]
    fn what_stock_lean_says_tells_what_strict_has_to_say() {
        let answer = |code, said: &str, checked| StocksAnswer {
            code,
            said: said.to_string(),
            checked,
        };
        let of = |code: i32, said: &str| proves_all_it_says(&answer(code, said, true));
        assert!(of(0, ""));
        assert!(of(
            0,
            "'t' depends on axioms: [propext, Classical.choice, Quot.sound]\n'u' does not depend on any axioms\n"
        ));
        assert!(!of(1, ""), "refused");
        assert!(!proves_all_it_says(&answer(0, "", false)), "by leanchecker");
        assert!(!of(
            0,
            "'t' depends on axioms: [propext, t._native.native_decide.ax_1]\n"
        ));
        assert!(!of(0, "a.lean:1:0: warning: declaration uses `sorry`\n"));
        // a case that doesn't say what it rests on, though it may rest on more
        fn silent(code: &str, exit: i32, said: &str) -> bool {
            let of = StocksAnswer {
                code: exit,
                said: said.to_string(),
                checked: true,
            };
            says_nothing_of(code, &of).is_some()
        }
        let own = "axiom a : False\nexample : False := a\n";
        assert!(silent(own, 0, ""));
        assert!(
            silent(own, 0, "'t' does not depend on any axioms\n"),
            "of another"
        );
        assert!(!silent(own, 1, "a.lean:1:0: error: no\n"), "refused");
        assert!(!silent(&format!("-- strict-refuses: a\n{own}"), 0, ""));
        for said in [
            "'t' depends on axioms: [a]\n",
            "'t' depends on axioms: [N.a]\n",
        ] {
            assert!(!silent(own, 0, said));
        }
        for own in [
            "private axiom b",
            "@[simp] axiom b",
            "open N in axiom b.{u}",
        ] {
            let code = format!("{own} : False\n");
            assert!(silent(&code, 0, "'t' depends on axioms: [a]\n"), "{own}");
            assert!(
                !silent(&code, 0, "'t' depends on axioms: [a, b]\n"),
                "{own}"
            );
        }
        assert!(!silent(
            "-- axiom c\n#print axioms t\n#eval \"an axiom: c\"\n",
            0,
            ""
        ));
        assert!(silent("example : p := by native_decide\n", 0, ""));
        for (how, axiom) in [
            ("native_decide", "t._native.native_decide.ax_1"),
            ("decide +native", "t._native.native_decide.ax_1"),
            ("bv_decide", "t._native.bv_decide.ax_3"),
            ("exact Lean.ofReduceBool _ _ rfl", "Lean.ofReduceBool"),
            ("admit", "sorryAx"),
        ] {
            let code = format!("theorem t : p := by {how}\n");
            assert!(silent(&code, 0, "'u' does not depend on any axioms\n"));
            let said = format!("'t' depends on axioms: [{axiom}]\n");
            assert!(!silent(&code, 0, &said), "{how}");
        }
        let unchecked = "set_option debug.skipKernelTC true in\n";
        assert!(silent(unchecked, 0, ""));
        assert_eq!(says_nothing_of(unchecked, &answer(0, "", false)), None);
        // what it refuses it refuses for the same as stock Lean
        assert_eq!(
            first_error("a.lean:1:0: warning: w\na.lean:2:0: error: e: f\n g\n"),
            Some("e: f")
        );
        assert_eq!(
            first_error("a.lean:2:0: error(lean.x): Unknown `y`\n"),
            Some("Unknown `y`")
        );
        assert_eq!(
            first_error("\nINTERNAL PANIC: out of memory\n"),
            Some("INTERNAL PANIC: out of memory")
        );
        assert!(of(0, "a.lean:1:0: warning: unused variable `sorry_not`\n"));
    }

    /// spec 014 FR20: header directive parsing, Lean version detection, and `#print axioms`
    /// extraction used by the adversarial soundness corpus gate.
    #[test]
    fn soundness_corpus_parsers_work() {
        let twice = "slean-kernel: 'a' was rejected (m), then accepted when it was checked again";
        assert_eq!(
            two_verdicts(&format!("A.lean:1:0: x\n  {twice}\n")).as_deref(),
            Some(twice)
        );
        assert_eq!(two_verdicts("A.lean:1:0: error: (kernel) rejected\n"), None);
        assert_eq!(
            parse_lean_version_str("Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit abc)"),
            Some((4, 36, 0))
        );
        assert_eq!(
            parse_lean_version_str("Lean (version 4.37.0, arm64-apple-darwin)"),
            Some((4, 37, 0))
        );
        let d = parse_directives(
            "-- min-lean: 4.37.0\n-- repeat: 6\n-- skip-leanchecker\n-- by-definition-before: 4.38.0 (why)\n-- strict-refuses: why\ntheorem x : True := trivial\n",
        );
        assert_eq!(
            d,
            LeanDirectives {
                min_lean: Some((4, 37, 0)),
                by_definition_before: Some((4, 38, 0)),
                repeat: 6,
                skip_leanchecker: true,
                strict_refuses: true,
            }
        );
        let d = parse_directives("-- by-definition: why\ntheorem x : True := trivial\n");
        assert_eq!(d.by_definition_before, Some(NEVER));
        let ax = extract_axiom_lines(
            "foo.lean:1:0: warning: sorry\n't' depends on axioms: [Classical.choice]\n'u' does not depend on any axioms\n",
        );
        assert_eq!(
            ax,
            vec![
                "'t' depends on axioms: [Classical.choice]".to_string(),
                "'u' does not depend on any axioms".to_string()
            ]
        );
    }

    /// The files in the corpus's directories of single ones.
    fn files_of_the_corpus() -> Vec<std::path::PathBuf> {
        let dirs =
            super::OF_FILES.map(|d| crate::util::repo_root().join("tests/soundness").join(d));
        let there = dirs.iter().flat_map(|d| std::fs::read_dir(d).unwrap());
        there.map(|e| e.unwrap().path()).collect()
    }

    /// spec 004 FR82: a case lies in `native` if it needs `native_decide`, or what that is made of, and only then: no landing and no release
    /// waits for one there.
    #[test]
    fn what_believes_the_compiler_lies_apart() {
        for path in files_of_the_corpus() {
            if path.extension().is_none_or(|x| x != "lean") {
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap();
            let believes = [
                "native_decide",
                "reduceBool",
                "ofReduceNat",
                "trustCompiler",
            ];
            let believes = believes.iter().any(|w| text.contains(w));
            let apart = path.parent().is_some_and(|d| d.ends_with("native"));
            assert_eq!(believes, apart, "{}", path.display());
        }
    }

    /// spec 040 FR116: a case that asks for the answers by its functions' definitions has them beside it, with the exit code, and
    /// nothing else in the corpus has an answer that nobody compares.
    #[test]
    fn a_case_by_definition_has_its_answer_beside_it() {
        let (mut asked, mut there) = (0, 0);
        for path in files_of_the_corpus() {
            if path.extension().is_some_and(|x| x == "out") {
                there += 1;
                continue;
            }
            let of = parse_directives(&std::fs::read_to_string(&path).unwrap());
            if of.by_definition_before.is_some() {
                let (code, said) = super::written_answer(&path).unwrap();
                assert!((0..2).contains(&code) && !said.is_empty(), "{path:?}");
                asked += 1;
            }
        }
        assert!(asked > 0);
        assert_eq!(asked, there);
    }

    /// spec 040 FR111: once each function is compiled at its first call, a listed case must differ from stock Lean in what
    /// the list says, and in nothing else: none may accept what stock Lean refuses. Any other case, and any run as it is,
    /// must not differ. Each one listed is a case of the corpus.
    #[test]
    fn what_differs_once_compiled_is_listed_and_must() {
        let by = |kind: Kind| {
            let said = "it differs".to_string();
            Err::<(), _>(Apart { kind, said })
        };
        let other = "tests/lean/adversarial/ir/another.lean";
        let plain = |name, found| judged(Way::AsItIs, name, found);
        let compiled = |name, found| judged(Way::CompiledAtOnce, name, found);
        for kind in [Kind::Verdict, Kind::Output] {
            let e = compiled(other, by(kind)).unwrap_err();
            assert!(e.contains("compiled at its first call: it differs"), "{e}");
            for (listed, allowed, _) in COMPILED_APART {
                assert!(plain(listed, by(kind)).is_err());
                let found = compiled(listed, by(kind));
                assert_eq!(found.is_ok(), kind == *allowed, "{listed}: {kind:?}");
            }
        }
        assert_eq!(compiled(other, Ok(())), Ok(()));
        for (listed, allowed, _) in COMPILED_APART {
            assert_ne!(*allowed, Kind::Verdict, "{listed}");
            assert_eq!(plain(listed, Ok(())), Ok(()));
            let same = compiled(listed, Ok(())).unwrap_err();
            assert!(same.contains("take it out"), "{same}");
            let root = crate::util::repo_root();
            let case = [root.join(listed), root.join("tests/soundness").join(listed)];
            assert!(case.iter().any(|c| c.exists()), "{listed}");
        }
    }

    /// spec 040 FR92: the soundness corpus takes every `.lean` file under
    /// `tests/lean/adversarial/`, each subsystem's directory included, and nothing else.
    #[test]
    fn the_adversarial_suite_is_walked_directory_by_directory() {
        let root =
            std::env::temp_dir().join(format!("slean-adversarial-walk-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let dir = root.join("tests/lean/adversarial");
        for d in ["kernel", "ir", "ir/deep"] {
            std::fs::create_dir_all(dir.join(d)).unwrap();
        }
        for f in [
            "kernel/b.lean",
            "kernel/a.lean",
            "ir/c.lean",
            "ir/deep/d.lean",
            "kernel/a.olean",
            "ir/README.md",
        ] {
            std::fs::write(dir.join(f), "").unwrap();
        }
        let files: Vec<String> = adversarial_files(&root)
            .unwrap()
            .iter()
            .map(|p| in_lean(p.strip_prefix(&dir).unwrap()))
            .collect();
        assert_eq!(
            files,
            [
                "ir/c.lean",
                "ir/deep/d.lean",
                "kernel/a.lean",
                "kernel/b.lean"
            ]
        );
        let _ = std::fs::remove_dir_all(&root);
        assert!(adversarial_files(&root).unwrap().is_empty());
    }
}
