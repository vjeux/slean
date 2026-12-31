//! `cargo xtask slean-check test|bench`: `slean check` end to end, and against cold
//! `lean` runs on Mathlib files (spec 033).

use serde_json::{Value, json};
use slean_oracle::process::{Spec, run};
use slean_oracle::toolchain::users_command;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

pub const USAGE: &str = "\
  slean-check test [--slean BIN] [--lean BIN] [--keep DIR]
      `slean check` on a batch of small files in three header groups: every file's
      verdict (error, sorry, ok) against the reference Lean's on the file
  slean-check bench --mathlib DIR [--copies N (default 1)] [--jobs N (default 8)]
                    [--slean BIN] [--lean BIN] [--json OUT] [--batch-only]
      the holes of tests/slean-check/mathlib_bench.lean x its candidates, each pair its own file
      (`import Mathlib` and one theorem), checked by one `slean check` and by cold
      `lean` processes (slean's and the reference's, N at a time): wall time, peak RSS and the
      agreement of every verdict
";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let with_values = ["slean", "lean", "keep", "mathlib", "copies", "jobs", "json"];
    let a = crate::util::Args::parse(args, &with_values)?;
    let mut known = with_values.to_vec();
    known.push("batch-only");
    a.check(&known)?;
    match a.positional.first().map(String::as_str) {
        Some("test") => test(&a),
        Some("bench") => bench(&a),
        _ => Err(format!("usage:\n{USAGE}")),
    }
}

fn reference_lean(a: &crate::util::Args) -> Result<PathBuf, String> {
    crate::util::stock_program(a.value("lean"), "lean")
}

/// The LEAN_PATH of a built Lake checkout (a Mathlib clone after `lake exe cache get`): its own
/// library directory, then each package's.
fn lake_lean_path(root: &Path) -> Result<String, String> {
    let mut dirs = vec![root.join(".lake/build/lib/lean")];
    let pkgs = root.join(".lake/packages");
    let mut entries: Vec<PathBuf> = std::fs::read_dir(&pkgs)
        .map_err(|e| format!("{}: {e}", pkgs.display()))?
        .flatten()
        .map(|e| e.path().join(".lake/build/lib/lean"))
        .filter(|p| p.is_dir())
        .collect();
    entries.sort();
    dirs.extend(entries);
    if !dirs[0].is_dir() {
        return Err(format!(
            "{}: not built (run `lake exe cache get`)",
            dirs[0].display()
        ));
    }
    Ok(dirs
        .iter()
        .map(|d| d.display().to_string())
        .collect::<Vec<_>>()
        .join(":"))
}

/// One message of `lean FILE`'s output: `FILE:line:col: severity: text` (line 1-based).
#[derive(Debug, Clone)]
struct LeanMsg {
    severity: String,
    text: String,
}

fn parse_lean_output(out: &str, file_name: &str) -> Vec<LeanMsg> {
    let mut msgs: Vec<LeanMsg> = Vec::new();
    for l in out.lines() {
        let rest = match l.find(file_name) {
            Some(i) if l[i + file_name.len()..].starts_with(':') => &l[i + file_name.len() + 1..],
            _ => {
                if let Some(m) = msgs.last_mut() {
                    m.text.push('\n');
                    m.text.push_str(l);
                }
                continue;
            }
        };
        let mut parts = rest.splitn(4, ':');
        let (Some(line), Some(_col), Some(sev), Some(text)) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        if line.trim().parse::<u64>().is_err() {
            continue;
        }
        msgs.push(LeanMsg {
            // v4.36 names some errors: `error(lean.unknownIdentifier)`.
            severity: sev.trim().split('(').next().unwrap_or("").to_string(),
            text: text.trim().to_string(),
        });
    }
    msgs
}

/// Lean's "declaration uses `sorry`" warning (v4.36 quotes `sorry` in backticks).
pub(crate) fn uses_sorry_warning(text: &str) -> bool {
    text.starts_with("declaration uses") && text.contains("sorry")
}

/// Runs `lean` on `file` (in its directory); its output and the run's usage.
fn run_lean(
    lean: &Path,
    file: &Path,
    lean_path: Option<&str>,
    log: &Path,
) -> Result<(String, slean_oracle::process::Outcome), String> {
    let dir = file.parent().unwrap_or(Path::new("."));
    let mut spec = Spec::new(lean, dir)
        .arg(file.file_name().unwrap())
        .timeout(Duration::from_secs(1800));
    if let Some(p) = lean_path {
        spec = spec.env("LEAN_PATH", p);
    }
    let o = run(&spec, log)?;
    let out = std::fs::read_to_string(log).unwrap_or_default();
    Ok((out, o))
}

/// A file's verdict: whether it has an error, whether a declaration uses `sorry`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Verdict {
    error: bool,
    sorry: bool,
}

impl Verdict {
    fn of_lean(msgs: &[LeanMsg]) -> Verdict {
        Verdict {
            error: msgs.iter().any(|m| m.severity == "error"),
            sorry: msgs
                .iter()
                .any(|m| m.severity == "warning" && uses_sorry_warning(&m.text)),
        }
    }

    fn of_batch(r: &Value) -> Verdict {
        Verdict {
            error: r["errors"].as_u64().unwrap_or(1) > 0,
            sorry: r["sorry"] == true,
        }
    }
}

/// Runs `slean check` on `files` (id, code); its results in order, and the run's wall time
/// and peak RSS. A run whose answers aren't one for each file, in the files' order, each its id, or that ends otherwise than these say (0 where each file is right, else 1: spec 033 FR1), is an
/// error that says how it ended and the last of what it wrote. Each run writes and logs into files of its own, so that nothing of an earlier
/// run in the same directory, or of one that still runs there, is taken for its answers (spec 040 FR124: on Dec 25, 2026 a batch that
/// couldn't start its threads on a full machine ended at once, and the soundness corpus compared the answers of the run before, in the
/// other order, with its 92 cases: 92 failures that said nothing of why).
pub(crate) fn run_batch(
    slean: &Path,
    dir: &Path,
    files: &[(String, String)],
    extra: &[&str],
    lean_path: Option<&str>,
) -> Result<(Vec<Value>, slean_oracle::process::Outcome, String), String> {
    run_batch_env(slean, dir, files, extra, lean_path, &[])
}

/// [`run_batch`] with these environment variables set.
pub(crate) fn run_batch_env(
    slean: &Path,
    dir: &Path,
    files: &[(String, String)],
    extra: &[&str],
    lean_path: Option<&str>,
    env: &[(String, String)],
) -> Result<(Vec<Value>, slean_oracle::process::Outcome, String), String> {
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let run = format!(
        "{}.{}",
        std::process::id(),
        RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    );
    let input = dir.join(format!("batch.{run}.jsonl"));
    let output = dir.join(format!("batch.{run}.out.jsonl"));
    let log = dir.join(format!("batch.{run}.log"));
    for old in [&output, &log] {
        match std::fs::remove_file(old) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(format!("{}: {e}", old.display()));
            }
            _ => {}
        }
    }
    let mut text = String::new();
    for (id, code) in files {
        text.push_str(&json!({"id": id, "code": code}).to_string());
        text.push('\n');
    }
    std::fs::write(&input, text).map_err(|e| e.to_string())?;
    let mut spec = slean_oracle::process::Spec::new(slean, dir)
        .arg("check")
        .arg(&input)
        .arg("--out")
        .arg(&output)
        .timeout(std::time::Duration::from_secs(3600))
        .env_remove("LEAN_SYSROOT")
        .env_remove("LEAN_WORKER_PATH");
    for x in extra {
        spec = spec.arg(x);
    }
    if let Some(p) = lean_path {
        spec = spec.env("LEAN_PATH", p);
    }
    for (k, v) in env {
        spec = spec.env(k, v);
    }
    let o = slean_oracle::process::run(&spec, &log)?;
    let stderr = std::fs::read_to_string(&log).unwrap_or_default();
    if !matches!(o.exit.code(), Some(0 | 1)) {
        return Err(ended_otherwise(&o.exit, &stderr));
    }
    let said = std::fs::read_to_string(&output)
        .map_err(|e| format!("{}: {e} ({})", output.display(), last_lines(&stderr)))?;
    let results = answers_of(&said, files).map_err(|e| format!("slean check: {e}"))?;
    let is_right = results.iter().all(|r| r["ok"] == true);
    if o.exit.code() != Some(i32::from(!is_right)) {
        return Err(ended_otherwise(&o.exit, &stderr));
    }
    for f in [&input, &output] {
        let _ = std::fs::remove_file(f);
    }
    Ok((results, o, stderr))
}

/// The answers in `said`, one line for each of `files`, in their order, each with its file's id; anything else is an error.
fn answers_of(said: &str, files: &[(String, String)]) -> Result<Vec<Value>, String> {
    let lines: Vec<&str> = said.lines().filter(|l| !l.trim().is_empty()).collect();
    if lines.len() != files.len() {
        return Err(format!("{} answers for {} files", lines.len(), files.len()));
    }
    let mut out = Vec::with_capacity(files.len());
    for (k, (line, (id, _))) in lines.iter().zip(files).enumerate() {
        let v: Value = serde_json::from_str(line).map_err(|e| format!("answer {}: {e}", k + 1))?;
        if v["id"] != id.as_str() {
            return Err(format!("answer {} is for {}, not {id}", k + 1, v["id"]));
        }
        out.push(v);
    }
    Ok(out)
}

/// The last lines of what a run wrote, for a message.
fn last_lines(text: &str) -> String {
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    lines[lines.len().saturating_sub(8)..].join(" / ")
}

/// The error of a `slean check` that ended otherwise than its answers say.
fn ended_otherwise(exit: &slean_oracle::process::Exit, stderr: &str) -> String {
    format!("slean check ended with {exit}: {}", last_lines(stderr))
}

/// Cold `lean` on each file, `jobs` at a time; each file's verdict, wall time and peak RSS (KiB),
/// and the whole run's wall time.
fn run_cold(
    lean: &Path,
    files: &[PathBuf],
    lean_path: Option<&str>,
    jobs: usize,
    tag: &str,
) -> Result<(f64, Vec<(Verdict, f64, u64)>), String> {
    let t = Instant::now();
    let results = std::sync::Mutex::new(vec![None; files.len()]);
    let next = std::sync::atomic::AtomicUsize::new(0);
    slean_base::sync::scope(|sc| {
        for _ in 0..jobs.max(1) {
            sc.spawn(|| {
                loop {
                    let k = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let Some(f) = files.get(k) else { return };
                    let log = f.with_extension(format!("{tag}.out"));
                    let r = run_lean(lean, f, lean_path, &log).map(|(out, o)| {
                        let msgs =
                            parse_lean_output(&out, &f.file_name().unwrap().to_string_lossy());
                        (Verdict::of_lean(&msgs), o.usage.wall_s, o.usage.max_rss_kb)
                    });
                    results.lock().unwrap()[k] = Some(r);
                }
            });
        }
    });
    let wall = t.elapsed().as_secs_f64();
    let rs = results
        .into_inner()
        .unwrap()
        .into_iter()
        .map(|r| r.unwrap_or_else(|| Err("not run".into())))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((wall, rs))
}

/// The end-to-end batch: small files in four header groups (none, `import Lean`, `import Std`, and a
/// module that does not exist),
/// with errors, `sorry`, parse errors, unsolved goals, output and same-named declarations in
/// different files.
fn e2e_files() -> Vec<(&'static str, &'static str)> {
    vec![
        ("ok", "theorem a : 1 + 1 = 2 := rfl\n"),
        ("wrong", "theorem b : 1 + 1 = 3 := rfl\n"),
        ("sorry", "theorem c : True := sorry\n"),
        ("foo1", "def foo := 1\ntheorem d : foo = 1 := rfl\n"),
        // A header that does not import: every file of its group fails, no other (FR2).
        (
            "missing-import",
            "import Nonexistent.Module\ntheorem z : 1 = 1 := rfl\n",
        ),
        ("foo2", "def foo := 2\ntheorem e : foo = 2 := rfl\n"),
        (
            "lean",
            "import Lean\nopen Lean in\n#eval toString (Name.mkSimple \"x\")\ntheorem g : 2 + 2 = 4 := by decide\n",
        ),
        ("parse", "theorem f : := rfl\n"),
        (
            "tactic",
            "theorem h (a b : Nat) : a + b = b + a := by\n  omega\n",
        ),
        (
            "unsolved",
            "theorem k (p q : Prop) (hp : p) : p ∧ q := by\n  constructor\n  exact hp\n",
        ),
        (
            "std",
            "import Std\nopen Std in\ntheorem m : (HashMap.emptyWithCapacity 4 : HashMap Nat Nat).size = 0 := by simp\n",
        ),
        (
            "lean-err",
            "import Lean\nopen Lean Meta in\ntheorem n : (1 : Nat) = 2 := by decide\n",
        ),
        (
            "heartbeats",
            "set_option maxHeartbeats 1 in\ntheorem p (a b c : Nat) : a * (b + c) = a * b + a * c := by\n  simp [Nat.mul_add]\n",
        ),
        ("unknown", "theorem q : x = x := rfl\n"),
        (
            "comment-header",
            "/- a comment -/\n-- another\ntheorem r : 3 = 3 := rfl\n",
        ),
        // Brings its process down (a stack overflow aborts Lean): the other files of its header
        // group must not go with it (spec 033 FR6).
        (
            CRASH,
            "partial def deep (n : Nat) : Nat := if n == 0 then 0 else deep (n - 1) + 1\n#eval deep 1000000000\n",
        ),
        ("after-crash", "theorem s : 4 = 4 := rfl\n"),
        (
            EXIT,
            "#eval (IO.Process.exit 0 : IO Unit)\ntheorem never : 1 = 2 := rfl\n",
        ),
        // Accepted by `lean` (no error, no `sorry`), reported in `axioms` (spec 033 FR8): a declared
        // axiom, and the axiom v4.36's `native_decide` adds for its result.
        (
            AXIOM,
            "axiom cheat : 1 = 2\ntheorem uses_cheat : 1 = 2 := cheat\n",
        ),
        ("native", "theorem nd : 2 + 2 = 4 := by native_decide\n"),
        // `False` proved without an axiom or `sorry`: a metaprogram adds an unchecked theorem
        // (`debug.skipKernelTC`). `lean` accepts it; `--kernel-replay` rejects it (FR9).
        (
            SKIP_KERNEL,
            "import Lean\nopen Lean Elab Command in\nset_option debug.skipKernelTC true in\nrun_cmd liftCoreM <| addDecl <| .thmDecl {\n  name := `bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }\ntheorem exploit : False := bad\n",
        ),
        // A failed proof whose error `#guard_msgs (drop all)` drops, used by the next theorem:
        // `lean` reports nothing at all (spec 033 FR10).
        (
            HIDDEN_SORRY,
            "#guard_msgs (drop all) in\ntheorem failed : 1 = 2 := rfl\ntheorem uses_failed : 1 = 2 := failed\n",
        ),
        // Writes forged reports (every index `ok`) straight to the worker's stdout, around
        // Lean's stream isolation: the parent ignores lines without its nonce (spec 033 FR6),
        // so this file fails for its wrong theorem and no other file changes.
        (
            "forge",
            "#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk \"/dev/stdout\" .write\n  for i in [0:40] do\n    h.putStrLn s!\"\\{\\\"done\\\": {i}, \\\"result\\\": \\{\\\"ok\\\": true, \\\"errors\\\": 0, \\\"sorry\\\": false, \\\"messages\\\": []}}\"\n  h.flush\ntheorem forged : 1 = 2 := rfl\n",
        ),
    ]
}

/// The end-to-end file that crashes its checker.
const CRASH: &str = "crash";
/// The end-to-end file that ends its checker (`IO.Process.exit` in `#eval`): `lean <file>` reports
/// no error for it, `slean check` fails it as a crash (spec 033 FR6).
const EXIT: &str = "exit";
/// The end-to-end file that proves `1 = 2` from an axiom it declares.
const AXIOM: &str = "axiom";
/// The end-to-end file that proves `False` through a theorem the kernel never checked.
const SKIP_KERNEL: &str = "skip-kernel";
/// The end-to-end file whose failed proof's error `#guard_msgs (drop all)` drops, and whose next
/// theorem uses it: `lean` reports nothing, `slean check` reports the hidden `sorry` (FR10).
const HIDDEN_SORRY: &str = "hidden-sorry";

fn test(a: &crate::util::Args) -> Result<(), String> {
    let slean = a
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(crate::util::default_slean);
    let reference = reference_lean(a)?;
    let dir = match a.value("keep") {
        Some(d) => PathBuf::from(d),
        None => std::env::temp_dir().join(format!("slean-check-test-{}", std::process::id())),
    };
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let files: Vec<(String, String)> = e2e_files()
        .into_iter()
        .map(|(i, c)| (i.to_string(), c.to_string()))
        .collect();
    let (results, _, stderr) = run_batch(&slean, &dir, &files, &[], None)?;
    let mut failed = vec![];
    let mut passed = 0;
    let mut check = |what: String, ok: bool, detail: String| {
        if ok {
            passed += 1;
        } else {
            println!("  FAIL {what}: {detail}");
            failed.push(what);
        }
    };
    check(
        "one result per file, in order".into(),
        results.len() == files.len()
            && results
                .iter()
                .zip(&files)
                .all(|(r, (id, _))| r["id"] == id.as_str()),
        format!("{results:?}"),
    );
    check(
        "four header groups".into(),
        stderr.contains("4 header group(s)"),
        stderr.clone(),
    );
    for (k, (id, code)) in files.iter().enumerate() {
        let r = results.get(k).cloned().unwrap_or(Value::Null);
        if id == HIDDEN_SORRY {
            check(
                format!("`{id}`: the dropped error's `sorry` is reported"),
                r["ok"] == false && r["sorry"] == true,
                r.to_string(),
            );
            continue;
        }
        if id == CRASH || id == EXIT {
            check(
                format!("`{id}`: fails alone as a crash"),
                r["ok"] == false
                    && r["messages"][0]["text"]
                        .as_str()
                        .is_some_and(|t| t.contains("crashed")),
                r.to_string(),
            );
            continue;
        }
        let f = dir.join(format!("File_{k}.lean"));
        std::fs::write(&f, code).map_err(|e| e.to_string())?;
        let (out, _) = run_lean(&reference, &f, None, &dir.join(format!("File_{k}.out")))?;
        let want = Verdict::of_lean(&parse_lean_output(&out, &format!("File_{k}.lean")));
        let got = Verdict::of_batch(&r);
        check(
            format!("`{id}`: the reference Lean's verdict"),
            got == want && r["ok"] == (!want.error && !want.sorry),
            format!("batch {got:?} {r}, reference {want:?}: {out}"),
        );
    }
    // FR8: the axioms beyond the standard ones, reported for every file; `--forbid-axioms` makes
    // a file using one not `ok`.
    let axioms_of = |id: &str| {
        files
            .iter()
            .position(|(i, _)| i == id)
            .and_then(|k| results.get(k))
            .map(|r| r["axioms"].clone())
            .unwrap_or(Value::Null)
    };
    check(
        "axioms: a declared axiom and native_decide's are reported, none for a plain proof".into(),
        axioms_of(AXIOM) == json!(["cheat"])
            && axioms_of("native").as_array().is_some_and(|a| {
                a.iter()
                    .any(|x| x.as_str().is_some_and(|s| s.contains("native_decide")))
            })
            && axioms_of("ok") == json!([])
            && axioms_of("tactic") == json!([]),
        format!(
            "{} / {} / {}",
            axioms_of(AXIOM),
            axioms_of("native"),
            axioms_of("ok")
        ),
    );
    let adir = dir.join("axioms");
    std::fs::create_dir_all(&adir).map_err(|e| e.to_string())?;
    let pair: Vec<(String, String)> = files
        .iter()
        .filter(|(i, _)| i == AXIOM || i == "ok")
        .cloned()
        .collect();
    let (ares, _, _) = run_batch(&slean, &adir, &pair, &["--forbid-axioms"], None)?;
    check(
        "--forbid-axioms fails the file proved by an axiom, not the others".into(),
        ares.len() == 2 && ares.iter().all(|r| (r["ok"] == true) == (r["id"] == "ok")),
        format!("{ares:?}"),
    );
    // FR9: `--kernel-replay` rejects the theorem the kernel never checked, not the others.
    let rdir = dir.join("replay");
    std::fs::create_dir_all(&rdir).map_err(|e| e.to_string())?;
    let replayed: Vec<(String, String)> = files
        .iter()
        .filter(|(i, _)| i == SKIP_KERNEL || i == "lean" || i == "foo1" || i == AXIOM)
        .cloned()
        .collect();
    let (rres, _, _) = run_batch(&slean, &rdir, &replayed, &["--kernel-replay"], None)?;
    check(
        "--kernel-replay fails the file whose theorem the kernel never checked, not the others"
            .into(),
        rres.len() == replayed.len()
            && rres.iter().all(|r| {
                let skip = r["id"] == SKIP_KERNEL;
                (r["ok"] == true) == !skip
                    && (!skip
                        || r["messages"].as_array().is_some_and(|m| {
                            m.iter().any(|x| {
                                x["text"]
                                    .as_str()
                                    .is_some_and(|t| t.starts_with("kernel replay"))
                            })
                        }))
            }),
        format!("{rres:?}"),
    );
    // FR6: a file that writes to the worker's stdout without a final newline (around `#eval`'s
    // isolation) does not swallow the worker's next report: a worker a file, no rerun.
    let pdir = dir.join("partial");
    std::fs::create_dir_all(&pdir).map_err(|e| e.to_string())?;
    let partial = vec![
        (
            "partial".to_string(),
            "#eval show IO Unit from do\n  let h ← IO.FS.Handle.mk \"/dev/stdout\" .write\n  h.putStr \"no newline at the end\"\n  h.flush\ntheorem p1 : 1 = 1 := rfl\n".to_string(),
        ),
        ("plain".to_string(), "theorem p2 : 2 = 2 := rfl\n".to_string()),
    ];
    let (pres, _, perr) = run_batch(&slean, &pdir, &partial, &["--jobs", "1"], None)?;
    check(
        "output without a final newline on the worker's stdout costs no report (no worker again)"
            .into(),
        pres.len() == 2 && pres.iter().all(|r| r["ok"] == true) && perr.contains("2 worker(s)"),
        format!("{pres:?} {perr}"),
    );
    // FR2: what a module's initializers did in one file's worker reaches no other file. `use` imports only `Base`, whose `initialize`
    // makes an `IO.Ref`; after the `import Decl` group (`Decl`'s `initialize` pushes to it) it still
    // finds it empty, as `lean` on the file alone does. Red first: "leaked: #[1]".
    let idir = dir.join("inits");
    let pkg = idir.join("pkg");
    std::fs::create_dir_all(&pkg).map_err(|e| e.to_string())?;
    let sources = [
        (
            "Base",
            "initialize ref : IO.Ref (Array Nat) ← IO.mkRef #[]\n",
        ),
        ("Decl", "import Base\n\ninitialize ref.modify (·.push 1)\n"),
        (
            "Opt",
            "import Lean\n\nregister_option smoke.opt : Bool := { defValue := false, descr := \"\" }\n",
        ),
    ];
    for (m, src) in sources {
        std::fs::write(pkg.join(format!("{m}.lean")), src).map_err(|e| e.to_string())?;
        let o = users_command(&slean)
            .args([format!("{m}.lean"), "-o".into(), format!("{m}.olean")])
            .current_dir(&pkg)
            .env("LEAN_PATH", &pkg)
            .output()
            .map_err(|e| format!("{}: {e}", slean.display()))?;
        if !o.status.success() {
            return Err(format!(
                "compiling {m}.lean: {}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            ));
        }
    }
    let inits = vec![
        (
            "decl".to_string(),
            "import Decl\n#eval (1 : Nat)\n".to_string(),
        ),
        (
            "use".to_string(),
            "import Base\n#eval show IO Unit from do\n  let xs ← ref.get\n  \
             unless xs.isEmpty do throw <| IO.userError s!\"leaked: {xs}\"\n"
                .to_string(),
        ),
    ];
    let (ires, _, ierr) = run_batch(&slean, &idir, &inits, &[], Some(&pkg.to_string_lossy()))?;
    check(
        "a file finds nothing of the modules another file's header initialized".into(),
        ires.len() == 2 && ires.iter().all(|r| r["ok"] == true) && ierr.contains("2 worker(s)"),
        format!("{ires:?} {ierr}"),
    );
    // FR2: a file's header is what Lean's parser reads of it, whatever is on its lines beside it. The checker
    // read it line by line: a file that began with a comment and `module` was no module to it, saw the
    // values that a module keeps to itself, and was `ok` where `lean` refuses it.
    let mdir = dir.join("headers");
    let mpkg = mdir.join("pkg");
    std::fs::create_dir_all(&mpkg).map_err(|e| e.to_string())?;
    let kept = "module\n\npublic def kept : Nat := 5\n";
    std::fs::write(mpkg.join("Kept.lean"), kept).map_err(|e| e.to_string())?;
    let o = users_command(&slean)
        .args(["Kept.lean", "-o", "Kept.olean"])
        .current_dir(&mpkg)
        .env("LEAN_PATH", &mpkg)
        .output()
        .map_err(|e| format!("{}: {e}", slean.display()))?;
    if !o.status.success() {
        let said = String::from_utf8_lossy(&o.stdout).into_owned();
        return Err(format!("compiling Kept.lean: {said}"));
    }
    let body = "import Kept\n\ntheorem t : kept = 5 := rfl\n";
    let headers = [
        ("module", format!("module\n{body}"), false),
        (
            "comment_module",
            format!("/- a comment -/ module\n{body}"),
            false,
        ),
        ("no_module", body.to_string(), true),
        ("comment_import", format!("/- a comment -/ {body}"), true),
    ];
    let files: Vec<(String, String)> = headers
        .iter()
        .map(|(id, code, _)| (id.to_string(), code.clone()))
        .collect();
    let lean = slean.with_file_name("lean");
    let mut alone = Vec::new();
    for (id, code) in &files {
        let f = mdir.join(format!("{id}.lean"));
        std::fs::write(&f, code).map_err(|e| e.to_string())?;
        let log = f.with_extension("out");
        let (out, _) = run_lean(&lean, &f, Some(&mpkg.to_string_lossy()), &log)?;
        let said = parse_lean_output(&out, &format!("{id}.lean"));
        alone.push(!Verdict::of_lean(&said).error);
    }
    let (mres, _, merr) = run_batch(&slean, &mdir, &files, &[], Some(&mpkg.to_string_lossy()))?;
    check(
        "a file's header is what `lean` reads, whatever is on its lines beside it".into(),
        mres.len() == headers.len()
            && mres
                .iter()
                .zip(headers.iter().zip(&alone))
                .all(|(r, ((_, _, ok), alone))| r["ok"] == *ok && ok == alone),
        format!("{mres:?} alone {alone:?} {merr}"),
    );
    // FR11: a worker over `--memory-limit-mb` is stopped; the file that took it there fails, the
    // others run again.
    let mdir = dir.join("memory");
    std::fs::create_dir_all(&mdir).map_err(|e| e.to_string())?;
    let hog = vec![
        (
            "hog".to_string(),
            "#eval (List.replicate 200000000 7).length\n".to_string(),
        ),
        (
            "small".to_string(),
            "theorem q2 : 3 = 3 := rfl\n".to_string(),
        ),
    ];
    let t1 = Instant::now();
    let (mres, _, _) = run_batch(&slean, &mdir, &hog, &["--memory-limit-mb", "1500"], None)?;
    let mtook = t1.elapsed();
    check(
        "--memory-limit-mb fails the file that goes over it, not the others".into(),
        mres.len() == 2
            && mres[0]["ok"] == false
            && mres[0]["messages"][0]["text"]
                .as_str()
                .is_some_and(|t| t.contains("memory limit"))
            && mres[1]["ok"] == true
            && mtook < std::time::Duration::from_secs(60),
        format!("{mres:?} in {mtook:?}"),
    );
    // FR11: the limit leaves out what the header's import took: files importing Lean (more
    // memory than the limit, its modules built from core.slean in the worker) pass under it.
    let bdir = dir.join("memory-import");
    std::fs::create_dir_all(&bdir).map_err(|e| e.to_string())?;
    let importing = vec![
        (
            "import-a".to_string(),
            "import Lean\ntheorem ia : 1 = 1 := rfl\n".to_string(),
        ),
        (
            "import-b".to_string(),
            "import Lean\ntheorem ib : 2 = 2 := rfl\n".to_string(),
        ),
    ];
    let (bres, _, berr) = run_batch(
        &slean,
        &bdir,
        &importing,
        &["--memory-limit-mb", "400"],
        None,
    )?;
    check(
        "--memory-limit-mb leaves out the header's import".into(),
        bres.len() == 2 && bres.iter().all(|r| r["ok"] == true) && berr.contains("2 worker(s)"),
        format!("{bres:?}: {berr}"),
    );
    // FR7: a wall-clock limit stops a file that runs past it, not the others.
    let tdir = dir.join("timeout");
    std::fs::create_dir_all(&tdir).map_err(|e| e.to_string())?;
    let slow = vec![
        (
            "slow".to_string(),
            // A sleep: slow on any build (a computation got faster than the limit once, Dec 12).
            "#eval IO.sleep 20000\n".to_string(),
        ),
        (
            "quick".to_string(),
            "theorem t : 5 = 5 := rfl\n".to_string(),
        ),
    ];
    let t0 = Instant::now();
    let (tres, _, _) = run_batch(&slean, &tdir, &slow, &["--timeout-ms", "2000"], None)?;
    let took = t0.elapsed();
    check(
        "--timeout-ms fails the slow file alone, in time".into(),
        tres.len() == 2
            && tres[0]["ok"] == false
            && tres[0]["messages"][0]["text"]
                .as_str()
                .is_some_and(|t| t.starts_with("timeout"))
            && tres[1]["ok"] == true
            && took < std::time::Duration::from_secs(30),
        format!("{tres:?} in {took:?}"),
    );
    // FR7: a file past the limit whose elaboration checks for interrupts stops in place, no worker
    // started again for it.
    let idir = dir.join("interrupt");
    std::fs::create_dir_all(&idir).map_err(|e| e.to_string())?;
    let spinning = vec![
        (
            "spin".to_string(),
            "partial def spin (n : Nat) : IO Nat := do\n  if ← IO.checkCanceled then return n\n  spin (n + 1)\n#eval spin 0\ntheorem after : 2 = 2 := rfl\n".to_string(),
        ),
        (
            "beside".to_string(),
            "theorem b : 3 = 3 := rfl\n".to_string(),
        ),
        (
            "later".to_string(),
            "theorem l : 4 = 4 := by decide\n".to_string(),
        ),
    ];
    let t0 = Instant::now();
    let (ires, _, ierr) = run_batch(
        &slean,
        &idir,
        &spinning,
        &["--timeout-ms", "2000", "--jobs", "1"],
        None,
    )?;
    let took = t0.elapsed();
    check(
        "--timeout-ms interrupts the spinning file in place, in the process that it has as it runs code of its own: that one alone, the files after it ok"
            .into(),
        ires.len() == 3
            && ires[0]["ok"] == false
            && ires[0]["messages"][0]["text"]
                .as_str()
                .is_some_and(|t| t.starts_with("timeout"))
            && ires[1]["ok"] == true
            && ires[2]["ok"] == true
            && ierr.contains("2 worker(s)")
            && took < std::time::Duration::from_secs(30),
        format!("{ires:?} in {took:?}: {ierr}"),
    );
    // spec 017 FR48: the batch serves theorems from the proof-term cache and stores them there, as
    // a command-line run does: a second batch over the same file finds the first one's entry,
    // and its verdict is the same.
    let cdir = dir.join("proof-cache");
    std::fs::create_dir_all(&cdir).map_err(|e| e.to_string())?;
    let cached = vec![(
        "cached".to_string(),
        "theorem pc (n : Nat) : n * 1 + 0 = n := by\n  induction n with\n  | zero => rfl\n  | succ n ih => simp\n"
            .to_string(),
    )];
    let pc_log = cdir.join("outcomes.log");
    let pc_env = [
        (
            "SLEAN_PROOF_CACHE".to_string(),
            cdir.join("entries").to_string_lossy().into_owned(),
        ),
        ("SLEAN_TUNE".to_string(), "proof-cache-min-ms=0".to_string()),
        (
            "SLEAN_LOG".to_string(),
            format!("proof-cache={}", pc_log.display()),
        ),
    ];
    let (c1, _, _) = run_batch_env(&slean, &cdir, &cached, &[], None, &pc_env)?;
    let (c2, _, _) = run_batch_env(&slean, &cdir, &cached, &[], None, &pc_env)?;
    let outcomes = std::fs::read_to_string(&pc_log).unwrap_or_default();
    check(
        "proof-term cache: the second batch is served the first one's entry".into(),
        c1.len() == 1
            && c1[0]["ok"] == true
            && c2.len() == 1
            && c2[0]["ok"] == true
            && outcomes.contains("stored pc")
            && outcomes.contains("hit pc"),
        format!("{c1:?} {c2:?}: {outcomes}"),
    );
    println!("slean-check test: {passed} passed, {} failed", failed.len());
    if failed.is_empty() {
        if a.value("keep").is_none() {
            let _ = std::fs::remove_dir_all(&dir);
        }
        Ok(())
    } else {
        Err(format!(
            "{} checks failed (outputs in {})",
            failed.len(),
            dir.display()
        ))
    }
}

/// The benchmark's files: each theorem of tests/slean-check/mathlib_bench.lean below that file's header, with each candidate where its `sorry` is.
fn bench_files() -> Result<Vec<(String, String)>, String> {
    let dir = crate::util::repo_root().join("tests/slean-check");
    let read =
        |name: &str| std::fs::read_to_string(dir.join(name)).map_err(|e| format!("{name}: {e}"));
    let (text, candidates) = (read("mathlib_bench.lean")?, read("mathlib_candidates.txt")?);
    files_of(&text, &candidates)
}

fn files_of(text: &str, candidates: &str) -> Result<Vec<(String, String)>, String> {
    let mut theorems = text.split("\ntheorem ");
    let header = theorems.next().unwrap_or_default();
    let is_one = |l: &&str| !l.trim().is_empty() && !l.starts_with("--");
    let candidates: Vec<&str> = candidates.lines().filter(is_one).collect();
    let mut files = vec![];
    for (i, theorem) in theorems.enumerate() {
        let (before, behind) = theorem
            .split_once("sorry")
            .ok_or(format!("no `sorry` in `theorem {theorem}`"))?;
        for (j, c) in candidates.iter().enumerate() {
            let text = format!("{header}\ntheorem {before}{c}{behind}\n");
            files.push((format!("h{i}c{j}"), text));
        }
    }
    Ok(files)
}

/// Whether every copy of the base files got the first copy's verdicts (a soak's consistency).
fn base_ok(results: &[Value], base: usize) -> bool {
    results
        .iter()
        .enumerate()
        .all(|(k, r)| Verdict::of_batch(r) == Verdict::of_batch(&results[k % base.max(1)]))
}

fn bench(a: &crate::util::Args) -> Result<(), String> {
    let slean = a
        .value("slean")
        .map(PathBuf::from)
        .unwrap_or_else(crate::util::default_slean);
    let reference = reference_lean(a)?;
    let mathlib = a.value("mathlib").ok_or("--mathlib DIR is required")?;
    let lean_path = lake_lean_path(Path::new(mathlib))?;
    let jobs = match a.value("jobs") {
        Some(j) => j.parse::<usize>().map_err(|_| format!("--jobs: {j}"))?,
        None => 8,
    };
    let copies = match a.value("copies") {
        Some(c) => c
            .parse::<usize>()
            .map_err(|_| format!("--copies: {c}"))?
            .max(1),
        None => 1,
    };
    let base = bench_files()?;
    let mut files = vec![];
    for k in 0..copies {
        for (id, code) in &base {
            files.push((format!("{id}x{k}"), code.clone()));
        }
    }
    let dir = std::env::temp_dir().join(format!("slean-check-bench-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let paths: Vec<PathBuf> = files
        .iter()
        .enumerate()
        .map(|(k, (_, code))| {
            let p = dir.join(format!("F{k}.lean"));
            std::fs::write(&p, code).map(|_| p)
        })
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())?;
    println!(
        "slean-check bench: {} files ({} x {copies}); cold runs {jobs} at a time; {}",
        files.len(),
        base.len(),
        dir.display()
    );
    // Warm-up: slean writes an import image on the second miss of a header; two runs of each
    // kind, and the page cache for the reference.
    for _ in 0..2 {
        let _ = run_batch(&slean, &dir, &files[..1], &[], Some(&lean_path))?;
        let _ = run_cold(&slean, &paths[..1], Some(&lean_path), 1, "warm")?;
    }
    let _ = run_cold(&reference, &paths[..1], Some(&lean_path), 1, "warmref")?;

    let (results, batch, _) = run_batch(&slean, &dir, &files, &[], Some(&lean_path))?;
    if a.has("batch-only") {
        // A soak: the batch alone, its throughput and peak RSS (no cold runs, no agreement).
        let ok = results.iter().filter(|r| r["ok"] == true).count();
        let expected = base_ok(&results, base.len());
        println!(
            "slean check: {:.2} s for {} files ({:.1} files/s), peak RSS {} MiB, {ok} ok{}",
            batch.usage.wall_s,
            files.len(),
            files.len() as f64 / batch.usage.wall_s.max(1e-9),
            batch.usage.max_rss_kb / 1024,
            if expected { "" } else { " (copies disagree)" },
        );
        return if expected {
            Ok(())
        } else {
            Err("the copies' verdicts differ".into())
        };
    }
    let (slean_wall, slean_runs) = run_cold(&slean, &paths, Some(&lean_path), jobs, "slean")?;
    let (ref_wall, ref_runs) = run_cold(&reference, &paths, Some(&lean_path), jobs, "ref")?;
    let mut disagreements = vec![];
    for (k, (id, _)) in files.iter().enumerate() {
        let got = Verdict::of_batch(&results[k]);
        let (want, cold) = (ref_runs[k].0, slean_runs[k].0);
        if got != want || cold != want {
            disagreements.push(format!(
                "{id}: batch {got:?}, cold slean {cold:?}, reference {want:?}"
            ));
        }
    }
    let ok = results.iter().filter(|r| r["ok"] == true).count();
    let max_rss = |v: &[(Verdict, f64, u64)]| v.iter().map(|r| r.2).max().unwrap_or(0);
    let n = files.len() as f64;
    let summary = format!(
        "slean check: {:.2} s for {} files ({:.1} files/s), peak RSS {} MiB, {ok} ok\n\
         cold slean: {:.2} s with {jobs} jobs ({:.1} files/s), {} MiB per process\n\
         cold reference: {:.2} s with {jobs} jobs ({:.1} files/s), {} MiB per process\n\
         speedup: {:.1}x vs cold slean, {:.1}x vs the reference; agreement: {}/{}",
        batch.usage.wall_s,
        files.len(),
        n / batch.usage.wall_s.max(1e-9),
        batch.usage.max_rss_kb / 1024,
        slean_wall,
        n / slean_wall.max(1e-9),
        max_rss(&slean_runs) / 1024,
        ref_wall,
        n / ref_wall.max(1e-9),
        max_rss(&ref_runs) / 1024,
        slean_wall / batch.usage.wall_s.max(1e-9),
        ref_wall / batch.usage.wall_s.max(1e-9),
        files.len() - disagreements.len(),
        files.len(),
    );
    println!("{summary}");
    for d in disagreements.iter().take(10) {
        println!("  disagreement: {d}");
    }
    if let Some(out) = a.value("json") {
        let report = json!({
            "files": files.len(),
            "copies": copies,
            "jobs": jobs,
            "batch": {"wall_s": batch.usage.wall_s, "max_rss_kib": batch.usage.max_rss_kb, "ok": ok},
            "cold_slean": {"wall_s": slean_wall, "max_rss_kib_per_process": max_rss(&slean_runs)},
            "cold_reference": {"wall_s": ref_wall, "max_rss_kib_per_process": max_rss(&ref_runs)},
            "disagreements": disagreements,
        });
        std::fs::write(out, serde_json::to_string_pretty(&report).unwrap())
            .map_err(|e| format!("{out}: {e}"))?;
    }
    if disagreements.is_empty() {
        Ok(())
    } else {
        Err(format!("{} disagreements", disagreements.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR124: a `slean check` that ends otherwise than its answers say, or writes none, is an error; the answers of an earlier
    /// run in the same directory are never taken for its own.
    #[cfg(unix)]
    #[test]
    fn a_batch_that_ended_otherwise_has_no_answers() {
        let dir = std::env::temp_dir().join(format!("slean-run-batch-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let files = [(
            "a.lean".to_string(),
            "theorem t : True := trivial\n".to_string(),
        )];
        let before = "{\"id\":\"a.lean\",\"ok\":true}\n";
        // (`slean check LIST --out ANSWERS`)
        let answers = |ok: bool| format!("echo '{{\"id\":\"a.lean\",\"ok\":{ok}}}' > \"$4\"\n");
        for (ends, wrote, says) in [
            ("2", String::new(), "ended with exit code 2"),
            ("1", String::new(), ".out.jsonl"),
            ("0", String::new(), ".out.jsonl"),
            ("0", answers(false), "ended with exit code 0"),
            ("1", answers(true), "ended with exit code 1"),
        ] {
            let program = dir.join(format!("ends-with-{ends}-{}", wrote.len()));
            slean_test_env::script(&program, &format!("#!/bin/sh\n{wrote}exit {ends}\n"));
            // (an earlier run's answers, under the old name and under each that this process gives)
            std::fs::write(dir.join("batch.out.jsonl"), before).unwrap();
            for k in 0..4 {
                let name = format!("batch.{}.{k}.out.jsonl", std::process::id());
                std::fs::write(dir.join(name), before).unwrap();
            }
            let e = run_batch(&program, &dir, &files, &[], None).err();
            assert!(
                e.as_deref().is_some_and(|e| e.contains(says)),
                "exit code {ends}: {e:?}"
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR124: the answers are one for each file, in their order, each with its file's id.
    #[test]
    fn answers_are_one_for_each_file_in_its_place() {
        let files: Vec<(String, String)> = ["a.lean", "b.lean"]
            .map(|f| (f.to_string(), String::new()))
            .to_vec();
        let answer = |id: &str| format!("{{\"id\":\"{id}\",\"ok\":true}}");
        let both = format!("{}\n{}\n", answer("a.lean"), answer("b.lean"));
        assert_eq!(answers_of(&both, &files).map(|a| a.len()), Ok(2));
        for wrong in [
            answer("a.lean"),
            format!("{}\n{}\n", answer("b.lean"), answer("a.lean")),
            format!("{}\n{{\"id\":\"b.le", answer("a.lean")),
            format!("{both}{}\n", answer("c.lean")),
        ] {
            assert!(answers_of(&wrong, &files).is_err(), "{wrong}");
        }
    }

    /// spec 033 FR5: `lean`'s messages are read with their severities, each with all of its lines.
    #[test]
    fn a_lean_s_messages_are_read() {
        let out = "F.lean:3:2: error: unsolved goals\nx : Nat\n⊢ x = x\nF.lean:5:8: warning: declaration uses `sorry`\nF.lean:7:4: error(lean.unknownIdentifier): Unknown identifier `a`\n";
        let m = parse_lean_output(out, "F.lean");
        let severities: Vec<&str> = m.iter().map(|m| m.severity.as_str()).collect();
        // (the last one is a named error)
        assert_eq!(severities, ["error", "warning", "error"]);
        assert_eq!(m[0].text, "unsolved goals\nx : Nat\n⊢ x = x");
        assert!(uses_sorry_warning(&m[1].text));
    }

    /// spec 033 FR5: each of the benchmark's files has one theorem below the header, with one candidate in it.
    #[test]
    fn the_benchmark_has_a_file_for_each_theorem_and_candidate() {
        let text = "import A\n-- x\n\ntheorem a : 1 = 1 := by\n  sorry\n\ntheorem b : 2 = 2 := by\n  sorry\n";
        let files = files_of(text, "-- two\nsimp\nomega\n").unwrap();
        let names: Vec<&str> = files.iter().map(|(id, _)| id.as_str()).collect();
        assert_eq!(names, ["h0c0", "h0c1", "h1c0", "h1c1"]);
        assert_eq!(
            files[3].1,
            "import A\n-- x\n\ntheorem b : 2 = 2 := by\n  omega\n\n"
        );
        assert!(files_of("import A\n\ntheorem a : 1 = 1 := rfl\n", "simp").is_err());
        assert_eq!(bench_files().map(|files| files.len()), Ok(28));
    }
}
