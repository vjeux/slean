//! `cargo xtask lake-plan-check` (spec 031 FR109): slean's `lake build` plan cache (FR106) held to
//! stock Lake. In each built workspace given, in a copy of it beside a stock copy changed the same
//! way:
//!
//! - the invalidation matrix: after each change that can matter (the lakefile, the manifest, a
//!   module's body or imports, a new or deleted module, an environment variable Lake reads, an
//!   edit in the same second as the recording, a dependency's tracked file), slean's `lake build`
//!   does not take the plan where it must not, and its output and exit code are stock's; and once
//!   the workspace settles, the next `lake build` takes the plan and prints exactly what the run
//!   that saved it printed;
//! - with `--strace`, the completeness audit: every file the recording `lake` process opened,
//!   statted or listed is one its plan observes (slean's cache root, the kernel's files and shared
//!   libraries excepted), and every byte it printed is one the plan replays.

use crate::util::Args;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const USAGE: &str =
    "  lake-plan-check --toolchain DIR --stock DIR --workspace WS=FILE [--workspace ...]
             [--strace] [--keep]
  lake-plan-check --toolchain DIR --stock DIR --fuzz N [--seed S] [--keep]
      spec 031 FR109: the plan cache of slean's `lake build` (toolchain DIR, holding bin/lake)
      held to stock Lake (--stock DIR) in each built workspace WS, FILE one of its modules (the
      one edited): copies of WS (slean's and stock's, under the system's temporary directory;
      --keep leaves them) go through the invalidation matrix (lakefile, manifest, body and
      import edits, a new and a deleted module, LEAN_PATH and CC, a same-second edit, a
      dependency's tracked file), each step's output and exit code compared with stock's and
      the plan's decision with what it must be; --strace adds the completeness audit (strace
      on a recording run: everything the lake process read is observed, everything it printed
      is replayed). --fuzz: N random changes of a workspace it writes (edits, imports, failing
      and fixed modules, deleted, restored, added and reverted modules, touched files, deleted
      outputs, a path dependency's and the lakefile's edits, same-second builds), seed S
      (default 1), each build's output and exit code compared with stock's, and the modules'
      values read back through `lake env lean` compared too.
";

pub fn run_cmd(args: impl Iterator<Item = String>) -> Result<(), String> {
    let args = Args::parse(args, &["toolchain", "stock", "workspace", "fuzz", "seed"])?;
    args.check(&[
        "toolchain",
        "stock",
        "workspace",
        "strace",
        "keep",
        "fuzz",
        "seed",
    ])?;
    let slean = PathBuf::from(args.value("toolchain").ok_or(USAGE)?);
    let stock = PathBuf::from(args.value("stock").ok_or(USAGE)?);
    if let Some(n) = args.value("fuzz") {
        let steps: usize = n.parse().map_err(|_| format!("--fuzz {n}: not a number"))?;
        let seed: u64 = match args.value("seed") {
            Some(v) => v.parse().map_err(|_| format!("--seed {v}: not a number"))?,
            None => 1,
        };
        let scratch = std::env::temp_dir().join(format!(
            "slean-lake-plan-fuzz-{}-{seed}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&scratch);
        std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
        println!(
            "== fuzz: {steps} changes, seed {seed} ({})",
            scratch.display()
        );
        let f = crate::lake_plan_fuzz::fuzz(&slean, &stock, steps, seed, &scratch);
        if !args.has("keep") {
            let _ = std::fs::remove_dir_all(&scratch);
        }
        for x in &f {
            println!("  FAIL {x}");
        }
        return if f.is_empty() {
            println!("lake-plan-check: ok");
            Ok(())
        } else {
            Err(format!(
                "lake-plan-check: {} failure(s) (seed {seed})",
                f.len()
            ))
        };
    }
    let workspaces: Vec<(PathBuf, String)> = args
        .flags
        .iter()
        .filter(|(k, _)| k == "workspace")
        .filter_map(|(_, v)| v.as_deref())
        .map(|w| match w.split_once('=') {
            Some((ws, f)) => Ok((PathBuf::from(ws), f.to_string())),
            None => Err(format!("--workspace {w}: expected WS=FILE")),
        })
        .collect::<Result<_, _>>()?;
    if workspaces.is_empty() {
        return Err(format!("usage:\n{USAGE}"));
    }
    let mut failures = Vec::new();
    for (ws, file) in &workspaces {
        let name = ws
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let scratch = std::env::temp_dir().join(format!(
            "slean-lake-plan-check-{}-{name}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&scratch);
        std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
        let ctx = Ctx {
            slean_lake: slean.join("bin").join("lake"),
            stock_lake: stock.join("bin").join("lake"),
            s: scratch.join("slean"),
            t: scratch.join("stock"),
            file: file.clone(),
            log: scratch.join("plan.log"),
        };
        copy(ws, &ctx.s)?;
        copy(ws, &ctx.t)?;
        println!("== {} ({file})", ws.display());
        let mut f = matrix(&ctx);
        if args.has("strace") {
            f.extend(audit(&ctx));
        }
        for x in &f {
            println!("  FAIL {x}");
        }
        failures.extend(f.into_iter().map(|x| format!("{name}: {x}")));
        if !args.has("keep") {
            let _ = std::fs::remove_dir_all(&scratch);
        }
    }
    if failures.is_empty() {
        println!("lake-plan-check: ok");
        Ok(())
    } else {
        Err(format!(
            "lake-plan-check: {} failure(s):\n{}",
            failures.len(),
            failures.join("\n")
        ))
    }
}

/// One workspace's copies and tools.
pub(crate) struct Ctx {
    pub(crate) slean_lake: PathBuf,
    pub(crate) stock_lake: PathBuf,
    /// slean's copy and stock's.
    pub(crate) s: PathBuf,
    pub(crate) t: PathBuf,
    /// The module the matrix edits, relative to the workspace.
    pub(crate) file: String,
    /// `SLEAN_LOG`'s `lake-plan` log of slean's runs.
    pub(crate) log: PathBuf,
}

/// A `lake build`'s result: exit code, standard output and error, and the plan's decisions
/// (`lake-plan`'s log lines: taken, not taken, saved, not saved).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Run {
    pub(crate) code: i32,
    pub(crate) out: Vec<u8>,
    pub(crate) err: Vec<u8>,
    pub(crate) plan: Vec<String>,
}

impl Run {
    fn taken(&self) -> bool {
        self.plan
            .iter()
            .any(|l| l == "taken" || l.starts_with("taken ("))
    }
    fn saved(&self) -> bool {
        self.plan.iter().any(|l| l.starts_with("saved"))
    }
    /// A plan saved with a replay (spec 031 FR106), not only jobs (FR112).
    fn saved_replay(&self) -> bool {
        self.plan
            .iter()
            .any(|l| l.starts_with("saved") && l.contains("a replay"))
    }
    /// A plan saved with its jobs (spec 031 FR112).
    fn saved_jobs(&self) -> bool {
        self.plan
            .iter()
            .any(|l| l.starts_with("saved") && l.contains("its jobs"))
    }
    /// The run reused a plan's jobs (spec 031 FR112).
    fn reused(&self) -> bool {
        self.plan.iter().any(|l| l.starts_with("reusing jobs"))
    }
    /// spec 031 FR112, root keys: what the run that reused a plan's jobs answered of its root
    /// modules: (root module keys answered, root modules, root modules run), from its log line
    /// (`… K root module keys of N root modules, R to run; …`).
    fn root_keys(&self) -> Option<(u64, u64, u64)> {
        let l = self.plan.iter().find(|l| l.starts_with("reusing jobs"))?;
        let num = |s: &str| s.trim().parse::<u64>().ok();
        let (before, rest) = l.split_once(" root module keys of ")?;
        let keys = num(before.rsplit(", ").next()?)?;
        let (modules, rest) = rest.split_once(" root modules, ")?;
        let run = num(rest.split_once(" to run")?.0)?;
        Some((keys, num(modules)?, run))
    }
}

fn copy(from: &Path, to: &Path) -> Result<(), String> {
    let st = Command::new("cp")
        .args(["-a", "--reflink=auto"])
        .arg(from)
        .arg(to)
        .status()
        .map_err(|e| format!("cp: {e}"))?;
    if st.success() {
        Ok(())
    } else {
        Err(format!("cp -a {} {}: {st}", from.display(), to.display()))
    }
}

pub(crate) fn lake(ctx: &Ctx, slean: bool, env: &[(&str, &str)]) -> Run {
    let (bin, dir) = if slean {
        (&ctx.slean_lake, &ctx.s)
    } else {
        (&ctx.stock_lake, &ctx.t)
    };
    let _ = std::fs::remove_file(&ctx.log);
    let mut c = Command::new(bin);
    c.arg("build").current_dir(dir);
    if slean {
        c.env("SLEAN_LOG", format!("lake-plan={}", ctx.log.display()));
    }
    // slean shares a module's outputs across checkouts through Lake's artifact cache (spec 031
    // FR105) where stock Lake, its cache off by default, builds them: off on both sides, so that
    // an edit this check made before is built again, as stock builds it.
    c.env("LAKE_ARTIFACT_CACHE", "false");
    // Elaboration snapshots off (spec 043 FR8: none in a CI job): a module slean builds from a
    // snapshot is not what this check compares, and stock has none.
    c.env("CI", "1");
    for (k, v) in env {
        c.env(k, v);
    }
    let o = c.output();
    let plan = std::fs::read_to_string(&ctx.log)
        .unwrap_or_default()
        .lines()
        .filter_map(|l| l.strip_prefix("slean: lake plan: "))
        .map(str::to_string)
        .collect();
    match o {
        Ok(o) => Run {
            code: o.status.code().unwrap_or(-1),
            out: o.stdout,
            err: o.stderr,
            plan,
        },
        Err(e) => Run {
            code: -1,
            out: Vec::new(),
            err: format!("{}: {e}", bin.display()).into_bytes(),
            plan,
        },
    }
}

/// Output as compared with stock's: the copy's directory (`ws`) named `<ws>`, job numbers and
/// build times (which vary run to run) left out, lines sorted (jobs finish in any order). Also
/// left out: metavariables' numbers (spec 001 FR1, DEC-9: generated IDs compare up to their
/// numbering), and the command line of a failed module's `trace: .>` line (DIFFERENCES.md: slean's
/// Lake writes `.slean` files, with its own `lean`).
pub(crate) fn normalized(bytes: &[u8], ws: &Path) -> Vec<String> {
    let text = String::from_utf8_lossy(bytes).replace(&*ws.to_string_lossy(), "<ws>");
    let text = slean_oracle::normalize::mvar_suffixes(&text);
    let mut lines: Vec<String> = text
        .lines()
        .map(|l| {
            if l.starts_with("trace: .> ") {
                return "trace: .> <command>".to_string();
            }
            let mut l = l.to_string();
            // `[12/34]`
            if let Some(i) = l.find('[')
                && let Some(j) = l[i..].find(']')
                && l[i + 1..i + j]
                    .chars()
                    .all(|c| c.is_ascii_digit() || c == '/')
            {
                l.replace_range(i..i + j + 1, "[#]");
            }
            // ` (3.2s)`, ` (850ms)`, ` (12s)`
            if l.ends_with("s)")
                && let Some(i) = l.rfind(" (")
                && l[i + 2..l.len() - 2]
                    .trim_end_matches('m')
                    .chars()
                    .all(|c| c.is_ascii_digit() || c == '.')
            {
                l.truncate(i);
            }
            l
        })
        .collect();
    lines.sort();
    lines
}

/// The two seconds a stamp must age before a plan trusts it (FR108), and a little more.
pub(crate) fn settle() {
    std::thread::sleep(std::time::Duration::from_millis(2200));
}

fn append(path: &Path, text: &str) -> Result<(), String> {
    let mut s = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    s.extend_from_slice(text.as_bytes());
    std::fs::write(path, s).map_err(|e| format!("{}: {e}", path.display()))
}

/// Inserts `line` after the last `import` line of the module at `path` (or first, without one).
fn add_import(path: &Path, line: &str) -> Result<(), String> {
    let s = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut lines: Vec<&str> = s.lines().collect();
    let at = lines
        .iter()
        .rposition(|l| {
            let l = l.trim_start();
            l.starts_with("import ") || l.starts_with("public import ")
        })
        .map_or(0, |i| i + 1);
    lines.insert(at, line);
    std::fs::write(path, lines.join("\n") + "\n").map_err(|e| format!("{}: {e}", path.display()))
}

/// The workspace's configuration file.
fn lakefile(dir: &Path) -> PathBuf {
    let lean = dir.join("lakefile.lean");
    if lean.exists() {
        lean
    } else {
        dir.join("lakefile.toml")
    }
}

/// A file a dependency's repository tracks (its configuration file), when the workspace has one.
fn dependency_file(dir: &Path) -> Option<PathBuf> {
    let pkgs = dir.join(".lake").join("packages");
    let mut names: Vec<PathBuf> = std::fs::read_dir(pkgs)
        .ok()?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.join(".git").is_dir())
        .collect();
    names.sort();
    names.into_iter().find_map(|p| {
        ["README.md", "lakefile.toml", "lakefile.lean"]
            .iter()
            .map(|f| p.join(f))
            .find(|f| f.is_file())
    })
}

/// A change applied to both copies, and the plan decision it requires of slean's next run.
struct Step {
    name: &'static str,
    /// Applied to a copy's directory.
    apply: Box<dyn Fn(&Path) -> Result<(), String>>,
    /// Environment of the step's runs.
    env: Vec<(&'static str, &'static str)>,
    /// The plan must not be taken.
    miss: bool,
    /// Run right after the change, without letting stamps age (the same-second edit).
    hurried: bool,
    /// spec 031 FR112: whether the run must reuse the plan's jobs (when the plan kept them), or
    /// must not; `None`: either.
    reuse: Option<bool>,
}

fn matrix(ctx: &Ctx) -> Vec<String> {
    let mut fails = Vec::new();
    let file = ctx.file.clone();
    let f2 = file.clone();
    let f3 = file.clone();
    let f4 = file.clone();
    let f5 = file.clone();
    let f6 = file.clone();
    let new_file = Path::new(&file)
        .parent()
        .map(|p| p.join("PlanCheckNew.lean"))
        .unwrap_or_else(|| PathBuf::from("PlanCheckNew.lean"));
    let nf2 = new_file.clone();
    let mut steps: Vec<Step> = vec![
        Step {
            name: "unchanged",
            apply: Box::new(|_| Ok(())),
            env: vec![],
            miss: false,
            hurried: false,
            reuse: None,
        },
        Step {
            name: "lakefile edit",
            apply: Box::new(|d| {
                let lf = lakefile(d);
                let comment = if lf.extension().is_some_and(|e| e == "toml") {
                    "\n# plan check\n"
                } else {
                    "\n-- plan check\n"
                };
                append(&lf, comment)
            }),
            env: vec![],
            miss: true,
            hurried: false,
            reuse: Some(false),
        },
        Step {
            name: "manifest edit",
            apply: Box::new(|d| append(&d.join("lake-manifest.json"), "\n")),
            env: vec![],
            miss: true,
            hurried: false,
            reuse: Some(false),
        },
        Step {
            name: "body edit",
            apply: Box::new(move |d| append(&d.join(&f2), "\n-- plan check: body\n")),
            env: vec![],
            miss: true,
            hurried: false,
            reuse: Some(true),
        },
        Step {
            name: "import edit",
            apply: Box::new(move |d| add_import(&d.join(&f3), "import Init.Data.List.Basic")),
            env: vec![],
            miss: true,
            hurried: false,
            reuse: Some(false),
        },
        Step {
            name: "new module",
            apply: Box::new(move |d| {
                std::fs::write(d.join(&new_file), "def planCheckNew : Nat := 1\n")
                    .map_err(|e| e.to_string())
            }),
            env: vec![],
            miss: false,
            hurried: false,
            reuse: None,
        },
        Step {
            name: "new module deleted",
            apply: Box::new(move |d| std::fs::remove_file(d.join(&nf2)).map_err(|e| e.to_string())),
            env: vec![],
            miss: false,
            hurried: false,
            reuse: None,
        },
        Step {
            name: "edited module deleted",
            apply: Box::new(move |d| {
                let p = d.join(&f4);
                std::fs::rename(&p, p.with_extension("lean.plan-check")).map_err(|e| e.to_string())
            }),
            env: vec![],
            miss: true,
            hurried: false,
            reuse: Some(false),
        },
        Step {
            name: "edited module restored",
            apply: Box::new(move |d| {
                let p = d.join(&f5);
                std::fs::rename(p.with_extension("lean.plan-check"), &p).map_err(|e| e.to_string())
            }),
            env: vec![],
            miss: true,
            hurried: false,
            reuse: None,
        },
        Step {
            name: "LEAN_PATH set",
            apply: Box::new(|_| Ok(())),
            env: vec![("LEAN_PATH", "/nonexistent-plan-check")],
            miss: true,
            hurried: false,
            reuse: Some(false),
        },
        Step {
            name: "CC set",
            apply: Box::new(|_| Ok(())),
            env: vec![("CC", "cc-plan-check")],
            miss: true,
            hurried: false,
            reuse: Some(false),
        },
        // A change that makes Lake write nothing (a dependency's tracked file, else a TOML
        // lakefile, else the edited module), recorded in the same second: no plan may be saved
        // with its stamp (FR108).
        Step {
            name: "same-second edit",
            apply: Box::new(move |d| {
                let lf = lakefile(d);
                let f = dependency_file(d)
                    .or_else(|| lf.extension().is_some_and(|e| e == "toml").then_some(lf))
                    .unwrap_or_else(|| d.join(&f6));
                let comment = if f.extension().is_some_and(|e| e == "toml") {
                    "\n# plan check: hurried\n"
                } else {
                    "\n-- plan check: hurried\n"
                };
                append(&f, comment)
            }),
            env: vec![],
            miss: true,
            hurried: true,
            reuse: Some(false),
        },
    ];
    if dependency_file(&ctx.s).is_some() {
        steps.push(Step {
            name: "dependency file edit",
            apply: Box::new(|d| match dependency_file(d) {
                Some(f) => append(&f, "\n"),
                None => Err("no dependency file".into()),
            }),
            env: vec![],
            miss: true,
            hurried: false,
            reuse: Some(false),
        });
    }
    // The starting state: built, then recorded once its stamps aged.
    let _ = lake(ctx, true, &[]);
    let _ = lake(ctx, false, &[]);
    settle();
    let mut saved: Option<Run> = None;
    let r = lake(ctx, true, &[]);
    // Whether the latest plan saved kept its jobs (spec 031 FR112).
    let mut jobs = r.saved_jobs();
    if r.saved_replay() {
        saved = Some(r);
    }
    for step in &steps {
        for dir in [&ctx.s, &ctx.t] {
            if let Err(e) = (step.apply)(dir) {
                fails.push(format!("{}: applying the change: {e}", step.name));
            }
        }
        if !step.hurried {
            settle();
        }
        let s = lake(ctx, true, &step.env);
        let t = lake(ctx, false, &step.env);
        let decision = s.plan.join("; ");
        println!(
            "  {:<24} exit {} (stock {}), plan: {decision}",
            step.name, s.code, t.code
        );
        if step.miss && s.taken() {
            fails.push(format!("{}: the plan was taken", step.name));
        }
        // spec 031 FR112, root keys: a reusing run answers the root modules the change does not
        // reach.
        if step.reuse == Some(true)
            && let Some((keys, modules, run)) = s.root_keys()
            && run < modules
            && keys == 0
        {
            fails.push(format!(
                "{}: the root modules the edit does not reach were run ({decision})",
                step.name
            ));
        }
        match step.reuse {
            Some(true) if jobs && !s.reused() => fails.push(format!(
                "{}: the plan's jobs were not reused ({decision})",
                step.name
            )),
            Some(false) if s.reused() => {
                fails.push(format!("{}: the plan's jobs were reused", step.name))
            }
            _ => {}
        }
        if step.hurried && s.saved() {
            fails.push(format!(
                "{}: a run in the same second as a change saved a plan",
                step.name
            ));
        }
        if !step.miss && step.name == "unchanged" && !s.taken() && saved.is_some() {
            fails.push(format!(
                "{}: the plan was not taken ({decision})",
                step.name
            ));
        }
        if s.taken()
            && let Some(sv) = &saved
            && (s.out != sv.out || s.err != sv.err || s.code != sv.code)
        {
            fails.push(format!(
                "{}: the replay differs from the run that saved the plan",
                step.name
            ));
        }
        if s.code != t.code {
            fails.push(format!(
                "{}: exit code {} (stock {})",
                step.name, s.code, t.code
            ));
        }
        if normalized(&s.out, &ctx.s) != normalized(&t.out, &ctx.t)
            || normalized(&s.err, &ctx.s) != normalized(&t.err, &ctx.t)
        {
            fails.push(format!(
                "{}: output differs from stock's:\n--- slean\n{}{}--- stock\n{}{}",
                step.name,
                String::from_utf8_lossy(&s.out),
                String::from_utf8_lossy(&s.err),
                String::from_utf8_lossy(&t.out),
                String::from_utf8_lossy(&t.err)
            ));
        }
        if s.saved() {
            jobs = s.saved_jobs();
        }
        if s.saved_replay() {
            saved = Some(s.clone());
        }
        // Settled: the next run, nothing changed, takes the plan its predecessor saved (when it
        // saved one), and prints exactly what that run printed.
        if step.hurried {
            let again = lake(ctx, true, &step.env);
            if again.taken() {
                fails.push(format!("{}: a plan of a racy run was taken", step.name));
            }
            if again.saved() {
                jobs = again.saved_jobs();
            }
            if again.saved_replay() {
                saved = Some(again);
            }
        }
        settle();
        let rec = lake(ctx, true, &step.env);
        let rep = lake(ctx, true, &step.env);
        if rec.saved() {
            jobs = rec.saved_jobs();
        }
        if rep.saved() {
            jobs = rep.saved_jobs();
        }
        if rec.saved_replay() {
            if !rep.taken() {
                fails.push(format!(
                    "{}: a saved plan was not taken by the next run ({})",
                    step.name,
                    rep.plan.join("; ")
                ));
            } else if rep.out != rec.out || rep.err != rec.err || rep.code != rec.code {
                fails.push(format!(
                    "{}: the replay differs from the run that saved the plan",
                    step.name
                ));
            }
            saved = Some(rec);
        } else if rec.taken() {
            if let Some(sv) = &saved
                && (rec.out != sv.out || rec.err != sv.err || rec.code != sv.code)
            {
                fails.push(format!(
                    "{}: the replay differs from the run that saved the plan",
                    step.name
                ));
            }
        } else {
            println!("    (settled run: {})", rec.plan.join("; "));
        }
    }
    fails
}

/// spec 031 FR109's completeness audit: a recording `lake build` under `strace -f`.
fn audit(ctx: &Ctx) -> Vec<String> {
    let mut fails = Vec::new();
    let plan_path = ctx.s.join(".lake").join("config").join("slean-plan.build");
    let _ = std::fs::remove_file(&plan_path);
    settle();
    let trace = ctx.log.with_file_name("strace.log");
    let _ = std::fs::remove_file(&ctx.log);
    let st = Command::new("strace")
        .args([
            "-f",
            "-qq",
            "-s",
            "0",
            "-e",
            "trace=%file,getdents64,write,writev,execve,clone,clone3,fork,vfork",
            "-o",
        ])
        .arg(&trace)
        .arg(&ctx.slean_lake)
        .arg("build")
        .current_dir(&ctx.s)
        .env("SLEAN_LOG", format!("lake-plan={}", ctx.log.display()))
        .env("LAKE_ARTIFACT_CACHE", "false")
        .env("CI", "1")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status();
    if !st.is_ok_and(|s| s.success()) {
        return vec!["strace: the recording run failed (is strace installed?)".into()];
    }
    let Some(plan) = slean_base::plan_file::read(&plan_path) else {
        let why = std::fs::read_to_string(&ctx.log).unwrap_or_default();
        return vec![format!(
            "strace: the recording run saved no plan: {}",
            why.trim()
        )];
    };
    let cwd = ctx.s.clone();
    let abs = |p: &[u8]| -> PathBuf {
        let p = PathBuf::from(String::from_utf8_lossy(p).into_owned());
        if p.is_absolute() { p } else { cwd.join(p) }
    };
    let mut observed: BTreeSet<PathBuf> = BTreeSet::new();
    for f in &plan.files {
        observed.insert(normal(&abs(plan.path(f))));
    }
    for (p, _) in &plan.lists {
        observed.insert(normal(&abs(p)));
    }
    for (p, _) in &plan.realpaths {
        observed.insert(normal(&abs(p)));
    }
    let text = std::fs::read_to_string(&trace).unwrap_or_default();
    let (paths, written) = traced(&text);
    let cache = std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))
        .map(|c| c.join("slean"));
    // A directory above an observed path is covered by it: replacing the directory changes the
    // identity (device, inode) of what is below, or its absence.
    let mut ancestors: BTreeSet<PathBuf> = BTreeSet::new();
    for p in &observed {
        for a in p.ancestors().skip(1) {
            if !ancestors.insert(a.to_path_buf()) {
                break;
            }
        }
    }
    let key = slean_base::key_path();
    let mut missing: Vec<PathBuf> = paths
        .into_iter()
        .map(|p| normal(&abs(p.as_bytes())))
        .filter(|p| !observed.contains(p) && !ancestors.contains(p))
        .filter(|p| !excepted(p, cache.as_deref(), &plan_path, &ctx.log))
        .filter(|p| key.as_deref() != Some(p.as_path()))
        .collect();
    missing.sort();
    missing.dedup();
    let replayed: usize = plan.output.iter().map(|(_, b)| b.len()).sum();
    println!(
        "  strace audit ({}): {} paths observed, {} read but not observed, {written} bytes printed, {replayed} replayed",
        trace.display(),
        observed.len(),
        missing.len()
    );
    if !missing.is_empty() {
        let shown: Vec<String> = missing
            .iter()
            .take(40)
            .map(|p| format!("    {}", p.display()))
            .collect();
        fails.push(format!(
            "strace: {} paths the lake process read are not in its plan:\n{}",
            missing.len(),
            shown.join("\n")
        ));
    }
    if written != replayed {
        fails.push(format!(
            "strace: the lake process printed {written} bytes, its plan replays {replayed}"
        ));
    }
    fails
}

/// `p` without `.` components and with `..` resolved lexically.
fn normal(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out
}

/// What the audit does not hold a plan to: the kernel's files (cgroup pressure, runtime state),
/// slean's caches, the plan's own files, the `lake-plan` log, the shared libraries the loader maps
/// before `main`, and what a replay consults again itself.
fn excepted(p: &Path, cache: Option<&Path>, plan: &Path, log: &Path) -> bool {
    let s = p.to_string_lossy();
    s.starts_with("/proc/")
        || s.starts_with("/sys/")
        || s.starts_with("/dev/")
        || s.starts_with("/cgroup2/")
        || s.starts_with("/run/")
        || p == log
        // The ahead-of-time update's state, which a replay consults again as it starts the
        // update (spec 015 FR37), and a store-only release's core, which every process consults
        // before Lake starts (spec 035 FR8), a replay's included.
        || s.ends_with("/.lake/build/slean")
        || s.contains("/.lake/build/slean/")
        || s.ends_with("/lib/lean/slean-core.slean")
        || s.contains("ld.so")
        || s.ends_with(".so")
        || s.contains(".so.")
        || cache.is_some_and(|c| p.starts_with(c))
        || Some(p) == plan.parent()
        || Some(p) == plan.parent().and_then(Path::parent)
        || p.parent() == plan.parent()
            && p.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with("slean-plan"))
}

/// The paths the `lake` process itself (its threads, not the processes it started nor their
/// threads) named in file system calls, and the bytes it wrote to its standard output and error,
/// from `strace -f` output.
fn traced(text: &str) -> (Vec<String>, usize) {
    use std::collections::{BTreeMap, BTreeSet};
    // Who created whom (`clone`, `clone3`, `fork`, `vfork`: their result, on the call's line or
    // on its `resumed` line), and who ran another program; the first process is lake itself.
    let mut first: Option<&str> = None;
    let mut parent: BTreeMap<String, &str> = BTreeMap::new();
    let mut execed: BTreeSet<&str> = BTreeSet::new();
    for l in text.lines() {
        let Some((pid, rest)) = l.split_once(' ') else {
            continue;
        };
        let rest = rest.trim_start();
        if first.is_none() {
            first = Some(pid);
        }
        if rest.starts_with("execve(") && Some(pid) != first {
            execed.insert(pid);
        }
        let creates = ["clone(", "clone3(", "fork(", "vfork("]
            .iter()
            .any(|c| rest.starts_with(c))
            || [
                "<... clone resumed>",
                "<... clone3 resumed>",
                "<... fork resumed>",
                "<... vfork resumed>",
            ]
            .iter()
            .any(|c| rest.starts_with(c));
        if creates
            && !rest.ends_with("<unfinished ...>")
            && let Some(ret) = rest.rsplit("= ").next()
            && let Ok(child) = ret.trim().parse::<u64>()
        {
            parent.insert(child.to_string(), pid);
        }
    }
    let is_child = |pid: &str| -> bool {
        let mut at = pid.to_string();
        for _ in 0..1000 {
            if Some(at.as_str()) == first {
                return false;
            }
            if execed.contains(at.as_str()) {
                return true;
            }
            match parent.get(&at) {
                Some(p) => at = p.to_string(),
                None => return false,
            }
        }
        false
    };
    let mut children: BTreeSet<&str> = BTreeSet::new();
    let mut ours: BTreeSet<&str> = BTreeSet::new();
    let mut paths = Vec::new();
    let mut written = 0usize;
    let mut pending_write: BTreeSet<&str> = BTreeSet::new();
    // What the process reads after its last write to its standard output or error cannot change
    // what it printed (the ahead-of-time update deciding whether to start, which a replay decides
    // again; the plan's own git observations): only the paths named before are held to the plan.
    let mut named_before: usize = 0;
    let ret_of = |rest: &str| -> Option<usize> {
        rest.rsplit("= ")
            .next()
            .and_then(|r| r.trim().parse::<usize>().ok())
    };
    for l in text.lines() {
        let Some((pid, rest)) = l.split_once(' ') else {
            continue;
        };
        if children.contains(pid) {
            continue;
        }
        if !ours.contains(pid) {
            if is_child(pid) {
                children.insert(pid);
                continue;
            }
            ours.insert(pid);
        }
        let rest = rest.trim_start();
        let to_std = |r: &str| {
            r.starts_with("write(1,")
                || r.starts_with("write(2,")
                || r.starts_with("writev(1,")
                || r.starts_with("writev(2,")
        };
        if to_std(rest) {
            if rest.ends_with("<unfinished ...>") {
                pending_write.insert(pid);
            } else if let Some(n) = ret_of(rest) {
                written += n;
            }
            named_before = paths.len();
            continue;
        }
        if (rest.starts_with("<... write resumed>") || rest.starts_with("<... writev resumed>"))
            && pending_write.remove(pid)
        {
            if let Some(n) = ret_of(rest) {
                written += n;
            }
            continue;
        }
        if rest.starts_with("execve(") || rest.starts_with("write") || rest.starts_with("<...") {
            continue;
        }
        // The first quoted argument is the path (an empty one: a descriptor's own stat).
        if let Some(i) = rest.find('"')
            && let Some(j) = rest[i + 1..].find('"')
        {
            let p = &rest[i + 1..i + 1 + j];
            // A path relative to a directory descriptor other than the working directory
            // cannot be resolved here.
            let relative_to_fd =
                !p.starts_with('/') && rest[..i].contains(", ") && !rest[..i].contains("AT_FDCWD");
            if !p.is_empty() && !relative_to_fd {
                paths.push(p.to_string());
            }
        }
    }
    if written > 0 {
        paths.truncate(named_before);
    }
    (paths, written)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR112, root keys: what a reusing run answered of its root modules is read from its
    /// log line.
    #[test]
    fn a_reusing_runs_root_keys_are_read_from_its_log() {
        let run = |line: &str| Run {
            code: 0,
            out: Vec::new(),
            err: Vec::new(),
            plan: vec![line.to_string()],
        };
        let r = run(
            "reusing jobs (1 changed sources, 0 boundary jobs, 0 registered jobs, 20 root module keys of 5 root modules, 3 to run; 0 ms)",
        );
        assert_eq!(r.root_keys(), Some((20, 5, 3)));
        assert_eq!(run("taken (read 0 ms, checked 0 ms)").root_keys(), None);
    }

    /// spec 031 FR109: job numbers and build times are left out of the comparison with stock,
    /// and lines are compared in any order.
    #[test]
    fn outputs_compare_without_job_numbers_and_times() {
        let a = b"\xe2\x9c\x94 [18252/18254] Built Bench (3.2s)\nBuild completed successfully (18254 jobs).\n";
        let b = b"Build completed successfully (18254 jobs).\n\xe2\x9c\x94 [18250/18254] Built Bench (850ms)\n";
        let ws = Path::new("/tmp/ws");
        assert_eq!(normalized(a, ws), normalized(b, ws));
        assert_ne!(normalized(a, ws), normalized(b"Build failed\n", ws));
        assert_eq!(
            normalized(b"warning: /tmp/ws/x has local changes\n", ws),
            normalized(
                b"warning: /tmp/other/x has local changes\n",
                Path::new("/tmp/other")
            )
        );
    }

    /// spec 031 FR109: the audit reads the lake process's own paths and printed bytes from strace
    /// output, leaving out the processes it started.
    #[test]
    fn the_audit_reads_the_lake_process_alone() {
        let t = "100 execve(\"/tc/bin/lake\", [\"lake\", \"build\"], 0x1 /* 3 vars */) = 0\n\
                 100 openat(AT_FDCWD, \"/ws/A.lean\", O_RDONLY|O_CLOEXEC) = 3\n\
                 101 statx(AT_FDCWD, \".lake/build/A.olean\", AT_STATX_SYNC_AS_STAT, STATX_ALL, {...}) = 0\n\
                 102 execve(\"/usr/bin/git\", [\"git\", \"diff\"], 0x1 /* 3 vars */) = 0\n\
                 102 openat(AT_FDCWD, \"/ws/.git/index\", O_RDONLY) = 3\n\
                 100 write(1, \"\"..., 12) = 12\n\
                 101 statx(5, \"\", AT_EMPTY_PATH, STATX_ALL, {...}) = 0\n\
                 102 clone3({flags=CLONE_VM|CLONE_THREAD}, 88) = 103\n\
                 103 newfstatat(AT_FDCWD, \"Mathlib.lean\", {...}, AT_SYMLINK_NOFOLLOW) = 0\n\
                 101 write(2, \"\"..., 5 <unfinished ...>\n\
                 100 openat(AT_FDCWD, \"/ws/B.lean\", O_RDONLY) = 4\n\
                 101 <... write resumed>) = 5\n";
        let (paths, written) = traced(t);
        // `/ws/B.lean` was opened after the last write to standard output or error.
        assert_eq!(paths, ["/ws/A.lean", ".lake/build/A.olean"]);
        assert_eq!(written, 17);
    }
}
