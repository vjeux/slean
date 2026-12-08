//! Items of a corpus and how each is checked against the reference Lean.
//!
//! Three kinds of items:
//! - [`KernelTask`]: an export and its expected verdict; slean runs `slean check`, and the
//!   reference kernel (`leanchecker --from-export`) can run too.
//! - [`ScriptTask`]: a test of Lean's own test suite, run by Lean's own scripts with `lean`
//!   on `PATH` being either the reference or slean (`slean` invoked as `lean`).
//! - [`DeclsTask`]: modules whose declarations slean exports (`slean export`) from `.olean`
//!   files, compared declaration by declaration with the reference export.

use crate::cache::Cache;
use crate::export::{self, Export};
use crate::hash::{self, H, KeyBuilder};
use crate::process::{self, Exit, Spec, Usage};
use crate::slean::{self, Slean};
use crate::toolchain::{self, Reference};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Mode {
    /// Kernel verdicts on exports (`slean check`).
    Kernel,
    /// Lean's own tests: messages and exit codes (`slean lean`).
    Elab,
    /// Declarations read from `.olean` files (`slean export`).
    Decls,
}

impl Mode {
    pub fn name(self) -> &'static str {
        match self {
            Mode::Kernel => "kernel",
            Mode::Elab => "elab",
            Mode::Decls => "decls",
        }
    }

    pub fn parse(s: &str) -> Result<Mode, String> {
        Ok(match s {
            "kernel" => Mode::Kernel,
            "elab" => Mode::Elab,
            "decls" => Mode::Decls,
            _ => return Err(format!("unknown mode {s:?} (kernel, elab, decls)")),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Outcome {
    Accept,
    Reject,
    /// Either verdict is acceptable (the arena's unsettled corner cases).
    Either,
}

#[derive(Clone, Debug)]
pub struct KernelTask {
    pub export: PathBuf,
    pub expected: Outcome,
    pub timeout: Duration,
}

#[derive(Clone, Debug)]
pub enum ScriptKind {
    /// A file of a test pile: `bash <with_env> <pile>/run_test.sh <file>` in the pile.
    Pile { pile: PathBuf, file: String },
    /// A test directory: `bash <with_env> <dir>/run_test.sh` in the directory.
    Dir { dir: PathBuf },
    /// A Lake test: `LAKE=lake ./test.sh` in the directory, with the test variables exported.
    Lake { dir: PathBuf },
}

#[derive(Clone, Debug)]
pub struct ScriptTask {
    pub kind: ScriptKind,
    /// Files (relative to the tree) whose contents key the cached results.
    pub inputs: Vec<PathBuf>,
    /// The output the script captured (relative to the tree), compared between the sides.
    pub produced: Option<PathBuf>,
    pub timeout: Duration,
}

#[derive(Clone, Debug)]
pub struct DeclsTask {
    /// The reference export of the same modules and constants (`leanexport`).
    pub reference: PathBuf,
    pub modules: Vec<String>,
    /// Constants to export (`-- <constants>`); all of the modules' if empty.
    pub constants: Vec<String>,
    pub lean_path: Vec<PathBuf>,
    pub timeout: Duration,
}

#[derive(Clone, Debug)]
pub enum Task {
    Kernel(KernelTask),
    Script(ScriptTask),
    Decls(DeclsTask),
    Cmd(CmdTask),
}

/// A tool of the side's toolchain: the reference's, or that of the toolchain directory whose
/// `lean` is slean.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tool {
    Lean,
    Lake,
}

#[derive(Clone, Debug)]
pub enum Program {
    Tool(Tool),
    /// An executable built by an earlier step, relative to the directory the task runs in.
    Exe(PathBuf),
}

#[derive(Clone, Debug)]
pub struct Step {
    pub program: Program,
    pub args: Vec<String>,
}

/// How the output of a [`CmdTask`] is compared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputMode {
    /// Byte for byte (up to a carriage return at the end of a line).
    Exact,
    /// Lake's output: build times removed and lines sorted (jobs finish in any order).
    Lake,
}

/// One command run on both sides, its exit code and output compared (lean-bench's
/// programs: `lean <file>`, `lake build`, a compiled executable).
#[derive(Clone, Debug)]
pub struct CmdTask {
    /// Directory the commands run in.
    pub dir: PathBuf,
    /// Run in a fresh copy of `dir` for each side (for commands that write to it).
    pub copy: bool,
    /// `LEAN_PATH`, unset if empty.
    pub lean_path: Vec<PathBuf>,
    /// Steps that must succeed before the compared one (not compared).
    pub setup: Vec<Step>,
    pub step: Step,
    /// Strings the reference's output must contain for the reference to count as correct.
    pub expect: Vec<String>,
    pub output: OutputMode,
    /// Files whose contents key the cached results.
    pub inputs: Vec<PathBuf>,
    pub timeout: Duration,
}

#[derive(Clone, Debug)]
pub struct Item {
    pub id: String,
    pub task: Task,
    /// Expected cost in seconds, for scheduling.
    pub cost: f64,
    /// Must not run in parallel with other items.
    pub serial: bool,
}

impl Item {
    pub fn mode(&self) -> Mode {
        match self.task {
            Task::Kernel(_) => Mode::Kernel,
            Task::Script(_) | Task::Cmd(_) => Mode::Elab,
            Task::Decls(_) => Mode::Decls,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Status {
    Pass,
    Fail,
    Declined,
    Timeout,
    Error,
    /// slean was not run (`--reference-only`).
    NotRun,
}

impl Status {
    pub fn name(self) -> &'static str {
        match self {
            Status::Pass => "pass",
            Status::Fail => "fail",
            Status::Declined => "declined",
            Status::Timeout => "timeout",
            Status::Error => "error",
            Status::NotRun => "not run",
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ItemResult {
    pub id: String,
    pub mode: Mode,
    pub status: Status,
    /// Why the item did not pass: a diff, a wrong verdict, an error.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub detail: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decline_reason: Option<String>,
    /// Whether the reference meets the item's own expectation (its expected output or
    /// verdict); `None` when the reference was not run.
    pub reference_ok: Option<bool>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub reference_detail: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reference_usage: Option<Usage>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slean_usage: Option<Usage>,
}

/// What every check needs.
pub struct Ctx {
    pub work: PathBuf,
    pub jobs: usize,
    pub reference: Reference,
    /// `None` with `--reference-only`.
    pub slean: Option<Slean>,
    pub cache: Cache,
    /// Also run the reference kernel on kernel items.
    pub reference_kernel: bool,
    /// Identity of the reference toolchain, part of every key of a reference result.
    pub reference_id: H,
    /// Directory of this invocation's logs.
    pub logs: PathBuf,
    file_hashes: Mutex<HashMap<PathBuf, (u64, i128, H)>>,
    slean_tc: std::sync::OnceLock<Result<PathBuf, String>>,
}

impl Ctx {
    pub fn new(
        work: PathBuf,
        jobs: usize,
        reference: Reference,
        slean: Option<Slean>,
        rerun: bool,
        reference_kernel: bool,
    ) -> Result<Ctx, String> {
        let logs = work.join("logs");
        std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
        let mut k = KeyBuilder::new("reference");
        k.str(&reference.githash);
        let lib = reference
            .dir
            .join("lib")
            .join("lean")
            .join("libleanshared.so");
        k.file(&lib)?;
        k.file(&reference.bin("lean"))?;
        let reference_id = k.finish();
        let ctx = Ctx {
            cache: Cache::new(work.join("cache"), rerun),
            work,
            jobs,
            reference,
            slean,
            reference_kernel,
            reference_id,
            logs,
            file_hashes: Mutex::new(HashMap::new()),
            slean_tc: std::sync::OnceLock::new(),
        };
        ctx.load_file_hashes();
        Ok(ctx)
    }

    fn file_hash_store(&self) -> PathBuf {
        self.work.join("cache").join("file-hashes.json")
    }

    fn load_file_hashes(&self) {
        if let Ok(text) = std::fs::read(self.file_hash_store())
            && let Ok(v) = serde_json::from_slice::<Vec<(PathBuf, u64, i128, String)>>(&text)
        {
            let mut m = self.file_hashes.lock().unwrap();
            for (p, size, mtime, h) in v {
                if let Ok(h) = u128::from_str_radix(&h, 16) {
                    m.insert(p, (size, mtime, H(h)));
                }
            }
        }
    }

    /// Saves the file hashes computed so far, so that the next run does not hash unchanged
    /// large files (exports) again.
    pub fn save_file_hashes(&self) -> Result<(), String> {
        let m = self.file_hashes.lock().unwrap();
        let v: Vec<(&PathBuf, u64, i128, String)> = m
            .iter()
            .map(|(p, (s, t, h))| (p, *s, *t, h.hex()))
            .collect();
        crate::cache::write_atomic(
            &self.file_hash_store(),
            &serde_json::to_vec(&v).map_err(|e| e.to_string())?,
        )
    }

    /// Hash of a file's contents, remembered by (path, size, modification time).
    pub fn file_hash(&self, path: &Path) -> Result<H, String> {
        let md = std::fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mtime = md
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map(|d| d.as_nanos() as i128)
            .unwrap_or(-1);
        let size = md.len();
        if let Some((s, t, h)) = self.file_hashes.lock().unwrap().get(path)
            && *s == size
            && *t == mtime
        {
            return Ok(*h);
        }
        let h = hash::file(path)?;
        self.file_hashes
            .lock()
            .unwrap()
            .insert(path.to_path_buf(), (size, mtime, h));
        Ok(h)
    }

    /// A fresh log file path for one run.
    pub fn log(&self, what: &str, id: &str) -> PathBuf {
        let safe: String = id
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '.' || c == '-' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        self.logs.join(what).join(format!("{safe}.log"))
    }

    /// The toolchain directory whose `lean` is slean (made once per run).
    pub fn slean_toolchain(&self) -> Result<PathBuf, String> {
        let sl = self.slean.as_ref().ok_or("slean is not run")?;
        self.slean_tc
            .get_or_init(|| slean_toolchain(self, sl))
            .clone()
    }
}

// ---------------------------------------------------------------------------------------------
// Kernel items
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
struct KernelRun {
    exit: Exit,
    usage: Usage,
    output: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Accepted,
    Rejected,
    Declined,
    Timeout,
    Error,
}

fn verdict(exit: Exit) -> Verdict {
    match exit {
        Exit::Code(0) => Verdict::Accepted,
        Exit::Code(1) => Verdict::Rejected,
        Exit::Code(2) => Verdict::Declined,
        Exit::Timeout => Verdict::Timeout,
        _ => Verdict::Error,
    }
}

fn read_tail(path: &Path, max: usize) -> String {
    let bytes = std::fs::read(path).unwrap_or_default();
    let start = bytes.len().saturating_sub(max);
    String::from_utf8_lossy(&bytes[start..]).to_string()
}

fn run_kernel_cmd(
    ctx: &Ctx,
    ns: &str,
    key: &str,
    spec: Spec,
    log: PathBuf,
) -> Result<KernelRun, String> {
    if let Some(r) = ctx.cache.get::<KernelRun>(ns, key) {
        return Ok(r);
    }
    std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
    let o = process::run(&spec, &log)?;
    let r = KernelRun {
        exit: o.exit,
        usage: o.usage,
        output: read_tail(&log, 4000),
    };
    // A timeout depends on the machine's load; it is not cached.
    if r.exit != Exit::Timeout {
        ctx.cache.put(ns, key, &r)?;
    }
    Ok(r)
}

fn matches(expected: Outcome, v: Verdict) -> Option<bool> {
    match (expected, v) {
        (_, Verdict::Declined | Verdict::Timeout | Verdict::Error) => None,
        (Outcome::Either, _) => Some(true),
        (Outcome::Accept, Verdict::Accepted) | (Outcome::Reject, Verdict::Rejected) => Some(true),
        _ => Some(false),
    }
}

fn check_kernel(ctx: &Ctx, item: &Item, t: &KernelTask) -> Result<ItemResult, String> {
    let export_hash = ctx.file_hash(&t.export)?;
    let mut res = ItemResult {
        id: item.id.clone(),
        mode: Mode::Kernel,
        status: Status::NotRun,
        detail: String::new(),
        decline_reason: None,
        reference_ok: None,
        reference_detail: String::new(),
        reference_usage: None,
        slean_usage: None,
    };
    if ctx.reference_kernel {
        let key = KeyBuilder::new("leanchecker")
            .hash(ctx.reference_id)
            .hash(export_hash)
            .u64(t.timeout.as_secs())
            .finish()
            .hex();
        let spec = ctx
            .reference
            .spec("leanchecker", &ctx.work)
            .arg("--from-export")
            .arg(&t.export)
            .timeout(t.timeout);
        let r = run_kernel_cmd(
            ctx,
            "reference-kernel",
            &key,
            spec,
            ctx.log("reference-kernel", &item.id),
        )?;
        let v = verdict(r.exit);
        res.reference_usage = Some(r.usage);
        match matches(t.expected, v) {
            Some(true) => res.reference_ok = Some(true),
            None if t.expected == Outcome::Either => {
                // No verdict where the arena accepts either: the official kernel is known not
                // to terminate on some of these corner cases (their descriptions say which).
                res.reference_detail = format!(
                    "the reference kernel gives no verdict ({}); either verdict is accepted here",
                    r.exit
                );
            }
            _ => {
                res.reference_ok = Some(false);
                res.reference_detail = format!(
                    "the reference kernel says {v:?} ({}), expected {:?}: {}",
                    r.exit,
                    t.expected,
                    slean::truncate(r.output.trim(), 300)
                );
            }
        }
    }
    let Some(sl) = &ctx.slean else {
        return Ok(res);
    };
    let key = KeyBuilder::new("slean-check")
        .hash(sl.id)
        .hash(export_hash)
        .u64(t.timeout.as_secs())
        .finish()
        .hex();
    let spec = toolchain::clean_env(Spec::new(&sl.bin, &ctx.work))
        .arg("check")
        .arg(&t.export)
        .timeout(t.timeout);
    let r = run_kernel_cmd(
        ctx,
        "slean-kernel",
        &key,
        spec,
        ctx.log("slean-kernel", &item.id),
    )?;
    res.slean_usage = Some(r.usage);
    let v = verdict(r.exit);
    res.status = match v {
        Verdict::Declined => {
            res.decline_reason = slean::decline_reason(r.exit.code(), &r.output, false);
            Status::Declined
        }
        Verdict::Timeout => Status::Timeout,
        Verdict::Error => {
            res.detail = format!("{}: {}", r.exit, slean::truncate(r.output.trim(), 600));
            Status::Error
        }
        _ => match matches(t.expected, v) {
            Some(true) => Status::Pass,
            _ => {
                res.detail = match v {
                    Verdict::Accepted => format!(
                        "accepted an export that must be rejected (a soundness bug): {}",
                        slean::truncate(r.output.trim(), 600)
                    ),
                    _ => format!(
                        "rejected an export that must be accepted: {}",
                        slean::truncate(r.output.trim(), 600)
                    ),
                };
                Status::Fail
            }
        },
    };
    Ok(res)
}

// ---------------------------------------------------------------------------------------------
// Script items (Lean's test suite)
// ---------------------------------------------------------------------------------------------

/// One side's copy of a corpus tree, with the variables its scripts expect.
pub struct ScriptSide {
    /// Copy of the tree the scripts run in (and may write to).
    pub tree: PathBuf,
    /// The `bin` directory placed first on `PATH`: the reference toolchain's, or that of a
    /// toolchain directory whose `lean` is slean (see [`slean_toolchain`]).
    pub bin: PathBuf,
    /// Identity of the side (reference toolchain, or slean binary and reference toolchain).
    pub id: H,
    pub is_slean: bool,
    /// Variables set for every script (Lean's `TEST_VARS`).
    pub vars: Vec<(String, String)>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
struct ScriptRun {
    exit: Exit,
    usage: Usage,
    /// The output of the program under test, as captured by the script (normalized by it).
    produced: Option<String>,
    /// The end of the script's own log (its `set -x` trace and diff).
    log: String,
    /// slean ran during the test (always true on the reference side).
    exercised: bool,
}

/// A toolchain directory for slean's side of Lean's test suite: the reference toolchain
/// with `bin/lean` replaced by the slean binary (which accepts `lean`'s command line), so
/// that scripts and Lake run slean wherever they run `lean`. `lake`, `leanc` and
/// `leanmake` are copied rather than linked, because they find `lean` next to their own
/// path.
pub fn slean_toolchain(ctx: &Ctx, sl: &Slean) -> Result<PathBuf, String> {
    let dir = ctx.work.join("slean-toolchain").join(sl.id.hex());
    if dir.join(".ready").is_file() {
        return Ok(dir);
    }
    crate::fetch::remove_tree(&dir)?;
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).map_err(|e| format!("{}: {e}", bin.display()))?;
    let ref_dir = &ctx.reference.dir;
    for e in std::fs::read_dir(ref_dir).map_err(|e| e.to_string())? {
        let e = e.map_err(|e| e.to_string())?;
        if e.file_name() != "bin" {
            std::os::unix::fs::symlink(e.path(), dir.join(e.file_name()))
                .map_err(|e| e.to_string())?;
        }
    }
    for e in std::fs::read_dir(ref_dir.join("bin")).map_err(|e| e.to_string())? {
        let e = e.map_err(|e| e.to_string())?;
        let name = e.file_name();
        let to = bin.join(&name);
        if name == "lean" {
            // A hard link (or a copy), not a symbolic link: Lean finds its sysroot from the
            // resolved path of its executable, which must be this directory's `bin/lean`.
            if std::fs::hard_link(&sl.bin, &to).is_err() {
                std::fs::copy(&sl.bin, &to).map_err(|e| format!("{}: {e}", to.display()))?;
            }
        } else if name == "lake" || name == "leanc" || name == "leanmake" {
            std::fs::copy(e.path(), &to).map_err(|e| format!("{}: {e}", to.display()))?;
        } else {
            std::os::unix::fs::symlink(e.path(), &to).map_err(|e| e.to_string())?;
        }
    }
    std::fs::write(dir.join(".ready"), "").map_err(|e| e.to_string())?;
    Ok(dir)
}

fn script_key(
    ctx: &Ctx,
    side: &ScriptSide,
    t: &ScriptTask,
    src_tree: &Path,
) -> Result<String, String> {
    let mut k = KeyBuilder::new("script");
    // Bump when the way scripts run changes (tree layout, variables).
    k.u64(3);
    k.hash(side.id);
    match &t.kind {
        ScriptKind::Pile { pile, file } => k.str("pile").str(&pile.to_string_lossy()).str(file),
        ScriptKind::Dir { dir } => k.str("dir").str(&dir.to_string_lossy()),
        ScriptKind::Lake { dir } => k.str("lake").str(&dir.to_string_lossy()),
    };
    for i in &t.inputs {
        k.str(&i.to_string_lossy());
        let p = src_tree.join(i);
        if p.exists() {
            k.hash(ctx.file_hash(&p)?);
        } else {
            k.str("missing");
        }
    }
    Ok(k.finish().hex())
}

fn run_script(
    ctx: &Ctx,
    side: &ScriptSide,
    item: &Item,
    t: &ScriptTask,
    src_tree: &Path,
) -> Result<ScriptRun, String> {
    let ns = if side.is_slean {
        "slean-script"
    } else {
        "reference-script"
    };
    let key = script_key(ctx, side, t, src_tree)?;
    if let Some(r) = ctx.cache.get::<ScriptRun>(ns, &key) {
        return Ok(r);
    }
    let with_env = side.tree.join("tests").join("with_oracle_env.sh");
    // The side's toolchain first, then elan (some tests need it), then the oracle's PATH.
    let mut path = std::ffi::OsString::from(&side.bin);
    let elan_bin = toolchain::elan_home().join("bin");
    if elan_bin.is_dir() {
        path.push(":");
        path.push(&elan_bin);
    }
    if let Some(p) = std::env::var_os("PATH") {
        path.push(":");
        path.push(p);
    }
    let spec = match &t.kind {
        ScriptKind::Pile { pile, file } => {
            let cwd = side.tree.join(pile);
            Spec::new("bash", &cwd)
                .arg(&with_env)
                .arg(cwd.join("run_test.sh"))
                .arg(file)
        }
        ScriptKind::Dir { dir } => {
            let cwd = side.tree.join(dir);
            Spec::new("bash", &cwd)
                .arg(&with_env)
                .arg(cwd.join("run_test.sh"))
        }
        // CMake runs `bash -c "set -eu; export ${TEST_VARS}; LAKE=lake ./test.sh"` in the
        // test's directory (bash runs a `test.sh` without a `#!` line itself); the variables
        // come from the environment here.
        ScriptKind::Lake { dir } => {
            let cwd = side.tree.join(dir);
            Spec::new("bash", &cwd).arg(cwd.join("test.sh"))
        }
    };
    let mut spec = toolchain::clean_env(spec)
        .timeout(t.timeout)
        .env("PATH", path);
    if matches!(t.kind, ScriptKind::Lake { .. }) {
        spec = spec.env("LAKE", "lake");
    }
    for (k, v) in &side.vars {
        spec = spec.env(k, v);
    }
    let trace = ctx
        .work
        .join("tmp")
        .join("trace")
        .join(format!("{key}.txt"));
    if side.is_slean {
        std::fs::create_dir_all(trace.parent().unwrap()).map_err(|e| e.to_string())?;
        let _ = std::fs::remove_file(&trace);
        spec = spec.env("SLEAN_TRACE", &trace);
    }
    let log = ctx.log(ns, &item.id);
    std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
    let o = process::run(&spec, &log)?;
    let produced = t
        .produced
        .as_ref()
        .and_then(|p| std::fs::read(side.tree.join(p)).ok())
        .map(|b| String::from_utf8_lossy(&b).to_string());
    let exercised = !side.is_slean || std::fs::metadata(&trace).is_ok_and(|m| m.len() > 0);
    let _ = std::fs::remove_file(&trace);
    let r = ScriptRun {
        exit: o.exit,
        usage: o.usage,
        produced,
        log: read_tail(&log, 6000),
        exercised,
    };
    if r.exit != Exit::Timeout {
        ctx.cache.put(ns, &key, &r)?;
    }
    Ok(r)
}

fn check_script(
    ctx: &Ctx,
    item: &Item,
    t: &ScriptTask,
    src_tree: &Path,
    reference: &ScriptSide,
    slean_side: Option<&ScriptSide>,
) -> Result<ItemResult, String> {
    let r = run_script(ctx, reference, item, t, src_tree)?;
    let mut res = ItemResult {
        id: item.id.clone(),
        mode: Mode::Elab,
        status: Status::NotRun,
        detail: String::new(),
        decline_reason: None,
        reference_ok: Some(r.exit == Exit::Code(0)),
        reference_detail: String::new(),
        reference_usage: Some(r.usage),
        slean_usage: None,
    };
    if r.exit != Exit::Code(0) {
        res.reference_detail = format!(
            "the reference fails Lean's own test ({}): {}",
            r.exit,
            slean::truncate(r.log.trim(), 1500)
        );
    }
    let Some(side) = slean_side else {
        return Ok(res);
    };
    let s = run_script(ctx, side, item, t, src_tree)?;
    res.slean_usage = Some(s.usage);
    let text = format!("{}\n{}", s.produced.as_deref().unwrap_or(""), s.log);
    let declined = text.lines().find_map(|l| {
        l.trim()
            .strip_prefix("slean: unsupported:")
            .map(|r| r.trim().to_string())
    });
    res.status = if s.exit == Exit::Timeout {
        Status::Timeout
    } else if let Some(reason) = declined {
        res.decline_reason = Some(reason);
        Status::Declined
    } else if !s.exercised {
        // The test passed or failed without slean: Lake or a script ran another tool.
        res.decline_reason = Some("slean was not run by this test".into());
        Status::Declined
    } else if r.exit != Exit::Code(0) {
        // The reference fails this test here (it depends on the environment, like network
        // access): slean passes when it behaves exactly like the reference.
        if s.exit == r.exit && s.produced == r.produced {
            Status::Pass
        } else {
            res.detail = match (&r.produced, &s.produced) {
                (Some(a), Some(b)) if a != b => format!(
                    "the reference fails this test here, and slean's output differs from the reference's (- reference, + slean):\n{}",
                    crate::normalize::line_diff(a, b, 60)
                ),
                _ => format!(
                    "the reference fails this test here ({}), slean differently ({}): {}",
                    r.exit,
                    s.exit,
                    slean::truncate(s.log.trim(), 1500)
                ),
            };
            Status::Fail
        }
    } else if s.exit == Exit::Code(0) {
        Status::Pass
    } else {
        res.detail = match (&r.produced, &s.produced) {
            (Some(a), Some(b)) if a != b => format!(
                "output differs from the reference's (- reference, + slean):\n{}",
                crate::normalize::line_diff(a, b, 60)
            ),
            _ => format!(
                "the test fails ({}): {}",
                s.exit,
                slean::truncate(s.log.trim(), 1500)
            ),
        };
        Status::Fail
    };
    Ok(res)
}

// ---------------------------------------------------------------------------------------------
// Declaration items
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
struct DeclsRun {
    status: Status,
    detail: String,
    decline_reason: Option<String>,
    usage: Usage,
}

fn check_decls(ctx: &Ctx, item: &Item, t: &DeclsTask) -> Result<ItemResult, String> {
    let mut res = ItemResult {
        id: item.id.clone(),
        mode: Mode::Decls,
        status: Status::NotRun,
        detail: String::new(),
        decline_reason: None,
        reference_ok: Some(true),
        reference_detail: String::new(),
        reference_usage: None,
        slean_usage: None,
    };
    let Some(sl) = &ctx.slean else {
        return Ok(res);
    };
    let ref_hash = ctx.file_hash(&t.reference)?;
    let mut k = KeyBuilder::new("slean-export");
    k.hash(sl.id).hash(ref_hash);
    for m in &t.modules {
        k.str(m);
    }
    k.str("--");
    for c in &t.constants {
        k.str(c);
    }
    for p in &t.lean_path {
        k.str(&p.to_string_lossy());
    }
    let key = k.finish().hex();
    if let Some(r) = ctx.cache.get::<DeclsRun>("slean-decls", &key) {
        res.status = r.status;
        res.detail = r.detail;
        res.decline_reason = r.decline_reason;
        res.slean_usage = Some(r.usage);
        return Ok(res);
    }
    let out = ctx.work.join("tmp").join(format!("{key}.ndjson"));
    std::fs::create_dir_all(out.parent().unwrap()).map_err(|e| e.to_string())?;
    let lean_path = std::env::join_paths(&t.lean_path).map_err(|e| e.to_string())?;
    let mut spec = toolchain::clean_env(Spec::new(&sl.bin, &ctx.work))
        .arg("export")
        .args(&t.modules)
        .env("LEAN_PATH", lean_path)
        .timeout(t.timeout);
    if !t.constants.is_empty() {
        spec = spec.arg("--").args(&t.constants);
    }
    // stdout is the export; stderr goes to a log.
    let log = ctx.log("slean-decls", &item.id);
    std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
    let o = run_split(&spec, &out, &log)?;
    let log_text = read_tail(&log, 4000);
    let run = if o.exit == Exit::Timeout {
        DeclsRun {
            status: Status::Timeout,
            detail: String::new(),
            decline_reason: None,
            usage: o.usage,
        }
    } else if let Some(reason) = slean::decline_reason(o.exit.code(), &log_text, true) {
        DeclsRun {
            status: Status::Declined,
            detail: String::new(),
            decline_reason: Some(reason),
            usage: o.usage,
        }
    } else if o.exit != Exit::Code(0) {
        DeclsRun {
            status: Status::Error,
            detail: format!(
                "slean export: {}: {}",
                o.exit,
                slean::truncate(log_text.trim(), 600)
            ),
            decline_reason: None,
            usage: o.usage,
        }
    } else {
        let reference = Export::read(&t.reference)?;
        match Export::read(&out) {
            Err(e) => DeclsRun {
                status: Status::Fail,
                detail: format!("slean's export does not parse: {e}"),
                decline_reason: None,
                usage: o.usage,
            },
            Ok(mine) => {
                let c = export::compare(&reference, &mine, 20);
                if c.identical() {
                    DeclsRun {
                        status: Status::Pass,
                        detail: String::new(),
                        decline_reason: None,
                        usage: o.usage,
                    }
                } else {
                    DeclsRun {
                        status: Status::Fail,
                        detail: describe_comparison(&c),
                        decline_reason: None,
                        usage: o.usage,
                    }
                }
            }
        }
    };
    let _ = std::fs::remove_file(&out);
    if run.status != Status::Timeout {
        ctx.cache.put("slean-decls", &key, &run)?;
    }
    res.status = run.status;
    res.detail = run.detail;
    res.decline_reason = run.decline_reason;
    res.slean_usage = Some(run.usage);
    Ok(res)
}

/// Runs `spec` with stdout to `out` and stderr to `log`.
fn run_split(spec: &Spec, out: &Path, log: &Path) -> Result<process::Outcome, String> {
    // process::run writes both streams to one file; for an export the streams must be
    // separate, so stderr goes through a second file descriptor.
    process::run_split(spec, out, log)
}

/// A summary of an export comparison: counts, then the first differences.
pub fn describe_comparison(c: &export::Comparison) -> String {
    let mut s = format!(
        "{} identical, {} different, {} only in the reference, {} only in slean's",
        c.same,
        c.different.len(),
        c.only_left.len(),
        c.only_right.len()
    );
    for (name, why) in c.different.iter().take(20) {
        if !why.is_empty() {
            s.push_str(&format!("\n  {name}: {why}"));
        }
    }
    let list = |v: &Vec<String>| {
        let mut x: Vec<&str> = v.iter().take(10).map(|s| s.as_str()).collect();
        if v.len() > 10 {
            x.push("…");
        }
        x.join(", ")
    };
    if !c.only_left.is_empty() {
        s.push_str(&format!(
            "\n  only in the reference: {}",
            list(&c.only_left)
        ));
    }
    if !c.only_right.is_empty() {
        s.push_str(&format!("\n  only in slean's: {}", list(&c.only_right)));
    }
    s
}

// ---------------------------------------------------------------------------------------------
// Command items (lean-bench's programs)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
struct CmdRun {
    /// A setup step that failed, and why.
    setup_error: Option<String>,
    exit: Exit,
    usage: Usage,
    output: String,
    /// slean ran (always true on the reference side).
    exercised: bool,
}

/// Lake's output with build times removed and its lines sorted: jobs finish in any order.
pub fn normalize_lake(text: &str) -> String {
    let mut lines: Vec<String> = text.lines().map(strip_lake_time).collect();
    lines.sort();
    lines.join("\n")
}

/// `✔ [3/5] Built X (1.1s)` → `✔ [3/5] Built X`.
fn strip_lake_time(line: &str) -> String {
    let t = line.trim_end();
    if let Some(open) = t.rfind(" (") {
        let inner = &t[open + 2..];
        if let Some(num) = inner
            .strip_suffix("ms)")
            .or_else(|| inner.strip_suffix("s)"))
            && !num.is_empty()
            && num.chars().all(|c| c.is_ascii_digit() || c == '.')
        {
            return t[..open].to_string();
        }
    }
    t.to_string()
}

fn step_string(s: &Step) -> String {
    let p = match &s.program {
        Program::Tool(Tool::Lean) => "lean".to_string(),
        Program::Tool(Tool::Lake) => "lake".to_string(),
        Program::Exe(p) => p.to_string_lossy().to_string(),
    };
    std::iter::once(p)
        .chain(s.args.iter().cloned())
        .collect::<Vec<_>>()
        .join(" ")
}

fn run_cmd_side(ctx: &Ctx, item: &Item, t: &CmdTask, slean_side: bool) -> Result<CmdRun, String> {
    let (bin, side_id) = match (&ctx.slean, slean_side) {
        (Some(sl), true) => (
            ctx.slean_toolchain()?.join("bin"),
            KeyBuilder::new("slean-side")
                .hash(sl.id)
                .hash(ctx.reference_id)
                .finish(),
        ),
        _ => (ctx.reference.dir.join("bin"), ctx.reference_id),
    };
    let mut k = KeyBuilder::new("cmd");
    k.hash(side_id)
        .str(&item.id)
        .str(&t.dir.to_string_lossy())
        .u64(t.copy as u64)
        .u64((t.output == OutputMode::Lake) as u64)
        .u64(t.timeout.as_secs());
    for p in &t.lean_path {
        k.str(&p.to_string_lossy());
    }
    for s in t.setup.iter().chain(std::iter::once(&t.step)) {
        k.str(&step_string(s));
    }
    for i in &t.inputs {
        k.str(&i.to_string_lossy());
        k.hash(ctx.file_hash(i)?);
    }
    let key = k.finish().hex();
    let ns = if slean_side {
        "slean-cmd"
    } else {
        "reference-cmd"
    };
    if let Some(r) = ctx.cache.get::<CmdRun>(ns, &key) {
        return Ok(r);
    }
    let dir = if t.copy {
        let safe: String = item
            .id
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        let d = ctx
            .work
            .join("runs")
            .join("cmd")
            .join(if slean_side { "slean" } else { "reference" })
            .join(safe);
        crate::fetch::remove_tree(&d)?;
        crate::fetch::copy_tree(&t.dir, &d, &[".lake"])?;
        d
    } else {
        t.dir.clone()
    };
    let trace = ctx
        .work
        .join("tmp")
        .join("trace")
        .join(format!("{key}.txt"));
    std::fs::create_dir_all(trace.parent().unwrap()).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&trace);
    let lean_path = std::env::join_paths(&t.lean_path).map_err(|e| e.to_string())?;
    let mk = |s: &Step| -> Spec {
        let program = match &s.program {
            Program::Tool(Tool::Lean) => bin.join("lean"),
            Program::Tool(Tool::Lake) => bin.join("lake"),
            Program::Exe(p) => dir.join(p),
        };
        let mut path = std::ffi::OsString::from(&bin);
        if let Some(p) = std::env::var_os("PATH") {
            path.push(":");
            path.push(p);
        }
        let mut spec = toolchain::clean_env(Spec::new(program, &dir))
            .args(&s.args)
            .env("PATH", path)
            .timeout(t.timeout);
        if !t.lean_path.is_empty() {
            spec = spec.env("LEAN_PATH", &lean_path);
        }
        if slean_side {
            spec = spec.env("SLEAN_TRACE", &trace);
        }
        spec
    };
    let log = ctx.log(ns, &item.id);
    std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
    let read = |p: &Path| -> String {
        let text = String::from_utf8_lossy(&std::fs::read(p).unwrap_or_default()).to_string();
        // A copy's own path differs between the sides.
        text.replace(&dir.to_string_lossy().to_string(), "<dir>")
    };
    let exercised = |_: ()| !slean_side || std::fs::metadata(&trace).is_ok_and(|m| m.len() > 0);
    let mut run = None;
    for (i, s) in t.setup.iter().enumerate() {
        let slog = log.with_extension(format!("setup{i}.log"));
        let o = process::run(&mk(s), &slog)?;
        if o.exit != Exit::Code(0) {
            let output = read(&slog);
            run = Some(CmdRun {
                setup_error: Some(format!(
                    "`{}` failed ({}): {}",
                    step_string(s),
                    o.exit,
                    slean::truncate(output.trim(), 1500)
                )),
                exit: o.exit,
                usage: o.usage,
                output,
                exercised: exercised(()),
            });
            break;
        }
    }
    let run = match run {
        Some(r) => r,
        None => {
            let o = process::run(&mk(&t.step), &log)?;
            let raw = read(&log);
            CmdRun {
                setup_error: None,
                exit: o.exit,
                usage: o.usage,
                output: match t.output {
                    OutputMode::Exact => raw,
                    OutputMode::Lake => normalize_lake(&raw),
                },
                exercised: exercised(()),
            }
        }
    };
    let _ = std::fs::remove_file(&trace);
    if run.exit != Exit::Timeout {
        ctx.cache.put(ns, &key, &run)?;
    }
    Ok(run)
}

fn check_cmd(ctx: &Ctx, item: &Item, t: &CmdTask) -> Result<ItemResult, String> {
    let r = run_cmd_side(ctx, item, t, false)?;
    let missing: Vec<&str> = t
        .expect
        .iter()
        .filter(|e| !r.output.contains(e.as_str()))
        .map(|s| s.as_str())
        .collect();
    let ref_ok = r.setup_error.is_none() && r.exit == Exit::Code(0) && missing.is_empty();
    let mut res = ItemResult {
        id: item.id.clone(),
        mode: Mode::Elab,
        status: Status::NotRun,
        detail: String::new(),
        decline_reason: None,
        reference_ok: Some(ref_ok),
        reference_detail: String::new(),
        reference_usage: Some(r.usage),
        slean_usage: None,
    };
    if !ref_ok {
        res.reference_detail = match &r.setup_error {
            Some(e) => format!("the reference fails a setup step: {e}"),
            None if r.exit != Exit::Code(0) => format!(
                "the reference fails ({}): {}",
                r.exit,
                slean::truncate(r.output.trim(), 1500)
            ),
            None => format!(
                "the reference's output lacks {missing:?}: {}",
                slean::truncate(r.output.trim(), 1500)
            ),
        };
    }
    if ctx.slean.is_none() {
        return Ok(res);
    }
    let s = run_cmd_side(ctx, item, t, true)?;
    res.slean_usage = Some(s.usage);
    let declined = s.output.lines().find_map(|l| {
        l.trim()
            .strip_prefix("slean: unsupported:")
            .map(|r| r.trim().to_string())
    });
    res.status = if s.exit == Exit::Timeout {
        Status::Timeout
    } else if let Some(reason) = declined {
        res.decline_reason = Some(reason);
        Status::Declined
    } else if !s.exercised {
        res.decline_reason = Some("slean was not run by this command".into());
        Status::Declined
    } else if s.setup_error.is_none()
        && r.setup_error.is_none()
        && s.exit == r.exit
        && crate::normalize::same_output(&s.output, &r.output)
    {
        Status::Pass
    } else {
        res.detail = if let Some(e) = &s.setup_error {
            format!("a setup step fails: {e}")
        } else if s.exit != r.exit {
            format!(
                "{} where the reference has {}; output (- reference, + slean):\n{}",
                s.exit,
                r.exit,
                crate::normalize::line_diff(&r.output, &s.output, 60)
            )
        } else {
            format!(
                "output differs (- reference, + slean):\n{}",
                crate::normalize::line_diff(&r.output, &s.output, 60)
            )
        };
        Status::Fail
    };
    Ok(res)
}

// ---------------------------------------------------------------------------------------------
// Checking items
// ---------------------------------------------------------------------------------------------

/// The two sides for script items, when the corpus has any.
pub struct ScriptSides {
    pub src_tree: PathBuf,
    pub reference: ScriptSide,
    pub slean: Option<ScriptSide>,
}

/// Checks one item; an infrastructure failure becomes an `Error` result rather than
/// stopping the whole run.
pub fn check(ctx: &Ctx, item: &Item, sides: Option<&ScriptSides>) -> ItemResult {
    let r = match &item.task {
        Task::Kernel(t) => check_kernel(ctx, item, t),
        Task::Script(t) => match sides {
            Some(s) => check_script(ctx, item, t, &s.src_tree, &s.reference, s.slean.as_ref()),
            None => Err("a script item in a corpus without script sides".into()),
        },
        Task::Decls(t) => check_decls(ctx, item, t),
        Task::Cmd(t) => check_cmd(ctx, item, t),
    };
    r.unwrap_or_else(|e| ItemResult {
        id: item.id.clone(),
        mode: item.mode(),
        status: Status::Error,
        detail: format!("oracle error: {e}"),
        decline_reason: None,
        reference_ok: None,
        reference_detail: String::new(),
        reference_usage: None,
        slean_usage: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lake_output_is_order_and_time_independent() {
        let a = "✔ [2/3] Built B (1.2s)\n✔ [1/3] Built A (310ms)\nBuild completed successfully (3 jobs).\n";
        let b = "✔ [1/3] Built A (2.0s)\n✔ [2/3] Built B (95ms)\nBuild completed successfully (3 jobs).\n";
        assert_eq!(normalize_lake(a), normalize_lake(b));
        assert!(normalize_lake(a).contains("Build completed successfully (3 jobs)."));
    }

    #[test]
    fn kernel_verdicts() {
        assert_eq!(verdict(Exit::Code(0)), Verdict::Accepted);
        assert_eq!(verdict(Exit::Code(2)), Verdict::Declined);
        assert_eq!(verdict(Exit::Signal(11)), Verdict::Error);
        assert_eq!(matches(Outcome::Reject, Verdict::Accepted), Some(false));
        assert_eq!(matches(Outcome::Either, Verdict::Rejected), Some(true));
        assert_eq!(matches(Outcome::Accept, Verdict::Timeout), None);
    }
}
