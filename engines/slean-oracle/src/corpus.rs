//! Items of a corpus and how each is checked against the reference Lean.
//!
//! Three kinds of items:
//! - [`KernelTask`]: an export and its expected verdict; slean runs its own `leanchecker
//!   --from-export`, and the reference's can run too.
//! - [`ScriptTask`]: a test of Lean's own test suite, run by Lean's own scripts with `lean`
//!   on `PATH` being either the reference or slean (`slean` invoked as `lean`).
//! - [`DeclsTask`]: modules whose declarations slean exports (its `leanexport`) from `.olean`
//!   files, compared declaration by declaration with the reference export.

use crate::cache::Cache;
use crate::export::{self, Export};
use crate::hash::{self, H, KeyBuilder};
use crate::process::{self, Exit, Spec, Usage};
use crate::room::AtOnce;
use crate::slean::{self, Slean};
use crate::toolchain::{self, Reference};
use serde::{Deserialize, Serialize};
use slean_base::part::Part;
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Mode {
    /// Kernel verdicts on exports (`leanchecker --from-export`).
    Kernel,
    /// Programs and Lean's own tests: messages and exit codes (slean as `lean`).
    Elab,
    /// Declarations read from the reference's `.olean` files (slean's `leanexport`).
    Decls,
    /// Declarations of the `.olean` files slean writes (slean as `lean`, then the reference's
    /// `leanexport`), compared with those of the reference's.
    Oleans,
    /// Incremental builds after edits against clean builds (`slean build`; Lake on the
    /// reference side).
    Edits,
}

impl Mode {
    pub fn name(self) -> &'static str {
        match self {
            Mode::Kernel => "kernel",
            Mode::Elab => "elab",
            Mode::Decls => "decls",
            Mode::Oleans => "oleans",
            Mode::Edits => "edits",
        }
    }

    pub fn parse(s: &str) -> Result<Mode, String> {
        Ok(match s {
            "kernel" => Mode::Kernel,
            "elab" => Mode::Elab,
            "decls" => Mode::Decls,
            "oleans" => Mode::Oleans,
            "edits" => Mode::Edits,
            _ => {
                return Err(format!(
                    "unknown mode {s:?} (kernel, elab, decls, oleans, edits)"
                ));
            }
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
    /// Host names the test needs to resolve that this machine's resolver cannot (public DNS):
    /// `(address, name)` lines added to a private `/etc/hosts` for the test (see
    /// [`process::Spec::hosts_file`]).
    pub hosts: Vec<(String, String)>,
    /// Variables the test runs with on both sides (part of its results' key).
    pub env: Vec<(String, String)>,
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
    /// spec 040 FR133: a command of `lean`'s, asked by itself and in a process that others run in ([`crate::late`]).
    Late(CmdTask),
    Oleans(OleansTask),
    Edits(crate::edits::EditsTask),
    Rebuild(crate::rebuilds::RebuildTask),
    OleanCheck(OleanCheckTask),
    Module(crate::modules::ModuleTask),
    Heartbeats(crate::corpora::heartbeats::HeartbeatsTask),
}

/// A whole import closure checked from its `.olean` files: the reference's `leanchecker
/// --fresh <root>` (which replays every constant of the closure into a fresh environment)
/// against slean's own (its toolchain's `bin/leanchecker`, spec 040 FR51), by exit code and
/// output.
#[derive(Clone, Debug)]
pub struct OleanCheckTask {
    pub root: String,
    /// The directories of the closure's `.olean` files besides the toolchain's own (`LEAN_PATH`
    /// for both leancheckers).
    pub search: Vec<PathBuf>,
    /// What the `.olean` files are (Mathlib's commit, the toolchain): keys the cached results.
    pub version: String,
    pub timeout: Duration,
}

impl OleanCheckTask {
    pub fn reference_spec(&self, ctx: &Ctx) -> Result<Spec, String> {
        Ok(ctx
            .reference
            .spec("leanchecker", &ctx.work)
            .arg("--fresh")
            .arg(&self.root)
            .env(
                "LEAN_PATH",
                std::env::join_paths(&self.search).map_err(|e| e.to_string())?,
            )
            .timeout(self.timeout))
    }

    /// spec 040 FR51: slean's own `leanchecker --fresh <root>` (its toolchain's `bin/leanchecker`),
    /// with the reference's search path and slean's environment. It asks for its toolchain by the `lean` that comes first on `PATH`, as stock Lean's
    /// does: its own, as for the reference's.
    pub fn slean_leanchecker_spec(&self, ctx: &Ctx, sl: &Slean) -> Result<Spec, String> {
        let bin = sl.bin.with_file_name("leanchecker");
        let path = toolchain::path_with(sl.bin.parent().unwrap_or(Path::new("")));
        Ok(sl
            .apply(toolchain::clean_env(Spec::new(&bin, &ctx.work)))
            .env("PATH", path)
            .arg("--fresh")
            .arg(&self.root)
            .env(
                "LEAN_PATH",
                std::env::join_paths(&self.search).map_err(|e| e.to_string())?,
            )
            .timeout(self.timeout))
    }
}

/// Builds a program with the toolchain whose `bin` directory is given (`.olean` files written
/// by that `lean`) and exports its declarations with the reference's `leanexport` to the given
/// file.
pub type OleansBuild =
    std::sync::Arc<dyn Fn(&Ctx, &Path, &Path) -> Result<(), String> + Send + Sync>;

/// The declarations of the `.olean` files slean writes for a program, against the reference
/// export of the same program.
#[derive(Clone)]
pub struct OleansTask {
    pub reference: PathBuf,
    pub build: OleansBuild,
    /// Files whose contents key the cached result.
    pub inputs: Vec<PathBuf>,
}

impl std::fmt::Debug for OleansTask {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OleansTask")
            .field("reference", &self.reference)
            .field("inputs", &self.inputs)
            .finish()
    }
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
    /// Only whether it ended well: what it prints says how long it took.
    Exit,
    /// A question a line, each compared by itself but for one that comes to the limit of heartbeats on one side alone, or is known to differ
    /// ([`questions_apart`]).
    Questions,
    /// Only whether each side takes the file, by [`crate::corpora::near_limits`]: with low limits the two end at other places.
    Room,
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
    /// [`crate::pool::Job::long`]: a rebuild scenario.
    pub fn long(&self) -> bool {
        matches!(self.task, Task::Rebuild(_))
    }

    pub fn mode(&self) -> Mode {
        match self.task {
            Task::Kernel(_) => Mode::Kernel,
            Task::Script(_) | Task::Cmd(_) | Task::Late(_) => Mode::Elab,
            Task::Decls(_) => Mode::Decls,
            Task::Oleans(_) => Mode::Oleans,
            Task::Edits(_) => Mode::Edits,
            Task::Rebuild(_) => Mode::Elab,
            Task::OleanCheck(_) => Mode::Kernel,
            Task::Module(_) => Mode::Elab,
            Task::Heartbeats(_) => Mode::Elab,
        }
    }
}

/// Why a test that never ran slean is declined: what it says shows nothing of slean.
pub const NOT_RUN: &str = "slean was not run by this test";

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
    /// spec 028 DEC-9: a passing item's explained differences from the reference (its build
    /// outputs' modules differing only in ways DIFFERENCES.md explains), for the report to name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub explained: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decline_reason: Option<String>,
    /// Whether the reference meets the item's own expectation (its expected output or
    /// verdict); `None` when the reference was not run.
    pub reference_ok: Option<bool>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub reference_detail: String,
    /// The reference kernel's verdict on a kernel item, in the arena's words (`accepted`,
    /// `rejected`, `declined`, `timeout`, `error`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reference_verdict: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reference_usage: Option<Usage>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slean_usage: Option<Usage>,
    /// Of an item that is a module, the theorems with another proof than the reference's: no difference (spec 001
    /// DEC-7), but said (spec 040 FR58).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub other_proofs: Vec<String>,
    /// Of an item that is a module, how often the reference compiled it again until it wrote slean's (spec 040 FR120).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reference_varies: Option<usize>,
    /// The questions that weren't compared, since one side alone came to the limit of heartbeats ([`OutputMode::Questions`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub limits_apart: Vec<String>,
    /// The questions that are known to differ so ([`OutputMode::Questions`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub known_apart: Vec<String>,
    /// The questions that are wrong, where that can be said of each ([`OutputMode::Questions`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub wrong_questions: Vec<String>,
}

impl ItemResult {
    /// The result of `item` in `mode` before anything has run.
    pub fn new(id: &str, mode: Mode) -> ItemResult {
        ItemResult {
            id: id.into(),
            mode,
            status: Status::NotRun,
            detail: String::new(),
            explained: None,
            decline_reason: None,
            reference_ok: None,
            reference_detail: String::new(),
            reference_verdict: None,
            reference_usage: None,
            slean_usage: None,
            other_proofs: vec![],
            reference_varies: None,
            limits_apart: vec![],
            known_apart: vec![],
            wrong_questions: vec![],
        }
    }
}

/// What every check needs.
pub struct Ctx {
    pub work: PathBuf,
    pub jobs: AtOnce,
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
    /// `--keep-outputs`: each compiled module's output files are copied under
    /// `<dir>/<module>/<side>/` (spec 040 FR22).
    pub keep_outputs: Option<PathBuf>,
    /// spec 040 FR86: the slean side of the module corpora runs its modules in `lean
    /// --lake-worker` processes (`--lake-workers`), else each in a `lean` of its own.
    pub lake_workers: bool,
    /// spec 040 FR87: the items that did not pass in the corpus's latest report run first.
    pub failed_first: bool,
    /// spec 040 FR87: after an item fails, errs or times out, no other item starts.
    pub fail_fast: bool,
}

/// The file name an item's own outputs go by (its kept outputs, its per-item log, its perf
/// files): a hash of its id. The key's tag is the one it was made with when the coverage runs
/// named their directories so, which keeps every such path where it was.
pub fn item_key(id: &str) -> String {
    let mut k = KeyBuilder::new("coverage-item");
    k.str(id);
    k.finish().hex()
}

/// The reference toolchain's identity, the key of its cached results: its commit, its shared
/// library and its `lean`, and (spec 040 FR55) each root module of its library that is missing:
/// a toolchain whose `.olean` files are gone (Dec 13: a release's `lib/lean` was copied over the
/// stock one, and the reference's runs failed with "Init.olean does not exist") is another
/// reference, and none of its failures is ever served for the whole toolchain. A healthy
/// toolchain's identity doesn't change.
pub fn reference_identity(reference: &Reference) -> Result<H, String> {
    let mut k = KeyBuilder::new("reference");
    k.str(&reference.githash);
    let lib = reference.dir.join("lib").join("lean");
    k.file(&lib.join("libleanshared.so"))?;
    k.file(&reference.bin("lean"))?;
    for probe in REFERENCE_LIBRARY_PROBES {
        if !lib.join(probe).is_file() {
            k.str("missing").str(probe);
        }
    }
    Ok(k.finish())
}

/// The library files whose absence makes another reference (spec 040 FR55).
const REFERENCE_LIBRARY_PROBES: &[&str] = &[
    "Init.olean",
    "Init/Prelude.olean",
    "Std.olean",
    "Lean.olean",
    "Lake.olean",
];

impl Ctx {
    pub fn new(
        work: PathBuf,
        jobs: AtOnce,
        reference: Reference,
        slean: Option<Slean>,
        rerun: bool,
        reference_kernel: bool,
    ) -> Result<Ctx, String> {
        let all = work.join("logs");
        for old in old_logs(&all, std::time::SystemTime::now(), process_alive) {
            // (another run that begins now may take it away as well)
            let _ = crate::fetch::remove_tree(&old);
        }
        let logs = all.join(std::process::id().to_string());
        std::fs::create_dir_all(&logs).map_err(|e| format!("{}: {e}", logs.display()))?;
        let reference_id = reference_identity(&reference)?;
        // spec 040 FR58: the `.olean` parts each run writes are kept under their hashes here.
        crate::olean_store::set_dir(work.join("olean-store"));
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
            keep_outputs: None,
            lake_workers: false,
            failed_first: false,
            fail_fast: false,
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

impl Verdict {
    /// The arena's `status` for the verdict.
    fn arena_status(self) -> &'static str {
        match self {
            Verdict::Accepted => "accepted",
            Verdict::Rejected => "rejected",
            Verdict::Declined => "declined",
            Verdict::Timeout => "timeout",
            Verdict::Error => "error",
        }
    }
}

fn verdict(exit: Exit) -> Verdict {
    match exit {
        Exit::Code(0) => Verdict::Accepted,
        Exit::Code(1) => Verdict::Rejected,
        Exit::Code(2) => Verdict::Declined,
        Exit::Timeout | Exit::Memory | Exit::Deadlock => Verdict::Timeout,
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
    if o.may_be_kept() {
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

/// An import closure checked from its `.olean` files by both kernels; both must accept.
/// spec 040 FR51 (spec 001 FR8): two runs of `leanchecker --fresh` agree when they exit the same way
/// and print the same output; otherwise why not.
fn leanchecker_outcomes_match(
    ref_exit: &Exit,
    ref_out: &str,
    sl_exit: &Exit,
    sl_out: &str,
) -> Result<(), String> {
    if ref_exit != sl_exit {
        return Err(format!(
            "leanchecker --fresh exits {sl_exit} on slean, {ref_exit} on the reference: {}",
            slean::truncate(sl_out.trim(), 400)
        ));
    }
    if ref_out.trim() != sl_out.trim() {
        return Err(format!(
            "leanchecker --fresh prints otherwise on slean: {} (reference: {})",
            slean::truncate(sl_out.trim(), 300),
            slean::truncate(ref_out.trim(), 300)
        ));
    }
    Ok(())
}

fn check_olean_kernel(ctx: &Ctx, item: &Item, t: &OleanCheckTask) -> Result<ItemResult, String> {
    let mut res = ItemResult::new(&item.id, Mode::Kernel);
    let mut k = KeyBuilder::new("olean-check");
    k.str(&t.root).str(&t.version).u64(t.timeout.as_secs());
    for p in &t.search {
        k.str(&p.to_string_lossy());
    }
    let base = k.finish();
    let mut reference_run: Option<KernelRun> = None;
    if ctx.reference_kernel {
        let key = KeyBuilder::new("leanchecker-fresh")
            .hash(ctx.reference_id)
            .hash(base)
            .finish()
            .hex();
        let r = run_kernel_cmd(
            ctx,
            "reference-kernel",
            &key,
            t.reference_spec(ctx)?,
            ctx.log("reference-kernel", &item.id),
        )?;
        let v = verdict(r.exit);
        res.reference_usage = Some(r.usage);
        res.reference_verdict = Some(v.arena_status().to_string());
        if v == Verdict::Accepted {
            res.reference_ok = Some(true);
        } else {
            res.reference_ok = Some(false);
            res.reference_detail = format!(
                "leanchecker --fresh {} says {v:?} ({}): {}",
                t.root,
                r.exit,
                slean::truncate(r.output.trim(), 300)
            );
        }
        reference_run = Some(r);
    }
    let Some(sl) = &ctx.slean else {
        return Ok(res);
    };
    // spec 040 FR51: slean's own leanchecker, compared with the reference's by exit code and
    // output (spec 001 FR8: the same command line on both sides).
    let key = KeyBuilder::new("slean-leanchecker-fresh")
        .hash(sl.id)
        .hash(base)
        .finish()
        .hex();
    let r = run_kernel_cmd(
        ctx,
        "slean-kernel",
        &key,
        t.slean_leanchecker_spec(ctx, sl)?,
        ctx.log("slean-kernel", &item.id),
    )?;
    res.slean_usage = Some(r.usage);
    res.status = match &reference_run {
        Some(rr) => match leanchecker_outcomes_match(&rr.exit, &rr.output, &r.exit, &r.output) {
            Ok(()) => Status::Pass,
            Err(why) => {
                res.detail = why;
                Status::Fail
            }
        },
        None if verdict(r.exit) == Verdict::Accepted => Status::Pass,
        None => {
            res.detail = format!("{}: {}", r.exit, slean::truncate(r.output.trim(), 600));
            Status::Fail
        }
    };
    Ok(res)
}

/// slean's own `leanchecker --from-export <export>` (its toolchain's `bin/leanchecker`, on
/// slean-kernel: spec 014 FR16), with slean's environment: exit code 0 accepted, 1 rejected, 2
/// declined.
pub fn slean_from_export(ctx: &Ctx, sl: &Slean, export: &Path) -> Spec {
    let bin = sl.bin.with_file_name("leanchecker");
    sl.apply(toolchain::clean_env(Spec::new(&bin, &ctx.work)))
        .arg("--from-export")
        .arg(export)
}

fn check_kernel(ctx: &Ctx, item: &Item, t: &KernelTask) -> Result<ItemResult, String> {
    let export_hash = ctx.file_hash(&t.export)?;
    let mut res = ItemResult::new(&item.id, Mode::Kernel);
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
        res.reference_verdict = Some(v.arena_status().to_string());
        match matches(t.expected, v) {
            Some(true) => res.reference_ok = Some(true),
            None if t.expected == Outcome::Either => {
                // No verdict where either verdict is correct: the arena records this as status
                // `timeout` (or `error`) with correctness `error`, as it does for its official
                // checker on the `*-no-whnf` corner cases, whose descriptions say the official
                // kernel does not terminate on them.
                res.reference_detail = format!(
                    "the reference kernel: status {} ({}), correctness `error` in the arena's scoring; either verdict would be correct",
                    v.arena_status(),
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
    let key = KeyBuilder::new("slean-leanchecker-export")
        .hash(sl.id)
        .hash(export_hash)
        .u64(t.timeout.as_secs())
        .finish()
        .hex();
    let spec = slean_from_export(ctx, sl, &t.export).timeout(t.timeout);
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
    /// The `bin` directory placed first on `PATH`: that of a test toolchain whose `lean` is the
    /// reference's or slean (see [`test_toolchain`]).
    pub bin: PathBuf,
    /// Tools supplied for the tests, next on `PATH` (see [`crate::tools`]).
    pub tools_bin: PathBuf,
    /// On slean's side, a directory before [`ScriptSide::tools_bin`] holding the `diff` that
    /// compares Lean's test outputs by spec 040 FR45 and spec 001 DEC-9 ([`crate::diff_shim`]).
    pub shim_bin: Option<PathBuf>,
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
    /// The reason of a `slean: unsupported:` line anywhere in the output or the whole log.
    #[serde(default)]
    declined: Option<String>,
    /// The build outputs the test wrote (`.olean`, `.olean.server`, `.olean.private`, `.ilean`,
    /// `.ir`): path relative to the test's directory → SHA-256.
    #[serde(default)]
    artifacts: BTreeMap<String, String>,
}

/// The build outputs compared byte for byte (the .olean bytes the writer produces are part of the results
/// bar).
const COMPARED: [Part; 6] = [
    Part::Olean,
    Part::Server,
    Part::Private,
    Part::Ilean,
    Part::Ir,
    Part::IrSig,
];

/// The names of the two sides' script trees (`runs/<corpus>/<name>`): the same length, so that
/// the slean side's build outputs can be compared with its tree's path replaced by the
/// reference's without shifting their layout (Lean writes absolute source paths into some, e.g.
/// Lake's lint log).
pub const REFERENCE_TREE: &str = "side-ref";
pub const SLEAN_TREE: &str = "side-sln";

/// When each build output of a directory was written, and its size. Asked before a step runs, it says what the
/// step writes ([`collect_artifacts`]), however shortly before it another one wrote.
pub type Written = std::collections::HashMap<PathBuf, (std::time::SystemTime, u64)>;

/// The build outputs that are under `dir` now, of those whose file name starts with `stem` (all of them when
/// `stem` is empty).
pub fn written(dir: &Path, stem: &str) -> Written {
    let mut out = Written::new();
    each_output(dir, stem, &mut |p, at| {
        out.insert(p, at);
    });
    out
}

/// Every build output under `dir` whose file name starts with `stem`, with when it was written and its size.
/// Directories named `.git` are skipped.
fn each_output(
    dir: &Path,
    stem: &str,
    each: &mut dyn FnMut(PathBuf, (std::time::SystemTime, u64)),
) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        let Ok(ft) = e.file_type() else { continue };
        if ft.is_dir() {
            if e.file_name() != ".git" {
                each_output(&p, stem, each);
            }
            continue;
        }
        let name = e.file_name().to_string_lossy().to_string();
        let output = Part::split(&name)
            .is_some_and(|(_, part)| part == Part::Slean || COMPARED.contains(&part));
        if output
            && name.starts_with(stem)
            && let Ok(m) = e.metadata()
            && let Ok(at) = m.modified()
        {
            each(p, (at, m.len()));
        }
    }
}

/// The build outputs under `dir` written since it had those of `before` ([`written`]), of those whose file name
/// starts with `stem` (all of them when `stem` is empty): relative path → hash of the bytes, each
/// occurrence of `rewrite.0` replaced by `rewrite.1` (the same length) first. A module's native `.slean` file
/// counts as the part files it holds (spec 040 FR52).
pub fn collect_artifacts(
    dir: &Path,
    before: &Written,
    stem: &str,
    rewrite: Option<(&[u8], &[u8])>,
) -> BTreeMap<String, String> {
    collect_artifacts_with(dir, before, stem, rewrite, &slean_parts)
}

/// The part files a module's own `.slean` file holds, a module pack, each with its bytes (spec 017 FR45).
fn slean_parts(path: &Path) -> Result<Vec<(Part, Vec<u8>)>, String> {
    let held = slean_pack::held::Held::Own(path.to_path_buf());
    let mut parts = slean_pack::held::module_files(&held)?;
    // spec 017 FR62: and its `.ilean`, which a native build keeps in it.
    if let Some(ilean) = slean_pack::ilean::of_module_pack(path) {
        parts.push((Part::Ilean, ilean));
    }
    Ok(parts)
}

/// What stands for the bytes of a `.slean` that this oracle cannot read: one that a slean of another commit
/// wrote, as a rule. Every part it holds is then "written by the reference only".
const UNREADABLE: &str = "unreadable .slean";

/// [`collect_artifacts`] with the `.slean` expander given.
fn collect_artifacts_with(
    dir: &Path,
    before: &Written,
    stem: &str,
    rewrite: Option<(&[u8], &[u8])>,
    expand: &dyn Fn(&Path) -> Result<Vec<(Part, Vec<u8>)>, String>,
) -> BTreeMap<String, String> {
    // spec 040 FR58: an `.olean` part is also kept under its hash, to be opened as a module
    // when the other side's bytes differ.
    let hash = |key: &str, mut bytes: Vec<u8>| {
        if let Some((from, to)) = rewrite {
            replace_bytes(&mut bytes, from, to);
        }
        let hex = crate::hash::bytes(&bytes).hex();
        if crate::olean_store::module_of(key).is_some() || crate::olean_store::is_ir(key) {
            crate::olean_store::put(&hex, &bytes);
        }
        hex
    };
    let mut out = BTreeMap::new();
    each_output(dir, stem, &mut |p, at| {
        if before.get(&p) == Some(&at) {
            return;
        }
        let rel = p.strip_prefix(dir).unwrap_or(&p);
        let rel = rel.to_string_lossy().to_string();
        let Some((base, Part::Slean)) = Part::split(&rel) else {
            // (spec 017 FR46: a pack that `leanir` wrote counts as the file it stands for)
            let bytes = match slean_pack::adapter::holds_code(&p) {
                true => slean_pack::adapter::held_part_file(&p),
                false => std::fs::read(&p).ok(),
            };
            if let Some(bytes) = bytes {
                let h = hash(&rel, bytes);
                out.insert(rel, h);
            }
            return;
        };
        // spec 040 FR52: the parts the reference writes as files of their own, compared
        // as if slean had written them; the `.slean` itself is no output of the reference.
        match expand(&p) {
            Ok(parts) => {
                for (part, bytes) in parts {
                    if COMPARED.contains(&part) {
                        let key = part.name(base);
                        let h = hash(&key, bytes);
                        out.insert(key, h);
                    }
                }
            }
            Err(why) => {
                out.insert(rel, format!("{UNREADABLE}: {why}"));
            }
        }
    });
    out
}

/// Replaces each occurrence of `from` by `to` (the same length) in place.
fn replace_bytes(bytes: &mut [u8], from: &[u8], to: &[u8]) {
    if from.is_empty() || from.len() != to.len() || from == to {
        return;
    }
    let mut i = 0;
    while i + from.len() <= bytes.len() {
        if &bytes[i..i + from.len()] == from {
            bytes[i..i + from.len()].copy_from_slice(to);
            i += from.len();
        } else {
            i += 1;
        }
    }
}

/// The differences between two sides' build outputs ([`artifact_differences_with`]).
#[derive(Debug, Default)]
pub struct Differences {
    /// One line per differing file (none: the reference's outputs).
    pub differ: Vec<String>,
    /// The modules that differ only in explained ways (spec 028 DEC-9), each `<module>: <why>`.
    pub explained: Vec<String>,
}

/// The differences between two sides' build outputs, one line per file (none: identical). An
/// `.olean` part whose bytes differ is no difference when its module is the reference's (spec 001
/// DEC-8, spec 040 FR58: `slean_olean::equiv`), nor an `.ir` whose module's IR is the reference's up to the
/// renumbering of Lean's name generator (spec 001 DEC-9: `crate::ir_equiv`); `.ilean` and the rest
/// compare byte for byte.
pub fn artifact_differences(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
) -> Differences {
    artifact_differences_with(
        reference,
        slean,
        None,
        &crate::olean_store::equivalent_parts,
    )
}

/// [`artifact_differences`] with the `.olean` parts kept in `store` compared as modules.
pub fn artifact_differences_in(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
    store: &Path,
) -> Differences {
    artifact_differences_with(
        reference,
        slean,
        Some(store),
        &crate::olean_store::equivalent_parts,
    )
}

/// The end of a difference line whose module could not be compared (a side's parts not kept):
/// both sides then run again, once.
pub const NOT_COMPARED: &str = "(no kept copy to compare as a module)";

/// [`artifact_differences`] with the store (none: bytes only) and the module comparison given.
pub fn artifact_differences_with(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
    store: Option<&Path>,
    open: crate::olean_store::Compare<'_>,
) -> Differences {
    use crate::olean_store::Verdict;
    let verdicts = store
        .map(|st| crate::olean_store::compare_modules(reference, slean, st, open))
        .unwrap_or_default();
    // spec 001 DEC-9: parts written under another name on each side (content-hashed names).
    let renamed = store
        .map(|st| renamed_parts(reference, slean, st, open))
        .unwrap_or_default();
    let mut out = vec![];
    let mut explained: Vec<String> = verdicts
        .iter()
        .filter_map(|(m, v)| match v {
            Verdict::Equivalent(same) => Some(format!("{m}: {}", same.explained.as_ref()?)),
            _ => None,
        })
        .collect();
    for (r, s, v) in &renamed {
        match v {
            Err(why) => out.push(format!(
                "{r} (the reference's) and {s} (slean's): written under other names, and the module is not the reference's: {why}"
            )),
            Ok(Some(why)) => explained.push(format!("{r} and {s}: {why}")),
            Ok(None) => {}
        }
    }
    let named = |p: &str| renamed.iter().any(|(r, s, _)| r == p || s == p);
    // (first, since a report shows the first lines: why slean's parts seem to be missing)
    let unread = |p: &str| slean.get(p).is_some_and(|h| h.starts_with(UNREADABLE));
    for p in slean.keys().filter(|p| unread(p)) {
        out.push(format!("{p}: {}", slean[p]));
    }
    for (p, h) in reference {
        match slean.get(p) {
            None if named(p) => {}
            None => out.push(format!("{p}: written by the reference only")),
            Some(s) if s != h => {
                match crate::olean_store::module_of(p).and_then(|m| verdicts.get(m)) {
                    Some(Verdict::Equivalent(_)) => {}
                    Some(Verdict::Different(why)) => out.push(format!(
                        "{p}: bytes differ, and the module is not the reference's: {why}"
                    )),
                    Some(Verdict::Unknown) => out.push(format!("{p}: bytes differ {NOT_COMPARED}")),
                    None => match store.and_then(|st| ir_verdict(reference, slean, p, st)) {
                        Some(Ok(())) => {}
                        Some(Err(why)) => out.push(format!(
                            "{p}: bytes differ, and the module's IR is not the reference's: {why}"
                        )),
                        // A side's `.ir` not kept: no verdict yet, as for an `.olean` part.
                        None if store.is_some() && p.ends_with(".ir") => {
                            out.push(format!("{p}: bytes differ {NOT_COMPARED}"))
                        }
                        None => out.push(format!("{p}: bytes differ")),
                    },
                }
            }
            _ => {}
        }
    }
    for p in slean
        .keys()
        .filter(|p| !reference.contains_key(*p) && !named(p) && !unread(p))
    {
        out.push(format!("{p}: written by slean only"));
    }
    Differences {
        differ: out,
        explained,
    }
}

/// spec 001 DEC-9: Lake's artifact cache names each part by the hash of its content
/// (`.lake/cache/artifacts/<hash>.olean.private`), so a part whose bytes differ only by the
/// renumbering of Lean's name generator has another name on each side (tests/lake/tests/ltarStable
/// under native SynthInstance). Where each side wrote exactly one part of a kind in a directory
/// that the other did not, the two are compared as the same part: each side's module opened from
/// it and the parts before it in its chain, found among that side's outputs in the directory by
/// their addresses (a chain's parts are laid out one after another, each at a 64 KiB boundary),
/// with `open` for `.olean` parts and `crate::ir_equiv` for `.ir`. Returns `(reference's path,
/// slean's path, verdict)`; a pair whose chain is not found on a side is left out (each stays
/// written by one side only).
fn renamed_parts(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
    store: &Path,
    open: crate::olean_store::Compare<'_>,
) -> Vec<(String, String, Result<Option<String>, String>)> {
    const OLEAN: &[Part] = &Part::DATA;
    const IR: &[Part] = &Part::CODE;
    // The kind of a part: its chain, and its place there.
    let kind = |p: &str| -> Option<(&'static [Part], usize)> {
        let (_, part) = Part::split(p)?;
        let place = |chain: &'static [Part]| Some((chain, chain.iter().position(|p| *p == part)?));
        [OLEAN, IR].into_iter().find_map(place)
    };
    let dir = |p: &str| Path::new(p).parent().map(Path::to_path_buf);
    let only = |a: &BTreeMap<String, String>, b: &BTreeMap<String, String>| -> Vec<String> {
        a.keys().filter(|p| !b.contains_key(*p)).cloned().collect()
    };
    let (ra, sb) = (only(reference, slean), only(slean, reference));
    let mut out = vec![];
    for r in &ra {
        let Some((chain, i)) = kind(r) else {
            continue;
        };
        let alike = |p: &&String| dir(p) == dir(r) && kind(p) == Some((chain, i));
        let (rs, ss): (Vec<&String>, Vec<&String>) = (
            ra.iter().filter(alike).collect(),
            sb.iter().filter(alike).collect(),
        );
        if rs.len() != 1 || ss.len() != 1 {
            continue;
        }
        let s = ss[0];
        let (Some(rc), Some(sc)) = (
            chain_of(reference, r, chain, i, store),
            chain_of(slean, s, chain, i, store),
        ) else {
            continue;
        };
        let verdict = if chain == OLEAN {
            open(&rc, &sc).map(|same| same.explained)
        } else {
            let read = |files: &[(Part, PathBuf)]| -> Result<slean_ir::load::ModuleIr, String> {
                let paths: Vec<&PathBuf> = files.iter().map(|(_, f)| f).collect();
                let img =
                    slean_olean::image::Image::open_chain(&paths).map_err(|e| e.to_string())?;
                slean_ir::load::decode_module(&img).map_err(|e| e.to_string())
            };
            read(&rc)
                .and_then(|a| crate::ir_equiv::equivalent(&a, &read(&sc)?))
                .map(|()| None)
        };
        out.push((r.clone(), s.clone(), verdict));
    }
    out
}

/// The parts of `side`'s module ending with its part `path` (kind `chain[i]`), in chain order,
/// as kept in `store`: each earlier part is the one of its kind in `path`'s directory whose file
/// ends where the next part begins (rounded up to 64 KiB); `None` when a part is missing or
/// ambiguous.
fn chain_of(
    side: &BTreeMap<String, String>,
    path: &str,
    chain: &[Part],
    i: usize,
    store: &Path,
) -> Option<Vec<(Part, PathBuf)>> {
    let span = |f: &Path| -> Option<(u64, u64)> {
        let bytes = std::fs::read(f).ok()?;
        let part = slean_olean::image::Part::from_vec(f.to_path_buf(), bytes).ok()?;
        Some((part.base(), part.base() + part.bytes().len() as u64))
    };
    let dir = Path::new(path).parent();
    let last = crate::olean_store::get(store, side.get(path)?)?;
    let mut base = span(&last)?.0;
    let mut parts = vec![(chain[i], last)];
    for part in chain[..i].iter().rev() {
        let found: Vec<(u64, PathBuf)> = side
            .iter()
            .filter(|(q, _)| Path::new(q.as_str()).parent() == dir && part.is(q.as_ref()))
            .filter_map(|(_, h)| {
                let f = crate::olean_store::get(store, h)?;
                let (b, e) = span(&f)?;
                (e.next_multiple_of(1 << 16) == base).then_some((b, f))
            })
            .collect();
        let [(b, f)] = <[_; 1]>::try_from(found).ok()?;
        base = b;
        parts.insert(0, (*part, f));
    }
    Some(parts)
}

/// spec 001 DEC-9: an `.ir` output whose bytes differ, its module's IR compared up to the
/// renumbering of Lean's name generator (`crate::ir_equiv`), both sides' `.ir` and `.ir.sig` read
/// from `store`; `None` for any other output, or when a side's files were not kept.
fn ir_verdict(
    reference: &BTreeMap<String, String>,
    slean: &BTreeMap<String, String>,
    path: &str,
    store: &Path,
) -> Option<Result<(), String>> {
    if !path.ends_with(".ir") {
        return None;
    }
    let sig = format!("{path}.sig");
    let kept = |side: &BTreeMap<String, String>| -> Option<[PathBuf; 2]> {
        Some([
            crate::olean_store::get(store, side.get(&sig)?)?,
            crate::olean_store::get(store, side.get(path)?)?,
        ])
    };
    let (r, s) = (kept(reference)?, kept(slean)?);
    let read = |files: [PathBuf; 2]| -> Result<slean_ir::load::ModuleIr, String> {
        let img = slean_olean::image::Image::open_chain(&files).map_err(|e| e.to_string())?;
        slean_ir::load::decode_module(&img).map_err(|e| e.to_string())
    };
    Some(read(r).and_then(|a| crate::ir_equiv::equivalent(&a, &read(s)?)))
}

/// The reason given on the first line that holds `slean: unsupported:` (anywhere in the line:
/// Lake and scripts may prefix what they relay).
pub fn decline_marker(text: &str) -> Option<String> {
    const MARK: &str = "slean: unsupported:";
    text.lines()
        .find_map(|l| l.find(MARK).map(|i| l[i + MARK.len()..].trim().to_string()))
}

/// What slean's side takes of stock Lean's toolchain, by name, since slean's has none of it (DIFFERENCES.md): the C compiler, the
/// linker and the archiver, which Lean's tests run by their names (what those need lies beside the directories `lean` in `lib` and
/// `include`); and the programs of other projects that Lean's releases bundle, checkers above all, which its tests run on what the
/// side's `lean` and `leanexport` wrote.
const OF_STOCK: [&str; 12] = [
    "clang",
    "ld.lld",
    // (macOS's)
    "ld64.lld",
    "llvm-ar",
    "beam-daemon",
    "con-leche",
    "con-ron",
    "lean4lean",
    "lean-beam",
    "lean-beam-mcp",
    "leanchecker-paranoid",
    "nanoda_bin",
];

/// A toolchain directory for running Lean's tools in tests: that of stock Lean, or with `slean` slean's, as it ships, and beside it
/// [`OF_STOCK`] (spec 040 FR53).
/// - Each program of `bin` is a hard link (or a copy), not a symbolic link: Lean finds its sysroot, and `lake` finds `lean`, by the
///   resolved path of its executable, which must be this directory's. A tool that's a link to the program beside it is that link here,
///   too.
/// - `lib` and `include` are links to stock Lean's, or directories: slean's own `lean` in each, and what stock Lean has beside it.
/// - With `src`, `src/lean` is the lean4 checkout's `src/` (sources at the same tag): the layout
///   of Lean's build tree that its test suite assumes (the language server tests normalize
///   source paths that resolve to `…/src/Lean/…`, while the release keeps them in
///   `src/lean/Lean/…`).
pub fn test_toolchain(
    ctx: &Ctx,
    slean: Option<&Slean>,
    src: Option<&Path>,
) -> Result<PathBuf, String> {
    let stock = &ctx.reference.dir;
    let own = match slean {
        Some(sl) => crate::slean::toolchain_root(&sl.bin)?,
        None => stock.clone(),
    };
    let mut k = KeyBuilder::new("test-toolchain");
    k.u64(10).str(&stock.to_string_lossy());
    k.str(&own.to_string_lossy());
    if let Some(sl) = slean {
        k.hash(sl.toolchain_id);
    }
    k.str(&src.unwrap_or(Path::new("")).to_string_lossy());
    let dir = ctx.work.join("toolchains").join(&k.finish().hex()[..16]);
    if dir.join(".ready").is_file() {
        return Ok(dir);
    }
    crate::fetch::remove_tree(&dir)?;
    lay_out(&own, slean.map(|_| stock.as_path()), src, &dir)?;
    std::fs::write(dir.join(".ready"), "").map_err(|e| e.to_string())?;
    Ok(dir)
}

/// The files of the directory `dir`, by name.
fn entries(dir: &Path) -> Result<Vec<(std::ffi::OsString, PathBuf)>, String> {
    let at = |e: std::io::Error| format!("{}: {e}", dir.display());
    let mut all = Vec::new();
    for e in std::fs::read_dir(dir).map_err(at)? {
        let e = e.map_err(at)?;
        all.push((e.file_name(), e.path()));
    }
    all.sort();
    Ok(all)
}

/// Lays the toolchain `own` out in `dir`, as [`test_toolchain`] says, with what slean's side takes of `stock`.
fn lay_out(own: &Path, stock: Option<&Path>, src: Option<&Path>, dir: &Path) -> Result<(), String> {
    let link = |from: &Path, to: &Path| {
        crate::fetch::symlink_any(from, to).map_err(|e| format!("{}: {e}", to.display()))
    };
    let make =
        |dir: &Path| std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()));
    make(dir)?;
    for (name, from) in entries(own)? {
        let to = dir.join(&name);
        match (name.to_str(), stock) {
            (Some("bin"), _) => {
                make(&to)?;
                let of_stock = stock.map(|s| s.join("bin"));
                link_programs(&from, of_stock.as_deref(), &to)?;
            }
            (Some("src"), _) if src.is_some() => {}
            (Some("lib" | "include"), Some(stock)) => {
                make(&to)?;
                for (name, from) in entries(&from)? {
                    link(&from, &to.join(name))?;
                }
                for (name, from) in entries(&stock.join(&name))? {
                    let to = to.join(&name);
                    if name == "lean" || to.symlink_metadata().is_ok() {
                        continue;
                    }
                    // A directory is made again of hard links: a test that copies it gets files, not a
                    // link out of its copy (Lean's tests/pkg/lean-beam copies `lib/lean-beam` and refuses
                    // a component whose path escapes the copy, Dec 18).
                    match from.is_dir() {
                        true => crate::fetch::link_tree(&from, &to)?,
                        false => link(&from, &to)?,
                    }
                }
            }
            _ => link(&from, &to)?,
        }
    }
    if let Some(src) = src {
        make(&dir.join("src"))?;
        link(src, &dir.join("src").join("lean"))?;
    }
    Ok(())
}

/// The programs of a test toolchain's `bin`: those of `own`, and with `stock`, stock Lean's, those of [`OF_STOCK`]. One of stock Lean's
/// that neither slean has nor that list is an error: on slean's side it would run as if it were slean's (spec 040 FR53; perf-daemon,
/// Dec 13: the reference's `leanir` couldn't read slean's `.slean` files, and slean's ports of those tools went untested).
fn link_programs(own: &Path, stock: Option<&Path>, bin: &Path) -> Result<(), String> {
    let program = |from: &Path, name: &std::ffi::OsStr, is_stocks: bool| -> Result<(), String> {
        let to = bin.join(name);
        let at = |e: std::io::Error| format!("{}: {e}", to.display());
        // A link to slean's multi-call binary (spec 004 FR26) stays the same relative link, so that the tool resolves its own
        // executable as it does in the toolchain that ships (perf-daemon, Dec 12: a hard-linked `lake` hid that `current_exe()`
        // names `bin/lean` for a linked one).
        if let Ok(target) = std::fs::read_link(from)
            && target.components().count() == 1
        {
            return crate::fetch::symlink_any(&target, &to).map_err(at);
        }
        // Hard links (or copies): a program that finds its siblings from its own path must
        // find this directory's, and tests that copy `bin` elsewhere (pkg/lean-beam) must get
        // files, not links back to the reference toolchain.
        if std::fs::hard_link(from, &to).is_err() {
            return std::fs::copy(from, &to).map(|_| ()).map_err(at);
        }
        // spec 040 FR60: a reference file shares its inode with the installed toolchain
        // every run uses, so it is read-only: a test writing it fails instead of truncating
        // the original for everyone (Dec 15: the stock `lean` went to 0 bytes).
        if is_stocks {
            make_read_only(&to);
        }
        Ok(())
    };
    for (name, from) in entries(own)? {
        program(&from, &name, stock.is_none())?;
    }
    for (name, from) in stock.map_or(Ok(Vec::new()), entries)? {
        if bin.join(&name).symlink_metadata().is_ok() {
            continue;
        }
        let of = name.to_string_lossy();
        let of = of.strip_suffix(std::env::consts::EXE_SUFFIX).unwrap_or(&of);
        if !OF_STOCK.contains(&of) {
            return Err(format!(
                "stock Lean's toolchain has bin/{of}, and slean's {} hasn't: it runs neither as slean's nor as one of those that slean \
                 leaves out (spec 040 FR53)",
                own.display()
            ));
        }
        program(&from, &name, true)?;
    }
    Ok(())
}

/// Clears every write bit of `p` (and of every hard link to it).
fn make_read_only(p: &Path) {
    if let Ok(m) = std::fs::metadata(p) {
        let mut perm = m.permissions();
        if !perm.readonly() {
            perm.set_readonly(true);
            let _ = std::fs::set_permissions(p, perm);
        }
    }
}

/// The toolchain directory whose `lean` is slean, for commands outside Lean's test suite.
pub fn slean_toolchain(ctx: &Ctx, sl: &Slean) -> Result<PathBuf, String> {
    test_toolchain(ctx, Some(sl), None)
}

/// The layout of slean's test toolchain `bin` (spec 040 FR53), part of every slean-side result's
/// key so a layout change reruns slean's side only. 3: nothing of stock Lean's but what's named. 2: slean's own multi-call tools.
pub const TEST_BIN_LAYOUT: u64 = 3;

/// The version of how script items run and what a run records: bump it whenever that changes,
/// so cached results of the old way are never reused (spec 040 FR7). 12: a module's `.ir.sig` is recorded and its `.ir` and `.ir.sig` kept, to compare its IR up to the renumbering (spec 001 DEC-9). 11: slean's linked lake runs as a
/// link (perf-daemon, Dec 12). 10: both sides padded to
/// slean::ENV_SLOTS variables. 9: the trees moved to
/// side-ref/side-sln (build outputs embed their path).
pub const SCRIPT_KEY_VERSION: u64 = 13;

/// The same for command items. 9: a panic prints no backtrace. 8: running an executable records no build outputs (its build's, in
/// a setup step a second before, were taken for its own). 7: as script items' 12. 6: slean's linked lake runs as a link. 5: padded to
/// slean::ENV_SLOTS variables. 4: build outputs of
/// commands run in a copy are recorded, and
/// the key starts with the harness key.
pub const CMD_KEY_VERSION: u64 = 9;

/// The start of a result's key: its kind, the harness version, and the side's identity (the
/// toolchain, and for slean every variable of its environment: `Slean::with_env`).
pub fn harness_key(kind: &str, version: u64, side: H) -> KeyBuilder {
    let mut k = KeyBuilder::new(kind);
    k.u64(version).hash(side);
    k
}

/// spec 040 FR50: the variables an item of Lean's tests adds to slean's side. One of Lake's own asserts that the shared
/// libraries of precompiled modules lie in the build directory, which slean makes only under
/// `SLEAN_TUNE=precompile=clang` (spec 015 FR21; DIFFERENCES.md, "No native code from files"), and some that
/// modules' files are `.olean` ones ([`OLEAN_ITEMS`]). All others run as a user's builds do.
pub fn item_slean_env(id: &str) -> &'static [(&'static str, &'static str)] {
    match id {
        "tests/lake/tests/precompileLink" => &[("SLEAN_TUNE", "precompile=clang")],
        id if OLEAN_ITEMS.contains(&id) => &[("SLEAN_PACK", "0")],
        _ => &[],
    }
}

/// spec 040 FR53 (spec 017 FR45, DEC-6, DEC-10): the items of Lean's tests that assert `.olean`
/// files, or a module's `.trace`, by name (they `test -f`, `rm` or `cp` `M.olean`, grep
/// `olean.private` in setup files, check Lake's `.olean`-named cache entries, read or rewrite
/// `M.trace`, or link a program reading `.olean` files at run time):
/// slean's side writes `.olean` files for them (`SLEAN_PACK=0`), whatever the mode (perf-daemon,
/// Dec 13).
const OLEAN_ITEMS: &[&str] = &[
    "tests/pkg/rebuild",
    "tests/lake/tests/copyDep",
    "tests/lake/tests/failFast",
    "tests/lake/tests/globs",
    "tests/lake/tests/init",
    "tests/lake/tests/lean",
    "tests/lake/tests/ltar",
    "tests/lake/tests/module",
    "tests/lake/tests/noBuild",
    "tests/lake/tests/targets",
    "tests/lake/tests/driver",
    "tests/lake/tests/cache",
    "tests/lake/tests/cacheTransfer",
    "tests/lake/tests/ltarStable",
    "tests/lake/tests/srcChanged",
    "tests/pkg/user_attr_app",
    // Importers' IR lists name `P.ir` and `Dep.ir` files, which a native build keeps in `.slean`
    // files (its postponed modules' IR, `leanir`'s files, has `xtask lake-slean-check` step 11).
    "tests/lake/tests/moduleCodegen",
    // They read, rewrite or remove a module's `.trace` file, which a native build keeps in the
    // module's `.slean` (spec 017 DEC-10, spec 031 FR117; `xtask lake-slean-check` steps 3 and 10).
    "tests/lake/tests/query",
    "tests/lake/tests/trace",
];

/// spec 040 FR7: how a supplied tool's link target enters a script's key. A tool the oracle built
/// in its work directory enters by its path there (its version is in that path), so the key is
/// the same in every work directory; any other enters by its path.
fn tool_identity(work: &Path, target: &Path) -> String {
    target
        .strip_prefix(work)
        .unwrap_or(target)
        .to_string_lossy()
        .to_string()
}

/// Adds this machine and its user to a key: what a test says of them, addresses and names, is of no use on
/// another machine, where a cache was copied to. (A container's `machine-id` is empty.)
fn this_machine(k: &mut KeyBuilder) {
    for file in ["/etc/machine-id", "/proc/sys/kernel/hostname"] {
        k.str(&std::fs::read_to_string(file).unwrap_or_default());
    }
    #[cfg(unix)]
    k.u64(nix::unistd::getuid().as_raw().into());
}

/// What's the same for every script that `side` runs. The directory that its tests lie in is part of it: the files that a test writes hold
/// its path, so what another corpus kept of the same test (`lean-tests` for `lean-tests-smoke`) isn't what this one's side would write.
fn side_key(side: &ScriptSide) -> KeyBuilder {
    let mut k = harness_key("script", SCRIPT_KEY_VERSION, side.id);
    k.str(&side.tree.to_string_lossy());
    k
}

fn script_key(
    ctx: &Ctx,
    side: &ScriptSide,
    t: &ScriptTask,
    src_tree: &Path,
    item_env: &[(&str, &str)],
) -> Result<String, String> {
    let mut k = side_key(side);
    if !side.is_slean {
        // The reference side's padding variables (see `reference_padding`).
        k.u64(reference_padding_count(ctx));
    } else {
        for (var, value) in item_env {
            k.str(var).str(value);
        }
    }
    match &t.kind {
        ScriptKind::Pile { pile, file } => k.str("pile").str(&pile.to_string_lossy()).str(file),
        ScriptKind::Dir { dir } => k.str("dir").str(&dir.to_string_lossy()),
        ScriptKind::Lake { dir } => k.str("lake").str(&dir.to_string_lossy()),
    };
    for (addr, name) in &t.hosts {
        k.str(addr).str(name);
    }
    for (var, value) in &t.env {
        k.str("env").str(var).str(value);
    }
    this_machine(&mut k);
    // The supplied tools are part of the environment.
    if side.shim_bin.is_some() {
        k.str("diff-shim").u64(crate::diff_shim::VERSION);
    }
    // A tool the oracle built is keyed by its path inside the work directory, so another agent's
    // work directory can serve a copy of these results (spec 006 FR12 gives each agent its own).
    for tool in ["python3", "curl", "jq"] {
        let target = std::fs::read_link(side.tools_bin.join(tool)).unwrap_or_default();
        k.str(tool).str(&tool_identity(&ctx.work, &target));
    }
    for i in &t.inputs {
        k.str(&i.to_string_lossy());
        let p = src_tree.join(i);
        if p.exists() {
            k.hash(ctx.file_hash(&p)?);
        } else {
            k.str("missing");
        }
        // (both sides' copies of it have other lines than the file)
        for m in crate::corpora::lean_tests::more_time(i) {
            k.str(m.has).str(m.given);
        }
    }
    Ok(k.finish().hex())
}

/// What the reference side gets so that it has as many environment variables as slean's side
/// (code that reads the whole environment, like `IO.getEnv`'s map, charges heartbeats for
/// every variable): with `trace`, a throwaway `SLEAN_INTERNAL_TRACE` (slean's side gets a real one), and
/// one `SLEAN_PAD_<i>` per extra variable of slean's. The reference ignores them all; its
/// results are keyed on [`reference_padding_count`].
pub fn reference_padding(ctx: &Ctx, trace: bool) -> Vec<(String, String)> {
    let mut v = vec![];
    if trace {
        v.push((
            "SLEAN_INTERNAL_TRACE".to_string(),
            ctx.work
                .join("tmp")
                .join("trace")
                .join("reference.txt")
                .to_string_lossy()
                .to_string(),
        ));
    }
    for i in 0..reference_padding_count(ctx) {
        v.push((format!("SLEAN_PAD_{i}"), "0".to_string()));
    }
    v
}

/// The number of padding variables [`reference_padding`] adds: as many variables as slean's
/// side has (its switches plus its own padding, `slean::ENV_SLOTS` in all), whatever slean's
/// environment holds, so the reference's results stay valid across slean environments.
pub fn reference_padding_count(ctx: &Ctx) -> u64 {
    let own = ctx.slean.as_ref().map_or(0, |s| s.env.len());
    own.max(crate::slean::ENV_SLOTS) as u64
}

/// A failed slean run that produced nothing in almost no CPU time: a transient start-up failure
/// (a race under heavy load, a killed process). It is never cached, a cached one
/// is not served, and the run is tried once more (spec 040 FR32; tactics and docstring, Dec 10:
/// such a failure was cached and served as a permanent fail until `--rerun`).
fn transient(is_slean: bool, r: &ScriptRun) -> bool {
    is_slean
        && !r.exit.limit()
        && r.exit != Exit::Code(0)
        && r.produced.as_deref().is_none_or(|p| p.trim().is_empty())
        && r.usage.user_s < 0.5
}

/// spec 040 FR61: the least time slean gets for a test, and how many times the reference's.
pub const MIN_TEST_TIMEOUT: Duration = Duration::from_secs(300);
pub const REFERENCE_TIME_FACTOR: f64 = 20.0;

/// spec 040 FR61: slean's time limit for a test the reference ran in `reference_wall_s`: the
/// test's own `limit`, but no more than 20 times the reference's time and no less than five
/// minutes (Dec 15: a rare hang of a test stock Lean runs in 4 s held a whole run for
/// the full 30 minutes). A build with AddressSanitizer (`sanitizer`) gets all of `limit`: it needs 459 s for
/// `elab_bench/verina.lean`, which slean's release has done in 7.9 s and stock Lean in 7.5.
pub fn bounded_timeout(limit: Duration, reference_wall_s: f64, sanitizer: bool) -> Duration {
    if sanitizer {
        return limit;
    }
    let scaled = Duration::from_secs_f64((reference_wall_s.max(0.0)) * REFERENCE_TIME_FACTOR);
    limit.min(scaled.max(MIN_TEST_TIMEOUT))
}

/// spec 040 FR48: whether a cached script run is served again: not a transient slean failure,
/// and on the slean side not a failed test at all (a failure of one run, another run's
/// interference or a loaded box, would otherwise be served again for the same binary; runtime
/// and compiler-ir, Dec 13). A slean failure that is real fails again when run anew.
fn reusable(is_slean: bool, r: &ScriptRun) -> bool {
    !transient(is_slean, r) && !(is_slean && r.exit != Exit::Code(0))
}

/// spec 040 FR48: whether the reference failed or didn't end where slean ended well: it runs once more then, since it can lack time as
/// slean can (Dec 24: two of Lean's `bv_decide` tests, whose solver gets 10 s, on a machine with 640 processes at once). What the
/// second run shows is kept in the first one's place; one that fails again is asked again by the next run, too.
fn the_reference_alone_failed(reference: &Exit, slean: &Exit) -> bool {
    *reference != Exit::Code(0) && *slean == Exit::Code(0)
}

fn run_script(
    ctx: &Ctx,
    side: &ScriptSide,
    item: &Item,
    t: &ScriptTask,
    src_tree: &Path,
) -> Result<ScriptRun, String> {
    let r = run_script_once(ctx, side, item, t, src_tree, false)?;
    // A crash is never retried away (spec 040 FR34): only a quick empty failure is.
    if transient(side.is_slean, &r) && !(side.is_slean && crashed(&r)) {
        return run_script_once(ctx, side, item, t, src_tree, false);
    }
    Ok(r)
}

/// spec 040 FR58: takes away what `lake` built below `dir`, a test's own directory. A test that runs there once more would find it, `lake`
/// would say "Replayed" and write nothing, and each file would count as written by the other side alone (Dec 25: all eight of
/// `misc_dir/server_project`). Lean's tests come without any.
fn without_builds(dir: &Path) -> Result<(), String> {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        if !e.file_type().is_ok_and(|t| t.is_dir()) {
            continue;
        }
        match e.file_name() == ".lake" {
            true => crate::fetch::remove_tree(&e.path())?,
            false => without_builds(&e.path())?,
        }
    }
    Ok(())
}

fn run_script_once(
    ctx: &Ctx,
    side: &ScriptSide,
    item: &Item,
    t: &ScriptTask,
    src_tree: &Path,
    fresh: bool,
) -> Result<ScriptRun, String> {
    let ns = if side.is_slean {
        "slean-script"
    } else {
        "reference-script"
    };
    let item_env = item_slean_env(&item.id);
    let key = script_key(ctx, side, t, src_tree, item_env)?;
    if !fresh
        && let Some(r) = ctx.cache.get::<ScriptRun>(ns, &key)
        && reusable(side.is_slean, &r)
    {
        return Ok(r);
    }
    if let ScriptKind::Dir { dir } | ScriptKind::Lake { dir } = &t.kind {
        without_builds(&side.tree.join(dir))?;
    }
    let with_env = side.tree.join("tests").join("with_oracle_env.sh");
    // The side's toolchain first, then the supplied tools, then elan (some tests need it), then
    // the oracle's PATH.
    let mut path = std::ffi::OsString::from(&side.bin);
    if let Some(shim) = &side.shim_bin {
        path.push(":");
        path.push(shim);
    }
    path.push(":");
    path.push(&side.tools_bin);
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
    // spec 040 FR101: what it costs, whatever else the machine does. (`perf stat` starts a program with
    // SIGWINCH blocked, which Lean's tests of signals send themselves: they are not counted.)
    let of_signals = |i: &PathBuf| names_a_signal(&side.tree.join(i));
    spec.perf = process::perf_here() && !t.inputs.iter().any(of_signals);
    if matches!(t.kind, ScriptKind::Lake { .. }) {
        spec = spec.env("LAKE", "lake");
    }
    // spec 040 FR99: a Lake artifact cache of the run's own, in the side's tree (whose path reads
    // the same on both sides): with the machine's, what an earlier run built came back from the
    // cache, and stock Lake's second run of a test failed (Dec 21, tests/lake/tests/moduleCodegen).
    let lake_cache = side.tree.join(format!(".lake-cache-{key}"));
    let _ = std::fs::remove_dir_all(&lake_cache);
    spec = spec.env("LAKE_CACHE_DIR", &lake_cache);
    for (k, v) in &side.vars {
        spec = spec.env(k, v);
    }
    for (k, v) in &t.env {
        spec = spec.env(k, v);
    }
    let trace = ctx
        .work
        .join("tmp")
        .join("trace")
        .join(format!("{}-{key}.txt", std::process::id()));
    if side.is_slean {
        std::fs::create_dir_all(trace.parent().unwrap()).map_err(|e| e.to_string())?;
        let _ = std::fs::remove_file(&trace);
        spec = spec.env("SLEAN_INTERNAL_TRACE", &trace);
        if let Some(sl) = &ctx.slean {
            spec = sl.apply_with(spec, item_env);
        }
    } else {
        for (k, v) in reference_padding(ctx, true) {
            spec = spec.env(k, v);
        }
    }
    if !t.hosts.is_empty() {
        // The machine's /etc/hosts plus the names the test needs.
        let mut hosts = std::fs::read_to_string("/etc/hosts").unwrap_or_default();
        if !hosts.ends_with('\n') && !hosts.is_empty() {
            hosts.push('\n');
        }
        for (addr, name) in &t.hosts {
            hosts.push_str(&format!("{addr} {name}\n"));
        }
        let file = ctx
            .work
            .join("tmp")
            .join("hosts")
            .join(format!("{key}.hosts"));
        crate::cache::write_atomic(&file, hosts.as_bytes())?;
        spec.hosts_file = Some(file);
    }
    let log = ctx.log(ns, &item.id);
    std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
    // Build outputs written from now on, in the test's directory (for a test of a pile, only
    // the files named after it: the pile's other tests share the directory).
    let (out_dir, out_stem) = match &t.kind {
        ScriptKind::Pile { pile, file } => (
            side.tree.join(pile),
            Path::new(file)
                .file_stem()
                .map(|s| s.to_string_lossy().to_string())
                .unwrap_or_default(),
        ),
        ScriptKind::Dir { dir } | ScriptKind::Lake { dir } => (side.tree.join(dir), String::new()),
    };
    let before = written(&out_dir, &out_stem);
    let o = process::run(&spec, &log)?;
    let _ = std::fs::remove_dir_all(&lake_cache);
    // spec 040 FR62: a timed-out run's process stacks go with its log.
    let stacks_file = spec.cwd.join(process::TIMEOUT_STACKS_FILE);
    let stacks = std::fs::read_to_string(&stacks_file).ok();
    let _ = std::fs::remove_file(&stacks_file);
    // The slean tree's path in its outputs reads as the reference tree's (same length).
    let tree_paths = (side.is_slean && side.tree.file_name().is_some_and(|n| n == SLEAN_TREE))
        .then(|| {
            (
                side.tree.to_string_lossy().to_string(),
                side.tree
                    .with_file_name(REFERENCE_TREE)
                    .to_string_lossy()
                    .to_string(),
            )
        });
    let artifacts = collect_artifacts(
        &out_dir,
        &before,
        &out_stem,
        tree_paths
            .as_ref()
            .map(|(s, r)| (s.as_bytes(), r.as_bytes())),
    );
    let produced = t
        .produced
        .as_ref()
        .and_then(|p| std::fs::read(side.tree.join(p)).ok())
        .map(|b| String::from_utf8_lossy(&b).to_string());
    let traced = ctx.slean.as_ref().is_some_and(|s| s.traces);
    let exercised =
        !side.is_slean || !traced || std::fs::metadata(&trace).is_ok_and(|m| m.len() > 0);
    let _ = std::fs::remove_file(&trace);
    let full_log = String::from_utf8_lossy(&std::fs::read(&log).unwrap_or_default()).to_string();
    let declined = if side.is_slean {
        decline_marker(produced.as_deref().unwrap_or("")).or_else(|| decline_marker(&full_log))
    } else {
        None
    };
    let log_tail = read_tail(&log, 6000);
    let r = ScriptRun {
        exit: o.exit,
        usage: o.usage,
        produced,
        log: match stacks {
            Some(s) if matches!(o.exit, Exit::Timeout | Exit::Deadlock) => {
                format!(
                    "{log_tail}\n--- {}: the stacks of its processes ---\n{s}",
                    o.exit
                )
            }
            _ => log_tail,
        },
        exercised,
        declined,
        artifacts,
    };
    // spec 040 FR34: a crashed slean run (a signal: segfault, abort, panic) is a failure, never a
    // flake: it goes to the crash log and is not cached, so every rerun collects another sample.
    // (`o.crashed`: a process of it said so, whatever the test made of that.)
    let crashed = side.is_slean && crashed(&r);
    if crashed {
        log_crash(ctx, &item.id, side, &r);
    }
    if !crashed && !o.crashed && cacheable(side.is_slean, &r, cpus()) {
        ctx.cache.put(ns, &key, &r)?;
    }
    Ok(r)
}

/// Whether the file `p` speaks of signals.
fn names_a_signal(p: &Path) -> bool {
    std::fs::read_to_string(p).is_ok_and(|t| t.to_lowercase().contains("signal"))
}

/// Whether a slean script run crashed: killed by a signal, a child the script reports killed by one
/// (exit status 129..=159), or a crash message in its log or output.
fn crashed(r: &ScriptRun) -> bool {
    let text = format!("{}\n{}", r.log, r.produced.as_deref().unwrap_or(""));
    matches!(r.exit, Exit::Signal(_))
        || matches!(r.exit, Exit::Code(c) if (129..=159).contains(&c))
        || [
            "Segmentation fault",
            "core dumped",
            "Rust panic in thread",
            "Aborted",
        ]
        .iter()
        .any(|m| text.contains(m))
}

/// Appends a crash to `<work>/crashes.jsonl`: time, item, slean binary, exit and the log's end
/// (its backtrace when slean printed one), for the oracle to route to the owner.
fn log_crash(ctx: &Ctx, id: &str, side: &ScriptSide, r: &ScriptRun) {
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let tail: String = r
        .log
        .chars()
        .rev()
        .take(3000)
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();
    let line = serde_json::json!({
        "time": now,
        "item": id,
        "slean": side.bin.display().to_string(),
        "exit": format!("{:?}", r.exit),
        "log_tail": tail,
    });
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(ctx.work.join("crashes.jsonl"))
    {
        let _ = writeln!(f, "{line}");
    }
}

fn check_script(
    ctx: &Ctx,
    item: &Item,
    t: &ScriptTask,
    src_tree: &Path,
    reference: &ScriptSide,
    slean_side: Option<&ScriptSide>,
) -> Result<ItemResult, String> {
    let mut r = run_script(ctx, reference, item, t, src_tree)?;
    // spec 040 FR61: slean's run is bounded by the reference's time, not only by the test's.
    let ts = &ScriptTask {
        timeout: bounded_timeout(
            t.timeout,
            r.usage.wall_s,
            ctx.slean.as_ref().is_some_and(|s| s.sanitizer),
        ),
        ..t.clone()
    };
    let s = match slean_side {
        Some(side) => Some(run_script(ctx, side, item, ts, src_tree)?),
        None => None,
    };
    if let Some(s) = &s
        && the_reference_alone_failed(&r.exit, &s.exit)
    {
        r = run_script_once(ctx, reference, item, t, src_tree, true)?;
    }
    let mut res = ItemResult {
        reference_ok: Some(r.exit == Exit::Code(0)),
        reference_usage: Some(r.usage),
        ..ItemResult::new(&item.id, Mode::Elab)
    };
    if r.exit != Exit::Code(0) {
        res.reference_detail = format!(
            "the reference fails Lean's own test ({}): {}",
            r.exit,
            slean::truncate(r.log.trim(), 1500)
        );
    }
    let (Some(side), Some(s)) = (slean_side, s) else {
        return Ok(res);
    };
    res.slean_usage = Some(s.usage);
    res.status = if s.exit.limit() {
        Status::Timeout
    } else if let Some(reason) = s.declined.clone() {
        res.decline_reason = Some(reason);
        Status::Declined
    } else if !s.exercised {
        // The test passed or failed without slean: Lake or a script ran another tool.
        res.decline_reason = Some(NOT_RUN.into());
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
        // The test passes; the build outputs it wrote must be the reference's (byte for byte, or
        // the same modules: spec 040 FR58).
        let store = ctx.work.join("olean-store");
        let mut diffs = artifact_differences_in(&r.artifacts, &s.artifacts, &store);
        if diffs.differ.iter().any(|d| d.ends_with(NOT_COMPARED)) {
            // A side ran before its parts were kept: both run again, once, keeping them.
            let r2 = run_script_once(ctx, reference, item, t, src_tree, true)?;
            let s2 = run_script_once(ctx, side, item, ts, src_tree, true)?;
            diffs = if (&r2.exit, &s2.exit) == (&r.exit, &s.exit) {
                artifact_differences_in(&r2.artifacts, &s2.artifacts, &store)
            } else {
                Differences {
                    differ: vec![format!(
                        "not compared: run again, the reference ended with {} ({} before) and slean with {} ({} before)",
                        r2.exit, r.exit, s2.exit, s.exit
                    )],
                    explained: vec![],
                }
            };
        }
        let Differences {
            differ: diffs,
            explained,
        } = diffs;
        if diffs.is_empty() {
            // spec 028 DEC-9: a module that differs only in explained ways passes, saying so.
            if !explained.is_empty() {
                res.explained = Some(explained.join("; "));
            }
            Status::Pass
        } else {
            let n = diffs.len();
            res.detail = format!(
                "the test passes, but its build outputs differ from the reference's ({n} file(s)):\n{}",
                diffs.into_iter().take(20).collect::<Vec<_>>().join("\n")
            );
            Status::Fail
        }
    } else {
        // spec 040 FR45 (spec 001 FR4, DEC-6): the kernel's error wording at the same rejection
        // positions, and its deterministic timeouts, don't fail a test of Lean's suite; a kernel
        // rejection on one side only (accept against reject) always does.
        let kernel = match (&r.produced, &s.produced) {
            (Some(a), Some(b)) => crate::normalize::kernel_comparison(a, b),
            _ => crate::normalize::KernelComparison::Differs,
        };
        let diff = match (&r.produced, &s.produced) {
            (Some(a), Some(b)) => crate::normalize::line_diff(a, b, 60),
            _ => String::new(),
        };
        match kernel {
            crate::normalize::KernelComparison::KernelCounters => {
                res.detail = format!(
                    "the kernel's diagnostics counters differ (spec 040 FR45, spec 001 DEC-6; - reference, + slean):\n{diff}"
                );
                Status::Pass
            }
            crate::normalize::KernelComparison::KernelWording => {
                res.detail = format!(
                    "{} (spec 040 FR45; - reference, + slean):\n{diff}",
                    crate::normalize::KERNEL_WORDING
                );
                Status::Pass
            }
            crate::normalize::KernelComparison::KernelTimeout => {
                res.decline_reason = Some(
                    "deferred: kernel heartbeat (only the kernel's resource limits differ, its deterministic timeouts or its recursion depth; spec 040 FR45)"
                        .into(),
                );
                res.detail = format!("(- reference, + slean):\n{diff}");
                Status::Declined
            }
            _ => {
                res.detail = match (&r.produced, &s.produced) {
                    (Some(a), Some(b)) if a != b => format!(
                        "output differs from the reference's (- reference, + slean):\n{diff}"
                    ),
                    _ => format!(
                        "the test fails ({}): {}",
                        s.exit,
                        // (enough of it for an entry of data/differences.txt to be held against: 4.37's tests/pkg/leanchecker says 4.7 KB)
                        slean::truncate(s.log.trim(), 6000)
                    ),
                };
                Status::Fail
            }
        }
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
        reference_ok: Some(true),
        ..ItemResult::new(&item.id, Mode::Decls)
    };
    let Some(sl) = &ctx.slean else {
        return Ok(res);
    };
    let ref_hash = ctx.file_hash(&t.reference)?;
    let mut k = KeyBuilder::new("slean-export");
    // 4: stock Lean's core too. 3: slean's `leanexport`. 2: the sysroot and PATH of its toolchain.
    k.u64(4).hash(sl.id).hash(ref_hash);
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
    // Stock Lean's core too: a toolchain of slean's has its own, some of whose proofs are others.
    let core = ctx.reference.dir.join("lib").join("lean");
    let lean_path = std::env::join_paths(t.lean_path.iter().chain([&core]));
    let lean_path = lean_path.map_err(|e| e.to_string())?;
    // slean's `leanexport` finds modules through LEAN_PATH, then in its toolchain, whose `lean` it asks for (its `bin` comes first on PATH, as for the reference's).
    let toolchain = ctx.slean_toolchain()?;
    let path = toolchain::path_with(&toolchain.join("bin"));
    let mut spec = sl
        .apply(toolchain::clean_env(Spec::new(
            toolchain.join("bin").join("leanexport"),
            &ctx.work,
        )))
        .args(&t.modules)
        .env("LEAN_PATH", lean_path)
        .env("LEAN_SYSROOT", &toolchain)
        .env("PATH", path)
        .timeout(t.timeout);
    if !t.constants.is_empty() {
        spec = spec.arg("--").args(&t.constants);
    }
    // stdout is the export; stderr goes to a log.
    let log = ctx.log("slean-decls", &item.id);
    std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
    let o = run_split(&spec, &out, &log)?;
    let log_text = read_tail(&log, 4000);
    let run = if o.exit.limit() {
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
                "leanexport: {}: {}",
                o.exit,
                slean::truncate(log_text.trim(), 600)
            ),
            decline_reason: None,
            usage: o.usage,
        }
    } else if crate::hash::file(&out)? == ctx.file_hash(&t.reference)? {
        // Byte for byte the reference's export: equal declarations without parsing either
        // (a Mathlib export is 6 GB).
        DeclsRun {
            status: Status::Pass,
            detail: "byte for byte the reference's export".into(),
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
    if o.may_be_kept() {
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
        "{} identical, {} different, {} theorems with another proof, {} only in the reference, {} only in slean's",
        c.same,
        c.different.len(),
        c.other_proofs.len(),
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
pub(crate) struct CmdRun {
    /// A setup step that failed, and why.
    setup_error: Option<String>,
    pub(crate) exit: Exit,
    usage: Usage,
    pub(crate) output: String,
    /// slean ran (always true on the reference side).
    exercised: bool,
    /// Build outputs the command wrote in its fresh copy (relative path → hash); empty for a
    /// command run in place.
    #[serde(default)]
    artifacts: BTreeMap<String, String>,
}

/// Lake's output with build times removed and its lines sorted: jobs finish in any order.
/// The version of [`normalize_lake`], in the keys of cached Lake outputs (2: job indices).
const LAKE_NORMALIZATION: u64 = 2;

pub fn normalize_lake(text: &str) -> String {
    let mut lines: Vec<String> = text
        .lines()
        .map(|l| strip_job_index(&strip_lake_time(l)))
        .collect();
    lines.sort();
    lines.join("\n")
}

/// `✔ [3/5] Built X` → `✔ [?/5] Built X`: a job's index is its completion order, which parallel
/// jobs make nondeterministic (the reference against itself differs there); the total is kept.
/// Only job lines (a status glyph, then the index) are touched.
fn strip_job_index(line: &str) -> String {
    for glyph in ["✔", "⚠", "✖", "ℹ"] {
        let Some(rest) = line.strip_prefix(glyph).and_then(|r| r.strip_prefix(" [")) else {
            continue;
        };
        let Some((index, after)) = rest.split_once('/') else {
            return line.to_string();
        };
        let Some((total, tail)) = after.split_once(']') else {
            return line.to_string();
        };
        let digits = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_digit());
        if digits(index) && digits(total) {
            return format!("{glyph} [?/{total}]{tail}");
        }
        return line.to_string();
    }
    line.to_string()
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

/// The `bin` directory of a side for command items, and the side's identity.
pub fn cmd_side(ctx: &Ctx, slean_side: bool) -> Result<(PathBuf, H), String> {
    Ok(match (&ctx.slean, slean_side) {
        (Some(sl), true) => (
            ctx.slean_toolchain()?.join("bin"),
            KeyBuilder::new("slean-side")
                .hash(sl.id)
                .hash(ctx.reference_id)
                .finish(),
        ),
        _ => (ctx.reference.dir.join("bin"), ctx.reference_id),
    })
}

/// The directory a command item runs in on one side: a fresh copy of its directory, or the
/// directory itself.
pub fn cmd_dir(ctx: &Ctx, item: &Item, t: &CmdTask, slean_side: bool) -> Result<PathBuf, String> {
    if !t.copy {
        return Ok(t.dir.clone());
    }
    let safe: String = item
        .id
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let side =
        ctx.work
            .join("runs")
            .join("cmd")
            .join(if slean_side { "slean" } else { "reference" });
    static PRUNED: std::sync::OnceLock<()> = std::sync::OnceLock::new();
    PRUNED.get_or_init(|| {
        for d in stale_run_dirs(&side, process_alive) {
            let _ = crate::fetch::remove_tree(&d);
        }
    });
    let d = side.join(std::process::id().to_string()).join(safe);
    crate::fetch::remove_tree(&d)?;
    crate::fetch::copy_tree(&t.dir, &d, &[".lake"])?;
    Ok(d)
}

/// spec 040 FR49: the directory for random programs of the seed `seed`, which `corpus` writes: two runs of other seeds at once don't write over each
/// other's. Those that no run has taken for a day go.
pub fn dir_of_seed(ctx: &Ctx, corpus: &str, seed: u64) -> Result<PathBuf, String> {
    let root = ctx.work.join(corpus);
    let dir = root.join(format!("seed-{seed}"));
    let made = std::fs::create_dir_all(&dir).and_then(|()| std::fs::write(dir.join(TAKEN), ""));
    made.map_err(|e| format!("{}: {e}", dir.display()))?;
    for old in untaken(&root, std::time::SystemTime::now()) {
        crate::fetch::remove_tree(&old)?;
    }
    Ok(dir)
}

/// The file in a directory of [`dir_of_seed`] whose time is that of the last run that took it.
const TAKEN: &str = "taken";

/// The directories in `root` that no run has taken in the day before `now`; for one without [`TAKEN`], as they were until Dec 27, by its own time.
fn untaken(root: &Path, now: std::time::SystemTime) -> Vec<PathBuf> {
    let time = |p: &Path| std::fs::metadata(p).and_then(|m| m.modified()).ok();
    let day = Duration::from_secs(24 * 3600);
    let entries = std::fs::read_dir(root).into_iter().flatten().flatten();
    let old = |d: &PathBuf| {
        let taken = time(&d.join(TAKEN)).or_else(|| time(d));
        taken.is_some_and(|t| now.duration_since(t).is_ok_and(|age| age > day))
    };
    let mut old: Vec<PathBuf> = entries.map(|e| e.path()).filter(old).collect();
    old.sort();
    old
}

/// spec 040 FR49: the per-process run directories under `side` (`<pid>/`, one per oracle run, so
/// that concurrent runs of one item don't share a tree) whose process is gone: each run prunes
/// them once, keeping the live runs' and its own.
fn stale_run_dirs(side: &Path, alive: impl Fn(u32) -> bool) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(side)
        .map(|rd| {
            rd.flatten()
                .filter(|e| {
                    e.file_name()
                        .to_str()
                        .and_then(|n| n.parse::<u32>().ok())
                        .is_some_and(|pid| pid != std::process::id() && !alive(pid))
                })
                .map(|e| e.path())
                .collect()
        })
        .unwrap_or_default();
    v.sort();
    v
}

/// spec 040 FR49: the directories of logs in `all` whose process is gone and that got their last file or directory a day ago or more: until
/// then somebody may look why something failed.
fn old_logs(all: &Path, now: std::time::SystemTime, alive: impl Fn(u32) -> bool) -> Vec<PathBuf> {
    let old = untaken(all, now);
    let gone = stale_run_dirs(all, alive).into_iter();
    gone.filter(|d| old.contains(d)).collect()
}

/// Whether process `pid` runs (Linux's /proc; elsewhere every process counts as running, so
/// nothing is pruned).
fn process_alive(pid: u32) -> bool {
    !Path::new("/proc/self").exists() || Path::new(&format!("/proc/{pid}")).exists()
}

/// One step of a command item on one side (`bin` from [`cmd_side`], `dir` from [`cmd_dir`]).
pub fn cmd_step_spec(t: &CmdTask, s: &Step, bin: &Path, dir: &Path) -> Result<Spec, String> {
    let program = match &s.program {
        Program::Tool(Tool::Lean) => bin.join("lean"),
        Program::Tool(Tool::Lake) => bin.join("lake"),
        Program::Exe(p) => dir.join(p),
    };
    let path = toolchain::path_with(bin);
    // (a panic's backtrace is the native stack, another one in each `lean`)
    let mut spec = toolchain::clean_env(Spec::new(program, dir))
        .args(&s.args)
        .env("PATH", path)
        .env("LEAN_BACKTRACE", "0")
        .timeout(t.timeout);
    if !t.lean_path.is_empty() {
        spec = spec.env(
            "LEAN_PATH",
            std::env::join_paths(&t.lean_path).map_err(|e| e.to_string())?,
        );
    }
    Ok(spec)
}

/// With `fresh` skipping a cached result; also whether the result came from the cache.
pub(crate) fn run_cmd_side_with(
    ctx: &Ctx,
    item: &Item,
    t: &CmdTask,
    slean_side: bool,
    fresh: bool,
) -> Result<(CmdRun, bool), String> {
    let (bin, side_id) = cmd_side(ctx, slean_side)?;
    let mut k = harness_key("cmd", CMD_KEY_VERSION, side_id);
    this_machine(&mut k);
    k.u64(if slean_side {
        TEST_BIN_LAYOUT
    } else {
        reference_padding_count(ctx)
    })
    .str(&item.id)
    .str(&t.dir.to_string_lossy())
    .u64(t.copy as u64)
    .u64(match t.output {
        OutputMode::Lake => LAKE_NORMALIZATION,
        OutputMode::Exact | OutputMode::Questions | OutputMode::Room => 0,
        OutputMode::Exit => u64::MAX,
    })
    .u64(t.timeout.as_secs());
    for p in &t.lean_path {
        k.str(&p.to_string_lossy());
    }
    for s in t.setup.iter().chain(std::iter::once(&t.step)) {
        k.str(&step_string(s));
    }
    // The variables the item adds to slean's side (`item_slean_env`).
    if slean_side {
        for (var, value) in item_slean_env(&item.id) {
            k.str(var).str(value);
        }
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
    if !fresh && let Some(r) = ctx.cache.get::<CmdRun>(ns, &key) {
        return Ok((r, true));
    }
    let dir = cmd_dir(ctx, item, t, slean_side)?;
    let trace = ctx
        .work
        .join("tmp")
        .join("trace")
        .join(format!("{}-{key}.txt", std::process::id()));
    std::fs::create_dir_all(trace.parent().unwrap()).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&trace);
    let mk = |s: &Step| -> Result<Spec, String> {
        let spec = cmd_step_spec(t, s, &bin, &dir)?;
        Ok(match (&ctx.slean, slean_side) {
            (Some(sl), true) => {
                // The item's own variables take padding slots (`Slean::apply_with`).
                sl.apply_with(
                    spec.env("SLEAN_INTERNAL_TRACE", &trace),
                    item_slean_env(&item.id),
                )
            }
            _ => reference_padding(ctx, true)
                .into_iter()
                .fold(spec, |s, (k, v)| s.env(k, v)),
        })
    };
    let log = ctx.log(ns, &item.id);
    std::fs::create_dir_all(log.parent().unwrap()).map_err(|e| e.to_string())?;
    let read = |p: &Path| -> String {
        let text = String::from_utf8_lossy(&std::fs::read(p).unwrap_or_default()).to_string();
        // A copy's own path differs between the sides.
        text.replace(&dir.to_string_lossy().to_string(), "<dir>")
    };
    // A step that runs `lean` itself runs the binary under test; otherwise (Lake, a compiled
    // program) slean's trace must show that it ran, unless the binary does not trace (it is
    // not slean).
    let direct = matches!(t.step.program, Program::Tool(Tool::Lean));
    let traced = ctx.slean.as_ref().is_some_and(|s| s.traces);
    let exercised = |_: ()| {
        !slean_side || direct || !traced || std::fs::metadata(&trace).is_ok_and(|m| m.len() > 0)
    };
    let (mut run, mut kept) = (None, true);
    for (i, s) in t.setup.iter().enumerate() {
        let slog = log.with_extension(format!("setup{i}.log"));
        let o = process::run(&mk(s)?, &slog)?;
        kept &= o.may_be_kept();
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
                artifacts: BTreeMap::new(),
            });
            break;
        }
    }
    let run = match run {
        Some(r) => r,
        None => {
            // An executable builds nothing.
            let builds = t.copy && matches!(t.step.program, Program::Tool(_));
            let before = builds.then(|| written(&dir, ""));
            // spec 040 FR101, FR121: what it costs, whatever else the machine does.
            let mut step = mk(&t.step)?;
            step.perf = process::perf_here();
            let o = process::run(&step, &log)?;
            kept &= o.may_be_kept();
            let raw = read(&log);
            CmdRun {
                setup_error: None,
                exit: o.exit,
                usage: o.usage,
                output: match t.output {
                    OutputMode::Exact | OutputMode::Questions | OutputMode::Room => raw,
                    OutputMode::Lake => normalize_lake(&raw),
                    OutputMode::Exit => String::new(),
                },
                exercised: exercised(()),
                // What the compared step wrote.
                artifacts: before.map_or_else(BTreeMap::new, |before| {
                    collect_artifacts(&dir, &before, "", None)
                }),
            }
        }
    };
    let _ = std::fs::remove_file(&trace);
    if kept {
        ctx.cache.put(ns, &key, &run)?;
    }
    Ok((run, false))
}

/// What a run took, `None` of one that a limit ended: it says nothing of how long the whole takes.
fn whole(run: &CmdRun) -> Option<Usage> {
    (!run.exit.limit()).then_some(run.usage)
}

/// How a question's line ends that says no more than this ([`OutputMode::Questions`]).
const AT_THE_LIMIT: &str = " comes to the limit of heartbeats";

/// spec 027 FR71: the questions that one side alone says [`AT_THE_LIMIT`] of: the two don't count alike (spec 001 FR5); and those whose two
/// lines differ as `is_known` of them. `None` where the outputs differ by anything else.
fn questions_apart(
    reference: &str,
    slean: &str,
    is_known: impl Fn(&str, &str) -> bool,
) -> Option<[Vec<String>; 2]> {
    let [mut apart, mut known] = [vec![], vec![]];
    let (mut ours, mut theirs) = (slean.lines(), reference.lines());
    loop {
        let (a, b) = match (theirs.next(), ours.next()) {
            (None, None) => return Some([apart, known]),
            (a, b) => (a?, b?),
        };
        if a == b {
            continue;
        }
        if is_known(a, b) {
            known.push(format!("{b}, and the reference {a}"));
            continue;
        }
        let (question, other, who) = match [a, b].map(|l| l.strip_suffix(AT_THE_LIMIT)) {
            [Some(q), None] => (q, b, "the reference"),
            [None, Some(q)] => (q, a, "slean"),
            _ => return None,
        };
        other.strip_prefix(question)?.strip_prefix(" says ")?;
        apart.push(format!("{question}: {who} alone"));
    }
}

/// The questions for which [`questions_apart`] is `None`, by their names; none where the two haven't been asked the same.
fn questions_wrong(
    reference: &str,
    slean: &str,
    is_known: impl Fn(&str, &str) -> bool,
) -> Vec<String> {
    let name = |line: &str| {
        let ends = line.find(" says ").or_else(|| line.find(AT_THE_LIMIT));
        ends.map(|at| line[..at].to_string())
    };
    if reference.lines().map(name).ne(slean.lines().map(name)) {
        return vec![];
    }
    let of_each = reference.lines().zip(slean.lines());
    let wrong = of_each.filter(|(a, b)| questions_apart(a, b, &is_known).is_none());
    wrong.filter_map(|(a, _)| name(a)).collect()
}

/// Whether two runs of a command say the same.
fn same_answer(a: &CmdRun, b: &CmdRun) -> bool {
    a.setup_error.is_none()
        && b.setup_error.is_none()
        && a.exit == b.exit
        && crate::normalize::same_output(&a.output, &b.output)
}

/// spec 040 FR48: whether the reference runs a command once more before slean's answer counts as another one: where it alone failed, and
/// where its answer is a `kept` one, which can be a slow run's of a test that goes by the clock (md-block, Dec 24: red by itself, too,
/// until the cache was emptied). What it says then counts, and is kept.
fn asked_again(reference: &CmdRun, kept: bool, slean: &CmdRun) -> bool {
    the_reference_alone_failed(&reference.exit, &slean.exit)
        || kept && !same_answer(reference, slean)
}

/// Which of the reference's two answers counts: the second one, but where that one only ran out of its time or its memory (md-block: then the
/// item would say so in the place of what differs).
fn the_answer(first: CmdRun, again: CmdRun) -> CmdRun {
    if again.exit.limit() { first } else { again }
}

/// spec 040 FR132: whether slean takes the file ([`OutputMode::Room`]), and stock Lean where that decides something.
fn check_room(ctx: &Ctx, item: &Item, t: &CmdTask) -> Result<ItemResult, String> {
    // (that stock Lean refuses a file is an answer here)
    let mut res = ItemResult {
        reference_ok: Some(true),
        ..ItemResult::new(&item.id, Mode::Elab)
    };
    if ctx.slean.is_none() {
        return Ok(res);
    }
    let mut reference = None;
    let mut answer = |s: &CmdRun| {
        crate::corpora::near_limits::judge(&item.id, s.exit, || {
            let r = run_cmd_side_with(ctx, item, t, false, false)?.0;
            reference = whole(&r);
            Ok(r.exit)
        })
    };
    let (mut s, kept) = run_cmd_side_with(ctx, item, t, true, false)?;
    let mut said = answer(&s)?;
    // (as of every other item: a kept answer that's wrong counts only if it's so again)
    if kept && said.0 != Status::Pass {
        s = run_cmd_side_with(ctx, item, t, true, true)?.0;
        said = answer(&s)?;
    }
    (res.slean_usage, res.reference_usage) = (whole(&s), reference);
    let (status, why) = said;
    res.status = if s.exit.limit() {
        Status::Timeout
    } else {
        status
    };
    res.detail = why.map_or_else(String::new, |why| {
        format!("{why}:\n{}", slean::truncate(s.output.trim(), 600))
    });
    Ok(res)
}

pub(crate) fn check_cmd(ctx: &Ctx, item: &Item, t: &CmdTask) -> Result<ItemResult, String> {
    if t.output == OutputMode::Room {
        return check_room(ctx, item, t);
    }
    let (mut r, kept) = run_cmd_side_with(ctx, item, t, false, false)?;
    let mut slean_s = None;
    let mut varies = None;
    if ctx.slean.is_some() {
        let (mut s, from_cache) = run_cmd_side_with(ctx, item, t, true, false)?;
        // spec 040 FR48: a cached slean result that differs from the reference is run again before
        // it fails the item, so a failure of one run (another run's interference, a loaded box)
        // isn't served again for the same binary (runtime and compiler-ir, Dec 13: two slean-tests
        // kept failing from a cached 02:57 result while every fresh run passed).
        if from_cache && !same_answer(&s, &r) {
            s = run_cmd_side_with(ctx, item, t, true, true)?.0;
        }
        if asked_again(&r, kept, &s) {
            let again = run_cmd_side_with(ctx, item, t, false, true)?.0;
            varies = (!same_answer(&r, &again) && same_answer(&s, &again)).then_some(1);
            r = the_answer(r, again);
        }
        slean_s = Some(s);
    }
    let missing: Vec<&str> = t
        .expect
        .iter()
        .filter(|e| !r.output.contains(e.as_str()))
        .map(|s| s.as_str())
        .collect();
    let ref_ok = r.setup_error.is_none() && r.exit == Exit::Code(0) && missing.is_empty();
    let mut res = ItemResult {
        reference_ok: Some(ref_ok),
        reference_usage: whole(&r),
        reference_varies: varies,
        ..ItemResult::new(&item.id, Mode::Elab)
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
    let Some(s) = slean_s else {
        return Ok(res);
    };
    res.slean_usage = whole(&s);
    let is_known = |a: &str, b: &str| {
        crate::corpora::meta_fuzz::is_known(&item.id, a, b)
            || crate::corpora::goal_fuzz::is_known(&item.id, a, b)
    };
    let declined = decline_marker(&s.output);
    res.status = if s.exit.limit() {
        Status::Timeout
    } else if let Some(reason) = declined {
        res.decline_reason = Some(reason);
        Status::Declined
    } else if !s.exercised {
        res.decline_reason = Some("slean was not run by this command".into());
        Status::Declined
    } else if same_answer(&s, &r) {
        let store = ctx.work.join("olean-store");
        let mut diffs = artifact_differences_in(&r.artifacts, &s.artifacts, &store);
        if diffs.differ.iter().any(|d| d.ends_with(NOT_COMPARED)) {
            // spec 040 FR58: a side ran before its parts were kept: both run again, once.
            let r2 = run_cmd_side_with(ctx, item, t, false, true)?.0;
            let s2 = run_cmd_side_with(ctx, item, t, true, true)?.0;
            diffs = artifact_differences_in(&r2.artifacts, &s2.artifacts, &store);
        }
        let Differences {
            differ: diffs,
            explained,
        } = diffs;
        if diffs.is_empty() {
            // spec 028 DEC-9: a command that succeeds, its modules differing only in explained
            // ways, passes saying so.
            if !explained.is_empty() && s.exit == Exit::Code(0) {
                res.explained = Some(explained.join("; "));
            }
            Status::Pass
        } else {
            let n = diffs.len();
            res.detail = format!(
                "same output, but the build outputs differ from the reference's ({n} file(s)):\n{}",
                diffs.into_iter().take(20).collect::<Vec<_>>().join("\n")
            );
            Status::Fail
        }
    } else if let Some(apart) = (t.output == OutputMode::Questions && s.exit == r.exit)
        .then(|| questions_apart(&r.output, &s.output, is_known))
        .flatten()
    {
        [res.limits_apart, res.known_apart] = apart;
        Status::Pass
    } else if let Some(why) =
        (s.setup_error.is_none() && r.setup_error.is_none() && s.exit == r.exit)
            .then(|| crate::normalize::kernel_comparison(&r.output, &s.output))
            .and_then(|k| match k {
                crate::normalize::KernelComparison::KernelCounters => {
                    Some("the kernel's diagnostics counters differ")
                }
                crate::normalize::KernelComparison::KernelWording => {
                    Some(crate::normalize::KERNEL_WORDING)
                }
                _ => None,
            })
    {
        // spec 040 FR45 (spec 001 FR4, DEC-6): the kernel's error wording and its `diagnostics`
        // counters don't fail a test, as they don't fail one of Lean's suite.
        res.detail = format!(
            "{why} (spec 040 FR45; - reference, + slean):\n{}",
            crate::normalize::line_diff(&r.output, &s.output, 60)
        );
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
        if t.output == OutputMode::Questions && s.exit == r.exit {
            res.wrong_questions = questions_wrong(&r.output, &s.output, is_known);
        }
        Status::Fail
    };
    Ok(res)
}

// ---------------------------------------------------------------------------------------------
// Olean items: the declarations of the .olean files slean writes
// ---------------------------------------------------------------------------------------------

fn check_oleans(ctx: &Ctx, item: &Item, t: &OleansTask) -> Result<ItemResult, String> {
    let mut res = ItemResult {
        reference_ok: Some(true),
        ..ItemResult::new(&item.id, Mode::Oleans)
    };
    let Some(sl) = &ctx.slean else {
        return Ok(res);
    };
    let mut k = KeyBuilder::new("slean-oleans");
    // 2: a theorem's proof is its own.
    k.u64(2)
        .hash(sl.id)
        .hash(ctx.reference_id)
        .str(&item.id)
        .hash(ctx.file_hash(&t.reference)?);
    for i in &t.inputs {
        k.str(&i.to_string_lossy()).hash(ctx.file_hash(i)?);
    }
    let key = k.finish().hex();
    if let Some(r) = ctx.cache.get::<DeclsRun>("slean-oleans", &key) {
        res.status = r.status;
        res.detail = r.detail;
        res.decline_reason = r.decline_reason;
        return Ok(res);
    }
    let bin = ctx.slean_toolchain()?.join("bin");
    let out = ctx.work.join("tmp").join(format!("{key}.oleans.ndjson"));
    std::fs::create_dir_all(out.parent().unwrap()).map_err(|e| e.to_string())?;
    let (start, crashed) = (std::time::Instant::now(), process::crashed_runs());
    let built = (t.build)(ctx, &bin, &out);
    let usage = Usage {
        wall_s: start.elapsed().as_secs_f64(),
        user_s: 0.0,
        sys_s: 0.0,
        max_rss_kb: 0,
        major_faults: 0,
        instructions: None,
        cycles: None,
        load1: None,
        others: None,
        pss_anon_kb: None,
    };
    let run = match built {
        Err(e) => match decline_marker(&e) {
            Some(reason) => DeclsRun {
                status: Status::Declined,
                detail: String::new(),
                decline_reason: Some(reason),
                usage,
            },
            None => DeclsRun {
                status: Status::Fail,
                detail: format!(
                    "building with slean or exporting its .olean files failed: {}",
                    slean::truncate(e.trim(), 1500)
                ),
                decline_reason: None,
                usage,
            },
        },
        Ok(()) => {
            let reference = Export::read(&t.reference)?;
            match Export::read(&out) {
                Err(e) => DeclsRun {
                    status: Status::Fail,
                    detail: format!("the export of slean's .olean files does not parse: {e}"),
                    decline_reason: None,
                    usage,
                },
                Ok(mine) => {
                    let c = export::compare(&reference, &mine, 20);
                    DeclsRun {
                        status: if c.same_but_proofs() {
                            Status::Pass
                        } else {
                            Status::Fail
                        },
                        detail: if c.identical() {
                            String::new()
                        } else {
                            describe_comparison(&c)
                        },
                        decline_reason: None,
                        usage,
                    }
                }
            }
        }
    };
    let _ = std::fs::remove_file(&out);
    if process::crashed_runs() == crashed {
        ctx.cache.put("slean-oleans", &key, &run)?;
    }
    res.status = run.status;
    res.detail = run.detail;
    res.decline_reason = run.decline_reason;
    res.slean_usage = Some(run.usage);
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
        Task::Late(t) => crate::late::check(ctx, item, t),
        Task::Oleans(t) => check_oleans(ctx, item, t),
        Task::Edits(t) => crate::edits::check(ctx, item, t),
        Task::Rebuild(t) => crate::rebuilds::check(ctx, item, t),
        Task::OleanCheck(t) => check_olean_kernel(ctx, item, t),
        Task::Module(t) => crate::modules::check(ctx, item, t),
        Task::Heartbeats(t) => crate::corpora::heartbeats::check(ctx, item, t),
    };
    r.unwrap_or_else(|e| ItemResult {
        status: Status::Error,
        detail: format!("oracle error: {e}"),
        ..ItemResult::new(&item.id, item.mode())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 040 FR61: slean's time for a test is bounded by twenty times the reference's, never
    /// under five minutes nor over the test's own limit (positive control: a slow reference keeps
    /// the test's limit).
    #[test]
    fn slean_time_is_bounded_by_the_references() {
        let limit = Duration::from_secs(1800);
        let release = |limit, reference_s| bounded_timeout(limit, reference_s, false);
        assert_eq!(release(limit, 4.0), MIN_TEST_TIMEOUT);
        assert_eq!(release(limit, 30.0), Duration::from_secs(600));
        assert_eq!(release(limit, 200.0), limit);
        let minute = Duration::from_secs(60);
        assert_eq!(release(minute, 1.0), minute);
        // (with AddressSanitizer, the test's own limit)
        assert_eq!(bounded_timeout(limit, 4.0, true), limit);
        assert_eq!(bounded_timeout(minute, 1.0, true), minute);
    }

    /// The files of a directory, each `<path>: <text>`, a link's as `-> <where>`.
    fn holds(dir: &Path) -> Vec<String> {
        let mut files = Vec::new();
        crate::fetch::files_under(dir, Path::new(""), &[], &mut files).unwrap();
        let of = |f: &PathBuf| {
            let at = dir.join(f);
            match std::fs::read_link(&at) {
                Ok(to) => format!("{}: -> {}", f.display(), to.display()),
                Err(_) => format!("{}: {}", f.display(), std::fs::read_to_string(&at).unwrap()),
            }
        };
        files.iter().map(of).collect()
    }

    /// A directory of the test's own with the files of `stock`, a toolchain like stock Lean's, and `slean`'s.
    fn two_toolchains(name: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!("slean-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (file, text) in [
            ("stock/bin/lean", "stock lean"),
            ("stock/bin/lake", "stock lake"),
            ("stock/bin/clang", "stock clang"),
            ("stock/bin/nanoda_bin", "nanoda"),
            ("stock/lib/libc++.so.1", "libc++"),
            ("stock/lib/clang/23/lib.a", "builtins"),
            ("stock/lib/lean/libleanshared.so", "stock library"),
            ("stock/lib/lean/libleancpp.a", "stock runtime"),
            ("stock/include/clang/stddef.h", "stddef"),
            ("stock/include/lean/lean.h", "stock lean.h"),
            ("stock/LICENSE", "stock license"),
            ("slean/bin/lean", "slean"),
            ("slean/lib/lean/libleanshared.so", "slean library"),
            ("slean/include/lean/lean.h", "slean lean.h"),
            ("slean/slean-build.json", "stamp"),
        ] {
            let at = root.join(file);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, text).unwrap();
        }
        for tool in ["lake", "repl"] {
            crate::fetch::symlink_any(Path::new("lean"), &root.join("slean/bin").join(tool))
                .unwrap();
        }
        root
    }

    /// spec 040 FR60: the reference files a test toolchain hard-links become read-only, so a test
    /// writing its toolchain's `bin/lean` fails instead of truncating the installed original;
    /// slean's own binary stays writable (positive control: the links hold the same bytes).
    #[cfg(unix)]
    #[test]
    fn hard_linked_reference_files_are_read_only() {
        let root = two_toolchains("ro");
        let (stock, slean) = (root.join("stock"), root.join("slean"));
        let (of_slean, of_stock) = (root.join("of-slean"), root.join("of-stock"));
        lay_out(&slean, Some(&stock), None, &of_slean).unwrap();
        lay_out(&stock, None, None, &of_stock).unwrap();
        let writes = |file: PathBuf| {
            let open = std::fs::OpenOptions::new()
                .write(true)
                .truncate(true)
                .open(&file);
            open.is_ok()
        };
        for of_stock_leans in [
            of_slean.join("bin/clang"),
            of_stock.join("bin/lean"),
            stock.join("bin/clang"),
        ] {
            assert!(
                !writes(of_stock_leans.clone()),
                "{}",
                of_stock_leans.display()
            );
        }
        let text = |file: &Path| std::fs::read_to_string(file).unwrap();
        assert_eq!(text(&of_slean.join("bin/clang")), "stock clang");
        assert_eq!(text(&stock.join("bin/lean")), "stock lean");
        assert_eq!(text(&of_slean.join("bin/lean")), "slean");
        assert!(writes(slean.join("bin/lean")));
        for file in ["lean", "lake", "clang", "nanoda_bin"] {
            use std::os::unix::fs::PermissionsExt as _;
            let mode = std::fs::Permissions::from_mode(0o644);
            std::fs::set_permissions(stock.join("bin").join(file), mode).unwrap();
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 040 FR53: slean's side is slean's toolchain as it ships, each tool the relative link to `lean` that it is there (a hard link
    /// hid a `current_exe()` bug), and of stock Lean's nothing but what's named: the C compiler and what it needs beside slean's
    /// own `lean` in `lib` and `include`, and other projects' programs. A program of stock Lean's that's neither slean's nor named
    /// is an error, and stock Lean's side is stock Lean's toolchain.
    #[cfg(unix)]
    #[test]
    fn a_test_toolchain_is_sleans_and_what_is_named_of_stock_leans() {
        use std::os::unix::fs::MetadataExt as _;
        let root = two_toolchains("side");
        let (stock, slean, side) = (root.join("stock"), root.join("slean"), root.join("side"));
        lay_out(&slean, Some(&stock), None, &side).unwrap();
        let s = |p: &str| slean.join(p).display().to_string();
        let t = |p: &str| stock.join(p).display().to_string();
        assert_eq!(
            holds(&side),
            [
                "bin/clang: stock clang".to_string(),
                "bin/lake: -> lean".into(),
                "bin/lean: slean".into(),
                "bin/nanoda_bin: nanoda".into(),
                "bin/repl: -> lean".into(),
                "include/clang/stddef.h: stddef".into(),
                format!("include/lean: -> {}", s("include/lean")),
                "lib/clang/23/lib.a: builtins".into(),
                format!("lib/lean: -> {}", s("lib/lean")),
                format!("lib/libc++.so.1: -> {}", t("lib/libc++.so.1")),
                format!("slean-build.json: -> {}", s("slean-build.json")),
            ]
        );
        let number = |p: PathBuf| std::fs::metadata(p).unwrap().ino();
        assert_eq!(
            number(side.join("bin/lake")),
            number(slean.join("bin/lean"))
        );
        // a program of stock Lean's that slean's toolchain lacks
        std::fs::remove_file(slean.join("bin/lake")).unwrap();
        let _ = std::fs::remove_dir_all(&side);
        let why = lay_out(&slean, Some(&stock), None, &side).unwrap_err();
        assert!(why.contains("bin/lake"), "{why}");
        // stock Lean's side, with Lean's sources
        let of_stock = root.join("of-stock");
        lay_out(&stock, None, Some(&root.join("sources")), &of_stock).unwrap();
        let has = holds(&of_stock);
        assert!(has.contains(&"bin/lake: stock lake".to_string()), "{has:?}");
        assert!(has.contains(&format!("lib: -> {}", t("lib"))), "{has:?}");
        let sources = root.join("sources").display().to_string();
        assert!(has.contains(&format!("src/lean: -> {sources}")), "{has:?}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 040 FR32: a failed slean run that produced nothing in almost no CPU time is a
    /// transient failure (never cached, run once more); a real failure or the reference is not.
    /// spec 040 FR34: a failure recorded while the machine was overloaded is not replayed from the
    /// cache (timing decided it as much as the code); the same failure at normal load is, and a
    /// pass at any load is (positive control).
    #[test]
    fn overloaded_failures_are_not_cached() {
        let run = |exit, load1: f64| ScriptRun {
            exit,
            usage: Usage {
                wall_s: 11.0,
                user_s: 3.3,
                sys_s: 0.0,
                max_rss_kb: 0,
                major_faults: 0,
                instructions: None,
                cycles: None,
                load1: Some(load1),
                others: None,
                pss_anon_kb: None,
            },
            produced: Some("error: The SAT solver timed out".into()),
            log: String::new(),
            exercised: true,
            declined: None,
            artifacts: BTreeMap::new(),
        };
        assert!(!cacheable(true, &run(Exit::Code(1), 66.0), 40));
        assert!(cacheable(true, &run(Exit::Code(1), 9.0), 40));
        assert!(cacheable(true, &run(Exit::Code(0), 66.0), 40));
    }

    /// spec 040 FR48: the reference runs again where it alone failed.
    #[test]
    fn the_reference_runs_again_where_it_alone_failed() {
        let again = |r, s| the_reference_alone_failed(&r, &s);
        assert!(again(Exit::Code(1), Exit::Code(0)) && again(Exit::Timeout, Exit::Code(0)));
        assert!(!again(Exit::Code(1), Exit::Code(1)) && !again(Exit::Code(0), Exit::Code(1)));
    }

    /// spec 040 FR48: a kept answer of the reference's that isn't slean's is asked for again; one of this very run isn't, unless the
    /// reference alone failed.
    #[test]
    fn a_question_at_the_limit_on_one_side_alone_is_told_apart() {
        let limit = |n: usize| format!("{n}: 7 in 2 under 0{AT_THE_LIMIT}\n");
        let says = |n: usize, what: u64| format!("{n}: 7 in 2 under 0 says {what} with 3 names\n");
        let all_of = |a: &[String], b: &[String], known: &str| {
            questions_apart(&a.concat(), &b.concat(), |_, b| b.contains(known))
        };
        let apart = |a: &[String], b: &[String]| {
            let [limits, known] = all_of(a, b, "nothing is known")?;
            assert!(known.is_empty());
            Some(limits)
        };
        let all = [says(0, 5), limit(1), says(2, 6)];
        assert_eq!(apart(&all, &all), Some(vec![]));
        assert_eq!(
            apart(&all, &[says(0, 5), says(1, 8), limit(2)]),
            Some(vec![
                "1: 7 in 2 under 0: the reference alone".into(),
                "2: 7 in 2 under 0: slean alone".into()
            ])
        );
        // Another answer is a difference, whatever else is at a limit, and so are a question more and another question.
        assert_eq!(apart(&all, &[says(0, 4), says(1, 8), says(2, 6)]), None);
        assert_eq!(apart(&all, &all[..2]), None);
        assert_eq!(apart(&[limit(1)], &[says(2, 8)]), None);
        // One that is known to differ so is named by itself; what's wrong beside it is as wrong as without it.
        let known = Some([
            vec!["1: 7 in 2 under 0: the reference alone".into()],
            vec![
                "2: 7 in 2 under 0 says 9 with 3 names, and the reference 2: 7 in 2 under 0 says 6 with 3 names"
                    .into(),
            ],
        ]);
        let ours = [says(0, 5), says(1, 8), says(2, 9)];
        assert_eq!(all_of(&all, &ours, "says 9 "), known);
        // spec 004 FR93: those that are wrong are named, where the two were asked the same.
        let wrong = |b: &[String]| {
            questions_wrong(&all.concat(), &b.concat(), |_, b| b.contains("says 9 "))
        };
        assert_eq!(wrong(&ours), Vec::<String>::new());
        assert_eq!(
            wrong(&[says(0, 4), says(1, 8), says(2, 9)]),
            ["0: 7 in 2 under 0"]
        );
        assert_eq!(wrong(&all[..2]), Vec::<String>::new());
        assert_eq!(
            wrong(&[says(0, 4), says(1, 8), says(3, 6)]),
            Vec::<String>::new()
        );
        assert_eq!(all_of(&all, &ours, "says 8 "), None);
        assert_eq!(
            all_of(&all, &[says(0, 4), says(1, 8), says(2, 9)], "says 9 "),
            None
        );
    }

    #[test]
    fn a_kept_answer_that_isnt_sleans_is_asked_for_again() {
        let run = |exit, output: &str| CmdRun {
            setup_error: None,
            exit,
            usage: Usage {
                wall_s: 11.0,
                user_s: 3.3,
                sys_s: 0.0,
                max_rss_kb: 0,
                major_faults: 0,
                instructions: None,
                cycles: None,
                load1: None,
                others: None,
                pss_anon_kb: None,
            },
            output: output.into(),
            exercised: true,
            artifacts: BTreeMap::new(),
        };
        let (says, other) = (run(Exit::Code(0), "true"), run(Exit::Code(0), "false"));
        assert!(asked_again(&other, true, &says) && !asked_again(&other, false, &says));
        assert!(!asked_again(&says, true, &says));
        let fails = run(Exit::Code(1), "true");
        assert!(asked_again(&fails, false, &says) && !asked_again(&says, false, &fails));
        assert!(asked_again(&says, true, &fails));
        assert_eq!(the_answer(other.clone(), says.clone()).output, "true");
        let no_end = run(Exit::Timeout, "");
        assert_eq!(the_answer(other, no_end).output, "false");
    }

    #[test]
    fn empty_quick_slean_failures_are_transient() {
        let run = |exit, produced: Option<&str>, user_s| ScriptRun {
            exit,
            usage: Usage {
                wall_s: 4.9,
                user_s,
                sys_s: 0.0,
                max_rss_kb: 0,
                major_faults: 0,
                instructions: None,
                cycles: None,
                load1: None,
                others: None,
                pss_anon_kb: None,
            },
            produced: produced.map(String::from),
            log: String::new(),
            exercised: true,
            declined: None,
            artifacts: BTreeMap::new(),
        };
        assert!(transient(true, &run(Exit::Code(1), Some(""), 0.099)));
        assert!(transient(true, &run(Exit::Code(1), None, 0.099)));
        assert!(!transient(false, &run(Exit::Code(1), Some(""), 0.099)));
        assert!(!transient(
            true,
            &run(Exit::Code(1), Some("error: x"), 0.099)
        ));
        assert!(!transient(true, &run(Exit::Code(1), Some(""), 3.0)));
        assert!(!transient(true, &run(Exit::Code(0), Some(""), 0.099)));
        assert!(!transient(true, &run(Exit::Timeout, Some(""), 0.099)));
    }

    /// spec 040 FR55: a reference toolchain whose library lost a root module is another
    /// reference (its results are never served for the healthy toolchain, nor the other way
    /// round), and the same toolchain restored is the same reference again (positive control).
    #[test]
    fn a_reference_without_its_library_is_another_reference() {
        let dir = std::env::temp_dir().join(format!("slean-refid-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let lib = dir.join("lib/lean");
        std::fs::create_dir_all(lib.join("Init")).unwrap();
        std::fs::create_dir_all(dir.join("bin")).unwrap();
        std::fs::write(dir.join("bin/lean"), "lean").unwrap();
        std::fs::write(lib.join("libleanshared.so"), "so").unwrap();
        for probe in REFERENCE_LIBRARY_PROBES {
            std::fs::write(lib.join(probe), probe).unwrap();
        }
        let reference = Reference {
            dir: dir.clone(),
            version: "Lean (version 4.37.0)".into(),
            githash: "abc".into(),
        };
        let healthy = reference_identity(&reference).unwrap();
        std::fs::remove_file(lib.join("Init/Prelude.olean")).unwrap();
        assert_ne!(reference_identity(&reference).unwrap(), healthy);
        std::fs::write(lib.join("Init/Prelude.olean"), "Init/Prelude.olean").unwrap();
        assert_eq!(reference_identity(&reference).unwrap(), healthy);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR52: a module's native `.slean` counts as the build outputs it holds (each part
    /// compared as the file the reference writes, `.ir.sig` included: an `.ir` is decoded with its
    /// signatures, spec 001 DEC-9), never as a `.slean` of its own; an unreadable one shows (positive
    /// control: plain files are collected as before).
    #[test]
    fn native_slean_files_count_as_their_parts() {
        let dir = std::env::temp_dir().join(format!("slean-native-art-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("lib/lean/A")).unwrap();
        std::fs::write(dir.join("lib/lean/A/B.slean"), b"store").unwrap();
        std::fs::write(dir.join("lib/lean/A/B.ilean"), b"ilean").unwrap();
        std::fs::write(dir.join("lib/lean/A/C.slean"), b"bad").unwrap();
        let expand = |p: &Path| -> Result<Vec<(Part, Vec<u8>)>, String> {
            if p.ends_with("A/B.slean") {
                Ok(vec![
                    (Part::Olean, b"o".to_vec()),
                    (Part::Server, b"s".to_vec()),
                    (Part::IrSig, b"g".to_vec()),
                    (Part::Ir, b"i".to_vec()),
                ])
            } else {
                Err("not a .slean store".into())
            }
        };
        let got = collect_artifacts_with(&dir, &Written::new(), "", None, &expand);
        let keys: Vec<&str> = got.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            [
                "lib/lean/A/B.ilean",
                "lib/lean/A/B.ir",
                "lib/lean/A/B.ir.sig",
                "lib/lean/A/B.olean",
                "lib/lean/A/B.olean.server",
                "lib/lean/A/C.slean"
            ]
        );
        assert_eq!(got["lib/lean/A/B.olean"], crate::hash::bytes(b"o").hex());
        assert!(got["lib/lean/A/C.slean"].starts_with(UNREADABLE));
        let parts = [("lib/lean/A/C.olean".to_string(), "a hash".to_string())].into();
        let said = artifact_differences_with(&parts, &got, None, &|_, _| Ok(Default::default()));
        assert!(
            said.differ[0].starts_with("lib/lean/A/C.slean: unreadable"),
            "{said:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR51: slean's `leanchecker --fresh` agrees with
    /// the reference's only on the same exit code and the same output (positive control: two
    /// identical runs agree).
    #[test]
    fn leanchecker_runs_agree_on_exit_and_output() {
        let ok = Exit::Code(0);
        let bad = Exit::Code(1);
        assert!(leanchecker_outcomes_match(&ok, "", &ok, "\n").is_ok());
        assert!(leanchecker_outcomes_match(&bad, "error: x", &bad, "error: x").is_ok());
        let e = leanchecker_outcomes_match(&ok, "", &bad, "error: (kernel) y").unwrap_err();
        assert!(e.contains("exits"), "{e}");
        let e = leanchecker_outcomes_match(&bad, "error: x", &bad, "error: y").unwrap_err();
        assert!(e.contains("prints otherwise"), "{e}");
    }

    /// spec 040 FR49: each oracle run copies command items into a directory of its own process
    /// (`runs/cmd/<side>/<pid>/`), and prunes the directories of processes that are gone, never a
    /// live run's or its own (positive control).
    #[test]
    fn runs_prune_only_the_directories_of_finished_runs() {
        let side = std::env::temp_dir().join(format!("slean-run-dirs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&side);
        let own = std::process::id().to_string();
        for d in ["1", "2", own.as_str(), "notes"] {
            std::fs::create_dir_all(side.join(d)).unwrap();
        }
        let stale = stale_run_dirs(&side, |pid| pid == 2);
        assert_eq!(stale, vec![side.join("1")]);
        assert!(stale_run_dirs(&side.join("missing"), |_| false).is_empty());
        let _ = std::fs::remove_dir_all(&side);
    }

    /// spec 040 FR49: a seed's programs lie in a directory of their own, which goes when no run has taken it for a day.
    #[test]
    fn a_seeds_directory_goes_when_nobody_takes_it() {
        let root = std::env::temp_dir().join(format!("slean-seeds-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for d in ["seed-1", "seed-2", "F0001"] {
            std::fs::create_dir_all(root.join(d)).unwrap();
        }
        let now = std::time::SystemTime::now();
        let hours = |h: u64| now + Duration::from_secs(h * 3600);
        for (d, at) in [("seed-1", now), ("seed-2", hours(10))] {
            let taken = std::fs::File::create(root.join(d).join(TAKEN)).unwrap();
            taken.set_modified(at).unwrap();
        }
        assert_eq!(untaken(&root, hours(1)), Vec::<PathBuf>::new());
        let old = untaken(&root, hours(25));
        assert_eq!(old, [root.join("F0001"), root.join("seed-1")]);
        assert!(untaken(&root.join("missing"), hours(25)).is_empty());
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// spec 040 FR49: a run's logs lie in a directory of its process, which stays a day when that is gone.
    #[test]
    fn a_runs_logs_stay_for_a_day() {
        let all = std::env::temp_dir().join(format!("slean-logs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&all);
        let own = std::process::id().to_string();
        for d in ["1", "2", own.as_str(), "notes"] {
            std::fs::create_dir_all(all.join(d)).unwrap();
        }
        let now = std::time::SystemTime::now();
        let after = |h: u64| old_logs(&all, now + Duration::from_secs(h * 3600), |pid| pid == 2);
        assert_eq!(after(23), Vec::<PathBuf>::new());
        assert_eq!(after(25), [all.join("1")]);
        std::fs::remove_dir_all(&all).unwrap();
    }

    /// spec 040 FR48: a cached slean run that failed its test is run anew, a passing one and any
    /// reference run are served from the cache (positive control).
    #[test]
    fn failed_slean_runs_are_never_served_from_the_cache() {
        let run = |exit| ScriptRun {
            exit,
            usage: Usage {
                wall_s: 4.9,
                user_s: 3.0,
                sys_s: 0.0,
                max_rss_kb: 0,
                major_faults: 0,
                instructions: None,
                cycles: None,
                load1: None,
                others: None,
                pss_anon_kb: None,
            },
            produced: Some("out".to_string()),
            log: String::new(),
            exercised: true,
            declined: None,
            artifacts: BTreeMap::new(),
        };
        assert!(reusable(true, &run(Exit::Code(0))));
        assert!(!reusable(true, &run(Exit::Code(1))));
        assert!(reusable(false, &run(Exit::Code(1))));
        assert!(reusable(false, &run(Exit::Code(0))));
    }

    /// spec 040 FR101: a test that speaks of signals runs without `perf stat`, which blocks one of them
    /// (Dec 22: three of Lean's tests failed under it, with stock Lean too).
    #[test]
    fn a_test_of_signals_is_not_counted() {
        let file = std::env::temp_dir().join(format!("slean-signals-{}.lean", std::process::id()));
        for (text, signals) in [
            ("let waiter ← Signal.Waiter.mk .sigwinch", true),
            ("#eval 1", false),
        ] {
            std::fs::write(&file, text).unwrap();
            assert_eq!(names_a_signal(&file), signals, "{text}");
        }
        std::fs::remove_file(&file).unwrap();
        assert!(!names_a_signal(&file));
    }

    /// spec 040 FR34: a crashed slean run (a signal, a child killed by one, a crash message) is a
    /// crash, and an ordinary failure is not (positive control).
    #[test]
    fn crashed_slean_runs_are_crashes() {
        let run = |exit, log: &str| ScriptRun {
            exit,
            usage: Usage {
                wall_s: 3.0,
                user_s: 0.0,
                sys_s: 0.0,
                max_rss_kb: 0,
                major_faults: 0,
                instructions: None,
                cycles: None,
                load1: None,
                others: None,
                pss_anon_kb: None,
            },
            produced: Some(String::new()),
            log: log.to_string(),
            exercised: true,
            declined: None,
            artifacts: BTreeMap::new(),
        };
        assert!(crashed(&run(Exit::Signal(11), "")));
        assert!(crashed(&run(Exit::Code(139), "")));
        assert!(crashed(&run(
            Exit::Code(1),
            "run_test.sh: line 3: 123 Segmentation fault (core dumped) lean x"
        )));
        assert!(!crashed(&run(Exit::Code(1), "error: unknown identifier")));
        assert!(!crashed(&run(Exit::Code(0), "")));
    }

    /// spec 040 FR7: a result's key covers slean's environment and the harness version:
    /// changing either changes the key, so a result computed another way is never reused. (No
    /// inherited SLEAN_*, LEAN_* or LAKE_* variable reaches a tool: `toolchain::clean_env`.)
    #[test]
    fn cache_keys_cover_the_environment_and_the_harness_version() {
        let dir = std::env::temp_dir().join(format!("slean-oracle-keys-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let bin = dir.join("lean");
        std::fs::copy("/bin/true", &bin).unwrap();
        let with = |env: &[(&str, &str)]| {
            crate::slean::Slean::with_env(
                &bin,
                env.iter()
                    .map(|(k, v)| (k.to_string(), v.to_string()))
                    .collect(),
            )
            .unwrap()
            .id
        };
        let a = with(&[("SLEAN_PACK", "1")]);
        assert_ne!(a, with(&[("SLEAN_PACK", "0")]));
        assert_ne!(a, with(&[]));
        assert_ne!(a, with(&[("SLEAN_JIT", "0")]));
        assert_eq!(a, with(&[("SLEAN_PACK", "1")]));
        for (kind, v) in [("script", SCRIPT_KEY_VERSION), ("cmd", CMD_KEY_VERSION)] {
            assert_ne!(
                harness_key(kind, v, a).finish(),
                harness_key(kind, v + 1, a).finish()
            );
            assert_ne!(
                harness_key(kind, v, a).finish(),
                harness_key(kind, v, H(a.0 ^ 1)).finish()
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 040 FR7, spec 006 FR12: a result keyed in one agent's work directory is served from a
    /// copy in another's. A tool the oracle built enters the key by its path inside the work
    /// directory, which names its version; a machine tool enters by its own path.
    #[test]
    fn built_tools_are_keyed_inside_the_work_directory() {
        let (a, b) = (
            Path::new("/w/a/slean-oracle"),
            Path::new("/w/b/slean-oracle"),
        );
        let curl = |w: &Path, v: &str| w.join(format!("tools/curl-{v}/bin/curl"));
        assert_eq!(
            tool_identity(a, &curl(a, "8.23.0")),
            tool_identity(b, &curl(b, "8.23.0"))
        );
        assert_eq!(
            tool_identity(a, &curl(a, "8.23.0")),
            "tools/curl-8.23.0/bin/curl"
        );
        assert_ne!(
            tool_identity(a, &curl(a, "8.23.0")),
            tool_identity(a, &curl(a, "8.24.0"))
        );
        let python = Path::new("/usr/local/bin/python3.14");
        assert_eq!(tool_identity(a, python), "/usr/local/bin/python3.14");
        assert_eq!(tool_identity(a, Path::new("")), "");
    }

    /// spec 040 FR7: what a corpus keeps of a test is its own: the same test run in another corpus's directory writes other paths.
    #[test]
    fn a_kept_answer_is_of_the_directory_it_ran_in() {
        let side = |corpus: &str| ScriptSide {
            vars: vec![],
            tree: Path::new("/work/runs").join(corpus).join(REFERENCE_TREE),
            bin: "/tc/bin".into(),
            tools_bin: "/tools".into(),
            shim_bin: None,
            id: H(1),
            is_slean: false,
        };
        let key = |corpus: &str| side_key(&side(corpus)).finish();
        assert_ne!(key("lean-tests"), key("lean-tests-smoke"));
        assert_eq!(key("lean-tests"), key("lean-tests"));
    }

    /// spec 040 FR4: build outputs are compared with the slean tree's path replaced by the
    /// reference tree's (equal lengths), so a path a file embeds makes no difference.
    #[test]
    fn byte_comparison_is_path_independent() {
        assert_eq!(REFERENCE_TREE.len(), SLEAN_TREE.len());
        let dir = std::env::temp_dir().join(format!("slean-oracle-paths-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (r, s) = (dir.join(REFERENCE_TREE), dir.join(SLEAN_TREE));
        std::fs::create_dir_all(&r).unwrap();
        std::fs::create_dir_all(&s).unwrap();
        let since = &Written::new();
        let embed = |tree: &Path| format!("lint {}/tests/x/Main.lean 1:2", tree.display());
        std::fs::write(r.join("Main.olean"), embed(&r)).unwrap();
        std::fs::write(s.join("Main.olean"), embed(&s)).unwrap();
        let (rp, sp) = (r.display().to_string(), s.display().to_string());
        let ra = collect_artifacts(&r, since, "", None);
        let sa = collect_artifacts(&s, since, "", Some((sp.as_bytes(), rp.as_bytes())));
        assert!(artifact_differences(&ra, &sa).differ.is_empty());
        // Without the substitution the same files differ, and a real difference still shows.
        let raw = collect_artifacts(&s, since, "", None);
        assert_eq!(
            artifact_differences(&ra, &raw).differ,
            vec!["Main.olean: bytes differ"]
        );
        std::fs::write(s.join("Main.olean"), embed(&s) + "!").unwrap();
        let sa = collect_artifacts(&s, since, "", Some((sp.as_bytes(), rp.as_bytes())));
        assert_eq!(
            artifact_differences(&ra, &sa).differ,
            vec!["Main.olean: bytes differ"]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn build_outputs_are_collected_and_compared() {
        let dir =
            std::env::temp_dir().join(format!("slean-oracle-artifacts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("sub")).unwrap();
        std::fs::write(dir.join("old.olean"), b"old").unwrap();
        // (written right before the step: how much time goes by says nothing)
        let since = &written(&dir, "");
        assert_eq!(since.keys().collect::<Vec<_>>(), [&dir.join("old.olean")]);
        std::fs::write(dir.join("Foo.olean"), b"a").unwrap();
        std::fs::write(dir.join("sub").join("Foo.ilean"), b"b").unwrap();
        std::fs::write(dir.join("Bar.olean"), b"c").unwrap();
        std::fs::write(dir.join("notes.txt"), b"d").unwrap();
        // Only fresh build outputs, and with a stem only those named after it.
        let all = collect_artifacts(&dir, since, "", None);
        assert_eq!(
            all.keys().collect::<Vec<_>>(),
            vec!["Bar.olean", "Foo.olean", "sub/Foo.ilean"]
        );
        let foo = collect_artifacts(&dir, since, "Foo", None);
        assert_eq!(foo.len(), 2);
        let mut other = all.clone();
        other.insert("Foo.olean".into(), "changed".into());
        other.remove("Bar.olean");
        other.insert("Baz.olean".into(), "x".into());
        assert_eq!(
            artifact_differences(&all, &other).differ,
            vec![
                "Bar.olean: written by the reference only".to_string(),
                "Foo.olean: bytes differ".to_string(),
                "Baz.olean: written by slean only".to_string()
            ]
        );
        assert!(artifact_differences(&all, &all).differ.is_empty());
        // The slean tree's path, written into an output, reads as the reference tree's.
        std::fs::write(dir.join("Lint.olean"), b"x/runs/c/side-sln/t/Main.lean y").unwrap();
        let s = collect_artifacts(&dir, since, "Lint", Some((b"/side-sln/", b"/side-ref/")));
        std::fs::write(dir.join("Lint.olean"), b"x/runs/c/side-ref/t/Main.lean y").unwrap();
        let r = collect_artifacts(&dir, since, "Lint", None);
        assert_eq!(s, r);
        assert_eq!(REFERENCE_TREE.len(), SLEAN_TREE.len());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 001 DEC-9 (tests/lake/tests/ltarStable under native SynthInstance): Lake's artifact
    /// cache names each part by its content's hash, so a renumbered `.olean.private` has another
    /// name on each side; one such part written by each side alone is compared as the same part,
    /// its module opened from the parts before it in its chain (found by their addresses), and is
    /// no difference when the module is the reference's. It is one when the module differs, and
    /// two parts of a kind on one side, or a chain whose earlier part is missing, leave each
    /// written by one side only (positive controls).
    #[test]
    fn content_named_parts_compare_as_the_same_part() {
        use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
        struct Text(Vec<&'static str>);
        impl ObjGraph for Text {
            type Id = usize;
            fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
                let s = self.0[id];
                Ok(Node::String(s.as_bytes(), s.chars().count() as u64))
            }
        }
        let store =
            std::env::temp_dir().join(format!("slean-oracle-renamed-{}", std::process::id()));
        crate::olean_store::set_dir(store.clone());
        let store = crate::olean_store::dir()
            .map(Path::to_path_buf)
            .unwrap_or(store);
        // A module's three parts, laid out one after another as Lean writes them, each kept under
        // its hash and named by it in the artifact cache.
        let chain = |private: &'static str| -> BTreeMap<String, String> {
            let g = Text(vec!["exported", "server", private]);
            let mut c = Compactor::new(0x2000_0000);
            let mut out = BTreeMap::new();
            for (id, ext) in [".olean", ".olean.server", ".olean.private"]
                .into_iter()
                .enumerate()
            {
                let bytes = c
                    .write_part(
                        &g,
                        Child::Obj(id),
                        slean_base::lean_release::VERSION,
                        slean_base::lean_release::GITHASH,
                        1,
                        4,
                    )
                    .unwrap();
                let h = crate::hash::bytes(&bytes).hex();
                crate::olean_store::put(&h, &bytes);
                out.insert(format!(".lake/cache/artifacts/{}{ext}", &h[..16]), h);
            }
            out
        };
        let (r, s) = (chain("private"), chain("private, renumbered"));
        let seen = std::sync::Mutex::new(vec![]);
        let same = |a: &[(Part, PathBuf)], b: &[(Part, PathBuf)]| {
            seen.lock()
                .unwrap()
                .push((a.iter().map(|p| p.0).collect::<Vec<_>>(), b.len()));
            Ok(Default::default())
        };
        assert!(
            artifact_differences_with(&r, &s, Some(&store), &same)
                .differ
                .is_empty()
        );
        {
            let seen = seen.lock().unwrap();
            assert_eq!(seen.len(), 1);
            assert_eq!(seen[0].0, Part::DATA);
            assert_eq!(seen[0].1, 3);
        }
        let other = |_: &[(Part, PathBuf)], _: &[(Part, PathBuf)]| Err("decl x".to_string());
        let d = artifact_differences_with(&r, &s, Some(&store), &other).differ;
        assert_eq!(d.len(), 1, "{d:?}");
        assert!(
            d[0].contains("written under other names") && d[0].ends_with("decl x"),
            "{d:?}"
        );
        // Two renamed parts of one kind on a side: no pairing.
        let mut two = s.clone();
        two.extend(chain("private, again"));
        let d = artifact_differences_with(&r, &two, Some(&store), &same).differ;
        assert!(
            d.iter()
                .any(|l| l.ends_with("written by the reference only")),
            "{d:?}"
        );
        assert!(
            d.iter()
                .filter(|l| l.ends_with("written by slean only"))
                .count()
                >= 2,
            "{d:?}"
        );
        // The chain's server part missing on slean's side: no pairing either.
        let mut cut = s.clone();
        cut.retain(|p, _| !p.ends_with(".olean.server"));
        let d = artifact_differences_with(&r, &cut, Some(&store), &same).differ;
        assert!(
            d.iter().any(|l| l.ends_with("written by slean only")),
            "{d:?}"
        );
    }
    /// spec 040 FR58: a test's second run in its directory finds nothing that the first one built with `lake`, there or in a package below,
    /// and all its own files.
    #[test]
    fn a_second_run_finds_nothing_built() {
        let dir = std::env::temp_dir().join(format!("slean-again-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (at, file) in [(".", "test.sh"), ("dep", "Dep.lean")] {
            let at = dir.join(at);
            std::fs::create_dir_all(at.join(".lake/build/lib")).unwrap();
            std::fs::write(at.join(".lake/build/lib/A.olean"), "a").unwrap();
            std::fs::write(at.join(file), "a").unwrap();
        }
        super::without_builds(&dir).unwrap();
        let there = |f: &str| dir.join(f).exists();
        assert!(there("test.sh") && there("dep/Dep.lean"));
        assert!(!there(".lake") && !there("dep/.lake"));
        super::without_builds(&dir.join("none")).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn lake_output_is_order_and_time_independent() {
        let a = "✔ [2/3] Built B (1.2s)\n✔ [1/3] Built A (310ms)\nBuild completed successfully (3 jobs).\n";
        let b = "✔ [1/3] Built A (2.0s)\n✔ [2/3] Built B (95ms)\nBuild completed successfully (3 jobs).\n";
        assert_eq!(normalize_lake(a), normalize_lake(b));
        assert!(normalize_lake(a).contains("Build completed successfully (3 jobs)."));
    }

    #[test]
    fn lake_job_indices_are_completion_order() {
        // Parallel jobs finish in any order, and Lake numbers them as they finish.
        let a = "✔ [1/3] Built B (1.2s)\n⚠ [2/3] Built A\nwarning: x\n";
        let b = "⚠ [1/3] Built A\n✔ [2/3] Built B (95ms)\nwarning: x\n";
        assert_eq!(normalize_lake(a), normalize_lake(b));
        assert!(normalize_lake(a).contains("✔ [?/3] Built B"));
        // Other lines keep their brackets, and the total still counts.
        assert_eq!(strip_job_index("[1/3] other"), "[1/3] other");
        assert_eq!(strip_job_index("✔ [x/3] Built B"), "✔ [x/3] Built B");
        assert_ne!(
            normalize_lake("✔ [1/3] Built B"),
            normalize_lake("✔ [1/4] Built B")
        );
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

/// The machine's CPU count, for [`cacheable`].
fn cpus() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// Whether a script run's result may be replayed from the cache: not a timeout or a transient
/// failure, and not a failure recorded while the machine was overloaded (1-minute load above
/// its CPU count), which timing decides as much as the code: bv_decide's 10 s `sat.timeout` with
/// cadical starved of CPU (lake-config, Dec 10: a load-32-to-66 gate's failure kept replaying).
/// The failure still counts in the run that saw it; the next run executes again.
fn cacheable(is_slean: bool, r: &ScriptRun, cpus: usize) -> bool {
    let overloaded = r.usage.load1.is_some_and(|l| l > cpus as f64);
    !r.exit.limit() && !transient(is_slean, r) && !(overloaded && r.exit != Exit::Code(0))
}
