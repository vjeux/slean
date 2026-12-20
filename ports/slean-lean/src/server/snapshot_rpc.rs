//! Proof-state snapshot RPC for AI tactic search (spec 032): `$/slean/snapshotPing`,
//! `$/slean/snapshotCapture`, `$/slean/snapshotBranch` and `$/slean/snapshotRelease`, answered
//! by the file worker of the document they name.
//!
//! `snapshotCapture` reuses the worker's elaboration of the document (its command snapshots and
//! info trees, no re-elaboration) to capture the proof state at a tactic position, keeps it
//! under an opaque id, and returns its goals. `snapshotBranch` evaluates candidate tactics on a
//! captured state, in parallel on Lean tasks of this process: every branch shares the state's
//! environment (the imports and the file prefix, gigabytes) by reference and builds only the
//! small states the candidate changes. A candidate that leaves goals yields a child snapshot, for
//! recursive tree search. Snapshots live in a bounded least-recently-used table until released.
//!
//! Inspired by "Keep the Proof State Live" (arXiv:2605.25556) and `A2DR1/Lean_Snapshot`.
//! The hooks that reach this module: the file worker's `handlePreRequestSpecialCases?`
//! (`server/file_worker.rs`) and the watchdog's request forwarding (`server/watchdog.rs`), which
//! routes these methods by their `textDocument.uri`.

pub mod proof_state;
pub mod protocol;
pub mod store;

use lean_obj::{LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::ExceptView;
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::json_rpc::ErrorCode;
use lean_types::lean::server::requests::{
    RequestContext, RequestContextApi as _, RequestError, RequestErrorApi as _,
    SerializedLspResponse, SerializedLspResponseApi as _,
};
use lean_types::prelude::*;
use proof_state::{BranchOptions, BranchOutcome, CaptureError, ProofState};
use protocol::{BranchParams, ReleaseParams, ms};
use serde_json::{Value as JsonValue, json};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use store::SnapshotStore;

pub use protocol::is_snapshot_method;

/// A file worker's snapshots and their health. Each worker has its own, in its session (spec 044
/// FR3): the language server's workers are sessions of one session server (spec 044 FR23), and
/// one file's snapshot ids answered another file's requests, its captures evicted the other's and
/// its stuck candidates degraded the other.
struct Snapshots {
    store: Mutex<SnapshotStore<Arc<ProofState>>>,
    /// Abandoned candidates whose tasks still run (each holds a thread and a core until it ends,
    /// which pure code that never checks for cancellation never does).
    stuck: AtomicUsize,
}

impl Default for Snapshots {
    fn default() -> Self {
        let capacity =
            store::capacity_from_env(slean_base::tune::<String>("snapshot-capacity").as_deref());
        Snapshots {
            store: Mutex::new(SnapshotStore::new(capacity, id_prefix())),
            stuck: AtomicUsize::new(0),
        }
    }
}

static SNAPSHOTS: lean_obj::session::SessionLocal<Snapshots> =
    lean_obj::session::SessionLocal::new();

/// The bound session's worker's snapshots.
fn snapshots() -> Arc<Snapshots> {
    SNAPSHOTS.get()
}

/// A prefix that makes this worker's ids distinct from another worker's (spec 032 FR5): another
/// process's, or another session's of this one (it ends with the bound session's id).
pub fn id_prefix() -> String {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.subsec_nanos())
        .unwrap_or(0);
    format!(
        "s{:x}{:04x}{:x}-",
        std::process::id(),
        nanos & 0xffff,
        slean_rt::session::bound_session_id()
    )
}

fn store(s: &Snapshots) -> std::sync::MutexGuard<'_, SnapshotStore<Arc<ProofState>>> {
    s.store.lock().unwrap_or_else(|e| e.into_inner())
}

fn available_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

// ---------------------------------------------------------------------------------------------
// JSON between Lean's `Json` and `serde_json`.

/// `params` as a `serde_json` value (through its compact text).
fn to_serde(j: Json) -> Result<JsonValue, String> {
    let s = crate::data::data::json::compress(j);
    serde_json::from_str(s.as_str()).map_err(|e| format!("malformed parameters: {e}"))
}

/// A `serde_json` value as Lean's `Json`.
fn to_lean_json(v: &JsonValue) -> Json {
    match crate::data::data::json_parse::parse(LString::new(&v.to_string())).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        _ => unreachable!("serde_json writes valid JSON"),
    }
}

/// A complete response carrying `v`.
fn response(v: &JsonValue) -> SerializedLspResponse {
    let j = to_lean_json(v);
    let s = crate::data::data::json::compress(j.clone());
    SerializedLspResponse::mk(LOption::some(j), s, true)
}

fn invalid_params(msg: impl AsRef<str>) -> RequestError {
    RequestError::mk(ErrorCode::InvalidParams, LString::new(msg.as_ref()))
}

fn internal_error(msg: impl AsRef<str>) -> RequestError {
    RequestError::mk(ErrorCode::InternalError, LString::new(msg.as_ref()))
}

// ---------------------------------------------------------------------------------------------
// The watchdog's routing.

/// Where the watchdog sends a snapshot request.
pub enum Route {
    /// To the file worker of this document.
    Worker(LString),
    /// Answered by the watchdog itself (`snapshotPing` naming no document).
    Answer(Json),
    /// Rejected: an invalid-parameters error with this message.
    Invalid(String),
}

/// The route of a snapshot request (spec 032 FR6): every method names its document, except a
/// capability `snapshotPing`, which the watchdog answers.
pub fn route(method: &str, params: &Json) -> Route {
    let v = match to_serde(params.clone()) {
        Ok(v) => v,
        Err(e) => return Route::Invalid(e),
    };
    match protocol::uri_of(&v) {
        Some(uri) => Route::Worker(LString::new(&uri)),
        None if method == protocol::PING => Route::Answer(to_lean_json(&ping_json(None))),
        None => Route::Invalid(format!(
            "`{method}` needs the document: `textDocument.uri` (or `uri`)"
        )),
    }
}

/// `snapshotPing`'s result: the protocol and, from a worker, its table.
fn ping_json(table: Option<&SnapshotStore<Arc<ProofState>>>) -> JsonValue {
    let mut v = json!({
        "protocol": protocol::PROTOCOL_VERSION,
        "server": "slean",
        "methods": protocol::METHODS,
        "workerThreads": available_threads(),
    });
    health(&mut v);
    if let Some(t) = table {
        v["snapshots"] = json!(t.len());
        v["capacity"] = json!(t.capacity());
        v["evicted"] = json!(t.evicted());
    }
    v
}

/// The watchdog's `initialize` result as JSON, the snapshot methods advertised beside Lean's
/// own experimental capabilities (spec 032 FR1): `capabilities.experimental.sleanSnapshotRpc`.
pub fn initialize_result_json(
    result: lean_types::lean::data::lsp::init_shutdown::InitializeResult,
) -> Json {
    let inst =
        crate::lean_globals::lean::data::lsp::init_shutdown::INST_TO_JSON_INITIALIZE_RESULT.get();
    let j = Json::from_obj(
        lean_obj::closure::Closure::cast_ref(inst.as_obj()).apply1(result.into_obj()),
    );
    let Ok(mut v) = to_serde(j.clone()) else {
        return j;
    };
    let Some(caps) = v.get_mut("capabilities").and_then(JsonValue::as_object_mut) else {
        return j;
    };
    let exp = caps.entry("experimental").or_insert_with(|| json!({}));
    let Some(exp) = exp.as_object_mut() else {
        return j;
    };
    exp.insert("sleanSnapshotRpc".into(), json!(true));
    to_lean_json(&v)
}

// ---------------------------------------------------------------------------------------------
// The file worker's handlers.

/// Answers a snapshot request in the file worker (spec 032 FR1): a `RequestTask` of its
/// serialized response. Capture and branch run in a dedicated task.
pub fn handle_request(
    method: &str,
    params: Json,
    rc: &RequestContext,
) -> Result<Obj, RequestError> {
    let v = to_serde(params).map_err(invalid_params)?;
    match method {
        protocol::PING => Ok(crate::server::server::requests::request_task_pure(
            response(&ping_json(Some(&store(&snapshots())))).into_obj(),
        )),
        protocol::RELEASE => {
            let p = protocol::parse_release(&v).map_err(invalid_params)?;
            let s = snapshots();
            let mut t = store(&s);
            let released = match p {
                ReleaseParams::Ids(ids) => t.release(ids.iter().map(String::as_str)),
                ReleaseParams::All => t.clear(),
            };
            let r = json!({"released": released, "remaining": t.len()});
            drop(t);
            Ok(crate::server::server::requests::request_task_pure(
                response(&r).into_obj(),
            ))
        }
        protocol::CAPTURE => {
            let p = protocol::parse_capture(&v).map_err(invalid_params)?;
            spawn(rc, move |rc| capture(rc, &p))
        }
        protocol::BRANCH => {
            let p = protocol::parse_branch(&v).map_err(invalid_params)?;
            spawn(rc, move |rc| branch(rc, &p))
        }
        _ => Err(
            crate::server::server::requests::request_error_method_not_found(&LString::new(method)),
        ),
    }
}

/// `RequestM.asTask`: `f` run on a dedicated task, its result the request's response (a Rust
/// panic becomes an internal error instead of unwinding into Lean's task).
fn spawn(
    rc: &RequestContext,
    f: impl Fn(&RequestContext) -> Result<JsonValue, RequestError> + Send + Sync + 'static,
) -> Result<Obj, RequestError> {
    let act = crate::server::support::closure_fn(2, move |args| {
        let rc = RequestContext::from_obj(crate::server::support::arg2(args).0);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(&rc)))
            .unwrap_or_else(|p| {
                let what = p
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_default();
                Err(internal_error(format!("internal error: {what}")))
            })
            .map(|v| response(&v));
        lean_obj::closure::est_out(r.map(Value::into_obj).map_err(Value::into_obj))
    });
    crate::server::server::requests::request_m_as_task(act.into_obj(), rc)
}

fn cancelled(rc: &RequestContext) -> bool {
    crate::server::server::requests::request_m_check_cancelled(rc).is_err()
}

/// `snapshotCapture` (spec 032 FR2).
fn capture(rc: &RequestContext, p: &protocol::CaptureParams) -> Result<JsonValue, RequestError> {
    let started = Instant::now();
    let deadline = p.timeout_ms.map(|t| started + Duration::from_millis(t));
    let doc = rc.doc().clone();
    let is_cancelled = || cancelled(rc);
    let state =
        proof_state::capture(&doc, p.line, p.character, deadline, &is_cancelled).map_err(|e| {
            match e {
                CaptureError::NoState(m) => invalid_params(m),
                CaptureError::Timeout(_) => internal_error(format!(
                    "timeout: the elaboration did not reach {}:{} within {} ms",
                    p.line,
                    p.character,
                    p.timeout_ms.unwrap_or(0)
                )),
                CaptureError::Cancelled => {
                    crate::lean_globals::lean::server::requests::REQUEST_CANCELLED
                        .get()
                        .clone()
                }
                CaptureError::Internal(m) => internal_error(m),
            }
        })?;
    let (goals, version, guarded) = (state.goals_pp.clone(), state.version, state.guard.is_some());
    let hole_kind = state.hole_kind;
    let id = store(&snapshots()).insert(Arc::new(state));
    let mut v = json!({
        "snapshotId": id,
        "goals": goals,
        "holeKind": hole_kind,
        "version": version,
        "line": p.line,
        "character": p.character,
        "envBeforeDeclaration": !guarded,
        "elapsedMs": ms(started.elapsed()),
    });
    health(&mut v);
    Ok(v)
}

/// `Task.Priority.max`, the highest priority of Lean's thread pool: candidates run on the pool's
/// threads, which live on, rather than on a dedicated thread each (the request's own task is
/// dedicated, so its watching never holds a pool thread; a candidate blocked on a task makes
/// the pool start another thread, as `Task.get` does).
const PRIO_MAX: usize = 8;

/// `Task.Priority.dedicated`: a thread of its own, for the task that takes over the queue of a
/// worker whose candidate never stopped.
const PRIO_DEDICATED: usize = 9;

/// How long a candidate whose cancel token is set may take to stop before the request stops
/// waiting for it.
const STOP_GRACE: Duration = Duration::from_millis(1000);

/// How many stuck candidates the worker tolerates before it is degraded and refuses branch
/// requests: half the machine's threads (`SLEAN_TUNE=snapshot-max-stuck` overrides it).
fn max_stuck() -> usize {
    slean_base::tune::<usize>("snapshot-max-stuck")
        .unwrap_or_else(|| available_threads() / 2)
        .max(1)
}

fn degraded() -> bool {
    snapshots().stuck.load(Ordering::SeqCst) >= max_stuck()
}

/// The worker's health, in every snapshot response (spec 032 FR10).
fn health(v: &mut JsonValue) {
    v["stuckCandidates"] = json!(snapshots().stuck.load(Ordering::SeqCst));
    v["degraded"] = json!(degraded());
}

fn degraded_error() -> RequestError {
    internal_error(format!(
        "the snapshot server is degraded: {} candidates never stopped after their cancel token \
         (pure code that never checks for cancellation) and keep {} threads busy; restart the \
         file worker (close and reopen the document). Untrusted candidates belong in \
         `slean verify-batch`, whose worker processes it kills",
        snapshots().stuck.load(Ordering::SeqCst),
        snapshots().stuck.load(Ordering::SeqCst)
    ))
}

/// One branch request's shared work: candidates handed out in order to the worker tasks.
struct Work {
    parent: Arc<ProofState>,
    candidates: Vec<String>,
    opts: BranchOptions,
    next: AtomicUsize,
    tokens: Vec<Option<Shared<CancelToken>>>,
    started: Mutex<Vec<Option<Instant>>>,
    results: Mutex<Vec<Option<BranchOutcome>>>,
    /// Candidates the request stopped waiting for (written under `results`' lock, as results
    /// are, so that `stuck` counts exactly the abandoned candidates still running).
    abandoned: Vec<std::sync::atomic::AtomicBool>,
    /// The worker's snapshots, whose `stuck` counts the candidates abandoned.
    snapshots: Arc<Snapshots>,
}

impl Work {
    /// Evaluates candidates until none is left (one worker task's loop).
    fn drain(&self) {
        loop {
            let i = self.next.fetch_add(1, Ordering::SeqCst);
            if i >= self.candidates.len() {
                return;
            }
            self.started.lock().unwrap_or_else(|e| e.into_inner())[i] = Some(Instant::now());
            let cand = &self.candidates[i];
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                proof_state::run_candidate(&self.parent, cand, &self.opts, self.tokens[i].as_ref())
            }))
            .unwrap_or_else(|p| {
                let what = p
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_default();
                BranchOutcome {
                    out: protocol::CandidateOut {
                        candidate: cand.clone(),
                        error: Some(format!("internal error: {what}")),
                        ..Default::default()
                    },
                    child: None,
                }
            });
            let mut results = self.results.lock().unwrap_or_else(|e| e.into_inner());
            results[i] = Some(r);
            if self.abandoned[i].load(Ordering::SeqCst) {
                self.snapshots.stuck.fetch_sub(1, Ordering::SeqCst);
            }
        }
    }
}

/// `snapshotBranch` (spec 032 FR3): the candidates evaluated on worker tasks sharing the parent
/// state, child snapshots stored in candidate order.
fn branch(rc: &RequestContext, p: &BranchParams) -> Result<JsonValue, RequestError> {
    if degraded() {
        return Err(degraded_error());
    }
    let started = Instant::now();
    let parent = store(&snapshots()).get(&p.snapshot_id).ok_or_else(|| {
        invalid_params(format!(
            "unknown snapshot id `{}` (released, evicted, or from another worker)",
            p.snapshot_id
        ))
    })?;
    let goal_index = match p.goal_index {
        None => None,
        Some(k) => {
            let n_goals = parent.goals_pp.len();
            if k as usize >= n_goals {
                return Err(invalid_params(format!(
                    "goalIndex {k}: the snapshot has {n_goals} goal(s)"
                )));
            }
            Some(k as usize)
        }
    };
    let n = p.candidates.len();
    let threads = protocol::branch_threads(p, available_threads());
    let tokens = (0..n)
        .map(|_| {
            Some(Shared::new(
                slean_init::system::init::system::cancel_token::new(),
            ))
        })
        .collect();
    let work = Arc::new(Work {
        parent: parent.clone(),
        candidates: p.candidates.clone(),
        opts: BranchOptions {
            max_heartbeats: p.max_heartbeats,
            kernel_check: p.kernel_check,
            keep_child: p.keep_children,
            goal_index,
        },
        next: AtomicUsize::new(0),
        tokens,
        started: Mutex::new(vec![None; n]),
        results: Mutex::new((0..n).map(|_| None).collect()),
        abandoned: (0..n)
            .map(|_| std::sync::atomic::AtomicBool::new(false))
            .collect(),
        snapshots: snapshots(),
    });
    let spawn_drain = |prio: usize| -> lean_types::Task<Obj> {
        let w = work.clone();
        let act = crate::server::support::closure_fn(1, move |_world| {
            w.drain();
            lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
        });
        let t = slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(prio));
        lean_types::Task::from_obj(t.into_obj())
    };
    // The worker tasks' handles (dropping one would not stop it).
    let mut tasks: Vec<lean_types::Task<Obj>> =
        (0..threads).map(|_| spawn_drain(PRIO_MAX)).collect();
    // The request's thread watches the candidates' clocks (`timeoutMs`) and the request's
    // cancellation (`$/cancelRequest`, a document edit), and stops candidates through their
    // cancel tokens (spec 032 FR10). A candidate that does not stop within `STOP_GRACE` of its
    // token (pure code that never checks it, such as a `run_tac` loop) is abandoned: the
    // response reports it, and a dedicated task takes over the queue its worker held.
    let limit = p.timeout_ms.map(Duration::from_millis);
    let mut fired: Vec<Option<&'static str>> = vec![None; n];
    let mut fired_at: Vec<Option<Instant>> = vec![None; n];
    let mut abandoned = vec![false; n];
    let mut skipped = vec![false; n];
    loop {
        let finished: Vec<bool> = work
            .results
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .map(Option::is_some)
            .collect();
        if (0..n).all(|i| finished[i] || abandoned[i] || skipped[i]) {
            break;
        }
        let stop_all = cancelled(rc);
        let starts = work
            .started
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        for i in 0..n {
            if finished[i] || abandoned[i] || skipped[i] {
                continue;
            }
            if let Some(at) = fired_at[i] {
                if at.elapsed() >= STOP_GRACE && starts[i].is_some() {
                    abandoned[i] = true;
                    {
                        let results = work.results.lock().unwrap_or_else(|e| e.into_inner());
                        if results[i].is_none() {
                            work.abandoned[i].store(true, Ordering::SeqCst);
                            work.snapshots.stuck.fetch_add(1, Ordering::SeqCst);
                        }
                    }
                    if degraded() {
                        // No more threads for this worker: the candidates not started yet are
                        // not run.
                        let first = work.next.swap(n, Ordering::SeqCst).min(n);
                        for k in first..n {
                            skipped[k] = true;
                        }
                    } else if work.next.load(Ordering::SeqCst) < n {
                        tasks.push(spawn_drain(PRIO_DEDICATED));
                    }
                }
                continue;
            }
            let late = limit.is_some_and(|l| starts[i].is_some_and(|s| s.elapsed() >= l));
            if late || stop_all {
                if let Some(tk) = &work.tokens[i] {
                    slean_init::system::init::system::cancel_token::set(tk.get());
                }
                fired[i] = Some(if late { "timeout" } else { "cancelled" });
                fired_at[i] = Some(Instant::now());
            }
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    drop(tasks);
    // Each settled candidate's outcome; an abandoned one's stays with its task.
    let starts = work
        .started
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    let outcomes: Vec<BranchOutcome> = {
        let mut r = work.results.lock().unwrap_or_else(|e| e.into_inner());
        (0..n)
            .map(|i| {
                r[i].take().unwrap_or_else(|| BranchOutcome {
                    out: protocol::CandidateOut {
                        candidate: p.candidates[i].clone(),
                        elapsed_ms: starts[i].map_or(0.0, |s| ms(s.elapsed())),
                        error: Some(match fired[i] {
                            _ if skipped[i] => "not run: the snapshot server is degraded (too \
                                                many candidates never stopped)"
                                .into(),
                            Some(why) => format!(
                                "{why}: the candidate did not stop (it runs pure code that \
                                 never checks for cancellation; its task keeps running)"
                            ),
                            None => "internal error: the candidate did not run".into(),
                        }),
                        ..Default::default()
                    },
                    child: None,
                })
            })
            .collect()
    };
    let mut results = Vec::with_capacity(n);
    {
        let mut t = store(&work.snapshots);
        for (i, o) in outcomes.into_iter().enumerate() {
            let mut out = o.out;
            if let Some(why) = fired[i]
                && out.error.as_deref() == Some(proof_state::INTERRUPTED)
            {
                out.error = Some(why.to_string());
            }
            if let Some(child) = o.child {
                out.child_snapshot_id = Some(t.insert(Arc::new(child)));
            }
            results.push(out.to_json());
        }
    }
    let mut v = json!({
        "snapshotId": p.snapshot_id,
        "depth": parent.depth,
        "parallel": threads > 1,
        "threads": threads,
        "elapsedMs": ms(started.elapsed()),
        "results": results,
    });
    health(&mut v);
    Ok(v)
}
