//! Proof-state snapshot RPC for AI tactic search (spec 032): `$/slean/snapshotPing`,
//! `$/slean/snapshotCapture`, `$/slean/snapshotBranch` and `$/slean/snapshotRelease`, answered
//! by the file worker of the document they name.
//!
//! `snapshotCapture` reuses the worker's elaboration of the document (its command snapshots and
//! info trees, no re-elaboration) to capture the proof state at a tactic position, keeps it
//! under an opaque id, and returns its goals. `snapshotBranch` evaluates candidate tactics on a
//! captured state, in parallel in this process: every branch shares the state's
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

use crate::data::data::json::{self, jarr, jnat, jobj, jstr};
use lean_obj::{Int, LString, Nat, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::lean::data::json::basic::{Json, JsonView};
use lean_types::lean::data::json_rpc::ErrorCode;
use lean_types::lean::server::requests::{
    RequestContext, RequestError, SerializedLspResponse, SerializedLspResponseApi as _,
};
use lean_types::prelude::*;
use proof_state::{BranchOptions, BranchOutcome, CaptureError, ProofState};
use protocol::{BranchParams, ReleaseParams, jstrs, ms};
use slean_base::sync::{Arc, Mutex};
use slean_rt::attempt::{Came, Stop, Tries, Why, lets_go, side_by_side};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use store::SnapshotStore;

pub use protocol::is_snapshot_method;

/// A file worker's snapshots and their health. Each worker has its own, its session's where a
/// process runs several (spec 044 FR3): shared, one file's snapshot ids answered another file's
/// requests, its captures evicted the other's and its stuck candidates degraded the other.
struct Snapshots {
    store: Mutex<SnapshotStore<Arc<ProofState>>>,
    /// The candidates given up that still run (each holds a thread and a core until it ends,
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

fn store(s: &Snapshots) -> slean_base::sync::MutexGuard<'_, SnapshotStore<Arc<ProofState>>> {
    s.store.lock().unwrap_or_else(|e| e.into_inner())
}

fn available_threads() -> usize {
    slean_base::concurrency::budget()
}

/// A complete response carrying `j`.
fn response(j: Json) -> SerializedLspResponse {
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
    match protocol::uri_of(params) {
        Some(uri) => Route::Worker(LString::new(&uri)),
        None if method == protocol::PING => Route::Answer(ping_json(None)),
        None => Route::Invalid(format!(
            "`{method}` needs the document: `textDocument.uri` (or `uri`)"
        )),
    }
}

/// `snapshotPing`'s result: the protocol and, from a worker, its table.
fn ping_json(table: Option<&SnapshotStore<Arc<ProofState>>>) -> Json {
    let mut fields = vec![
        ("protocol", jnat(Nat::from_u64(protocol::PROTOCOL_VERSION))),
        ("server", jstr("slean")),
        ("methods", jstrs(&protocol::METHODS)),
        ("workerThreads", jnat(Nat::small(available_threads()))),
    ];
    if let Some(t) = table {
        fields.push(("snapshots", jnat(Nat::small(t.len()))));
        fields.push(("capacity", jnat(Nat::small(t.capacity()))));
        fields.push(("evicted", jnat(Nat::from_u64(t.evicted()))));
    }
    with_health(fields)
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
    use crate::data::data::json::{get_obj_val_d, is_null, mk_obj, set_obj_val_bang};
    let (caps, exp) = (LString::new("capabilities"), LString::new("experimental"));
    let capabilities = get_obj_val_d(j.clone(), &caps);
    let experimental = match get_obj_val_d(capabilities.clone(), &exp) {
        none if is_null(&none) => mk_obj(&lean_types::List::nil()),
        some => some,
    };
    let is_object = |j: &Json| matches!(j.view(), JsonView::Obj { .. });
    if !is_object(&capabilities) || !is_object(&experimental) {
        return j;
    }
    let ours = LString::new("sleanSnapshotRpc");
    let experimental = set_obj_val_bang(experimental, ours, Json::bool(true));
    set_obj_val_bang(j, caps, set_obj_val_bang(capabilities, exp, experimental))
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
    match method {
        protocol::PING => Ok(crate::server::server::requests::request_task_pure(
            response(ping_json(Some(&store(&snapshots())))).into_obj(),
        )),
        protocol::RELEASE => {
            let p = protocol::parse_release(&params).map_err(invalid_params)?;
            let s = snapshots();
            let mut t = store(&s);
            let released = match p {
                ReleaseParams::Ids(ids) => t.release(ids.iter().map(String::as_str)),
                ReleaseParams::All => t.clear(),
            };
            let r = jobj(vec![
                ("released", jnat(Nat::small(released.len()))),
                ("remaining", jnat(Nat::small(t.len()))),
            ]);
            drop(t);
            lets_go(released);
            Ok(crate::server::server::requests::request_task_pure(
                response(r).into_obj(),
            ))
        }
        protocol::CAPTURE => {
            let p = protocol::parse_capture(&params).map_err(invalid_params)?;
            spawn(rc, move |rc| capture(rc, &p))
        }
        protocol::BRANCH => {
            let p = protocol::parse_branch(&params).map_err(invalid_params)?;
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
    f: impl Fn(&RequestContext) -> Result<Json, RequestError> + Send + Sync + 'static,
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
            .map(response);
        lean_obj::closure::est_out(r.map(Value::into_obj).map_err(Value::into_obj))
    });
    crate::server::server::requests::request_m_as_task(act.into_obj(), rc)
}

fn cancelled(rc: &RequestContext) -> bool {
    crate::server::server::requests::request_m_check_cancelled(rc).is_err()
}

/// Why a candidate was stopped, as the response says it.
fn says(why: Why) -> &'static str {
    match why {
        Why::Late => "timeout",
        Why::CalledOff | Why::Enough | Why::NoThread => "cancelled",
    }
}

/// The calling thread is unparked once the request is cancelled, until this is dropped.
fn wakes_when_cancelled(rc: &RequestContext) -> lean_types::Task<Obj> {
    let me = std::thread::current();
    let wakes = crate::server::support::closure_fn(2, move |_| {
        me.unpark();
        Obj::boxed(0)
    });
    let is_cancelled =
        crate::server::server::request_cancellation::request_cancellation_token_request_cancellation_task(
            rc.cancel_tk(),
        );
    lean_types::externs::init::system::io::base_io_map_task::<Obj, Obj>(
        wakes.into_obj(),
        lean_types::Task::from_obj(is_cancelled.into_obj()),
        Nat::small(0),
        true,
    )
}

/// `snapshotCapture` (spec 032 FR2).
fn capture(rc: &RequestContext, p: &protocol::CaptureParams) -> Result<Json, RequestError> {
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
    let (goals, guarded) = (state.goals_pp.clone(), state.guard.is_some());
    let version = Json::num(json::from_int(Int::from_i64(state.version)));
    let hole_kind = state.hole_kind;
    let (id, evicted) = store(&snapshots()).insert(Arc::new(state));
    lets_go(evicted);
    Ok(with_health(vec![
        ("snapshotId", jstr(&id)),
        ("goals", jstrs(&goals)),
        ("holeKind", jstr(hole_kind)),
        ("version", version),
        ("line", jnat(Nat::from_u64(p.line))),
        ("character", jnat(Nat::from_u64(p.character))),
        ("envBeforeDeclaration", Json::bool(!guarded)),
        ("elapsedMs", ms(started.elapsed())),
    ]))
}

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

/// The answer of these fields, with the worker's health, as every one (spec 032 FR10).
fn with_health(mut fields: Vec<(&str, Json)>) -> Json {
    let stuck = snapshots().stuck.load(Ordering::SeqCst);
    fields.push(("stuckCandidates", jnat(Nat::small(stuck))));
    fields.push(("degraded", Json::bool(degraded())));
    jobj(fields)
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

/// One branch request's candidates, each a try of its own (spec 010 FR118).
struct Candidates {
    parent: Arc<ProofState>,
    candidates: Vec<String>,
    opts: BranchOptions,
    /// The worker's snapshots, whose `stuck` counts those that are given up and go on.
    snapshots: Arc<Snapshots>,
}

impl Tries for Candidates {
    type Out = BranchOutcome;

    fn run(&self, i: usize, stops: &dyn Fn(Stop)) -> BranchOutcome {
        let token = Shared::new(slean_init::system::init::system::cancel_token::new());
        let its = token.clone();
        stops(Box::new(move || {
            slean_init::system::init::system::cancel_token::set(its.get());
        }));
        let cand = &self.candidates[i];
        let run = || proof_state::run_candidate(&self.parent, cand, &self.opts, Some(&token));
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).unwrap_or_else(|p| {
            let what = p
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default();
            no_outcome(cand, Duration::ZERO, format!("internal error: {what}"))
        })
    }

    fn is_given_up(&self, _: usize) -> bool {
        // (no more threads for this worker, once there are too many of them)
        self.snapshots.stuck.fetch_add(1, Ordering::SeqCst) + 1 < max_stuck()
    }

    fn has_ended_after_all(&self, _: usize) {
        self.snapshots.stuck.fetch_sub(1, Ordering::SeqCst);
    }
}

/// What's said of a candidate that came to nothing by itself.
fn no_outcome(candidate: &str, elapsed: Duration, error: String) -> BranchOutcome {
    BranchOutcome {
        out: protocol::CandidateOut {
            candidate: candidate.to_owned(),
            elapsed,
            error: Some(error),
            ..Default::default()
        },
        child: None,
    }
}

/// `snapshotBranch` (spec 032 FR3): the candidates evaluated on worker tasks sharing the parent
/// state, child snapshots stored in candidate order.
fn branch(rc: &RequestContext, p: &BranchParams) -> Result<Json, RequestError> {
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
    let snapshots = snapshots();
    let tries = Candidates {
        parent: parent.clone(),
        candidates: p.candidates.clone(),
        opts: BranchOptions {
            max_heartbeats: p.max_heartbeats,
            kernel_check: p.kernel_check,
            keep_child: p.keep_children,
            goal_index,
        },
        snapshots: snapshots.clone(),
    };
    // spec 032 FR10: a candidate is stopped through its cancel token once it has run for `timeoutMs`, and so are all once the request is cancelled (`$/cancelRequest`, which wakes this thread).
    let limit = p.timeout_ms.map(Duration::from_millis);
    let _wakes = wakes_when_cancelled(rc);
    let came = side_by_side(tries, vec![limit; n], Some(threads), &|| cancelled(rc));
    let outcomes = came.into_iter().zip(&p.candidates);
    let outcomes = outcomes.map(|(came, candidate)| match came {
        Came::Ended(mut its, why) => {
            if let Some(why) = why
                && its.out.error.as_deref() == Some(proof_state::INTERRUPTED)
            {
                its.out.error = Some(says(why).into());
            }
            its
        }
        Came::GoesOn(why, ran) => {
            let error = format!(
                "{}: the candidate did not stop (it runs pure code that never checks for \
                 cancellation; it keeps running)",
                says(why)
            );
            no_outcome(candidate, ran, error)
        }
        Came::Never(why) => {
            let error = match why {
                Why::Enough => {
                    "not run: the snapshot server is degraded (too many candidates never stopped)"
                        .into()
                }
                Why::NoThread => format!("not run: {}", slean_base::thread::REFUSED),
                Why::Late | Why::CalledOff => says(why).into(),
            };
            no_outcome(candidate, Duration::ZERO, error)
        }
    });
    let outcomes: Vec<BranchOutcome> = outcomes.collect();
    let (mut results, mut evicted) = (Vec::with_capacity(n), Vec::new());
    {
        let mut t = store(&snapshots);
        for o in outcomes {
            let mut out = o.out;
            if let Some(child) = o.child {
                let (id, gone) = t.insert(Arc::new(child));
                out.child_snapshot_id = Some(id);
                evicted.extend(gone);
            }
            results.push(out.to_json());
        }
    }
    let depth = parent.depth;
    // (this request may be the last that has it, where it was released or evicted meanwhile)
    evicted.push(parent);
    lets_go(evicted);
    Ok(with_health(vec![
        ("snapshotId", jstr(&p.snapshot_id)),
        ("depth", jnat(Nat::small(depth as usize))),
        ("parallel", Json::bool(threads > 1)),
        ("threads", jnat(Nat::small(threads))),
        ("elapsedMs", ms(started.elapsed())),
        ("results", jarr(results)),
    ]))
}
