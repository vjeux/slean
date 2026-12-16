//! slean's extensions of the REPL protocol (spec 034 FR4, FR7): opt-in, enabled only through
//! fields under one top-level key, `slean`, which the reference REPL ignores; a request with
//! none of them is a reference request and gets the reference response.
//!
//! - Tactic batch (FR7): `{"proofState": n, "slean": {"tactics": ["t₁", "t₂", …]}}` runs each
//!   tactic from proof state `n`, in parallel, and answers
//!   `{"slean": {"results": [r₁, r₂, …]}}`, each `rᵢ` the response
//!   `{"tactic": "tᵢ", "proofState": n}` would get, the new proof states numbered in list order.

use super::snapshots::ProofSnapshot;
use super::tactic::{Step, StepData, compute_step, emit_step};
use super::{State, Uncaught, error_value, mk_obj};
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::OptionApi as _;
use lean_types::init::prelude::ExceptView;
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonView};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// The extension fields of a request (its `slean` object).
#[derive(Clone, Default)]
pub struct Ext {
    /// FR7: the tactics of a tactic batch.
    pub tactics: Option<Vec<String>>,
    /// FR8: the commands of a command batch (each a `REPL.Command` object).
    pub commands: Option<Vec<Json>>,
    /// FR9: the time limit of the request (or of each item of a batch), in milliseconds.
    pub timeout_ms: Option<u64>,
    /// FR10: whether a command's response (or each command's of a batch) carries the cheat check.
    pub cheat_check: bool,
}

/// The fields `slean` may hold.
const KNOWN: &[&str] = &[
    "tactics",
    "commands",
    "timeoutMs",
    "cheatCheck",
    "isolate",
    "memoryLimitMb",
];

/// The request's `slean` object: `None` when it has none (or `null`); an error for anything
/// but an object of known fields.
pub fn parse_ext(j: &Json) -> Result<Option<Ext>, String> {
    let s = slean_lean::data::data::json::get_obj_val_d(j.clone(), &LString::new("slean"));
    let kvs = match s.view() {
        JsonView::Null => return Ok(None),
        JsonView::Obj { .. } => object_fields(&s),
        _ => return Err("slean: `slean` must be an object".into()),
    };
    let mut ext = Ext::default();
    for (k, v) in kvs {
        match k.as_str() {
            "tactics" => {
                let JsonView::Arr { elems } = v.view() else {
                    return Err("slean: `tactics` must be an array of strings".into());
                };
                let mut ts = vec![];
                for e in elems.iter() {
                    match e.view() {
                        JsonView::Str { s } => ts.push(s.as_str().to_string()),
                        _ => return Err("slean: `tactics` must be an array of strings".into()),
                    }
                }
                ext.tactics = Some(ts);
            }
            "commands" => {
                let JsonView::Arr { elems } = v.view() else {
                    return Err("slean: `commands` must be an array of command objects".into());
                };
                ext.commands = Some(elems.iter().cloned().collect());
            }
            "timeoutMs" => {
                let n = slean_lean::data::data::json::get_nat_q(v.clone());
                let ms = match n.view() {
                    ExceptView::Ok { a0 } => a0.to_u64(),
                    _ => None,
                };
                match ms {
                    Some(ms) => ext.timeout_ms = Some(ms),
                    None => return Err("slean: `timeoutMs` must be a natural number".into()),
                }
            }
            // FR11: read by the process in front of this one (repl/supervise.rs).
            "isolate" => match v.view() {
                JsonView::Bool { .. } => {}
                _ => return Err("slean: `isolate` must be a boolean".into()),
            },
            "memoryLimitMb" => {
                let n = slean_lean::data::data::json::get_nat_q(v.clone());
                if !matches!(n.view(), ExceptView::Ok { .. }) {
                    return Err("slean: `memoryLimitMb` must be a natural number".into());
                }
            }
            "cheatCheck" => match v.view() {
                JsonView::Bool { b } => ext.cheat_check = b,
                _ => return Err("slean: `cheatCheck` must be a boolean".into()),
            },
            other => {
                return Err(format!(
                    "slean: unknown field `{other}` (known: {})",
                    KNOWN.join(", ")
                ));
            }
        }
    }
    Ok(Some(ext))
}

/// The fields of a JSON object, by name.
fn object_fields(j: &Json) -> Vec<(String, Json)> {
    let compressed = slean_lean::data::data::json::compress(j.clone());
    // The keys through Lean's own accessors: each key of the compressed object's top level.
    let mut out = vec![];
    for k in top_level_keys(compressed.as_str()) {
        let v = slean_lean::data::data::json::get_obj_val_d(j.clone(), &LString::new(&k));
        out.push((k, v));
    }
    out
}

/// The keys of a compact JSON object's top level, in order (a JSON string's escapes decoded).
fn top_level_keys(s: &str) -> Vec<String> {
    let v: serde_json::Value = match serde_json::from_str(s) {
        Ok(v) => v,
        Err(_) => return vec![],
    };
    match v {
        serde_json::Value::Object(m) => m.keys().cloned().collect(),
        _ => vec![],
    }
}

/// A proof state marked for other threads.
pub(crate) struct SharedSnapshot {
    core_state: Shared<lean_types::lean::core_m::State>,
    core_context: Shared<lean_types::lean::core_m::Context>,
    meta_state: Shared<lean_types::lean::meta::basic::State>,
    meta_context: Shared<lean_types::lean::meta::basic::Context>,
    term_state: Shared<lean_types::lean::elab::term::term_elab_m::TermState>,
    goals: Vec<Shared<lean_types::lean::expr::MVarId>>,
    root_goals: Vec<Shared<lean_types::lean::expr::MVarId>>,
}

impl SharedSnapshot {
    pub(crate) fn new(p: &ProofSnapshot) -> Self {
        SharedSnapshot {
            core_state: Shared::new(p.core_state.clone()),
            core_context: Shared::new(p.core_context.clone()),
            meta_state: Shared::new(p.meta_state.clone()),
            meta_context: Shared::new(p.meta_context.clone()),
            term_state: Shared::new(p.term_state.clone()),
            goals: p.goals.iter().cloned().map(Shared::new).collect(),
            root_goals: p.root_goals.iter().cloned().map(Shared::new).collect(),
        }
    }

    pub(crate) fn get(&self) -> ProofSnapshot {
        ProofSnapshot {
            core_state: self.core_state.get().clone(),
            core_context: self.core_context.get().clone(),
            meta_state: self.meta_state.get().clone(),
            meta_context: self.meta_context.get().clone(),
            term_state: self.term_state.get().clone(),
            goals: self.goals.iter().map(|g| g.get().clone()).collect(),
            root_goals: self.root_goals.iter().map(|g| g.get().clone()).collect(),
        }
    }
}

/// A computed step marked for other threads.
pub(crate) struct SharedStep {
    rec: Vec<SharedSnapshot>,
    result: Result<SharedStepData, String>,
}

struct SharedStepData {
    messages: Vec<Shared<Json>>,
    traces: Vec<String>,
    sorries: Vec<(
        String,
        Shared<lean_types::lean::data::position::Position>,
        Shared<lean_types::lean::data::position::Position>,
        usize,
    )>,
    main: usize,
    goals: Vec<String>,
    status: String,
}

impl SharedStep {
    pub(crate) fn new(s: Step) -> Self {
        SharedStep {
            rec: s.rec.iter().map(SharedSnapshot::new).collect(),
            result: match s.result {
                Ok(d) => Ok(SharedStepData {
                    messages: d.messages.into_iter().map(Shared::new).collect(),
                    traces: d.traces,
                    sorries: d
                        .sorries
                        .into_iter()
                        .map(|p| (p.goal, Shared::new(p.pos), Shared::new(p.end_pos), p.local))
                        .collect(),
                    main: d.main,
                    goals: d.goals,
                    status: d.status,
                }),
                Err(Uncaught(e)) => Err(e),
            },
        }
    }

    pub(crate) fn get(self) -> Step {
        Step {
            rec: self.rec.iter().map(SharedSnapshot::get).collect(),
            result: match self.result {
                Ok(d) => Ok(StepData {
                    messages: d.messages.into_iter().map(Shared::into_inner).collect(),
                    traces: d.traces,
                    sorries: d
                        .sorries
                        .into_iter()
                        .map(|(goal, pos, end_pos, local)| super::command::PendingSorry {
                            goal,
                            pos: pos.into_inner(),
                            end_pos: end_pos.into_inner(),
                            local,
                        })
                        .collect(),
                    main: d.main,
                    goals: d.goals,
                    status: d.status,
                }),
                Err(e) => Err(Uncaught(e)),
            },
        }
    }
}

/// A tactic batch's shared work: the proof state, the tactics, each one's cancellation token
/// (when the batch has a time limit), the next one to take, when each started, and each one's
/// computed step.
struct Batch {
    parent: SharedSnapshot,
    tactics: Vec<String>,
    tokens: Vec<Option<Shared<lean_types::init::system::cancel_token::CancelToken>>>,
    next: AtomicUsize,
    started: Mutex<Vec<Option<Instant>>>,
    results: Mutex<Vec<Option<SharedStep>>>,
}

impl Batch {
    /// Takes tactics until none is left: each run from the proof state (with its token in the
    /// core context, so that the elaborator stops when it is set) and its response computed up
    /// to the ids.
    fn drain(&self) {
        loop {
            let k = self.next.fetch_add(1, Ordering::SeqCst);
            if k >= self.tactics.len() {
                return;
            }
            self.started.lock().unwrap_or_else(|e| e.into_inner())[k] = Some(Instant::now());
            let tk = self.tokens[k].as_ref().map(|t| t.get().clone());
            let step = compute_tactic(&self.parent.get(), &self.tactics[k], tk.as_ref());
            let shared = SharedStep::new(step);
            self.results.lock().unwrap_or_else(|e| e.into_inner())[k] = Some(shared);
        }
    }
}

/// `Task.Priority.max`: the batch runs on the pool's threads.
const PRIO_MAX: usize = 8;

/// How long a computation whose token was set may take to stop before it is abandoned (FR9).
const STOP_GRACE: Duration = Duration::from_secs(1);

/// How many computations were abandoned: they may still be running, so the process exits
/// without waiting for its tasks (`exit_now`).
static ABANDONED: AtomicUsize = AtomicUsize::new(0);

/// Whether the session left computations running that the runtime would wait for at exit.
pub fn abandoned() -> bool {
    ABANDONED.load(Ordering::SeqCst) > 0
}

/// The answer to a request (or batch item) stopped at its time limit (FR9).
pub fn timeout_value(limit_ms: u64) -> Json {
    mk_obj(vec![
        (
            "message",
            super::jstr(&format!(
                "slean: the request ran longer than its time limit of {limit_ms} ms and was stopped"
            )),
        ),
        ("slean", mk_obj(vec![("timeout", Json::bool(true))])),
    ])
}

/// FR7, FR9: each tactic run from proof state `i` on the task pool, then the responses in list
/// order, each as its own tactic-mode request would get it (`Lean error:` and the error for
/// one that fails), the new proof states numbered in list order. With a time limit, a tactic
/// still running when it is over is stopped through its cancellation token (abandoned if it does
/// not stop within `STOP_GRACE`) and answered with `timeout_value`; it records nothing.
pub fn tactic_batch_results(
    state: &mut State,
    i: usize,
    tactics: &[String],
    limit_ms: Option<u64>,
) -> Vec<Json> {
    let n = tactics.len();
    let batch = Arc::new(Batch {
        parent: SharedSnapshot::new(&state.proof_states[i]),
        tactics: tactics.to_vec(),
        tokens: (0..n)
            .map(|_| {
                limit_ms.map(|_| Shared::new(slean_init::system::init::system::cancel_token::new()))
            })
            .collect(),
        next: AtomicUsize::new(0),
        started: Mutex::new(vec![None; n]),
        results: Mutex::new((0..n).map(|_| None).collect()),
    });
    let workers = std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(4)
        .min(n.max(1));
    let mut tasks: Vec<lean_types::Task<Obj>> = vec![];
    let spawn = |b: Arc<Batch>| -> lean_types::Task<Obj> {
        let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
            b.drain();
            lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
        });
        let t =
            slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
        lean_types::Task::from_obj(t.into_obj())
    };
    for _ in 0..workers {
        tasks.push(spawn(batch.clone()));
    }
    let mut timed_out = vec![false; n];
    match limit_ms {
        None => {
            for t in &tasks {
                t.get();
            }
        }
        Some(ms) => {
            // Each tactic's clock starts when a worker takes it; past the limit its token is set,
            // and past the grace it is abandoned (a new worker takes over the rest of the queue).
            let limit = Duration::from_millis(ms);
            let mut fired_at: Vec<Option<Instant>> = vec![None; n];
            let mut abandoned = vec![false; n];
            loop {
                let finished: Vec<bool> = batch
                    .results
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .iter()
                    .map(Option::is_some)
                    .collect();
                if (0..n).all(|k| finished[k] || abandoned[k]) {
                    break;
                }
                let starts = batch
                    .started
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .clone();
                for k in 0..n {
                    if finished[k] || abandoned[k] {
                        continue;
                    }
                    let Some(s) = starts[k] else { continue };
                    match fired_at[k] {
                        None if s.elapsed() >= limit => {
                            if let Some(tk) = &batch.tokens[k] {
                                slean_init::system::init::system::cancel_token::set(tk.get());
                            }
                            fired_at[k] = Some(Instant::now());
                            timed_out[k] = true;
                        }
                        Some(at) if at.elapsed() >= STOP_GRACE => {
                            abandoned[k] = true;
                            ABANDONED.fetch_add(1, Ordering::SeqCst);
                            if batch.next.load(Ordering::SeqCst) < n {
                                tasks.push(spawn(batch.clone()));
                            }
                        }
                        _ => {}
                    }
                }
                std::thread::sleep(Duration::from_millis(1));
            }
        }
    }
    let steps = std::mem::take(&mut *batch.results.lock().unwrap_or_else(|e| e.into_inner()));
    let mut results = vec![];
    for (k, s) in steps.into_iter().enumerate() {
        if timed_out[k] {
            results.push(timeout_value(limit_ms.unwrap_or(0)));
            continue;
        }
        let step = match s {
            Some(s) => s.get(),
            None => Step {
                rec: vec![],
                result: Err(Uncaught("slean: the tactic did not run".into())),
            },
        };
        results.push(match emit_step(state, step) {
            Ok(j) => j,
            Err(Uncaught(e)) => error_value(&format!("Lean error:\n{e}")),
        });
    }
    results
}

/// FR7: a tactic batch's response, `{"slean": {"results": […]}}`.
pub fn run_tactic_batch(
    state: &mut State,
    i: usize,
    tactics: &[String],
    limit_ms: Option<u64>,
) -> Json {
    let results = tactic_batch_results(state, i, tactics, limit_ms);
    mk_obj(vec![(
        "slean",
        mk_obj(vec![("results", Json::arr(LArray::from_vec(results)))]),
    )])
}

/// A decoded command item: its environment's snapshot (when it exists before the batch), its
/// options and text.
type CommandItem = (
    Option<super::share::SharedCmdSnapshot>,
    super::CommandOptions,
    String,
);

/// The language processor's first command of a run, as published for cancellation.
type ProcessorTask =
    Shared<lean_types::Task<lean_types::lean::language::lean::types::CommandParsedSnapshot>>;

/// A command batch's shared work: the items checked here (the others run later, in order), the
/// next one to take, when each started, each one's language processor (for a time limit), and
/// each one's computed outcome.
struct CommandWork {
    items: Vec<Option<CommandItem>>,
    next: AtomicUsize,
    started: Mutex<Vec<Option<Instant>>>,
    processors: Mutex<Vec<Option<ProcessorTask>>>,
    results: Mutex<Vec<Option<super::share::SharedCommand>>>,
    /// FR10: whether each response carries the cheat check.
    cheat: bool,
}

impl CommandWork {
    fn drain(&self) {
        loop {
            let k = self.next.fetch_add(1, Ordering::SeqCst);
            if k >= self.items.len() {
                return;
            }
            let Some((snap, opts, cmd)) = &self.items[k] else {
                continue;
            };
            self.started.lock().unwrap_or_else(|e| e.into_inner())[k] = Some(Instant::now());
            let snapshot = snap.as_ref().map(|s| s.get());
            let publish = |t: &lean_types::Task<
                lean_types::lean::language::lean::types::CommandParsedSnapshot,
            >| {
                self.processors.lock().unwrap_or_else(|e| e.into_inner())[k] =
                    Some(Shared::new(t.clone()));
            };
            let outcome = super::command::compute_command(
                snapshot.as_ref(),
                opts,
                cmd,
                Some(&publish),
                self.cheat,
            );
            let shared = super::share::SharedCommand::new(outcome);
            self.results.lock().unwrap_or_else(|e| e.into_inner())[k] = Some(shared);
        }
    }
}

/// Cancels a run of the language processor (FR9): every snapshot task's cancellation token set
/// as the run reaches it (`SnapshotTask.cancelRec` on the first command's children, which stops
/// the running command and the parsing of the next), on its own task, without waiting.
fn cancel_processor(t: ProcessorTask) {
    let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
        let snap = t.get().get().clone();
        let tree = lean_types::lean::language::basic::SnapshotTree::from_obj(
            slean_lean::elab::language::lean::types::inst_to_snapshot_tree_command_parsed_snapshot_go(
                snap,
                &slean_lean::elab::language::basic::default_transform(),
            ),
        );
        let inst = slean_lean::elab::language::basic::inst_to_snapshot_tree_snapshot_tree();
        use lean_types::lean::language::basic::SnapshotTreeApi as _;
        for c in tree.children().iter() {
            lean_calls::lean::language::basic::cancel_rec::<
                lean_types::lean::language::basic::SnapshotTree,
            >(Value::from_obj(inst.clone()), c.clone());
        }
        lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
    });
    let t = slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
    drop(t);
}

/// FR8, FR9: the items that name an environment existing before the batch (or none) checked on
/// the task pool; then the responses in list order, each as its own request would get it, the
/// new environments and proof states numbered in list order. An item naming an environment made
/// by an earlier item of the batch is checked once that one is recorded; one that is not a
/// command gets the reference's decoding error; one whose own request would end the session gets
/// that error as its response. With a time limit, an item still running past it is cancelled
/// through its language processor (abandoned if it does not stop within `STOP_GRACE`, or if it
/// is still importing) and answered with `timeout_value`; it records nothing.
pub fn command_batch_results(
    state: &mut State,
    decoded: Vec<Result<(super::CommandOptions, Option<Nat>, String), String>>,
    limit_ms: Option<u64>,
    cheat: bool,
) -> Vec<Json> {
    let n = decoded.len();
    let known = state.cmd_states.len();
    let parallel: Vec<Option<CommandItem>> = decoded
        .iter()
        .map(|d| match d {
            Ok((opts, env, cmd)) => match env {
                None => Some((None, opts.clone(), cmd.clone())),
                Some(e) => super::index(e, known).map(|i| {
                    (
                        Some(super::share::SharedCmdSnapshot::new(&state.cmd_states[i])),
                        opts.clone(),
                        cmd.clone(),
                    )
                }),
            },
            Err(_) => None,
        })
        .collect();
    let work = Arc::new(CommandWork {
        items: parallel,
        next: AtomicUsize::new(0),
        started: Mutex::new(vec![None; n]),
        processors: Mutex::new((0..n).map(|_| None).collect()),
        results: Mutex::new((0..n).map(|_| None).collect()),
        cheat,
    });
    let workers = std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(4)
        .min(n.max(1));
    let spawn = |w: Arc<CommandWork>| -> lean_types::Task<Obj> {
        let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
            w.drain();
            lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
        });
        let t =
            slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
        lean_types::Task::from_obj(t.into_obj())
    };
    let mut tasks: Vec<lean_types::Task<Obj>> = (0..workers).map(|_| spawn(work.clone())).collect();
    let mut timed_out = vec![false; n];
    match limit_ms {
        None => {
            for t in &tasks {
                t.get();
            }
        }
        Some(ms) => {
            let limit = Duration::from_millis(ms);
            let mut fired_at: Vec<Option<Instant>> = vec![None; n];
            let mut abandoned = vec![false; n];
            loop {
                let finished: Vec<bool> = work
                    .results
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .iter()
                    .enumerate()
                    .map(|(k, r)| r.is_some() || work.items[k].is_none())
                    .collect();
                if (0..n).all(|k| finished[k] || abandoned[k]) {
                    break;
                }
                let starts = work
                    .started
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .clone();
                for k in 0..n {
                    if finished[k] || abandoned[k] {
                        continue;
                    }
                    let Some(s) = starts[k] else { continue };
                    match fired_at[k] {
                        None if s.elapsed() >= limit => {
                            let p = work.processors.lock().unwrap_or_else(|e| e.into_inner())[k]
                                .clone();
                            if let Some(p) = p {
                                cancel_processor(p);
                            }
                            fired_at[k] = Some(Instant::now());
                            timed_out[k] = true;
                        }
                        Some(at) if at.elapsed() >= STOP_GRACE => {
                            abandoned[k] = true;
                            ABANDONED.fetch_add(1, Ordering::SeqCst);
                            if work.next.load(Ordering::SeqCst) < n {
                                tasks.push(spawn(work.clone()));
                            }
                        }
                        _ => {}
                    }
                }
                std::thread::sleep(Duration::from_millis(1));
            }
        }
    }
    let mut computed = std::mem::take(&mut *work.results.lock().unwrap_or_else(|e| e.into_inner()));
    let mut results = vec![];
    for (k, d) in decoded.into_iter().enumerate() {
        if timed_out[k] {
            results.push(timeout_value(limit_ms.unwrap_or(0)));
            continue;
        }
        let r = match d {
            Err(e) => Ok(error_value(&format!(
                "Could not parse as a valid JSON command:\n{e}"
            ))),
            Ok((opts, env, cmd)) => match computed[k].take() {
                Some(c) => super::command::emit_command(state, c.get()),
                // An item on an environment of this batch: checked now, in order.
                None => match env
                    .as_ref()
                    .and_then(|e| super::index(e, state.cmd_states.len()))
                {
                    Some(_) => super::command::run_command_with(state, &opts, env, &cmd, cheat),
                    None => Ok(error_value("Unknown environment.")),
                },
            },
        };
        results.push(match r {
            Ok(j) => j,
            Err(Uncaught(e)) => error_value(&format!("uncaught exception: {e}")),
        });
    }
    results
}

/// FR8: a command batch's response, `{"slean": {"results": […]}}`.
pub fn run_command_batch(
    state: &mut State,
    items: &[Json],
    limit_ms: Option<u64>,
    cheat: bool,
) -> Json {
    let decoded = items.iter().map(super::decode_command).collect();
    let results = command_batch_results(state, decoded, limit_ms, cheat);
    mk_obj(vec![(
        "slean",
        mk_obj(vec![("results", Json::arr(LArray::from_vec(results)))]),
    )])
}

/// A tactic run from proof state `p` (with `tk` in the core context, so that the elaborator stops
/// when it is set) and its response computed up to the ids.
pub(crate) fn compute_tactic(
    p: &ProofSnapshot,
    tactic: &str,
    tk: Option<&lean_types::init::system::cancel_token::CancelToken>,
) -> Step {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let mut run_from = p.clone();
    if let Some(tk) = tk {
        let cold = run_from
            .core_context
            .to_cold()
            .clone()
            .with_cancel_tk_q(lean_types::Option::some(tk.clone()));
        run_from.core_context = run_from.core_context.clone().with_to_cold(cold);
    }
    match run_from.run_string(tactic) {
        Ok(mut p2) => {
            // The new proof state keeps the parent's context, without the token.
            p2.core_context = p.core_context.clone();
            compute_step(p2, Some(p))
        }
        Err(e) => Step {
            rec: vec![],
            result: Err(Uncaught(e)),
        },
    }
}
