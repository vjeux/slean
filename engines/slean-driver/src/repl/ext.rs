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
use super::{State, Uncaught, error_value, jobj};
use lean_obj::{LArray, LString, Nat, Obj, Shared, Value};
use lean_types::OptionApi as _;
use lean_types::init::prelude::ExceptView;
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonView};
use slean_base::sync::{Arc, Mutex};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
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
        JsonView::Obj { .. } => slean_lean::data::data::json::entries(&s),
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
    jobj(vec![
        (
            "message",
            super::jstr(&format!(
                "slean: the request ran longer than its time limit of {limit_ms} ms and was stopped"
            )),
        ),
        ("slean", jobj(vec![("timeout", Json::bool(true))])),
    ])
}

/// What stops an item of a batch whose time is over.
type Stop = Box<dyn FnOnce() + Send>;

/// The items of a batch that run side by side ([`side_by_side`]).
struct Work<T> {
    items: Vec<usize>,
    run: Box<dyn Fn(usize, &dyn Fn(Stop)) -> T + Send + Sync>,
    /// The place in `items` of the next one to take.
    next: AtomicUsize,
    /// Of each: when it started, what stops it, and what came of it.
    of: Mutex<Vec<(Option<Instant>, Option<Stop>, Option<T>)>>,
}

impl<T> Work<T> {
    fn of(
        &self,
    ) -> slean_base::sync::MutexGuard<'_, Vec<(Option<Instant>, Option<Stop>, Option<T>)>> {
        self.of.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Takes items until none is left.
    fn drain(&self) {
        loop {
            let at = self.next.fetch_add(1, Ordering::SeqCst);
            let Some(&item) = self.items.get(at) else {
                return;
            };
            self.of()[at].0 = Some(Instant::now());
            let came = (self.run)(item, &|stop| self.of()[at].1 = Some(stop));
            self.of()[at].2 = Some(came);
        }
    }
}

/// FR7 to FR9: `run` of each of `items` on the task pool, `at_once` of them side by side: what came of each, or `None` where
/// that took longer than its `limit`. An item's clock starts when a worker takes it. Once its time is over it's stopped by
/// what it gave `run`'s second argument, and if it still runs after `STOP_GRACE` it's abandoned: another worker takes
/// over the rest.
fn side_by_side<T: Send + 'static>(
    items: Vec<usize>,
    at_once: usize,
    limit: impl Fn(usize) -> Option<Duration>,
    run: impl Fn(usize, &dyn Fn(Stop)) -> T + Send + Sync + 'static,
) -> BTreeMap<usize, Option<T>> {
    let n = items.len();
    let limits: Vec<Option<Duration>> = items.iter().map(|&k| limit(k)).collect();
    let work = Arc::new(Work {
        items,
        run: Box::new(run),
        next: AtomicUsize::new(0),
        of: Mutex::new((0..n).map(|_| (None, None, None)).collect()),
    });
    let spawn = || -> lean_types::Task<Obj> {
        let work = work.clone();
        let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
            work.drain();
            lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
        });
        let t =
            slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
        lean_types::Task::from_obj(t.into_obj())
    };
    let mut tasks: Vec<_> = (0..at_once.min(n)).map(|_| spawn()).collect();
    if limits.iter().all(Option::is_none) {
        tasks.iter().for_each(|t| drop(t.get().clone()));
    }
    let mut over: Vec<Option<Instant>> = vec![None; n];
    let mut abandoned = vec![false; n];
    loop {
        let mut of = work.of();
        let runs =
            |at: usize, came: &Option<T>, abandoned: &[bool]| came.is_none() && !abandoned[at];
        if !(of.iter().enumerate()).any(|(at, (_, _, came))| runs(at, came, &abandoned)) {
            let came = (work.items.iter().zip(&mut *of).zip(&over)).map(
                |((&item, (_, _, came)), over)| (item, came.take().filter(|_| over.is_none())),
            );
            return came.collect();
        }
        for (at, (started, stop, came)) in of.iter_mut().enumerate() {
            let (Some(started), Some(limit)) = (*started, limits[at]) else {
                continue;
            };
            if !runs(at, came, &abandoned) || started.elapsed() < limit {
                continue;
            }
            if let Some(stop) = stop.take() {
                stop();
            }
            if over[at].get_or_insert_with(Instant::now).elapsed() >= STOP_GRACE {
                abandoned[at] = true;
                ABANDONED.fetch_add(1, Ordering::SeqCst);
                if work.next.load(Ordering::SeqCst) < n {
                    tasks.push(spawn());
                }
            }
        }
        drop(of);
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// FR7, FR9: each tactic run from proof state `i` side by side, then the responses in list
/// order, each as its own tactic-mode request would get it (`Lean error:` and the error for
/// one that fails), the new proof states numbered in list order. With a time limit, a tactic
/// still running when it is over is stopped through its cancellation token
/// and answered with `timeout_value`; it records nothing.
pub fn tactic_batch_results(
    state: &mut State,
    i: usize,
    tactics: &[String],
    limit_ms: Option<u64>,
) -> Vec<Json> {
    let n = tactics.len();
    let parent = match state.proof_state(i) {
        Ok(p) => SharedSnapshot::new(p),
        Err(why) => {
            let error = || error_value(&format!("Lean error:\n{why}"));
            return tactics.iter().map(|_| error()).collect();
        }
    };
    let tactics = tactics.to_vec();
    let limit = limit_ms.map(Duration::from_millis);
    let at_once = slean_base::concurrency::capacity(n, 0);
    let run = move |k: usize, stop: &dyn Fn(Stop)| {
        use slean_init::system::init::system::cancel_token;
        // (its token is in the core context, so that the elaborator stops when it is set)
        let tk = limit.map(|_| cancel_token::new());
        if let Some(tk) = tk.clone().map(Shared::new) {
            stop(Box::new(move || cancel_token::set(tk.get())));
        }
        SharedStep::new(compute_tactic(&parent.get(), &tactics[k], tk.as_ref()))
    };
    let steps = side_by_side((0..n).collect(), at_once, |_| limit, run);
    let answer = |step: Option<SharedStep>| match step {
        None => timeout_value(limit_ms.unwrap_or(0)),
        Some(step) => match emit_step(state, step.get()) {
            Ok(j) => j,
            Err(Uncaught(e)) => error_value(&format!("Lean error:\n{e}")),
        },
    };
    steps.into_values().map(answer).collect()
}

/// FR7: a tactic batch's response, `{"slean": {"results": […]}}`.
pub fn run_tactic_batch(
    state: &mut State,
    i: usize,
    tactics: &[String],
    limit_ms: Option<u64>,
) -> Json {
    let results = tactic_batch_results(state, i, tactics, limit_ms);
    jobj(vec![(
        "slean",
        jobj(vec![("results", Json::arr(LArray::from_vec(results)))]),
    )])
}

/// The language processor's first command of a run, as published for cancellation.
type ProcessorTask =
    Shared<lean_types::Task<lean_types::lean::language::lean::types::CommandParsedSnapshot>>;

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
            slean_lean::elab::language::basic::cancel_rec(
                inst.clone(),
                lean_obj::retype(c.clone()),
            );
        }
        lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
    });
    let t = slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
    drop(t);
}

/// A command of a batch.
type Decoded = Result<(super::CommandOptions, Option<Nat>, String), String>;

/// What a batch does with a command.
enum Item {
    /// It runs beside the others, after an import of its own that took so long.
    Runs(super::share::SharedStart, Duration),
    /// Its header's import failed, or a state is missing that its environment needs: why.
    Fails(String),
    /// Its import took longer than its time.
    TooLong,
    /// It's no command, or names an environment that an earlier one makes: it's done in its turn.
    InItsTurn,
}

/// FR8, FR9: the imports of the items that name no environment, one after the other; then the items that have one of these or
/// name one from before the batch checked on the task pool, so that each has the states of all extensions that the imports
/// registered (FR17); then the responses in list order, each as its own request would get it, the
/// new environments and proof states numbered in list order. An item naming an environment made
/// by an earlier item of the batch is checked once that one is recorded; one that is not a
/// command gets the reference's decoding error; one whose own request would end the session gets
/// that error as its response. With a time limit, an item still running past it is cancelled
/// through its language processor (abandoned if it does not stop within `STOP_GRACE`, or if it
/// is still importing) and answered with `timeout_value`; it records nothing.
pub fn command_batch_results(
    state: &mut State,
    decoded: Vec<Decoded>,
    limit_ms: Option<u64>,
    cheat: bool,
) -> Vec<Json> {
    use super::command::{compute_command, import_header};
    use super::share::{SharedCommand, SharedStart};
    // (what the workers read of them)
    let commands: Vec<_> = (decoded.iter())
        .map(|d| {
            d.as_ref()
                .ok()
                .map(|(opts, _, cmd)| (opts.clone(), cmd.clone()))
        })
        .collect();
    let commands = Arc::new(commands);
    let of = |commands: &Arc<Vec<Option<(super::CommandOptions, String)>>>| {
        let commands = commands.clone();
        move |k: usize| commands[k].clone().expect("a command")
    };
    let limit = limit_ms.map(Duration::from_millis);
    let imports = decoded.iter().enumerate();
    let imports = imports.filter_map(|(k, d)| matches!(d, Ok((_, None, _))).then_some(k));
    let command = of(&commands);
    let import = move |k: usize, _: &dyn Fn(Stop)| {
        let began = Instant::now();
        let header = import_header(&command(k).1).map_err(|e| super::io_uncaught(e).0);
        (header.map(|h| SharedStart::after(&h)), began.elapsed())
    };
    let mut imported = side_by_side(imports.collect(), 1, |_| limit, import);
    let mut items: Vec<Item> = (decoded.iter().enumerate())
        .map(|(k, d)| match (d, imported.remove(&k)) {
            (_, Some(None)) => Item::TooLong,
            (_, Some(Some((header, took)))) => match header.and_then(SharedStart::filled) {
                Ok(start) => Item::Runs(start, took),
                Err(why) => Item::Fails(why),
            },
            (Ok((_, Some(env), _)), None) => match super::index(env, state.cmd_states.len()) {
                Some(i) => match state.cmd_state(i) {
                    Ok(s) => Item::Runs(SharedStart::on(s), Duration::ZERO),
                    Err(why) => Item::Fails(why),
                },
                None => Item::InItsTurn,
            },
            _ => Item::InItsTurn,
        })
        .collect();
    let mut starts = BTreeMap::new();
    for (k, item) in items.iter_mut().enumerate() {
        if let Item::Runs(..) = item
            && let Item::Runs(start, took) = std::mem::replace(item, Item::InItsTurn)
        {
            starts.insert(k, (start, took));
        }
    }
    let run: Vec<usize> = starts.keys().copied().collect();
    let left: BTreeMap<usize, Option<Duration>> = (starts.iter())
        .map(|(&k, (_, took))| (k, limit.map(|limit| limit.saturating_sub(*took))))
        .collect();
    let command = of(&commands);
    let check = move |k: usize, stop: &dyn Fn(Stop)| {
        let (opts, cmd) = command(k);
        let publish = |t: &lean_types::Task<
            lean_types::lean::language::lean::types::CommandParsedSnapshot,
        >| {
            let t = Shared::new(t.clone());
            stop(Box::new(move || cancel_processor(t)));
        };
        let start = starts[&k].0.get();
        SharedCommand::new(compute_command(
            start.at(),
            &opts,
            &cmd,
            Some(&publish),
            cheat,
        ))
    };
    let at_once = slean_base::concurrency::capacity(run.len(), 0);
    let mut computed = side_by_side(run, at_once, |k| left[&k], check);
    let answer = |(k, (d, item)): (usize, (&Decoded, Item))| {
        let r = match (item, computed.remove(&k), d) {
            (Item::Fails(why), ..) => Ok(error_value(&why)),
            (Item::TooLong, ..) | (_, Some(None), _) => Ok(timeout_value(limit_ms.unwrap_or(0))),
            (_, Some(Some(c)), _) => super::command::emit_command(state, c.get()),
            (_, None, Err(e)) => Ok(error_value(&format!(
                "Could not parse as a valid JSON command:\n{e}"
            ))),
            // An item on an environment of this batch: checked now, in order.
            (_, None, Ok((opts, env, cmd))) => {
                let known = env
                    .as_ref()
                    .and_then(|e| super::index(e, state.cmd_states.len()));
                match known {
                    Some(_) => {
                        super::command::run_command_with(state, opts, env.clone(), cmd, cheat)
                    }
                    None => Ok(error_value("Unknown environment.")),
                }
            }
        };
        match r {
            Ok(j) => j,
            Err(Uncaught(e)) => error_value(&format!("uncaught exception: {e}")),
        }
    };
    let all = decoded.iter().zip(items).enumerate();
    all.map(answer).collect()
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
    jobj(vec![(
        "slean",
        jobj(vec![("results", Json::arr(LArray::from_vec(results)))]),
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
