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
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonView};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// The extension fields of a request (its `slean` object).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Ext {
    /// FR7: the tactics of a tactic batch.
    pub tactics: Option<Vec<String>>,
}

/// The fields `slean` may hold.
const KNOWN: &[&str] = &["tactics"];

/// The request's `slean` object: `None` when it has none (or `null`); an error for anything
/// but an object of known fields.
pub fn parse_ext(j: &Json) -> Result<Option<Ext>, String> {
    let s = lean_calls::lean::data::json::basic::get_obj_val_d(j.clone(), &LString::new("slean"));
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
    let compressed = lean_calls::lean::data::json::printer::compress(j.clone());
    // The keys through Lean's own accessors: each key of the compressed object's top level.
    let mut out = vec![];
    for k in top_level_keys(compressed.as_str()) {
        let v = lean_calls::lean::data::json::basic::get_obj_val_d(j.clone(), &LString::new(&k));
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
struct SharedSnapshot {
    core_state: Shared<lean_types::lean::core_m::State>,
    core_context: Shared<lean_types::lean::core_m::Context>,
    meta_state: Shared<lean_types::lean::meta::basic::State>,
    meta_context: Shared<lean_types::lean::meta::basic::Context>,
    term_state: Shared<lean_types::lean::elab::term::term_elab_m::TermState>,
    goals: Vec<Shared<lean_types::lean::expr::MVarId>>,
    root_goals: Vec<Shared<lean_types::lean::expr::MVarId>>,
}

impl SharedSnapshot {
    fn new(p: &ProofSnapshot) -> Self {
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

    fn get(&self) -> ProofSnapshot {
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
struct SharedStep {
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
    fn new(s: Step) -> Self {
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

    fn get(self) -> Step {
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

/// A tactic batch's shared work: the proof state, the tactics, the next one to take, and each
/// tactic's computed step.
struct Batch {
    parent: SharedSnapshot,
    tactics: Vec<String>,
    next: AtomicUsize,
    results: Mutex<Vec<Option<SharedStep>>>,
}

impl Batch {
    /// Takes tactics until none is left: each run from the proof state and its response
    /// computed up to the ids.
    fn drain(&self) {
        loop {
            let k = self.next.fetch_add(1, Ordering::SeqCst);
            if k >= self.tactics.len() {
                return;
            }
            let p = self.parent.get();
            let step = match p.run_string(&self.tactics[k]) {
                Ok(p2) => compute_step(p2, Some(&p)),
                Err(e) => Step {
                    rec: vec![],
                    result: Err(Uncaught(e)),
                },
            };
            let shared = SharedStep::new(step);
            self.results.lock().unwrap_or_else(|e| e.into_inner())[k] = Some(shared);
        }
    }
}

/// `Task.Priority.max`: the batch runs on the pool's threads.
const PRIO_MAX: usize = 8;

/// FR7: each tactic run from proof state `i` on the task pool, then the responses in list
/// order, each as its own tactic-mode request would get it (`Lean error:` and the error for
/// one that fails), the new proof states numbered in list order.
pub fn run_tactic_batch(state: &mut State, i: usize, tactics: &[String]) -> Json {
    let n = tactics.len();
    let batch = Arc::new(Batch {
        parent: SharedSnapshot::new(&state.proof_states[i]),
        tactics: tactics.to_vec(),
        next: AtomicUsize::new(0),
        results: Mutex::new((0..n).map(|_| None).collect()),
    });
    let workers = std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(4)
        .min(n);
    let tasks: Vec<lean_types::Task<Obj>> = (0..workers)
        .map(|_| {
            let b = batch.clone();
            let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
                b.drain();
                lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
            });
            let t = lean_calls::init::system::io::io_as_task::<Obj>(
                act.into_obj(),
                Nat::small(PRIO_MAX),
            );
            lean_types::Task::from_obj(t.into_obj())
        })
        .collect();
    for t in &tasks {
        t.get();
    }
    let steps = std::mem::take(&mut *batch.results.lock().unwrap_or_else(|e| e.into_inner()));
    let mut results = vec![];
    for s in steps {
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
    mk_obj(vec![(
        "slean",
        mk_obj(vec![("results", Json::arr(LArray::from_vec(results)))]),
    )])
}
