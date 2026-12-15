//! Pipelined requests for `slean repl` (spec 034 FR6): when a client sends several requests
//! before reading the responses, the ones that depend on no earlier pending request (a command on
//! no environment or on one already recorded, a tactic on a proof state already recorded) are
//! checked in parallel on the task pool (with cheat checks or not), while the responses are written, and the ids assigned,
//! in input order, as sequential processing would. Any other request (pickles, batches, requests
//! with extensions, input that does not parse, and commands or tactics that may act on the world:
//! `#eval`, `run_cmd`, `IO`, …) waits until every earlier request is answered and runs alone, and
//! nothing after it starts before it is done. A client that waits for each response gets each
//! request run as it comes, on this thread, as before.

use super::CommandOptions;
use super::command;
use super::ext::{SharedSnapshot, SharedStep};
use super::share::{SharedCmdSnapshot, SharedCommand};
use super::{Input, State, Uncaught, error_value, get_lines, index, parse, pretty, run_input};
use lean_obj::{Nat, Obj, Value};
use std::collections::VecDeque;
use std::io::Write;
use std::sync::mpsc;
use std::sync::{Arc, Mutex};

/// What wakes the loop: a request read (`""` at the end of the input), or a check finished.
enum Event {
    Query(String),
    ReadError(String),
    Done,
}

/// A request's check on the pool, and its outcome once done.
enum Outcome {
    Command(SharedCommand),
    Step(SharedStep),
}

struct Job {
    outcome: Mutex<Option<Outcome>>,
}

struct Entry {
    input: Option<Result<Input, Uncaught>>,
    job: Option<Arc<Job>>,
}

/// Text that may make a command or tactic act on the world (files, processes, the output), so
/// that it must not run ahead of the requests before it.
fn may_act(text: &str) -> bool {
    const MARKS: &[&str] = &[
        "#eval",
        "#exit",
        "run_cmd",
        "run_elab",
        "run_meta",
        "run_tac",
        "IO.",
        "IO ",
        "#print",
        "initialize",
        "unsafe",
        "extern",
        "implemented_by",
    ];
    MARKS.iter().any(|m| text.contains(m))
}

/// Whether a request can run on the pool: a reference command or tactic, nothing that may act on
/// the world.
fn parallel_kind(input: &Input) -> bool {
    match input {
        Input::Command { cmd, .. } => !may_act(cmd),
        // A command with cheat checks (spec 034 FR10) is as pure as one without.
        Input::ExtCommand {
            cmd,
            limit_ms: None,
            ..
        } => !may_act(cmd),
        Input::ProofStep { tactic, .. } => !may_act(tactic),
        _ => false,
    }
}

/// `Task.Priority.max`: checks run on the pool's threads.
const PRIO_MAX: usize = 8;

fn spawn(
    work: impl Fn() -> Outcome + Send + Sync + 'static,
    job: Arc<Job>,
    tx: Arc<Mutex<mpsc::Sender<Event>>>,
) {
    let act = lean_obj::closure::Closure::from_fn(1, move |_world| {
        let o = work();
        *job.outcome.lock().unwrap_or_else(|e| e.into_inner()) = Some(o);
        let _ = tx
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .send(Event::Done);
        lean_obj::closure::est_out(Ok::<Obj, Obj>(Obj::boxed(0)))
    });
    let t = slean_init::system::init::system::io::io_as_task(act.into_obj(), Nat::small(PRIO_MAX));
    drop(t);
}

/// Starts an entry's check on the pool if it can run now: a parallel kind whose environment or
/// proof state is recorded already.
fn try_start(
    state: &State,
    input: &Input,
    tx: &Arc<Mutex<mpsc::Sender<Event>>>,
) -> Option<Arc<Job>> {
    let job = Arc::new(Job {
        outcome: Mutex::new(None),
    });
    match input {
        Input::Command { .. } | Input::ExtCommand { .. } => {
            let (opts, env, cmd, cheat) = match input {
                Input::Command { opts, env, cmd } => (opts, env, cmd, false),
                Input::ExtCommand {
                    opts,
                    env,
                    cmd,
                    cheat,
                    ..
                } => (opts, env, cmd, *cheat),
                _ => return None,
            };
            let snap = match env {
                None => None,
                Some(e) => Some(SharedCmdSnapshot::new(
                    &state.cmd_states[index(e, state.cmd_states.len())?],
                )),
            };
            let (opts, cmd): (CommandOptions, String) = (opts.clone(), cmd.clone());
            spawn(
                move || {
                    let s = snap.as_ref().map(|s| s.get());
                    Outcome::Command(SharedCommand::new(command::compute_command(
                        s.as_ref(),
                        &opts,
                        &cmd,
                        None,
                        cheat,
                    )))
                },
                job.clone(),
                tx.clone(),
            );
        }
        Input::ProofStep {
            proof_state,
            tactic,
        } => {
            let i = index(proof_state, state.proof_states.len())?;
            let parent = SharedSnapshot::new(&state.proof_states[i]);
            let tactic = tactic.clone();
            spawn(
                move || {
                    Outcome::Step(SharedStep::new(super::ext::compute_tactic(
                        &parent.get(),
                        &tactic,
                        None,
                    )))
                },
                job.clone(),
                tx.clone(),
            );
        }
        _ => return None,
    }
    Some(job)
}

/// Where a session's responses go: the process's stdout, or a client's connection (`--serve`).
pub type Out = Arc<Mutex<dyn Write + Send>>;

fn print(out: &Out, j: &lean_types::lean::data::json::basic::Json) {
    let mut out = out.lock().unwrap_or_else(|e| e.into_inner());
    let _ = writeln!(out, "{}", pretty(j));
    let _ = writeln!(out);
    let _ = out.flush();
}

/// The read-eval-print loop (`repl.loop`) on the process's stdin and stdout.
pub fn repl_loop(state: &mut State) -> Result<(), Uncaught> {
    let out: Out = Arc::new(Mutex::new(std::io::stdout()));
    session_loop(
        state,
        Box::new(std::io::BufReader::new(std::io::stdin())),
        &out,
    )
}

/// The read-eval-print loop of one session, with requests read ahead (spec 034 FR6).
pub fn session_loop(
    state: &mut State,
    input: Box<dyn std::io::BufRead + Send>,
    out: &Out,
) -> Result<(), Uncaught> {
    let (tx, rx) = mpsc::channel::<Event>();
    {
        let tx = tx.clone();
        std::thread::spawn(move || {
            let mut r = input;
            loop {
                match get_lines(&mut r) {
                    Ok(q) => {
                        let end = q.is_empty();
                        if tx.send(Event::Query(q)).is_err() || end {
                            return;
                        }
                    }
                    Err(e) => {
                        let _ = tx.send(Event::ReadError(e.to_string()));
                        return;
                    }
                }
            }
        });
    }
    let tx = Arc::new(Mutex::new(tx));
    let max_running = std::thread::available_parallelism()
        .map(|p| p.get())
        .unwrap_or(4);
    // Checks started ahead of the answers: enough to keep every core busy behind a slow request.
    // On PutnamBench (attempts of 0.26 s on average, some running 10-20 s to the heartbeat limit)
    // 8 per core drained in 2 s and left 25 of 30 cores idle until the slow one was answered.
    // Every answered outcome stays in the session's state, so holding outcomes before their turn
    // costs nothing the session would not hold once they are answered.
    let max_ahead = max_running * 128;
    // Checks started and not done, and started and not answered.
    let mut running = 0usize;
    let mut ahead = 0usize;
    let mut queue: VecDeque<Entry> = VecDeque::new();
    let mut ended = false;
    let mut read_error: Option<String> = None;
    let handle = |ev: Event,
                  queue: &mut VecDeque<Entry>,
                  ended: &mut bool,
                  read_error: &mut Option<String>,
                  running: &mut usize| match ev {
        Event::Query(q) if !*ended => {
            if q.is_empty() {
                *ended = true;
            } else if !(q.starts_with('#') || q.starts_with("--")) {
                queue.push_back(Entry {
                    input: Some(parse(&q)),
                    job: None,
                });
            }
        }
        Event::ReadError(e) if !*ended => {
            *ended = true;
            *read_error = Some(e);
        }
        Event::Done => *running = running.saturating_sub(1),
        _ => {}
    };
    loop {
        // Everything read so far.
        while let Ok(ev) = rx.try_recv() {
            handle(ev, &mut queue, &mut ended, &mut read_error, &mut running);
        }
        // Checks to start: requests after the first, up to the first that must run alone. At most
        // `max_running` run at once; finished ones wait for their turn to be answered without
        // counting (a slow request at the front must not hold back the ones behind it), up to
        // `max_ahead` started and not answered.
        if queue.len() > 1 && running < max_running && ahead < max_ahead {
            for k in 1..queue.len() {
                if running >= max_running || ahead >= max_ahead {
                    break;
                }
                // Started already (a parallel kind): the cheap check first.
                if queue[k].job.is_some() {
                    continue;
                }
                let Some(Ok(input)) = &queue[k].input else {
                    break;
                };
                if !parallel_kind(input) {
                    break;
                }
                if let Some(job) = try_start(state, input, &tx) {
                    queue[k].job = Some(job);
                    running += 1;
                    ahead += 1;
                }
            }
        }
        // The first request: answered once its check is done, or run here.
        let Some(front) = queue.front_mut() else {
            if ended {
                return match read_error {
                    Some(e) => Err(Uncaught(e)),
                    None => Ok(()),
                };
            }
            let ev = rx.recv().map_err(|e| Uncaught(e.to_string()))?;
            handle(ev, &mut queue, &mut ended, &mut read_error, &mut running);
            continue;
        };
        if let Some(job) = &front.job {
            let done = job.outcome.lock().unwrap_or_else(|e| e.into_inner()).take();
            match done {
                None => {
                    let ev = rx.recv().map_err(|e| Uncaught(e.to_string()))?;
                    handle(ev, &mut queue, &mut ended, &mut read_error, &mut running);
                    continue;
                }
                Some(Outcome::Command(c)) => {
                    queue.pop_front();
                    ahead = ahead.saturating_sub(1);
                    print(out, &command::emit_command(state, c.get())?);
                }
                Some(Outcome::Step(s)) => {
                    queue.pop_front();
                    ahead = ahead.saturating_sub(1);
                    let j = match super::tactic::emit_step(state, s.get()) {
                        Ok(j) => j,
                        Err(Uncaught(e)) => error_value(&format!("Lean error:\n{e}")),
                    };
                    print(out, &j);
                }
            }
            continue;
        }
        let input = front.input.take().expect("an entry not yet run");
        queue.pop_front();
        let j = run_input(state, input?)?;
        print(out, &j);
    }
}
