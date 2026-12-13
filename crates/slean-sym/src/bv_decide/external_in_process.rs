//! perf-sat (spec 028 FR5; an addition to kernel-perf's port, agreed with kernel-perf):
//! `External.satQuery` with CaDiCaL in process, by default (`SLEAN_SAT_INPROCESS=0` runs the binary;
//! read once).
//!
//! When the solver is the toolchain's bundled `cadical` (by resolved path, so a `sat.solver`
//! setting still runs its own binary), slean-cadical drives the same CaDiCaL exactly as that
//! binary's `main` does with these arguments (configuration, then each `--option` in order, the
//! proof traced, `read_dimacs` on the DIMACS file `runExternal` wrote, `solve`), with the proof
//! written to memory and then to `proofOutput`, as the binary would have. The search runs on a
//! scoped thread while this one keeps `runInterruptible`'s watch: the same budget and sleep
//! accounting, the timeout checked before the interrupt and both before the result, the same
//! exceptions; it only wakes as soon as the search ends instead of at the end of a sleep. The
//! verdicts map to the command line's: the witness is `val i` for `1..=vars`, as `print_witness`
//! prints it, and an unknown result is the binary's `c UNKNOWN` line.
//!
//! With `SLEAN_SAT_INPROCESS_LOG=<file>` too, the command line runs as well (its proof written next
//! to `proofOutput`) and a JSON line saying whether the verdict, witness and LRAT bytes are
//! identical is appended to the file: the evidence for switching this on.
//!
//! `SLEAN_SAT_PORTFOLIO=N` (spec 028 FR6, opt-in; `1` means 4) solves in process with `N` racing
//! instances: instance 0 is the binary's run, instance `k` adds `--seed=k`. The first refutation
//! wins once slean-sat's checker accepts its proof against the problem; a satisfiable verdict is
//! instance 0's, so counterexamples stay the binary's. Proofs, and so certificates and `.olean`
//! files, may then differ from the default mode's.
//!
//! `SLEAN_SAT_CACHE=<dir>` (spec 028 FR8, opt-in) keeps every in-process answer in `<dir>`, keyed by
//! the BLAKE3 hash of the problem, the arguments, the solver's signature and the portfolio size, and
//! answers a query from it when the recorded search time fits the query's timeout: the same
//! verdict, model and proof bytes as solving (the solver is deterministic).

use super::external::throw_sat_timeout;
use lean_obj::{LArray, Nat};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::external::{SolverResult, SolverResultApi};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use std::path::PathBuf;
use std::sync::OnceLock;

type Res<T> = Result<T, Exception>;

/// `SLEAN_SAT_INPROCESS`, `SLEAN_SAT_INPROCESS_LOG` and `SLEAN_SAT_PORTFOLIO`, read once.
struct Config {
    on: bool,
    log: Option<PathBuf>,
    /// `SLEAN_SAT_CACHE`: the directory of the persistent answer cache (spec 028 FR8).
    cache: Option<PathBuf>,
    /// Solver instances raced per query (1: no portfolio).
    portfolio: usize,
}

fn config() -> &'static Config {
    static C: OnceLock<Config> = OnceLock::new();
    C.get_or_init(|| {
        // `SLEAN_SAT_PORTFOLIO=1` races 4 instances; `=N` (N >= 2) races N, at most 64.
        let portfolio = match std::env::var("SLEAN_SAT_PORTFOLIO").ok().as_deref() {
            None | Some("") | Some("0") => 1,
            Some("1") => 4,
            Some(n) => n.parse::<usize>().map_or(1, |n| n.clamp(1, 64)),
        };
        Config {
            // On unless `SLEAN_SAT_INPROCESS=0` (spec 028 FR5: identical to the binary on every
            // solver call of the corpus); a portfolio solves in process anyway.
            on: portfolio > 1 || std::env::var_os("SLEAN_SAT_INPROCESS").is_none_or(|v| v != "0"),
            log: std::env::var_os("SLEAN_SAT_INPROCESS_LOG").map(PathBuf::from),
            cache: std::env::var_os("SLEAN_SAT_CACHE")
                .filter(|d| !d.is_empty())
                .map(PathBuf::from),
            portfolio,
        }
    })
}

/// Whether in-process solving is switched on (one cached environment read): by
/// default (not `SLEAN_SAT_INPROCESS=0`), or by `SLEAN_SAT_PORTFOLIO`, which solves in process.
pub fn enabled() -> bool {
    slean_version::if_else_ge_4_36!({ config().on } else { false })
}

/// Whether `solver` is the bundled `cadical`: `determineSolver`'s default, `IO.appPath`'s
/// directory's `cadical`, by resolved path.
pub fn is_bundled(solver: &str) -> bool {
    static BUNDLED: OnceLock<Option<PathBuf>> = OnceLock::new();
    let bundled = BUNDLED.get_or_init(|| {
        let exe = std::env::current_exe().ok()?;
        std::fs::canonicalize(exe.parent()?.join("cadical")).ok()
    });
    bundled.is_some() && std::fs::canonicalize(solver).ok().as_ref() == bundled.as_ref()
}

/// How an in-process search ended.
enum Outcome {
    Unsat,
    Sat(Vec<(bool, u64)>),
    Unknown,
    Timeout,
    Interrupted,
}

/// Configures `s` as the command line `args` does (`App::main`'s loop): `None` when an argument is
/// one the binary would reject, which only the binary reports exactly.
fn configure(s: &mut slean_cadical::Solver, args: &[String]) -> Option<()> {
    for a in args {
        let configuration = a
            .strip_prefix("--")
            .filter(|c| matches!(*c, "default" | "plain" | "sat" | "unsat"));
        let ok = match configuration {
            Some(c) => s.configure(c),
            None => s.set_long_option(a),
        };
        if !ok {
            return None;
        }
    }
    Some(())
}

/// The search on `n` solver instances, watched like `runInterruptible`'s process. Instance 0 runs
/// `args` alone, the binary's run; with `SLEAN_SAT_PORTFOLIO` (spec 028 FR6), instance `k > 0`
/// also gets `--seed=k`. The verdict is the first refutation, or instance 0's verdict when it
/// comes first or the problem is satisfiable (so that a counterexample is the binary's); a seeded
/// instance's proof stands only once `check_dimacs` accepts it. Returns the outcome, the proof and
/// the instance it comes from; `None` when the binary would have to report something itself (a
/// rejected option or DIMACS file).
fn run(
    args: &[String],
    n: usize,
    dimacs: &[u8],
    budget_ms: u64,
    cancelled: &mut dyn FnMut() -> bool,
) -> Option<(Outcome, Vec<u8>, usize)> {
    let mut solvers = Vec::with_capacity(n);
    let mut vars = 0;
    for k in 0..n {
        let mut s = slean_cadical::Solver::new();
        configure(&mut s, args)?;
        if k > 0 && !s.set_long_option(&format!("--seed={k}")) {
            return None;
        }
        if !s.trace_proof_to_memory() {
            return None;
        }
        // `force_strict_parsing = 1`, the binary's default.
        let v = s.read_dimacs(dimacs, 1).ok()?;
        if k == 0 {
            vars = v;
        }
        solvers.push(s);
    }
    let ended = std::thread::scope(|scope| {
        let (tx, rx) = std::sync::mpsc::channel::<(usize, i32)>();
        let mut terminators = Vec::with_capacity(n);
        let mut running = 0;
        for (k, s) in solvers.iter_mut().enumerate() {
            let mut solving = s.solving();
            terminators.push(solving.terminator());
            let tx = tx.clone();
            // The binary searches on its main thread (an 8 MiB stack, the usual limit); a search
            // thread gets more than that, and Rust's 2 MiB default would be less.
            let spawned = std::thread::Builder::new()
                .name(format!("cadical-{k}"))
                .stack_size(64 << 20)
                .spawn_scoped(scope, move || {
                    let _ = tx.send((k, solving.solve()));
                });
            match spawned {
                Ok(_) => running += 1,
                // No thread for instance 0 (the first spawned): the binary runs instead.
                Err(_) if k == 0 => return Err(None),
                // A seeded instance without a thread sits the race out.
                Err(_) => {}
            }
        }
        drop(tx);
        // Stops every search still running and waits for them all.
        let stop = |running: &mut usize| {
            for t in &terminators {
                t.terminate();
            }
            while *running > 0 && rx.recv().is_ok() {
                *running -= 1;
            }
        };
        // `runInterruptible.go (timeout * 1000) 1 64`: each round checks the budget, then the
        // cancellation token, then whether the search ended; otherwise it sleeps and spends.
        let (mut budget, mut sleep) = (budget_ms, 1u64);
        let mut seeded_model = false;
        loop {
            if budget == 0 {
                stop(&mut running);
                return Err(Some(Outcome::Timeout));
            }
            if cancelled() {
                stop(&mut running);
                return Err(Some(Outcome::Interrupted));
            }
            match rx.recv_timeout(std::time::Duration::from_millis(sleep)) {
                Ok((k, code)) => {
                    running -= 1;
                    if k != 0 && code != slean_cadical::UNSATISFIABLE {
                        // A seeded instance's model: the verdict waits for instance 0's, the
                        // binary's; the other seeded searches stop.
                        if !seeded_model {
                            seeded_model = true;
                            for t in &terminators[1..] {
                                t.terminate();
                            }
                        }
                        continue;
                    }
                    // The binary's exit is seen at the next round, after the sleep is spent and
                    // after that round's budget and cancellation checks.
                    budget = budget.saturating_sub(sleep);
                    let early = if budget == 0 {
                        Some(Outcome::Timeout)
                    } else if cancelled() {
                        Some(Outcome::Interrupted)
                    } else {
                        None
                    };
                    stop(&mut running);
                    return match early {
                        Some(o) => Err(Some(o)),
                        None => Ok((k, code)),
                    };
                }
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    budget = budget.saturating_sub(sleep);
                    sleep = if sleep >= 64 { sleep } else { sleep * 2 };
                }
                // Every search ended undecided (instance 0 always decides).
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                    return Err(Some(Outcome::Unknown));
                }
            }
        }
    });
    let (winner, outcome) = match ended {
        Err(None) => return None,
        Err(Some(o)) => (0, o),
        Ok((k, slean_cadical::UNSATISFIABLE)) => (k, Outcome::Unsat),
        Ok((k, slean_cadical::SATISFIABLE)) => {
            let model = (1..=vars)
                .map(|i| (solvers[k].val(i) >= 0, i as u64))
                .collect();
            (k, Outcome::Sat(model))
        }
        Ok((k, _)) => (k, Outcome::Unknown),
    };
    let proof = solvers[winner].take_proof();
    if winner != 0 && slean_sat::lrat::check_dimacs(dimacs, &proof) != Some(true) {
        // A seeded refutation the checker rejects (never seen): the binary's own run alone.
        drop(solvers);
        return run(args, 1, dimacs, budget_ms, cancelled);
    }
    Some((outcome, proof, winner))
}

/// The search's verdict as `satQuery` returns or throws it.
fn verdict(m: &mut CoreM<'_>, outcome: Outcome) -> Res<SolverResult> {
    match outcome {
        Outcome::Unsat => Ok(SolverResult::unsat()),
        Outcome::Sat(assignment) => Ok(SolverResult::sat(LArray::from_vec(
            assignment
                .into_iter()
                .map(|(b, i)| Prod::new(Boxed::new(b), Nat::from_u64(i)))
                .collect(),
        ))),
        Outcome::Unknown => super::external::throw_error(
            m,
            "The external prover produced unexpected output, stdout:\nc UNKNOWN\n\nstderr:\n",
        ),
        Outcome::Timeout => throw_sat_timeout(m),
        Outcome::Interrupted => {
            use lean_types::lean::data::kv_map::{KVMap, KVMapApi as _};
            let id = slean_env::lean_globals::lean::exception::INTERRUPT_EXCEPTION_ID
                .get()
                .clone();
            Err(Exception::internal(id, KVMap::mk(lean_types::List::nil())))
        }
    }
}

/// `satQuery` in process: `None` when the binary has to run (see [`run`]).
pub fn sat_query(
    m: &mut CoreM<'_>,
    problem_path: &str,
    dimacs: Option<&[u8]>,
    proof_output: &str,
    timeout: &Nat,
    args: &[String],
    external: &mut dyn FnMut(&mut CoreM<'_>, &str) -> Res<SolverResult>,
) -> Res<Option<SolverResult>> {
    // The problem in memory (spec 028 FR7), or the file `runExternal` wrote.
    let read;
    let dimacs = match dimacs {
        Some(d) => d,
        None => match std::fs::read(problem_path) {
            Ok(d) => {
                read = d;
                &read[..]
            }
            Err(_) => return Ok(None),
        },
    };
    let args = args.to_vec();
    let budget_ms = timeout
        .to_u64()
        .and_then(|t| t.checked_mul(1000))
        .unwrap_or(u64::MAX);
    let token = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        m.ctx().to_cold().cancel_tk_q().get().cloned()
    };
    let mut cancelled = || {
        token
            .clone()
            .is_some_and(lean_calls::init::system::cancel_token::is_set_export)
    };
    let portfolio = config().portfolio;
    // `SLEAN_SAT_CACHE` (spec 028 FR8): an answer found for this very problem, arguments,
    // solver and portfolio, in less time than this query's budget, is the answer.
    let cache = config()
        .cache
        .as_deref()
        .map(|dir| (dir, cache::key(dimacs, &args, portfolio)));
    if let Some((dir, key)) = &cache
        && let Some(e) = cache::load(dir, key)
        && e.solve_ms < budget_ms
        && std::fs::write(proof_output, &e.proof).is_ok()
    {
        let outcome = match e.model {
            None => Outcome::Unsat,
            Some(model) => Outcome::Sat(model.iter().map(|&v| (v > 0, v.unsigned_abs())).collect()),
        };
        return verdict(m, outcome).map(Some);
    }
    let started = std::time::Instant::now();
    let Some((outcome, proof, _instance)) =
        run(&args, portfolio, dimacs, budget_ms, &mut cancelled)
    else {
        return Ok(None);
    };
    let solve_ms = started.elapsed().as_millis() as u64;
    // The binary writes its proof file, whatever the verdict.
    if std::fs::write(proof_output, &proof).is_err() {
        return Ok(None);
    }
    if let Some((dir, key)) = &cache {
        let model = match &outcome {
            Outcome::Unsat => Some(None),
            Outcome::Sat(a) => Some(Some(
                a.iter()
                    .map(|&(b, i)| if b { i as i64 } else { -(i as i64) })
                    .collect::<Vec<i64>>(),
            )),
            _ => None,
        };
        if let Some(model) = model {
            cache::store(dir, key, model.as_deref(), solve_ms, &proof);
        }
    }
    // The identity log compares the binary's run with its in-process twin, not with a portfolio.
    if logging() && portfolio == 1 {
        log_both(m, &outcome, &proof, proof_output, external);
    }
    verdict(m, outcome).map(Some)
}

/// `SLEAN_SAT_INPROCESS_LOG`: the command line run too, and whether everything it produces is
/// identical, as one JSON line.
fn log_both(
    m: &mut CoreM<'_>,
    outcome: &Outcome,
    proof: &[u8],
    proof_output: &str,
    external: &mut dyn FnMut(&mut CoreM<'_>, &str) -> Res<SolverResult>,
) {
    use lean_types::lean::meta::tactic::bv_decide::external::SolverResultView;
    let cli_proof_path = format!("{proof_output}.cli");
    let cli = external(m, &cli_proof_path);
    let cli_proof = std::fs::read(&cli_proof_path).unwrap_or_default();
    let _ = std::fs::remove_file(&cli_proof_path);
    let (kind, same_verdict) = match (outcome, &cli) {
        (Outcome::Unsat, Ok(r)) => ("unsat", matches!(r.view(), SolverResultView::Unsat)),
        (Outcome::Sat(a), Ok(r)) => (
            "sat",
            match r.view() {
                SolverResultView::Sat { assignment } => {
                    assignment.len() == a.len()
                        && assignment
                            .iter()
                            .zip(a)
                            .all(|(p, &(b, i))| p.fst().get() == b && p.snd().to_u64() == Some(i))
                }
                _ => false,
            },
        ),
        (Outcome::Unknown, Err(_)) => ("unknown", true),
        (Outcome::Timeout, Err(_)) => ("timeout", true),
        (Outcome::Interrupted, Err(_)) => ("interrupted", true),
        _ => ("mismatch", false),
    };
    let line = format!(
        "{{\"verdict\":\"{kind}\",\"same_verdict\":{same_verdict},\"proof_bytes\":{},\"cli_proof_bytes\":{},\"same_proof\":{}}}\n",
        proof.len(),
        cli_proof.len(),
        proof == cli_proof.as_slice()
    );
    log_line(&line);
}

/// Appends `line` (a JSON object and a newline) to the `SLEAN_SAT_INPROCESS_LOG` file, if any.
pub fn log_line(line: &str) {
    use std::io::Write as _;
    if let Some(log) = &config().log
        && let Ok(mut f) = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(log)
    {
        let _ = f.write_all(line.as_bytes());
    }
}

/// Whether `SLEAN_SAT_INPROCESS_LOG` asks for the identity evidence.
pub fn logging() -> bool {
    config().log.is_some()
}

/// `SLEAN_SAT_CACHE`'s files (spec 028 FR8): `<dir>/<key>.lrat`, the proof as the solver wrote it,
/// and `<dir>/<key>.meta`, the rest (slean-sat's `cache` text), each written to a temporary file
/// renamed into place, the metadata last. A key names one problem, solver and arguments, whose
/// answers (the solver being deterministic) are all the same.
mod cache {
    use slean_sat::cache::{Entry, meta};
    use std::path::Path;

    /// BLAKE3 of the format, the linked solver's signature, the portfolio size, the arguments
    /// and the DIMACS problem.
    pub fn key(dimacs: &[u8], args: &[String], portfolio: usize) -> String {
        let mut h = blake3::Hasher::new();
        h.update(b"slean-sat-cache 1\0");
        h.update(slean_cadical::signature().as_bytes());
        h.update(format!("\0portfolio={portfolio}").as_bytes());
        for a in args {
            h.update(b"\0");
            h.update(a.as_bytes());
        }
        h.update(b"\0dimacs\0");
        h.update(dimacs);
        h.finalize().to_hex().to_string()
    }

    /// The entry under `key`; `None` for a miss, a damaged entry included.
    pub fn load(dir: &Path, key: &str) -> Option<Entry> {
        let meta = std::fs::read_to_string(dir.join(format!("{key}.meta"))).ok()?;
        let proof = std::fs::read(dir.join(format!("{key}.lrat"))).ok()?;
        Entry::read(&meta, proof)
    }

    /// Records an answer under `key` (a failure to write only loses the entry).
    pub fn store(dir: &Path, key: &str, model: Option<&[i64]>, solve_ms: u64, proof: &[u8]) {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let put = |name: &str, bytes: &[u8]| -> std::io::Result<()> {
            let tmp = dir.join(format!("{name}.tmp.{}.{n}", std::process::id()));
            std::fs::write(&tmp, bytes)?;
            std::fs::rename(&tmp, dir.join(name)).inspect_err(|_| {
                let _ = std::fs::remove_file(&tmp);
            })
        };
        let _ = std::fs::create_dir_all(dir)
            .and_then(|()| put(&format!("{key}.lrat"), proof))
            .and_then(|()| {
                put(
                    &format!("{key}.meta"),
                    meta(model, solve_ms, proof.len()).as_bytes(),
                )
            });
    }
}
