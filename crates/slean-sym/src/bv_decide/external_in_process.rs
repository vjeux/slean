//! perf-sat (spec 028 FR5; an addition to kernel-perf's port, agreed with kernel-perf):
//! `External.satQuery` with CaDiCaL in process, opt-in with `SLEAN_SAT_INPROCESS=1` (read once).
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

use super::external::{sat_options_to_args, throw_sat_timeout};
use lean_obj::{LArray, Nat};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::external::{
    SatOptions, SolverResult, SolverResultApi,
};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use std::path::PathBuf;
use std::sync::OnceLock;

type Res<T> = Result<T, Exception>;

/// `SLEAN_SAT_INPROCESS` and `SLEAN_SAT_INPROCESS_LOG`, read once.
struct Config {
    on: bool,
    log: Option<PathBuf>,
}

fn config() -> &'static Config {
    static C: OnceLock<Config> = OnceLock::new();
    C.get_or_init(|| Config {
        on: std::env::var_os("SLEAN_SAT_INPROCESS").is_some_and(|v| v == "1"),
        log: std::env::var_os("SLEAN_SAT_INPROCESS_LOG").map(PathBuf::from),
    })
}

/// Whether in-process solving is switched on (one cached environment read).
pub fn enabled() -> bool {
    config().on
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

/// The search, watched like `runInterruptible`'s process: `None` when the binary would have to
/// report something itself (a rejected option or DIMACS file).
fn run(
    args: &[String],
    dimacs: &[u8],
    budget_ms: u64,
    cancelled: &mut dyn FnMut() -> bool,
) -> Option<(Outcome, Vec<u8>)> {
    let mut s = slean_cadical::Solver::new();
    configure(&mut s, args)?;
    if !s.trace_proof_to_memory() {
        return None;
    }
    // `force_strict_parsing = 1`, the binary's default.
    let vars = s.read_dimacs(dimacs, 1).ok()?;
    let ended = std::thread::scope(|scope| {
        let mut solving = s.solving();
        let terminator = solving.terminator();
        let (tx, rx) = std::sync::mpsc::channel();
        scope.spawn(move || {
            let _ = tx.send(solving.solve());
        });
        // `runInterruptible.go (timeout * 1000) 1 64`: each round checks the budget, then the
        // cancellation token, then whether the search ended; otherwise it sleeps and spends.
        let (mut budget, mut sleep) = (budget_ms, 1u64);
        let stop = |o: Outcome| {
            terminator.terminate();
            let _ = rx.recv();
            o
        };
        loop {
            if budget == 0 {
                return Err(stop(Outcome::Timeout));
            }
            if cancelled() {
                return Err(stop(Outcome::Interrupted));
            }
            match rx.recv_timeout(std::time::Duration::from_millis(sleep)) {
                Ok(code) => {
                    // The binary's exit is seen at the next round, after the sleep is spent and
                    // after that round's budget and cancellation checks.
                    budget = budget.saturating_sub(sleep);
                    if budget == 0 {
                        return Err(Outcome::Timeout);
                    }
                    if cancelled() {
                        return Err(Outcome::Interrupted);
                    }
                    return Ok(code);
                }
                Err(_) => {
                    budget = budget.saturating_sub(sleep);
                    sleep = if sleep >= 64 { sleep } else { sleep * 2 };
                }
            }
        }
    });
    let outcome = match ended {
        Err(o) => o,
        Ok(slean_cadical::UNSATISFIABLE) => Outcome::Unsat,
        Ok(slean_cadical::SATISFIABLE) => {
            Outcome::Sat((1..=vars).map(|i| (s.val(i) >= 0, i as u64)).collect())
        }
        Ok(_) => Outcome::Unknown,
    };
    let proof = s.take_proof();
    Some((outcome, proof))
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
            let id = lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID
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
    proof_output: &str,
    timeout: &Nat,
    options: &SatOptions,
    external: &mut dyn FnMut(&mut CoreM<'_>, &str) -> Res<SolverResult>,
) -> Res<Option<SolverResult>> {
    let Ok(dimacs) = std::fs::read(problem_path) else {
        return Ok(None);
    };
    let args = sat_options_to_args(options);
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
    let Some((outcome, proof)) = run(&args, &dimacs, budget_ms, &mut cancelled) else {
        return Ok(None);
    };
    // The binary writes its proof file, whatever the verdict.
    if std::fs::write(proof_output, &proof).is_err() {
        return Ok(None);
    }
    if let Some(log) = &config().log {
        log_both(m, log, &outcome, &proof, proof_output, external);
    }
    verdict(m, outcome).map(Some)
}

/// `SLEAN_SAT_INPROCESS_LOG`: the command line run too, and whether everything it produces is
/// identical, as one JSON line.
fn log_both(
    m: &mut CoreM<'_>,
    log: &std::path::Path,
    outcome: &Outcome,
    proof: &[u8],
    proof_output: &str,
    external: &mut dyn FnMut(&mut CoreM<'_>, &str) -> Res<SolverResult>,
) {
    use lean_types::lean::meta::tactic::bv_decide::external::SolverResultView;
    use std::io::Write as _;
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
    if let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(log)
    {
        let _ = f.write_all(line.as_bytes());
    }
}
