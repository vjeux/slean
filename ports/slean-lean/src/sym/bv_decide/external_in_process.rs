//! perf-sat (spec 028 FR5; an addition to kernel-perf's port, agreed with kernel-perf):
//! `External.satQuery` with CaDiCaL in process.
//!
//! When the solver is the toolchain's bundled `cadical` (by resolved path, so a `sat.solver`
//! setting still runs its own binary), slean-driver's search (spec 004 FR37: registered at startup,
//! over slean-cadical) drives the same CaDiCaL exactly as that binary's `main` does with these
//! arguments (configuration, then each `--option` in order, the proof traced, `read_dimacs` on the
//! DIMACS file `runExternal` wrote, `solve`), with the proof written to memory and then to
//! `proofOutput`, as the binary would have. The search runs on the calling thread, and CaDiCaL asks there
//! whether `runInterruptible`'s watch would end it: the same budget and sleep
//! accounting, the timeout checked before the interrupt and both before the result, the same
//! exceptions; its answer only comes as soon as the search ends instead of at the end of a sleep. The
//! verdicts map to the command line's: the witness is `val i` for `1..=vars`, as `print_witness`
//! prints it, and an unknown result is the binary's `c UNKNOWN` line. What only the binary
//! reports exactly (an option it rejects, a DIMACS file it cannot read) runs the binary.

use super::external::throw_sat_timeout;
use lean_obj::{LArray, Nat};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::bv_decide::external::{SolverResult, SolverResultApi};
use lean_types::monad::CoreM;
use lean_types::prelude::*;
use lean_types::{Boxed, Prod};
use slean_base::sync::OnceLock;
use std::path::PathBuf;

type Res<T> = Result<T, Exception>;

/// The in-process search: `args` (the solver's command line), the DIMACS problem, the time budget
/// in milliseconds and whether the elaboration was cancelled, to the outcome and the LRAT proof;
/// `None` when the binary has to run (an option or a problem only it reports exactly, or less stack left than the
/// binary has). slean-driver's, over slean-cadical, registered at startup ([`set_search`]): this crate
/// does not depend on CaDiCaL, whose C++ build would come before its compile (spec 004 FR37).
pub type Search = fn(&[String], &[u8], u64, &mut dyn FnMut() -> bool) -> Option<(Outcome, Vec<u8>)>;

static SEARCH: OnceLock<Search> = OnceLock::new();

/// Registers the in-process search (spec 004 FR37; slean-driver's startup).
pub fn set_search(search: Search) {
    let _ = SEARCH.set(search);
}

/// Whether in-process solving runs: once a search is registered (a binary without one, such as a
/// test, runs the bundled binary as Lean does).
pub fn enabled() -> bool {
    SEARCH.get().is_some()
}

/// Whether `solver` is the bundled `cadical`: `determineSolver`'s default, `IO.appPath`'s
/// directory's `cadical`, by resolved path. Where it's called something else (a link of the user's, which leads there), that's something outside Lean
/// (spec 043 FR34): it can lead elsewhere the next time.
pub fn is_bundled(solver: &str) -> bool {
    // (as it's named there, and resolved)
    static BUNDLED: OnceLock<Option<[PathBuf; 2]>> = OnceLock::new();
    let bundled = BUNDLED.get_or_init(|| {
        let exe = std::env::current_exe().ok()?;
        let cadical = format!("cadical{}", std::env::consts::EXE_SUFFIX);
        let named = exe.parent()?.join(cadical);
        Some([std::fs::canonicalize(&named).ok()?, named])
    });
    let Some(names) = bundled else {
        return false;
    };
    let is_it = std::fs::canonicalize(solver).is_ok_and(|solver| solver == names[0]);
    if is_it
        && !names
            .iter()
            .any(|name| name == std::path::Path::new(solver))
    {
        slean_rt::observe::did_something_outside();
    }
    is_it
}

/// How an in-process search ended.
pub enum Outcome {
    Unsat,
    Sat(Vec<(bool, u64)>),
    Unknown,
    Timeout,
    Interrupted,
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
        Outcome::Timeout => {
            slean_rt::observe::did_something_outside();
            throw_sat_timeout(m)
        }
        Outcome::Interrupted => Err(crate::core::rt::imports::interrupt_exception()),
    }
}

/// `satQuery` in process: `None` when the binary has to run (no registered search, or the search
/// declines: see [`Search`]).
pub fn sat_query(
    m: &mut CoreM<'_>,
    problem_path: &str,
    dimacs: Option<&[u8]>,
    proof_output: &str,
    timeout: &Nat,
    args: &[String],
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
    let budget_ms = timeout
        .to_u64()
        .and_then(|t| t.checked_mul(1000))
        .unwrap_or(u64::MAX);
    let token = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        m.ctx().to_cold().cancel_tk_q().get().cloned()
    };
    let token = token.as_ref().map(lean_obj::Value::as_obj);
    let mut cancelled = || slean_rt::wanted::should_stop(token, 0).is_some();
    let Some(search) = SEARCH.get() else {
        return Ok(None);
    };
    let Some((outcome, proof)) = search(args, dimacs, budget_ms, &mut cancelled) else {
        return Ok(None);
    };
    // The binary writes its proof file, whatever the verdict.
    let mut may = true;
    if !slean_rt::observe::is_nobodys(proof_output.as_bytes()) {
        // (`bv_decide?` leaves it beside the source)
        slean_rt::observe::did_something_outside();
        may = slean_rt::runs::asks_to_write(proof_output.as_ref()).is_ok();
    }
    if !may || std::fs::write(proof_output, &proof).is_err() {
        return Ok(None);
    }
    verdict(m, outcome).map(Some)
}
