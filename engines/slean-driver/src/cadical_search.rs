//! perf-sat (spec 028 FR5): the in-process CaDiCaL search behind slean-lean's
//! `External.satQuery` port (`sym::bv_decide::external_in_process`), which slean-lean registers
//! from here at startup (`set_search`) instead of depending on slean-cadical itself: CaDiCaL's
//! C++ build then never runs before slean-lean's compile (spec 004 FR37). Moved from that port
//! unchanged (a small interface change in perf-sat's port, by runtime).
//!
//! It drives the toolchain's bundled `cadical` exactly as that binary's `main` does with these
//! arguments (configuration, then each `--option` in order, the proof traced, `read_dimacs` on the
//! DIMACS problem, `solve`), on a scoped thread while the caller's keeps `runInterruptible`'s
//! watch.

use slean_lean::sym::bv_decide::external_in_process::Outcome;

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

/// The search, watched like `runInterruptible`'s process. Returns the outcome and the proof;
/// `None` when the binary would have to report something itself (a rejected option or DIMACS
/// file) or the search gets no thread.
pub(crate) fn run(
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
    let ended = slean_base::sync::scope(|scope| {
        let (tx, rx) = std::sync::mpsc::channel::<i32>();
        let mut solving = s.solving();
        let terminator = solving.terminator();
        // The binary searches on its main thread (an 8 MiB stack, the usual limit); a search
        // thread gets more than that, and Rust's 2 MiB default would be less.
        slean_base::thread::Builder::new()
            .name("cadical".into())
            .stack_size(64 << 20)
            .spawn_scoped(scope, move || {
                let _ = tx.send(solving.solve());
            })
            .map_err(|_| None)?;
        // Stops the search and waits for it.
        let stop = || {
            terminator.terminate();
            let _ = rx.recv();
        };
        // `runInterruptible.go (timeout * 1000) 1 64`: each round checks the budget, then the
        // cancellation token, then whether the search ended; otherwise it sleeps and spends.
        let (mut budget, mut sleep) = (budget_ms, 1u64);
        loop {
            if budget == 0 {
                stop();
                return Err(Some(Outcome::Timeout));
            }
            if cancelled() {
                stop();
                return Err(Some(Outcome::Interrupted));
            }
            match rx.recv_timeout(std::time::Duration::from_millis(sleep)) {
                Ok(code) => {
                    // The binary's exit is seen at the next round, after the sleep is spent and
                    // after that round's budget and cancellation checks.
                    budget = budget.saturating_sub(sleep);
                    if budget == 0 {
                        return Err(Some(Outcome::Timeout));
                    }
                    if cancelled() {
                        return Err(Some(Outcome::Interrupted));
                    }
                    return Ok(code);
                }
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    budget = budget.saturating_sub(sleep);
                    sleep = if sleep >= 64 { sleep } else { sleep * 2 };
                }
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                    return Err(Some(Outcome::Unknown));
                }
            }
        }
    });
    let outcome = match ended {
        Err(None) => return None,
        Err(Some(o)) => o,
        Ok(slean_cadical::UNSATISFIABLE) => Outcome::Unsat,
        Ok(slean_cadical::SATISFIABLE) => {
            Outcome::Sat((1..=vars).map(|i| (s.val(i) >= 0, i as u64)).collect())
        }
        Ok(_) => Outcome::Unknown,
    };
    Some((outcome, s.take_proof()))
}
