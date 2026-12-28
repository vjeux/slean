//! perf-sat (spec 028 FR5): the in-process CaDiCaL search behind slean-lean's
//! `External.satQuery` port (`sym::bv_decide::external_in_process`), which slean-lean registers
//! from here at startup (`set_search`) instead of depending on slean-cadical itself: CaDiCaL's
//! C++ build then never runs before slean-lean's compile (spec 004 FR37). Moved from that port
//! unchanged (a small interface change in perf-sat's port, by runtime).
//!
//! It drives the toolchain's bundled `cadical` exactly as that binary's `main` does with these
//! arguments (configuration, then each `--option` in order, the proof traced, `read_dimacs` on the
//! DIMACS problem, `solve`), on the calling thread. CaDiCaL asks us itself whether it's to stop, and there `runInterruptible`'s watch goes on.

use slean_lean::sym::bv_decide::external_in_process::Outcome;
use std::time::{Duration, Instant};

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

/// `runInterruptible.go (timeout * 1000) 1 64`, by the clock: each round checks the budget, then the cancellation token, then whether the search ended; otherwise it sleeps
/// and spends.
struct Watch<'a> {
    since: Instant,
    /// When the next round begins.
    at: Duration,
    budget_ms: u64,
    sleep_ms: u64,
    cancelled: &'a mut dyn FnMut() -> bool,
}

impl Watch<'_> {
    /// A round begins: why the search is to end, or it sleeps.
    fn round(&mut self) -> Option<Outcome> {
        if self.budget_ms == 0 {
            return Some(Outcome::Timeout);
        }
        if (self.cancelled)() {
            return Some(Outcome::Interrupted);
        }
        self.at += Duration::from_millis(self.sleep_ms);
        self.budget_ms = self.budget_ms.saturating_sub(self.sleep_ms);
        self.sleep_ms = (2 * self.sleep_ms).min(64);
        None
    }

    /// All rounds that have begun by now.
    fn rounds(&mut self) -> Option<Outcome> {
        while self.since.elapsed() >= self.at {
            if let Some(why) = self.round() {
                return Some(why);
            }
        }
        None
    }
}

/// The stack that the binary has for its search: its main thread's, as the system gives it by default. (CaDiCaL needs a small part of that: its one recursion goes a
/// thousand calls deep at most, `minimizedepth`.)
const BINARYS_STACK: usize = 8 << 20;

/// The search, watched like `runInterruptible`'s process. Returns the outcome and the proof;
/// `None` when the binary would have to report something itself (a rejected option or DIMACS
/// file) or has more stack for it than is left here.
pub(crate) fn run(
    args: &[String],
    dimacs: &[u8],
    budget_ms: u64,
    cancelled: &mut dyn FnMut() -> bool,
) -> Option<(Outcome, Vec<u8>)> {
    if slean_base::stack::left() < BINARYS_STACK {
        return None;
    }
    let mut s = slean_cadical::Solver::new();
    configure(&mut s, args)?;
    if !s.trace_proof_to_memory() {
        return None;
    }
    // `force_strict_parsing = 1`, the binary's default.
    let vars = s.read_dimacs(dimacs, 1).ok()?;
    let mut watch = Watch {
        since: Instant::now(),
        at: Duration::ZERO,
        budget_ms,
        sleep_ms: 1,
        cancelled,
    };
    let mut why = None;
    let code = s.solve(&mut || {
        // (the first yes stays the answer)
        why = why.take().or_else(|| watch.rounds());
        why.is_some()
    });
    // (the binary's exit is seen at the next round, after the sleep is spent and after that round's budget and cancellation checks)
    let ended = why.or_else(|| watch.rounds()).or_else(|| watch.round());
    let outcome = match (ended, code) {
        (Some(why), _) => why,
        (None, slean_cadical::UNSATISFIABLE) => Outcome::Unsat,
        (None, slean_cadical::SATISFIABLE) => {
            Outcome::Sat((1..=vars).map(|i| (s.val(i) >= 0, i as u64)).collect())
        }
        (None, _) => Outcome::Unknown,
    };
    Some((outcome, s.take_proof()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// So many pigeons in one hole fewer: no way, and CaDiCaL takes long to say so where there are ten or more.
    fn pigeons(n: i32) -> Vec<u8> {
        let (at, holes) = (|p: i32, h: i32| p * (n - 1) + h + 1, n - 1);
        let mut clauses: Vec<Vec<i32>> = (0..n)
            .map(|p| (0..holes).map(|h| at(p, h)).collect())
            .collect();
        for h in 0..holes {
            for p in 0..n {
                clauses.extend((0..p).map(|q| vec![-at(p, h), -at(q, h)]));
            }
        }
        let lines = clauses.iter().map(|c| {
            let literals: String = c.iter().map(|l| format!("{l} ")).collect();
            literals + "0\n"
        });
        let lines: String = lines.collect();
        format!("p cnf {} {}\n{lines}", n * holes, clauses.len()).into_bytes()
    }

    fn asks(problem: &[u8], budget_ms: u64, cancelled: &mut dyn FnMut() -> bool) -> Outcome {
        let options = ["--unsat", "--lrat", "--quiet", "--shrink=0", "--binary=1"];
        let (outcome, _) = run(&options.map(String::from), problem, budget_ms, cancelled).unwrap();
        outcome
    }

    /// spec 028 FR5: a search ends once its time is over or its token is set, soon after that, on the thread that called it; and the end of its time comes before its answer,
    /// as `runInterruptible` looks at it first.
    #[test]
    fn a_search_ends_when_its_time_is_over_or_nobody_wants_it() {
        // (with less stack than the binary has it isn't begun here, and a test's thread has 2 MiB)
        let kind = slean_base::desks::Kind::deep(2 * BINARYS_STACK);
        slean_base::desks::each_of(kind, 1, || (), |(), _| ends_in_time());
    }

    fn ends_in_time() {
        assert!(matches!(
            asks(&pigeons(5), 60_000, &mut || false),
            Outcome::Unsat
        ));
        assert!(matches!(
            asks(&pigeons(5), 0, &mut || false),
            Outcome::Timeout
        ));
        assert!(matches!(
            asks(&pigeons(5), 60_000, &mut || true),
            Outcome::Interrupted
        ));
        let (hard, from) = (pigeons(13), Instant::now());
        assert!(matches!(asks(&hard, 300, &mut || false), Outcome::Timeout));
        let took = from.elapsed();
        // (by the clock from below, and with room for a busy machine from above: the search itself takes hours)
        assert!((300..60_000).contains(&took.as_millis()), "{took:?}");
        let (me, mut times) = (std::thread::current().id(), 0);
        let mut later = || {
            assert_eq!(std::thread::current().id(), me);
            times += 1;
            times > 7
        };
        let from = Instant::now();
        assert!(matches!(
            asks(&hard, 3_600_000, &mut later),
            Outcome::Interrupted
        ));
        // (rounds after 0, 1, 3, 7, 15, 31, 63 and 127 ms)
        assert!(from.elapsed().as_millis() >= 127, "{:?}", from.elapsed());
        assert_eq!(times, 8);
    }
}
