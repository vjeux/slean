//! spec 010 FR58: how many threads this process has for its work: `-j`, `LEAN_NUM_THREADS`, or the processors. Who gets which work, and who waits
//! for whom, is [`crate::desks`]'s; no caller asks here for a number of its own.
//!
//! What still does, until its owner has moved it over: an install's files ([`acquire_for_work`]), and the theorems checked ahead ([`share`], [`idle`]).

use crate::desks;
use crate::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The threads that this process has for its work, the one that asks among them: those that Lean's runtime would have for its tasks ([`lean_num_threads`]), until
/// somebody asks for another number ([`set_budget`]).
fn number() -> &'static AtomicUsize {
    static NUMBER: OnceLock<AtomicUsize> = OnceLock::new();
    NUMBER.get_or_init(|| AtomicUsize::new(to_spread(lean_num_threads() as usize)))
}

/// Those of the whole process ([`budget`] is what the calling thread's run may have of them).
pub(crate) fn threads() -> usize {
    number().load(Ordering::Relaxed)
}

/// The threads for a runtime that has `n` for tasks: `n` and at least one, or the processors where `n` is no number of threads
/// but none at all (`LEAN_NUM_THREADS=-1`, which is 2^32 - 1 there).
fn to_spread(n: usize) -> usize {
    match i32::try_from(n) {
        Ok(_) => n.max(1),
        Err(_) => processors(),
    }
}

/// The process has `n` threads from now on (a `-j` / `--threads` option; what a program starts Lean's task manager with).
pub fn set_budget(n: usize) {
    number().store(to_spread(n), Ordering::Relaxed);
}

/// spec 031 FR37: how many threads a program of Lean's has for its tasks, and Lake for its jobs, unless told
/// otherwise: `LEAN_NUM_THREADS` ([`threads_by`]), else the processors.
pub fn lean_num_threads() -> u32 {
    threads_by(crate::env::LEAN_NUM_THREADS.get().as_deref())
}

/// `LEAN_NUM_THREADS` as Lean's runtime reads it (`atoi`: 0 without a number, and -1 is 2^32 - 1), else the processors.
fn threads_by(var: Option<&std::ffi::OsStr>) -> u32 {
    match var {
        Some(n) => crate::c_number::atoi(n).cast_unsigned(),
        None => u32::try_from(processors()).unwrap_or(u32::MAX),
    }
}

/// The machine's processors, whichever of them this process may use: what C++'s `std::thread::hardware_concurrency`
/// says, and as many workers as a `lean` of stock Lean's has.
pub fn machine_processors() -> usize {
    slean_os::processors_online().unwrap_or(1)
}

/// The processors this process may run on (1 where unknown): for what is the machine's rather
/// than the process's (Lean's `IO.getNumHeartbeats`'s neighbor, `getHardwareConcurrency`); work the
/// process spreads asks the budget.
pub fn processors() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// The threads for what the calling thread hands in, itself included: the process's, or its run's own, if that is less ([`desks::Run::keep_to`]).
pub fn budget() -> usize {
    threads().min(desks::threads_of_this_run().unwrap_or(usize::MAX))
}

/// How many of `of` processors have nothing to do now: those, less the threads that the system counts as runnable (`/proc/loadavg`'s fourth
/// field, this one included). What's worth a thread only then asks it, and takes nothing from others on a machine that is fully busy, as in a
/// parallel build. `None` where the system doesn't tell.
pub fn idle(of: usize) -> Option<usize> {
    let load = std::fs::read_to_string("/proc/loadavg").ok()?;
    let runnable = load.split_whitespace().nth(3)?.split('/').next()?;
    Some(of.saturating_sub(runnable.parse().ok()?))
}

/// Helpers that a place has threads of its own for ([`acquire_for_work`]); their places are free again when this is dropped.
#[must_use = "the places are free again when this is dropped"]
pub struct Permits(usize);

impl Permits {
    /// How many there are, besides the thread that asked.
    pub fn helpers(&self) -> usize {
        self.0
    }
}

impl Drop for Permits {
    fn drop(&mut self) {
        desks::has_back(self.0);
    }
}

/// Places for helpers with `items` items of work, for threads that the caller starts itself: at most one fewer than there are items, and possibly none. It never
/// waits.
pub fn acquire_for_work(items: usize) -> Permits {
    let most = share().min(items).saturating_sub(1);
    Permits(desks::lends(most))
}

/// The threads that one of the sessions running beside others may have at once, its own among them: all, divided among those ([`desks::occupies`]), or the run's own
/// number, if that is less.
pub fn share() -> usize {
    let each = threads() / desks::beside().max(1);
    each.max(1).min(budget())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR37, spec 010 FR71: `LEAN_NUM_THREADS` as Lean's runtime reads it (`atoi`, of glibc), else the
    /// processors.
    #[test]
    fn lean_num_threads_reads_as_leans_atoi() {
        for (text, threads) in [
            ("8", 8),
            ("  3x", 3),
            ("\t\u{b}\r\n3", 3),
            ("x", 0),
            ("", 0),
            ("-", 0),
            ("+4", 4),
            ("-1", u32::MAX),
            ("+-1", 0),
            ("4294967296", 0),
            ("4294967297", 1),
            ("99999999999999999999", u32::MAX),
            ("-99999999999999999999", 0),
            ("9223372036854775807", u32::MAX),
            ("-9223372036854775808", 0),
        ] {
            assert_eq!(threads_by(Some(text.as_ref())), threads, "{text:?}");
        }
        assert_eq!(threads_by(None) as usize, processors());
    }

    /// spec 010 FR58: a number of threads given late (`lean -j`, read after the process used its budget) holds from then
    /// on; one that a run was given in a process that others share holds for that run's threads and nobody else's, and is
    /// never more than the process has.
    #[test]
    fn a_number_of_threads_given_late_holds() {
        if !crate::goes_on_alone("concurrency::tests::a_number_of_threads_given_late_holds") {
            return;
        }
        let threads = || (budget(), share(), acquire_for_work(100).helpers());
        assert_eq!(budget(), lean_num_threads().max(1) as usize);
        set_budget(6);
        assert_eq!(threads(), (6, 6, 5));
        let run = desks::Run::new(|| None);
        desks::in_run(Some(run.clone()));
        run.keep_to(2);
        assert_eq!(threads(), (2, 2, 1));
        let others = crate::thread::spawn(threads).join().unwrap();
        assert_eq!(others, (6, 6, 5));
        run.keep_to(1);
        assert_eq!(threads(), (1, 1, 0));
        run.keep_to(9);
        assert_eq!(threads(), (6, 6, 5));
        desks::in_run(None);
        set_budget(0);
        assert_eq!(threads(), (1, 1, 0));
        set_budget(u32::MAX as usize);
        assert_eq!(budget(), processors());
    }
}
