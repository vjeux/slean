//! The machine's state for timing measurements (spec 004 FR7): timing refuses to start on a
//! loaded machine, and every measured run records the load next to its major page faults, and how many
//! processors everything else on the machine kept busy meanwhile.

use serde::{Deserialize, Serialize};
use std::time::Instant;

/// The 1-minute load average (`/proc/loadavg`), if the system has one.
pub fn load_average() -> Option<f64> {
    std::fs::read_to_string("/proc/loadavg")
        .ok()?
        .split_whitespace()
        .next()?
        .parse()
        .ok()
}

/// The seconds of processor time that the machine has spent since it started, every process of every container's together, and
/// what a hypervisor gave to others: the first line of a `/proc/stat` (user, nice, system, idle, iowait, irq, softirq, steal), its
/// idle time and the time that it waited for a disk left out.
fn busy_seconds(stat: &str) -> Option<f64> {
    let all = stat.lines().next()?.strip_prefix("cpu ")?;
    let ticks: Vec<u64> = (all.split_whitespace().take(8))
        .map(|n| n.parse().ok())
        .collect::<Option<_>>()?;
    let busy = ticks
        .iter()
        .enumerate()
        .filter(|(i, _)| ![3, 4].contains(i));
    (ticks.len() >= 5)
        .then(|| busy.map(|(_, n)| n).sum::<u64>() as f64 / crate::tree::ticks_per_second())
}

/// The processors that the seconds of [`busy_seconds`] are of, all that the machine has: a `/proc/stat` has a line for each. (This
/// process may use fewer, [`cpus`]: a container's share of a host.)
fn processors(stat: &str) -> usize {
    let its = |l: &&str| l.starts_with("cpu") && !l.starts_with("cpu ");
    stat.lines().filter(its).count()
}

/// How many of the machine's processors everything but a run kept busy beside it.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Others {
    pub busy: f64,
    /// All that the machine has.
    pub of: usize,
}

/// A moment, what the machine's processors had done until then, and how many it has.
#[derive(Clone, Copy)]
pub struct Moment(Instant, Option<(f64, usize)>);

impl Moment {
    pub fn now() -> Moment {
        let stat = std::fs::read_to_string("/proc/stat").ok();
        let done = |stat: &str| Some((busy_seconds(stat)?, processors(stat)));
        Moment(Instant::now(), stat.as_deref().and_then(done))
    }

    /// How many processors everything but a run of `own_s` seconds of processor time kept busy from here to `end`: other processes
    /// here, and other containers of the host, which no list of processes shows. (What the run started and didn't wait for is in it,
    /// too.)
    pub fn others(self, end: Moment, own_s: f64) -> Option<Others> {
        let wall = end.0.duration_since(self.0).as_secs_f64();
        let ((before, _), (after, of)) = (self.1?, end.1?);
        let busy = beside(after - before, own_s, wall);
        Some(Others { busy, of })
    }
}

/// What was busy beside a run of `own_s` seconds of processor time, where the whole machine spent `all_s` in `wall_s` seconds.
fn beside(all_s: f64, own_s: f64, wall_s: f64) -> f64 {
    ((all_s - own_s) / wall_s.max(0.001)).max(0.0)
}

/// What a report says of a run that this ran beside: nothing on a quiet machine. (By the same limit as [`refuse_if_busy`], of all
/// that the machine has: four processors' work somewhere on a host of 64 isn't much, whatever this process may use of it.)
pub fn busy_beside(others: Option<Others>) -> Option<String> {
    let Others { busy, of } = others.filter(|o| is_busy(o.busy, o.of))?;
    Some(format!(
        "something else kept {busy:.0} of the machine's {of} processors busy"
    ))
}

/// The logical CPUs available to this process.
pub fn cpus() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
}

/// The 1-minute load above which a machine counts as busy: an eighth of its CPUs, at least 2.
pub fn busy_limit(cpus: usize) -> f64 {
    (cpus as f64 / 8.0).max(2.0)
}

/// Whether a load makes the machine too busy for timing.
pub fn is_busy(load: f64, cpus: usize) -> bool {
    load > busy_limit(cpus)
}

/// Refuses `what` on a busy machine unless `busy_ok`; returns the load at the start (for the
/// report) when known.
pub fn refuse_if_busy(what: &str, why: &str, busy_ok: bool) -> Result<Option<f64>, String> {
    let n = cpus();
    let load = load_average();
    if let Some(l) = load
        && is_busy(l, n)
        && !busy_ok
    {
        return Err(format!(
            "the machine is busy (1-minute load {l:.1} on {n} CPUs, above {:.1}): {what} {why}; wait for a quiet machine or pass --busy-ok",
            busy_limit(n)
        ));
    }
    Ok(load)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR7: what else a machine did during a run is all that its processors did, less the run's own time. (Made-up numbers,
    /// worked out by hand: 130,100 ticks of `user` and 40,000 of `system` between the two are 1,701 s; less the run's 1 s, over 10 s,
    /// that's 170 processors.)
    #[test]
    fn what_else_ran_beside_a_run_is_told() {
        let at = |user: u64, system: u64, idle: u64| {
            busy_seconds(&format!(
                "cpu  {user} 5 {system} {idle} 7 0 0 0 0 0\ncpu0 1 2 3\n"
            ))
            .unwrap()
        };
        let (before, after) = (
            at(1_000_000, 200_000, 9_000_000),
            at(1_130_100, 240_000, 9_005_900),
        );
        assert_eq!((after - before).round(), 1701.0);
        assert_eq!(beside(after - before, 1.0, 10.0).round(), 170.0);
        // Time without work isn't anybody's; a run that did all there was had nothing beside it.
        assert_eq!(beside(at(1, 1, 99_999) - at(1, 1, 5), 0.0, 10.0), 0.0);
        assert_eq!(beside(40.0, 41.0, 10.0), 0.0);
        assert_eq!(busy_seconds("intr 1 2 3"), None);

        let of = |busy, of| busy_beside(Some(Others { busy, of }));
        assert_eq!(of(9.7, 176), None);
        assert_eq!(busy_beside(None), None);
        let said = "something else kept 170 of the machine's 176 processors busy";
        assert_eq!(of(170.0, 176).as_deref(), Some(said));
    }

    /// spec 004 FR7: how much is much goes by the processors that were counted, the machine's, and not by those that this process may
    /// use. (A container with four of a host's 64: work of five somewhere else on it is no more than on any quiet host.)
    #[test]
    fn what_is_much_goes_by_the_processors_that_were_counted() {
        let host = "cpu  1 2 3 4 5 6 7 8 0 0\ncpu0 1 2\ncpu1 1 2\ncpu10 1 2\nintr 5\nctxt 7\n";
        assert_eq!(processors(host), 3);
        let of = |busy, of| busy_beside(Some(Others { busy, of }));
        assert_eq!((of(5.0, 64), of(5.0, 4).is_some()), (None, true));
        // On this machine: at least as many as this process may use.
        if let Some((_, all)) = Moment::now().1 {
            assert!(all >= cpus(), "{all}");
        }
    }

    /// spec 004 FR7: and on this machine: processes that work beside a run that does nothing are seen, whoever started them.
    #[cfg(target_os = "linux")]
    #[test]
    fn work_beside_a_run_that_sleeps_is_seen() {
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let work = || {
            let stop = stop.clone();
            slean_base::thread::spawn(
                move || while !stop.load(std::sync::atomic::Ordering::Relaxed) {},
            )
        };
        let at = Moment::now();
        let working = [work(), work()];
        std::thread::sleep(std::time::Duration::from_secs(1));
        let others = at.others(Moment::now(), 0.0).expect("Linux has /proc/stat");
        stop.store(true, std::sync::atomic::Ordering::Relaxed);
        working.into_iter().for_each(|w| w.join().unwrap());
        // (two threads for a second, whatever else this machine does; one processor's worth where it has no more)
        let least = if cpus() >= 2 { 1.5 } else { 0.7 };
        assert!(others.busy > least, "{others:?}");
    }

    /// spec 004 FR7: timing refuses a machine whose 1-minute load is above max(2, CPUs/8).
    #[test]
    fn busy_check_refuses_a_loaded_machine() {
        assert_eq!(busy_limit(40), 5.0);
        assert_eq!(busy_limit(8), 2.0);
        assert!(is_busy(6.5, 40));
        assert!(!is_busy(4.9, 40));
        assert!(is_busy(2.1, 8));
        assert!(!is_busy(2.0, 8));
        // The check itself: on this machine either it passes and reports the load, or it
        // refuses with the load and the limit; --busy-ok always passes.
        match refuse_if_busy("timing", "would measure noise", false) {
            Ok(load) => assert!(load.is_none_or(|l| !is_busy(l, cpus()))),
            Err(e) => assert!(e.contains("busy") && e.contains("--busy-ok"), "{e}"),
        }
        assert!(refuse_if_busy("timing", "would measure noise", true).is_ok());
    }
}
