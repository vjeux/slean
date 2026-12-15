//! spec 014 FR28: the memory the heavy declarations of a run hold together, at most.
//!
//! A worker of a run whose values, environments, overlay and caches pass [`HEAVY_FROM`] in the
//! middle of a declaration's check is heavy: it registers what it holds with the run's gate, in
//! steps of [`HEAVY_STEP`], and waits while the run's heavy workers together would pass the
//! gate's budget, unless its declaration is the oldest of theirs, so that one of them always
//! runs. Its session's reset gives its part back. A run of many workers keeps checking its light
//! declarations at full width and its heavy ones (computations of `decide +kernel` certificates,
//! up to 9 GiB a worker on the CFSG closure) a few at a time, rather than all at once past the
//! machine's memory.

use std::collections::BTreeSet;
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::Duration;

/// The bytes from which a worker is heavy: a Mathlib check's workers stay under 200 MiB.
pub(crate) const HEAVY_FROM: usize = 256 << 20;

/// The growth a heavy worker registers at a time.
pub(crate) const HEAVY_STEP: usize = 64 << 20;

/// A worker's claim on its run's gate: the bytes it registered and its ticket (0: none).
pub(crate) struct Claim {
    pub gate: std::sync::Arc<HeavyGate>,
    pub held: usize,
    pub ticket: u64,
}

impl Claim {
    /// Gives back what the claim registered.
    #[cold]
    #[inline(never)]
    pub(crate) fn release(&mut self) {
        if self.ticket != 0 {
            self.gate.release(self.ticket, self.held);
            self.ticket = 0;
            self.held = 0;
        }
    }
}

/// A run's heavy workers' budget: what they hold together, and which declarations are theirs.
pub(crate) struct HeavyGate {
    budget: usize,
    state: Mutex<HeavyState>,
    freed: Condvar,
}

#[derive(Default)]
struct HeavyState {
    /// The bytes the heavy workers registered.
    used: usize,
    /// Their tickets, the oldest first.
    heavy: BTreeSet<u64>,
    next: u64,
}

impl HeavyGate {
    pub(crate) fn new(budget: usize) -> HeavyGate {
        HeavyGate {
            budget,
            state: Mutex::new(HeavyState::default()),
            freed: Condvar::new(),
        }
    }

    /// The gate of a run: a budget of `SLEAN_TUNE=nbe-heavy-budget-mib`, or of three quarters of
    /// the memory the machine and the process's cgroup have available when the run starts (the
    /// light workers, under [`HEAVY_FROM`] each, and the margin take the rest); none when that is
    /// not known.
    pub(crate) fn for_run() -> Option<HeavyGate> {
        let budget = match slean_config::tune::<usize>("nbe-heavy-budget-mib") {
            Some(mib) => mib.saturating_mul(1 << 20),
            None => available_memory()? / 4 * 3,
        };
        Some(HeavyGate::new(budget))
    }

    fn lock(&self) -> MutexGuard<'_, HeavyState> {
        self.state.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// Registers the `more` bytes the worker of `ticket` (a new ticket when 0, written back) grew
    /// by, which it holds already, and returns once the heavy workers' bytes are within the
    /// budget or its declaration is the oldest of theirs, for it to grow on. `cancelled` is
    /// polled while it waits: `Err` when it says so. Returns whether it waited.
    pub(crate) fn grow(
        &self,
        ticket: &mut u64,
        more: usize,
        cancelled: &dyn Fn() -> bool,
    ) -> Result<bool, ()> {
        let mut st = self.lock();
        if *ticket == 0 {
            st.next += 1;
            *ticket = st.next;
            st.heavy.insert(*ticket);
        }
        st.used += more;
        let mut waited = false;
        while st.used > self.budget && st.heavy.first() != Some(ticket) {
            waited = true;
            st = self
                .freed
                .wait_timeout(st, Duration::from_millis(100))
                .unwrap_or_else(|p| p.into_inner())
                .0;
            if cancelled() {
                return Err(());
            }
        }
        Ok(waited)
    }

    /// Gives back the `held` bytes of the worker of `ticket`.
    pub(crate) fn release(&self, ticket: u64, held: usize) {
        let mut st = self.lock();
        st.used = st.used.saturating_sub(held);
        st.heavy.remove(&ticket);
        drop(st);
        self.freed.notify_all();
    }

    /// The heavy workers' bytes and their number.
    pub(crate) fn held(&self) -> (usize, usize) {
        let st = self.lock();
        (st.used, st.heavy.len())
    }

    pub(crate) fn budget(&self) -> usize {
        self.budget
    }
}

/// The bytes the machine has available (`MemAvailable`) or, when less, the room under the
/// memory limits of the process's cgroup and its ancestors (cgroup v2: `memory.max` less
/// `memory.current`); `None` when neither is known.
pub(crate) fn available_memory() -> Option<usize> {
    let machine = std::fs::read_to_string("/proc/meminfo").ok().and_then(|s| {
        let line = s.lines().find(|l| l.starts_with("MemAvailable:"))?;
        let kb: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
        Some(kb.saturating_mul(1024))
    });
    let cgroup = std::fs::read_to_string("/proc/self/cgroup")
        .ok()
        .and_then(|s| cgroup_room(&s, &|p| std::fs::read_to_string(p).ok()));
    let room = match (machine, cgroup) {
        (Some(a), Some(b)) => a.min(b),
        (a, b) => a.or(b)?,
    };
    Some(usize::try_from(room).unwrap_or(usize::MAX))
}

/// The room under the memory limits of the cgroup v2 path in `proc_cgroup` (the contents of
/// `/proc/self/cgroup`) and its ancestors, its files read with `read`.
fn cgroup_room(proc_cgroup: &str, read: &dyn Fn(&str) -> Option<String>) -> Option<u64> {
    let path = proc_cgroup
        .lines()
        .find_map(|l| l.strip_prefix("0::"))?
        .trim_end_matches('/');
    let mut room: Option<u64> = None;
    let mut p = path;
    loop {
        let dir = format!("/sys/fs/cgroup{p}");
        let max = read(&format!("{dir}/memory.max")).and_then(|s| s.trim().parse::<u64>().ok());
        let current =
            read(&format!("{dir}/memory.current")).and_then(|s| s.trim().parse::<u64>().ok());
        if let (Some(max), Some(current)) = (max, current) {
            let r = max.saturating_sub(current);
            room = Some(room.map_or(r, |x| x.min(r)));
        }
        match p.rfind('/') {
            Some(i) if !p.is_empty() => p = &p[..i],
            _ => break,
        }
    }
    room
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// spec 014 FR28: heavy workers past the budget wait for the oldest to give its bytes back,
    /// and the oldest never waits.
    #[test]
    fn heavy_workers_past_the_budget_wait_for_the_oldest() {
        let gate = Arc::new(HeavyGate::new(100));
        let never = || false;
        let mut first = 0;
        assert_eq!(gate.grow(&mut first, 80, &never), Ok(false));
        // The oldest grows past the budget without waiting.
        assert_eq!(gate.grow(&mut first, 60, &never), Ok(false));
        assert_eq!(gate.held(), (140, 1));
        let done = Arc::new(AtomicUsize::new(0));
        let waiter = {
            let (gate, done) = (gate.clone(), done.clone());
            std::thread::spawn(move || {
                let mut second = 0;
                let waited = gate.grow(&mut second, 50, &|| false);
                done.store(1, Ordering::SeqCst);
                (waited, second)
            })
        };
        std::thread::sleep(Duration::from_millis(300));
        assert_eq!(done.load(Ordering::SeqCst), 0, "the second waits");
        gate.release(first, 140);
        let (waited, second) = waiter.join().unwrap();
        assert_eq!(waited, Ok(true));
        // What the second held while it waited was counted.
        assert_eq!(gate.held(), (50, 1));
        gate.release(second, 50);
        assert_eq!(gate.held(), (0, 0));
    }

    /// spec 014 FR28: a waiting worker whose check is cancelled stops waiting.
    #[test]
    fn a_cancelled_worker_stops_waiting() {
        let gate = HeavyGate::new(10);
        let mut first = 0;
        assert_eq!(gate.grow(&mut first, 10, &|| false), Ok(false));
        let mut second = 0;
        assert_eq!(gate.grow(&mut second, 5, &|| true), Err(()));
        // It still holds what it registered, until its session gives it back.
        assert_eq!(gate.held(), (15, 2));
        gate.release(second, 5);
        assert_eq!(gate.held(), (10, 1));
    }

    /// spec 014 FR28: the room under a cgroup's limits is the least over it and its ancestors
    /// that have one.
    #[test]
    fn the_room_of_a_cgroup_is_its_tightest_ancestors() {
        let files = |p: &str| -> Option<String> {
            Some(
                match p {
                    "/sys/fs/cgroup/a/memory.max" => "1000",
                    "/sys/fs/cgroup/a/memory.current" => "400",
                    "/sys/fs/cgroup/a/b/memory.max" => "max",
                    "/sys/fs/cgroup/a/b/memory.current" => "300",
                    "/sys/fs/cgroup/memory.max" => "10000",
                    "/sys/fs/cgroup/memory.current" => "1000",
                    _ => return None,
                }
                .to_string(),
            )
        };
        assert_eq!(cgroup_room("0::/a/b\n", &files), Some(600));
        assert_eq!(cgroup_room("0::/\n", &files), Some(9000));
        assert_eq!(cgroup_room("1:memory:/x\n", &files), None);
    }
}
