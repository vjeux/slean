//! spec 014 FR28: the memory the heavy declarations of a run hold together, at most.
//!
//! A worker of a run whose values, environments, overlay and caches pass [`heavy_from`] of its
//! session (twice a full session's bytes, at least [`HEAVY_FROM`]) in the middle of a
//! declaration's check is heavy: it registers what it holds with the run's gate, in
//! steps of [`HEAVY_STEP`]. When the run's heavy workers together pass the gate's budget and its
//! declaration is not the oldest of theirs (so that one of them always runs), its check stops,
//! its session gives its bytes back, and the declaration is deferred: checked again, with the
//! bytes it had reached reserved, when the heavy workers leave room for them. A worker never waits
//! holding memory (waiting, 64 of 88 workers held 95 GiB on the CFSG closure, gruszka-verify).
//! Its session's reset gives its part back. A run of many workers keeps checking its light
//! declarations at full width and its heavy ones (computations of `decide +kernel` certificates,
//! up to 9 GiB a worker on the CFSG closure) a few at a time, rather than all at once past the
//! machine's memory.

use slean_base::sync::{Mutex, MutexGuard};
use std::collections::BTreeSet;

/// The bytes from which a worker is heavy at the least (a Mathlib check's workers stay under
/// 200 MiB).
pub(crate) const HEAVY_FROM: usize = 128 << 20;

/// About the bytes a session's value costs its worker, with its memo, spine, environments,
/// indexes and caches (a Mathlib check's workers at -j 8 held 128 MiB at 273,000 values, Dec 20).
pub(crate) const SESSION_VALUE_BYTES: usize = 512;

/// The bytes from which a worker of sessions of `session` values is heavy (spec 014 FR28): twice
/// what a full session of its holds, at least [`HEAVY_FROM`]. A worker whose session holds more
/// than the threshold was heavy at every declaration that filled it, and its session was reset
/// after each, whatever its size (FR17): sessions of 2^20 values on Mathlib at -j 8 ended at
/// 273,000 values, 632 sessions where 144 would do.
pub(crate) fn heavy_from(session: usize) -> usize {
    session
        .saturating_mul(2 * SESSION_VALUE_BYTES)
        .max(HEAVY_FROM)
}

/// The growth a heavy worker registers at a time.
pub(crate) const HEAVY_STEP: usize = 32 << 20;

/// The share of the budget a deferred declaration reserves at least when checked again: with as
/// little as they reached, at most this many deferred declarations are checked at a time.
pub(crate) const RETRY_SHARE: usize = 24;

/// The bytes a declaration deferred at `reached` bytes reserves when checked again (spec 014
/// FR28): twice what it reached, since it was still growing, and at least a [`RETRY_SHARE`]th of
/// the budget, at most all of it. Reserving only what it reached let every worker of a run take a
/// deferred declaration at once when room came back (88 of 128-180 MiB in 45 GiB), all of which
/// then grew together: +64.7 GiB of the process in 30 s past the machine, and each deferred again
/// 5-10 times (the last 0.2% of CFSG's 43.26M declarations took 100 minutes, gruszka-verify).
pub(crate) fn retry_reservation(reached: usize, budget: usize) -> usize {
    reached
        .saturating_mul(2)
        .max(budget / RETRY_SHARE)
        .min(budget)
}

/// The first deferred declaration (`(declaration, ticket, bytes reached)`, in deferral order) the
/// gate has room for, taken out of `q` with its reservation made: one that needs more than is free
/// waits without holding back the ones behind it (spec 014 FR28: a declaration reserving the
/// whole budget at the queue's head left 86 of 88 workers idle for hours while 80,000 small ones
/// waited behind it, the CFSG check, gruszka-verify, Dec 17).
pub(crate) fn take_deferred(
    q: &mut std::collections::VecDeque<(usize, u64, usize)>,
    gate: &HeavyGate,
) -> Option<(usize, u64, usize)> {
    let budget = gate.budget();
    let (used, heavy) = gate.held();
    let free = budget.saturating_sub(used);
    let at = q
        .iter()
        .position(|&(_, _, reached)| heavy == 0 || retry_reservation(reached, budget) <= free)?;
    let (k, ticket, reached) = q[at];
    let bytes = retry_reservation(reached, budget);
    // The room may have gone meanwhile: the declaration then waits where it was.
    if !gate.try_reserve(ticket, bytes) {
        return None;
    }
    q.remove(at);
    Some((k, ticket, bytes))
}

/// Whether a declaration whose check the gate deferred goes to the queue of deferred ones: it
/// started on a session under half of the heavy threshold of a worker of sessions of `session`
/// values ([`heavy_from`]; `held` bytes). One that met an older
/// session's bytes is checked again at once on a session of its own, deferred only if it then
/// passes the gate by itself (spec 014 FR28: light declarations met sessions of 120 MiB, crossed
/// the threshold and waited for a reservation of a 24th of the budget each, the CFSG check,
/// gruszka-verify, Dec 17).
pub(crate) fn defer_from(held: usize, session: usize) -> bool {
    held < heavy_from(session) / 2
}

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
            // The session it was gave back what it held: the C library's arenas keep it
            // otherwise (spec 014 FR28).
            crate::alloc::trim_system_heap();
        }
    }
}

/// A run's heavy workers' budget: what they hold together, and which declarations are theirs.
pub(crate) struct HeavyGate {
    budget: usize,
    state: Mutex<HeavyState>,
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
        }
    }

    /// The gate of a run: a budget of `SLEAN_TUNE=nbe-heavy-budget-mib`, or of three quarters of
    /// the memory the machine and the process's cgroup have available when the run starts (the
    /// light workers, under [`heavy_from`] of their sessions each, and the margin take the rest); none when that is
    /// not known.
    pub(crate) fn for_run() -> Option<HeavyGate> {
        let budget = match slean_base::tune::<usize>("nbe-heavy-budget-mib") {
            Some(mib) => mib.saturating_mul(1 << 20),
            None => usize::try_from(slean_base::mem::available()?).unwrap_or(usize::MAX) / 4 * 3,
        };
        Some(HeavyGate::new(budget))
    }

    fn lock(&self) -> MutexGuard<'_, HeavyState> {
        self.state.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// Registers the `more` bytes the worker of `ticket` (a new ticket when 0, written back) grew
    /// by, which it holds already. Returns `false` when the heavy workers are then past the
    /// budget and its declaration is not the oldest of theirs: its check stops, its session gives
    /// its bytes back, and the declaration is checked again when there is room
    /// ([`HeavyGate::try_reserve`]), rather than wait holding them.
    pub(crate) fn grow(&self, ticket: &mut u64, more: usize) -> bool {
        let mut st = self.lock();
        if *ticket == 0 {
            st.next += 1;
            *ticket = st.next;
            st.heavy.insert(*ticket);
        }
        st.used += more;
        st.used <= self.budget || st.heavy.first() == Some(ticket)
    }

    /// Takes room for the `bytes` a deferred declaration of `ticket` reached: when the heavy
    /// workers leave it, or hold nothing. Not past the budget for being older than them all: the
    /// younger ones were to stop at their next growth, but a worker whose regions keep it flat
    /// (FR30) does not grow, and three such declarations, each let in past the budget, held
    /// 106 GiB of a 45 GiB budget for 20 minutes (a CFSG check at -j 88, gruszka-verify, Dec 15).
    pub(crate) fn try_reserve(&self, ticket: u64, bytes: usize) -> bool {
        let mut st = self.lock();
        let room = st.used + bytes <= self.budget || st.heavy.is_empty();
        if room {
            st.heavy.insert(ticket);
            st.used += bytes;
        }
        room
    }

    /// Gives back the `held` bytes of the worker of `ticket`.
    pub(crate) fn release(&self, ticket: u64, held: usize) {
        let mut st = self.lock();
        st.used = st.used.saturating_sub(held);
        st.heavy.remove(&ticket);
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR28: a heavy worker past the budget is deferred (its bytes stay registered
    /// until its session gives them back), and the oldest heavy declaration never is.
    #[test]
    fn a_heavy_worker_past_the_budget_is_deferred_but_never_the_oldest() {
        let gate = HeavyGate::new(100);
        let mut first = 0;
        assert!(gate.grow(&mut first, 80));
        // The oldest grows past the budget.
        assert!(gate.grow(&mut first, 60));
        assert_eq!(gate.held(), (140, 1));
        let mut second = 0;
        assert!(!gate.grow(&mut second, 50), "the second is deferred");
        assert_eq!(gate.held(), (190, 2));
        gate.release(second, 50);
        assert_eq!(gate.held(), (140, 1));
        // No room for its 50 bytes while the first holds 140.
        assert!(!gate.try_reserve(second, 50));
        gate.release(first, 140);
        assert!(gate.try_reserve(second, 50));
        assert_eq!(gate.held(), (50, 1));
    }

    /// spec 014 FR28: a declaration deferred with little reserves twice that and at least a share
    /// of the budget when checked again, so that room coming back lets a few of them in, not
    /// every worker at once.
    #[test]
    fn deferred_declarations_come_back_a_few_at_a_time() {
        let budget = 45_000usize << 20;
        assert_eq!(retry_reservation(150 << 20, budget), budget / RETRY_SHARE);
        assert_eq!(retry_reservation(4_000 << 20, budget), 8_000 << 20);
        assert_eq!(retry_reservation(budget, budget), budget);
        let gate = HeavyGate::new(budget);
        let admitted = (1..=88u64)
            .filter(|&t| gate.try_reserve(t, retry_reservation(150 << 20, budget)))
            .count();
        assert_eq!(admitted, RETRY_SHARE);
    }

    /// spec 014 FR28: the first deferred declaration the gate has room for is taken, wherever it
    /// waits: a small one behind one that needs the whole budget goes while a heavy worker holds
    /// part of it, and the big one, still first, once nothing does (positive control: it is not
    /// taken while the room is not there).
    #[test]
    fn a_deferred_declaration_with_room_is_taken_whatever_waits_before_it() {
        let budget = 2_400usize;
        let gate = HeavyGate::new(budget);
        let mut running = 0;
        assert!(gate.grow(&mut running, 400));
        let mut q: std::collections::VecDeque<(usize, u64, usize)> =
            [(1, 101, budget), (2, 102, 10), (3, 103, 10)].into();
        let (k, ticket, bytes) = take_deferred(&mut q, &gate).expect("a small one has room");
        assert_eq!((k, ticket, bytes), (2, 102, budget / RETRY_SHARE));
        assert_eq!(
            q.front().map(|e| e.0),
            Some(1),
            "the big one still waits first"
        );
        assert_eq!(take_deferred(&mut q, &gate).map(|e| e.0), Some(3));
        assert!(
            take_deferred(&mut q, &gate).is_none(),
            "no room for the big one"
        );
        gate.release(running, 400);
        gate.release(102, bytes);
        gate.release(103, bytes);
        assert_eq!(take_deferred(&mut q, &gate).map(|e| e.0), Some(1));
        assert!(q.is_empty());
    }

    /// spec 014 FR28: a declaration deferred after its check began on a session holding half the
    /// threshold or more is checked again at once on a session of its own, not queued.
    #[test]
    fn only_a_declaration_that_began_on_a_light_session_is_deferred() {
        let s = 1 << 14;
        assert!(defer_from(0, s));
        assert!(defer_from(HEAVY_FROM / 2 - 1, s));
        assert!(!defer_from(HEAVY_FROM / 2, s));
        assert!(!defer_from(120 << 20, s));
        // Half of a larger session's threshold.
        assert!(defer_from(HEAVY_FROM / 2, 1 << 20));
        assert!(!defer_from(heavy_from(1 << 20) / 2, 1 << 20));
    }

    /// spec 014 FR28: a worker is heavy past twice its full session's bytes, at least 128 MiB: a
    /// session of 2^14 or 2^16 values keeps the floor, one of 2^18 or 2^20 values its own, so that
    /// a full session of a worker of a run is not heavy whatever its size (FR17).
    #[test]
    fn a_full_session_is_not_heavy() {
        assert_eq!(heavy_from(1 << 14), HEAVY_FROM);
        assert_eq!(heavy_from(1 << 16), HEAVY_FROM);
        assert_eq!(heavy_from(1 << 18), 256 << 20);
        assert_eq!(heavy_from(1 << 20), 1 << 30);
        for s in [1usize << 14, 1 << 16, 1 << 18, 1 << 20, 1 << 22] {
            assert!(heavy_from(s) >= 2 * s * SESSION_VALUE_BYTES);
            assert!(heavy_from(s) >= HEAVY_FROM);
        }
        assert_eq!(heavy_from(usize::MAX), usize::MAX, "no overflow");
    }

    /// spec 014 FR28: a deferred declaration waits for room, older than the heavy workers running
    /// as it may be (they may never grow again to stop), or for none to hold anything.
    #[test]
    fn a_deferred_declaration_waits_for_room_even_when_oldest() {
        let gate = HeavyGate::new(100);
        let (mut a, mut b) = (0, 0);
        assert!(gate.grow(&mut a, 10));
        assert!(gate.grow(&mut b, 10));
        assert!(gate.grow(&mut a, 70));
        assert!(!gate.grow(&mut b, 30), "b is deferred");
        gate.release(b, 40);
        assert!(!gate.try_reserve(b, 40), "a holds the budget");
        gate.release(a, 80);
        let mut c = 0;
        assert!(gate.grow(&mut c, 90));
        // b is older than c, which may stop growing (its regions keep it flat): b waits.
        assert!(!gate.try_reserve(b, 40), "no room");
        assert_eq!(gate.held(), (90, 1));
        gate.release(c, 90);
        assert!(gate.try_reserve(b, 40), "the heavy workers hold nothing");
        assert_eq!(gate.held(), (40, 1));
    }
}
