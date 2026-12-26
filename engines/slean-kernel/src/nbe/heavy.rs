//! spec 014 FR28: the memory the heavy declarations of a run hold together, at most.
//!
//! A worker of a run whose values, environments, overlay and caches pass [`heavy_from`] of its
//! session (twice a full session's bytes, at least [`HEAVY_FROM`]) in the middle of a
//! declaration's check is heavy: it registers what it holds with the run's gate, in
//! steps of [`HEAVY_STEP`]. When the run's heavy workers together pass the gate's budget and
//! one of them checks an earlier declaration of the file, its check stops, its session gives its bytes
//! back, and its declaration is put off: checked again, twice the bytes it had reached reserved
//! for it, when the heavy workers leave room for them, or once no declaration before it is left. So
//! the first declaration left is never put off, and always checked: no later one can keep it
//! waiting, not even one that unfolds it without end because it is wrong ([`super::run`]). A worker
//! never waits holding memory (waiting, 64 of 88 workers held 95 GiB on the CFSG closure,
//! gruszka-verify). A run of many workers keeps checking its light
//! declarations at full width and its heavy ones (computations of `decide +kernel` certificates,
//! up to 9 GiB a worker on the CFSG closure) a few at a time, rather than all at once past the
//! machine's memory.

use slean_base::sync::{Mutex, MutexGuard};
use std::collections::{BTreeMap, BTreeSet};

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

/// The share of the budget a declaration put off reserves at least when checked again: with as
/// little as they reached, at most this many of them are checked at a time.
pub(crate) const RETRY_SHARE: usize = 24;

/// The bytes a declaration put off at `reached` bytes reserves when checked again (spec 014
/// FR28): twice what it reached, since it was still growing, and at least a [`RETRY_SHARE`]th of
/// the budget, at most all of it. Reserving only what it reached let every worker of a run take
/// one at once when room came back (88 of 128-180 MiB in 45 GiB), all of which
/// then grew together: +64.7 GiB of the process in 30 s past the machine, and each put off again
/// 5-10 times (the last 0.2% of CFSG's 43.26M declarations took 100 minutes, gruszka-verify).
fn retry_reservation(reached: usize, budget: usize) -> usize {
    reached
        .saturating_mul(2)
        .max(budget / RETRY_SHARE)
        .min(budget)
}

/// The declaration put off (`q`: each with the bytes it had reached) to check again now, taken out
/// of `q`, with the bytes reserved for it: the file's first left when that is one of them
/// (`checking`: the first being checked), whatever the room, else the first there is room for. One
/// that needs more than is free does not hold back those behind it (spec 014 FR28: a declaration
/// reserving the whole budget left 86 of 88 workers idle for hours while 80,000 small ones waited
/// behind it, the CFSG check, gruszka-verify, Dec 17).
pub(crate) fn take_put_off(
    q: &mut BTreeMap<usize, usize>,
    gate: &HeavyGate,
    checking: usize,
) -> Option<(usize, usize)> {
    let first = q.keys().next().copied().filter(|&k| k < checking);
    let budget = gate.budget();
    let (k, bytes) = (q.iter())
        .map(|(&k, &reached)| (k, retry_reservation(reached, budget)))
        .find(|&(k, bytes)| gate.reserve(k, bytes, first == Some(k)))?;
    q.remove(&k);
    Some((k, bytes))
}

/// A worker's claim on its run's gate: the declaration it checks and the bytes it registered for it
/// (0: it is not heavy).
pub struct Claim {
    pub(crate) gate: std::sync::Arc<HeavyGate>,
    pub(crate) decl: usize,
    pub(crate) held: usize,
    /// Those of them that it has in use, as it said last: fewer, at first, where they were reserved for it.
    pub(crate) in_use: usize,
}

impl Claim {
    /// The worker has `bytes` in use by now. Those that aren't registered are from now on: `false` where the check has to stop for that
    /// ([`HeavyGate::grow`]).
    pub(crate) fn grows(&mut self, bytes: usize) -> bool {
        self.gate.have_in_use(self.in_use, bytes);
        let more = bytes.saturating_sub(self.held);
        (self.held, self.in_use) = (self.held + more, bytes);
        more == 0 || self.gate.grow(self.decl, more)
    }

    /// Gives back what the claim registered.
    #[cold]
    #[inline(never)]
    pub(crate) fn release(&mut self) {
        if self.held != 0 {
            self.gate.have_in_use(self.in_use, 0);
            self.gate.release(self.decl, self.held);
            (self.held, self.in_use) = (0, 0);
            // The session it was gave back what it held: the C library's arenas keep it
            // otherwise (spec 014 FR28).
            crate::alloc::trim_system_heap();
        }
    }
}

/// A claim goes with its worker, also one that a panic ends in the middle of a check: kept, its bytes would
/// be missing to the declarations that are put off, for good.
impl Drop for Claim {
    fn drop(&mut self) {
        self.release();
    }
}

/// A run's heavy workers' budget: what they hold together, and which declarations are theirs.
pub(crate) struct HeavyGate(Mutex<HeavyState>);

/// What the checks that somebody makes beside one another may hold together ([`HeavyGate`]).
#[derive(Clone)]
pub struct Gate(pub(crate) std::sync::Arc<HeavyGate>);

impl Gate {
    /// One for checks that begin now, by the memory that there is ([`HeavyGate::for_run`]).
    pub fn for_run() -> Gate {
        Gate::of(HeavyGate::budget_now(0))
    }

    /// One of `budget` bytes.
    pub fn of(budget: usize) -> Gate {
        Gate(std::sync::Arc::new(HeavyGate::new(budget)))
    }

    /// What they may hold goes by the memory that there is now, beside what they hold already.
    pub fn renew(&self) {
        let mut st = self.0.lock();
        // (what's only reserved is there still)
        st.budget = HeavyGate::budget_now(st.in_use);
    }

    /// What they may hold.
    pub fn budget(&self) -> usize {
        self.0.budget()
    }

    /// The claim of the `k`th check, which had to stop at `reached` bytes before (0: it never had to): with room for what it needs by that, as long as
    /// there is any.
    pub fn claim(&self, k: usize, reached: usize) -> Option<Claim> {
        let needs = self.needs(reached);
        let room = needs == 0 || self.0.reserve(k, needs, false);
        room.then(|| Claim {
            gate: self.0.clone(),
            decl: k,
            held: needs,
            in_use: 0,
        })
    }

    /// What there has to be room for before a check is made again that had to stop at `reached` bytes ([`retry_reservation`]).
    fn needs(&self, reached: usize) -> usize {
        match reached {
            0 => 0,
            reached => retry_reservation(reached, self.0.budget()),
        }
    }

    /// For how many checks there's room now, one beside the other, that had to stop at so many bytes each.
    pub fn fits(&self, reached: &[usize]) -> usize {
        let needs: Vec<usize> = reached.iter().map(|&n| self.needs(n)).collect();
        let st = self.0.lock();
        let (mut used, mut is_first) = (st.used, st.heavy.is_empty());
        let fits = |bytes: &&usize| {
            let fits = is_first || used + **bytes <= st.budget;
            if fits {
                (used, is_first) = (used + **bytes, false);
            }
            fits
        };
        needs.iter().filter(fits).count()
    }

    /// What `wait` gives, in which somebody waits for the `k`th check: that goes on meanwhile, whatever the others hold.
    pub fn waiting<T>(&self, k: usize, wait: impl FnOnce() -> T) -> T {
        self.0.lock().waited_for.insert(k);
        let it = wait();
        self.0.lock().waited_for.remove(&k);
        it
    }
}

#[derive(Default)]
struct HeavyState {
    budget: usize,
    /// The bytes the heavy workers registered.
    used: usize,
    /// Those of them that aren't only reserved ([`Claim::in_use`]).
    in_use: usize,
    /// Their declarations.
    heavy: BTreeSet<usize>,
    /// The checks that somebody waits for ([`Gate::waiting`]).
    waited_for: BTreeSet<usize>,
}

impl HeavyGate {
    pub(crate) fn new(budget: usize) -> HeavyGate {
        let state = HeavyState {
            budget,
            ..HeavyState::default()
        };
        HeavyGate(Mutex::new(state))
    }

    /// The gate of a run: a budget of `SLEAN_TUNE=nbe-heavy-budget-mib`, or of three quarters of
    /// the memory the machine and the process's cgroup have available when the run starts (the
    /// light workers, under [`heavy_from`] of their sessions each, and the margin take the rest).
    pub(crate) fn for_run() -> HeavyGate {
        HeavyGate::new(HeavyGate::budget_now(0))
    }

    /// The budget of workers that hold `used` bytes now.
    fn budget_now(used: usize) -> usize {
        match slean_base::tune::<usize>("nbe-heavy-budget-mib") {
            Some(mib) => mib.saturating_mul(1 << 20),
            None => {
                let available = usize::try_from(slean_base::mem::available());
                available.unwrap_or(usize::MAX).saturating_add(used) / 4 * 3
            }
        }
    }

    fn lock(&self) -> MutexGuard<'_, HeavyState> {
        self.0.lock().unwrap_or_else(|p| p.into_inner())
    }

    /// A worker has `now` bytes in use of those that it registered, where it had `before`.
    fn have_in_use(&self, before: usize, now: usize) {
        let mut st = self.lock();
        st.in_use = st.in_use - before + now;
    }

    /// Registers the `more` bytes the worker checking declaration `k` grew by, which it holds
    /// already. Returns `false` when the heavy workers are then past the budget and one of them checks
    /// an earlier declaration: the check stops and gives its bytes back, rather than wait holding
    /// them, and the declaration is put off ([`take_put_off`]).
    pub(crate) fn grow(&self, k: usize, more: usize) -> bool {
        let mut st = self.lock();
        st.heavy.insert(k);
        st.used += more;
        st.used <= st.budget || st.heavy.first() == Some(&k) || st.waited_for.contains(&k)
    }

    /// Reserves `bytes` for declaration `k`, put off before: when the heavy workers leave them or hold
    /// nothing, or when it is the `first` of the file left. Being earlier than every heavy worker's is not
    /// enough: a worker that no longer grows holds what it has, and three declarations, each let in past
    /// the budget, held 106 GiB of a 45 GiB budget for 20 minutes (a CFSG check at -j 88,
    /// gruszka-verify, Dec 15).
    fn reserve(&self, k: usize, bytes: usize, first: bool) -> bool {
        let mut st = self.lock();
        let room = st.used + bytes <= st.budget || st.heavy.is_empty() || first;
        if room {
            st.heavy.insert(k);
            st.used += bytes;
        }
        room
    }

    /// Gives back the `held` bytes of the worker that checked declaration `k`.
    pub(crate) fn release(&self, k: usize, held: usize) {
        let mut st = self.lock();
        st.used = st.used.saturating_sub(held);
        st.heavy.remove(&k);
    }

    /// The heavy workers' bytes and their number.
    pub(crate) fn held(&self) -> (usize, usize) {
        let st = self.lock();
        (st.used, st.heavy.len())
    }

    pub(crate) fn budget(&self) -> usize {
        self.lock().budget
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR28, FR107: a check that had to stop for the memory has room for twice what it had reached before it's made again, once the others leave
    /// that, and gives it back also where nobody makes it. One that never had to needs none. And one that somebody waits for goes on past the budget.
    #[test]
    fn a_check_that_had_to_stop_has_room_before_it_is_made_again() {
        let gate = Gate::of(100);
        let held = || gate.0.held();
        let first = gate.claim(1, 0).expect("nothing to wait for");
        assert_eq!((first.held, held()), (0, (0, 0)));
        assert!(gate.0.grow(1, 50) && gate.0.grow(2, 20));
        assert_eq!(
            [0, 1, 15, 20, 90].map(|n| gate.needs(n)),
            [0, 4, 30, 40, 100]
        );
        assert!(gate.claim(3, 20).is_none(), "110 of 100");
        let third = gate.claim(3, 15).expect("100 of 100");
        assert_eq!((third.held, held()), (30, (100, 3)));
        assert!(gate.claim(4, 1).is_none() && gate.claim(4, 0).is_some());
        // (what's reserved is nobody's until it grows that far)
        let mut third = third;
        let in_use = || gate.0.lock().in_use;
        assert_eq!((in_use(), third.grows(20), in_use()), (0, true, 20));
        assert_eq!((third.held, held().0), (30, 100));
        assert_eq!((third.grows(35), in_use(), held().0), (false, 35, 105));
        drop(third);
        assert_eq!((held(), in_use()), ((70, 2), 0));
        let reached: [&[usize]; 3] = [&[20, 10, 10, 5], &[0; 5], &[16]];
        assert_eq!(reached.map(|reached| gate.fits(reached)), [2, 5, 0]);
        let goes_on = gate.waiting(2, || gate.0.grow(2, 40));
        assert!(goes_on, "somebody waits for it");
        assert!(!gate.0.grow(2, 10), "nobody does");
        gate.0.release(1, 50);
        gate.0.release(2, 70);
        // (where nobody holds any there's room for one, whatever it needs)
        assert_eq!(gate.fits(&[200, 1]), 1);
        assert_eq!(gate.claim(5, 200).map(|c| c.held), Some(100));
        assert_eq!(held(), (0, 0));
    }

    /// spec 014 FR28: a heavy worker past the budget puts its declaration off (its bytes stay
    /// registered until its session gives them back), and the one checking the earliest declaration
    /// never does, whichever grew first.
    #[test]
    fn past_the_budget_the_earliest_heavy_declaration_goes_on() {
        let gate = HeavyGate::new(100);
        assert!(gate.grow(20, 80));
        // The only one grows past the budget.
        assert!(gate.grow(20, 60));
        assert_eq!(gate.held(), (140, 1));
        assert!(!gate.grow(30, 50), "a later one is put off");
        assert_eq!(gate.held(), (190, 2));
        gate.release(30, 50);
        assert!(gate.grow(10, 50), "an earlier one goes on");
        assert!(!gate.grow(20, 10), "and the first to be heavy is put off");
        gate.release(20, 150);
        assert_eq!(gate.held(), (50, 1));
    }

    /// spec 014 FR28: a worker that a panic ends in a heavy check gives back what it registered: kept, no
    /// declaration that needs the room would ever be checked again.
    #[test]
    fn a_worker_lost_in_a_heavy_check_gives_its_room_back() {
        let gate = std::sync::Arc::new(HeavyGate::new(100));
        let mut claim = Claim {
            gate: gate.clone(),
            decl: 3,
            held: 0,
            in_use: 0,
        };
        let worker = slean_base::thread::spawn(move || {
            assert!(claim.gate.grow(3, 80));
            claim.held = 80;
            assert_eq!(claim.gate.held(), (80, 1));
            panic!("in the middle of a check");
        });
        assert!(worker.join().is_err());
        assert_eq!(gate.held(), (0, 0));
    }

    /// spec 014 FR28: a declaration put off with little reserves twice that and at least a share
    /// of the budget when checked again, so that room coming back lets a few of them in, not
    /// every worker at once.
    #[test]
    fn declarations_put_off_come_back_a_few_at_a_time() {
        let budget = 45_000usize << 20;
        assert_eq!(retry_reservation(150 << 20, budget), budget / RETRY_SHARE);
        assert_eq!(retry_reservation(4_000 << 20, budget), 8_000 << 20);
        assert_eq!(retry_reservation(budget, budget), budget);
        let gate = HeavyGate::new(budget);
        let mut q: BTreeMap<usize, usize> = (1..=88).map(|k| (k, 150 << 20)).collect();
        let admitted = std::iter::from_fn(|| take_put_off(&mut q, &gate, 0)).count();
        assert_eq!(admitted, RETRY_SHARE);
    }

    /// spec 014 FR28: the first declaration put off that there is room for is taken, wherever it
    /// waits: a small one behind one that needs the whole budget goes while a heavy worker holds
    /// part of it, and the big one, still first, once nothing does (positive control: it is not
    /// taken while the room is not there).
    #[test]
    fn one_put_off_with_room_is_taken_whatever_waits_before_it() {
        let budget = 2_400usize;
        let gate = HeavyGate::new(budget);
        assert!(gate.grow(0, 400));
        let mut q: BTreeMap<usize, usize> = [(1, budget), (2, 10), (3, 10)].into();
        let small = budget / RETRY_SHARE;
        assert_eq!(take_put_off(&mut q, &gate, 0), Some((2, small)));
        assert_eq!(take_put_off(&mut q, &gate, 0), Some((3, small)));
        assert_eq!(
            take_put_off(&mut q, &gate, 0),
            None,
            "no room for the big one"
        );
        gate.release(0, 400);
        gate.release(2, small);
        gate.release(3, small);
        assert_eq!(take_put_off(&mut q, &gate, 0), Some((1, budget)));
        assert!(q.is_empty());
    }

    /// spec 014 FR28: a declaration put off waits for room though the heavy workers all check later
    /// ones, which may never grow again to stop, but no longer once it is the file's first left: a
    /// check that unfolds it and never ends would keep its room for good. It is then the earliest of
    /// the heavy ones, and not put off again.
    #[test]
    fn the_first_declaration_left_waits_for_no_room() {
        let gate = HeavyGate::new(100);
        assert!(gate.grow(20, 90));
        let mut q: BTreeMap<usize, usize> = [(10, 40), (11, 40)].into();
        assert_eq!(
            take_put_off(&mut q, &gate, 5),
            None,
            "5 is checked: no room"
        );
        assert_eq!(take_put_off(&mut q, &gate, 20), Some((10, 80)));
        assert_eq!(gate.held(), (170, 2));
        assert!(gate.grow(10, 50), "it goes on past the budget");
        assert!(!gate.grow(20, 1), "and the later one gives way");
        // With the first of the file checked again, the next waits.
        assert_eq!(take_put_off(&mut q, &gate, 10), None);
        assert_eq!(q.len(), 1);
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
}
