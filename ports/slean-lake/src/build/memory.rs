//! spec 044 FR52: how many of a build's modules run at once, by the memory there is.
//!
//! A module's run is a session of Lake's process, beside as many others as there are processors. What it
//! needs is known once it ends, so what the last ones held says what the next may need ([`expected`]). What really
//! decides is the memory that is left. Another run begins only while there is enough of it (the
//! lanes, spec 031 FR104). When it gets [short](short) all the same, the runs that hold the least take no more
//! ([`slean_rt::pace`]), until those that hold more have ended and what they still need fits ([`fitting`]).
//! And when even that leaves too little, the run that holds the least leaves
//! ([`slean_rt::session::Session::leave`]: it has changed nothing outside, and counts for nothing), and
//! starts over once there is room. The run that holds the most always goes on, so that the build does: it
//! is the nearest to its end, and gives the most back.

use slean_base::sync::{Arc, Mutex};
use slean_rt::session::Session;
use std::cmp::Reverse;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

const GIB: u64 = 1 << 30;

/// What a module is taken to need while none has ended.
const UNKNOWN: u64 = 4 * GIB;

/// What a run that starts over later left for ([`Session::left_for`]).
pub const FOR_MEMORY: &str = "memory";

/// What the next module is expected to need: half as much again as the last ones held.
pub fn expected() -> u64 {
    expected_from(&slean_rt::session::last_sizes())
}

fn expected_from(last: &[u64]) -> u64 {
    mean(last).map_or(UNKNOWN, |n| (n + n / 2).max(GIB / 8))
}

fn mean(of: &[u64]) -> Option<u64> {
    (!of.is_empty()).then(|| of.iter().sum::<u64>() / of.len() as u64)
}

/// What a run that has `taken` so much is expected to take still: up to what those of the `last` ones held that
/// held more, or half as much again when none did.
fn still_needs(taken: u64, last: &[u64]) -> u64 {
    let more: Vec<u64> = last.iter().copied().filter(|&n| n > taken).collect();
    mean(&more).map_or(taken / 2, |n| n - taken)
}

/// How many of the runs that have `taken` so much, the first ones, can go on together until they end, when `room` is
/// left for them: one can whatever is left.
fn fitting(taken: &[u64], last: &[u64], room: u64) -> usize {
    let mut needs = 0;
    let more = taken.iter().take_while(|&&t| {
        needs += still_needs(t, last);
        needs <= room
    });
    more.count().max(taken.len().min(1))
}

/// `SLEAN_TUNE=lake-memory-mib`: the build is to do with this much, in bytes.
fn limit() -> Option<u64> {
    slean_base::tune::<u64>("lake-memory-mib").map(|mib| mib << 20)
}

/// The memory there is for the build: the machine's, or its cgroup's limit, or [`limit`], the least of them.
fn total() -> Option<u64> {
    slean_base::mem::total().into_iter().chain(limit()).min()
}

/// The memory left for the build now, and what is left with what may still be swapped out.
fn left() -> Option<(u64, u64)> {
    let limited = limit().map(|l| l.saturating_sub(super::build_anon_mib() << 20));
    let machine = slean_base::mem::available();
    let with_swap = machine.map(|left| left.saturating_add(slean_base::mem::swap_free()));
    let least = |left: Option<u64>| left.into_iter().chain(limited).min();
    least(machine).zip(least(with_swap))
}

/// The memory left below which it is short: enough for the first run to end while the others take no more, and
/// for the files the build reads, whose pages the system keeps in what is left.
pub fn short() -> u64 {
    short_of(total())
}

fn short_of(total: Option<u64>) -> u64 {
    total.map_or(GIB, |t| (t / 8).clamp(GIB, 4 * GIB))
}

/// The memory left for a module that may begin now: none while a run that left waits for room, and not
/// what those that began again are about to take.
pub fn left_for_another() -> Option<u64> {
    let mut s = state();
    if !s.waiting.is_empty() {
        return Some(0);
    }
    let soon = s.soon_taken();
    drop(s);
    Some(left()?.0.saturating_sub(soon))
}

/// The modules' runs in this process.
struct State {
    running: Vec<Running>,
    /// Of the runs that left: 0 until all one held is freed ([`Session::freed`]), and when it left.
    leaving: Vec<(Arc<AtomicU64>, Instant)>,
    /// The runs that left and wait for room, by number, the first to wait first.
    waiting: VecDeque<u64>,
    next: u64,
    /// When runs began again, and what they are expected to need.
    again: Vec<(Instant, u64)>,
    /// How many of the runs, those that hold the least, take no more memory for now.
    held_back: usize,
    watched: bool,
}

#[derive(Clone)]
struct Running {
    session: Arc<Session>,
    file: Arc<str>,
}

static STATE: Mutex<State> = Mutex::new(State {
    running: Vec::new(),
    leaving: Vec::new(),
    waiting: VecDeque::new(),
    next: 0,
    again: Vec::new(),
    held_back: 0,
    watched: false,
});

fn state() -> std::sync::MutexGuard<'static, State> {
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

/// What is still to be taken `since` a run began that needs `needs`: less and less of it, for as long as a
/// lane counts what its module is expected to need.
fn still_to_take(needs: u64, since: Duration) -> u64 {
    const GROWS: Duration = super::machine_lanes::RAMP;
    let left = GROWS.saturating_sub(since).as_secs_f64() / GROWS.as_secs_f64();
    // fits: at most `needs`
    (needs as f64 * left) as u64
}

impl State {
    /// What the runs that began again will still take.
    fn soon_taken(&mut self) -> u64 {
        let still = |(at, needs): &(Instant, u64)| still_to_take(*needs, at.elapsed());
        self.again.retain(|a| still(a) > 0);
        self.again.iter().map(still).sum()
    }
}

/// A module's run in this process, until dropped: from then on it can't be told to leave any more.
pub struct Run(Arc<Session>);

/// `session` begins the run of the module `file`.
pub fn running(session: &Arc<Session>, file: &str) -> Run {
    let mut s = state();
    s.running.push(Running {
        session: session.clone(),
        file: file.into(),
    });
    if !std::mem::replace(&mut s.watched, true) {
        let watch = std::thread::Builder::new().name("lake-memory".into());
        // (without it the build has what the lanes leave)
        let _ = watch.spawn(watch_memory);
    }
    Run(session.clone())
}

impl Drop for Run {
    fn drop(&mut self) {
        let mut s = state();
        s.running.retain(|r| !Arc::ptr_eq(&r.session, &self.0));
    }
}

/// How often the memory left is looked at.
const LOOK: Duration = Duration::from_millis(25);
/// How long after a run left the next one may, when what the first held isn't back yet.
const NEXT: Duration = Duration::from_secs(1);
/// How long what a run held may take to come back before it is no longer waited for.
const COMES_BACK: Duration = Duration::from_secs(20);

/// What to do about the memory that is left.
#[derive(Debug, PartialEq, Eq)]
struct Plan {
    /// How many of the runs, those that hold the least, take no more for now.
    held_back: usize,
    /// Whether one of them leaves.
    one_leaves: bool,
}

/// What to do when `left` of the memory is left, and `soon` in a moment, `short` is little, of `runs` runs `held_back`
/// take no more already and `fits` have the room they need; `coming` tells for how long what a run held that
/// left has been awaited, if it is.
fn plan(
    (left, soon): (u64, u64),
    short: u64,
    (runs, held_back, fits): (usize, usize, usize),
    coming: Option<Duration>,
) -> Plan {
    let others = runs.saturating_sub(1);
    let held_back = if soon < short / 2 {
        others
    } else if soon < short {
        // (a quarter of them at a time: all within a tenth of a second)
        held_back + runs.div_ceil(4)
    } else {
        held_back.min(runs.saturating_sub(fits))
    };
    Plan {
        held_back: held_back.min(others),
        one_leaves: others > 0
            && match coming {
                None => left < short / 4,
                Some(since) => left < short / 8 && since > NEXT,
            },
    }
}

/// The memory left at the last looks, over [`Lately::MOMENT`].
#[derive(Default)]
struct Lately(VecDeque<(Instant, u64)>);

impl Lately {
    const MOMENT: Duration = Duration::from_millis(200);

    /// What will be left in a moment, now that `left` is, if it goes on falling as it did.
    fn soon(&mut self, left: u64, now: Instant) -> u64 {
        let old = |&(at, _): &(Instant, u64)| now - at > Self::MOMENT;
        while self.0.front().is_some_and(old) {
            self.0.pop_front();
        }
        let before = self.0.front().map_or(left, |&(_, before)| before);
        self.0.push_back((now, left));
        left.saturating_sub(before.saturating_sub(left))
    }
}

/// Whether the runs held back are to go on for a moment: one that isn't may wait for what they have.
struct Stuck {
    waits: Vec<u64>,
    cpu: Duration,
    at: Instant,
    /// Since when the process has done nothing.
    quiet: Instant,
    /// Until when they go on.
    until: Instant,
}

impl Stuck {
    /// How long the process does nothing until they go on (one that computes and sleeps by turns isn't quiet),
    const QUIET: Duration = Duration::from_secs(1);
    /// and for how long they do then.
    const MOMENT: Duration = Duration::from_millis(100);

    fn new() -> Stuck {
        let now = Instant::now();
        Stuck {
            waits: Vec::new(),
            cpu: Duration::ZERO,
            at: now,
            quiet: now,
            until: now,
        }
    }

    /// Whether the runs held back are to go on all the same; `others` tells the numbers of the sessions that do.
    fn is(&mut self, others: impl Fn(u64) -> bool) -> bool {
        let (now, cpu) = (Instant::now(), slean_rt::pace::cpu_time());
        let (before, was) = (
            std::mem::replace(&mut self.at, now),
            std::mem::replace(&mut self.cpu, cpu),
        );
        // (not asked for a while: nothing is known of it)
        if 4 * cpu.saturating_sub(was) >= now - before || now - before > 5 * LOOK {
            self.quiet = now;
        }
        if now < self.until {
            return true;
        }
        if slean_base::sync::lasting(&mut self.waits, others) {
            return true;
        }
        if now - self.quiet < Self::QUIET {
            return false;
        }
        (self.quiet, self.until) = (now, now + Self::MOMENT);
        true
    }
}

/// Has runs wait or leave when little memory is left, for as long as the process lives.
fn watch_memory() {
    let (mut lately, mut stuck) = (Lately::default(), Stuck::new());
    loop {
        std::thread::sleep(LOOK);
        let Some((left, with_swap)) = left() else {
            return;
        };
        let soon = lately.soon(left, Instant::now());
        let mut s = state();
        s.leaving
            .retain(|(freed, at)| freed.load(Ordering::Acquire) == 0 && at.elapsed() < COMES_BACK);
        let coming = s.leaving.iter().map(|(_, at)| at.elapsed()).min();
        let short = short();
        // those that hold the most first, and those that left last: they are about to end
        let mut runs = s.running.clone();
        runs.sort_by_key(|r| {
            let left = r.session.left_for() == FOR_MEMORY;
            (left, Reverse(r.session.taken()), r.session.id())
        });
        let fits = if s.held_back == 0 {
            runs.len()
        } else {
            let taken: Vec<u64> = runs.iter().map(|r| r.session.taken()).collect();
            let last = slean_rt::session::last_sizes();
            fitting(&taken, &last, left.saturating_sub(short))
        };
        let p = plan((left, soon), short, (runs.len(), s.held_back, fits), coming);
        if (p.held_back == 0) != (s.held_back == 0) {
            slean_base::logln!(
                "lake-worker",
                "{} MiB of memory left: {}",
                left >> 20,
                if p.held_back == 0 {
                    "every module goes on"
                } else {
                    "not every module goes on"
                }
            );
        }
        s.held_back = p.held_back;
        let (go_on, wait) = runs.split_at(runs.len() - p.held_back);
        let waits = !wait.is_empty() && !stuck.is(|s| go_on.iter().any(|r| r.session.id() == s));
        slean_rt::pace::hold_back(
            (go_on.iter().map(|r| (&*r.session, false)))
                .chain(wait.iter().map(|r| (&*r.session, waits))),
        );
        slean_rt::task::more_workers(slean_rt::pace::waiting());
        if p.one_leaves
            && let Some(r) = one_leaves(&runs)
        {
            s.leaving.push((r.session.freed(), Instant::now()));
            slean_base::logln!(
                "lake-worker",
                "{} MiB of memory left: {} leaves, to start over later",
                left >> 20,
                r.file
            );
        }
        // one run needs more than there is, and nothing else can make room
        if let [alone] = &s.running[..]
            && s.leaving.is_empty()
            && with_swap < GIB / 8
        {
            let r = alone.clone();
            drop(s);
            slean_rt::runs::out_of_memory(&r.session);
        }
    }
}

/// Has the run that holds the least leave, of those that can, but never the one that holds the most, the first.
fn one_leaves(runs: &[Running]) -> Option<&Running> {
    let mut others = runs.iter().skip(1).rev();
    others.find(|r| r.session.left_for() != FOR_MEMORY && r.session.leave(FOR_MEMORY))
}

/// Waits until a run that left may start over: all it held is back, and there is room for half as much again (at
/// least for what a module is expected to need), twice as much each of the `times` it left; or nothing else
/// runs. The first to wait is the first to start.
pub fn wait_to_start_over(times: u32, freed: &AtomicU64) {
    let since = Instant::now();
    let me = {
        let mut s = state();
        s.next += 1;
        let me = s.next;
        s.waiting.push_back(me);
        me
    };
    loop {
        std::thread::sleep(LOOK);
        let held = freed.load(Ordering::Acquire);
        if held == 0 && since.elapsed() < COMES_BACK {
            continue;
        }
        let needs = (held + held / 2).max(expected()) << times.min(8).saturating_sub(1);
        let left = left().map(|(left, _)| left);
        let mut s = state();
        if s.waiting.front() != Some(&me) {
            continue;
        }
        let soon = s.soon_taken();
        if left.is_none_or(|left| left >= soon + needs + short()) || s.running.is_empty() {
            s.waiting.pop_front();
            s.again.push((Instant::now(), needs));
            slean_base::logln!(
                "lake-worker",
                "{} MiB of memory left: one that left starts over",
                left.unwrap_or(0) >> 20
            );
            return;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 044 FR52: a module is taken to need 4 GiB until one has ended, then half as much again as
    /// the last ones held, and a run as much as those of them that held more than it has now; an
    /// eighth of the memory is little, 1 to 4 GiB.
    #[test]
    fn what_modules_held_says_what_the_next_may_need() {
        assert_eq!(expected_from(&[]), 4 * GIB);
        assert_eq!(expected_from(&[GIB, 3 * GIB]), 3 * GIB);
        assert_eq!(expected_from(&[1000]), GIB / 8);
        assert_eq!(short_of(Some(16 * GIB)), 2 * GIB);
        assert_eq!(short_of(Some(4 * GIB)), GIB);
        assert_eq!(short_of(Some(256 * GIB)), 4 * GIB);
        let ramp = super::super::machine_lanes::RAMP;
        assert_eq!(still_to_take(GIB, Duration::ZERO), GIB);
        assert_eq!(still_to_take(GIB, ramp / 2), GIB / 2);
        assert_eq!(still_to_take(GIB, 2 * ramp), 0);
        let last = [1, 3 * GIB, 5 * GIB];
        assert_eq!(still_needs(2 * GIB, &last), 2 * GIB);
        assert_eq!(still_needs(4 * GIB, &last), GIB);
        assert_eq!(still_needs(6 * GIB, &last), 3 * GIB);
        // of four that have 2 GiB and need 2 more each, as many go on as there is room for, or the first
        let four = [2 * GIB; 4];
        let go_on = |room| fitting(&four, &last, room);
        assert_eq!(
            [0, 2, 3, 4, 7, 8].map(|n| go_on(n * GIB)),
            [1, 1, 1, 2, 3, 4]
        );
        assert_eq!(fitting(&[], &last, 0), 0);
    }

    /// spec 044 FR52: when little memory is left, or will be in a moment, the runs that hold the least take no
    /// more, within a tenth of a second all but one; one leaves only when that wasn't enough, and the next only
    /// once what the one before held is back, or nearly nothing is left.
    #[test]
    fn little_memory_holds_runs_back_and_has_them_leave_one_by_one() {
        let short = 2 * GIB;
        let go = |left, runs, held, coming| {
            let p = plan((left, left), short, (runs, held, 3), coming);
            (p.held_back, p.one_leaves)
        };
        assert_eq!(go(3 * GIB, 16, 0, None), (0, false));
        assert_eq!(go(2 * GIB - 1, 16, 0, None), (4, false));
        let mut held = 0;
        for _ in 0..4 {
            held = go(3 * GIB / 2, 16, held, None).0;
        }
        assert_eq!(held, 15);
        // it falls by 5 GiB a second: little is left in a fifth of one
        let mut lately = Lately::default();
        let start = Instant::now();
        let soon = [0, 100, 200]
            .map(|ms| lately.soon(4 * GIB - ms * GIB / 200, start + Duration::from_millis(ms)));
        assert_eq!(soon, [4 * GIB, 3 * GIB, 2 * GIB]);
        let falling = |soon| plan((3 * GIB, soon), short, (16, 0, 16), None).held_back;
        assert_eq!([soon[2], soon[2] - 1, GIB - 1].map(falling), [0, 4, 15]);
        let (soon, late) = (Duration::from_millis(100), Duration::from_secs(2));
        assert_eq!(go(GIB / 2 - 1, 16, 15, None), (15, true));
        assert_eq!(go(GIB / 2 - 1, 16, 15, Some(late)), (15, false));
        assert_eq!(go(GIB / 5, 16, 15, Some(soon)), (15, false));
        assert_eq!(go(GIB / 5, 16, 15, Some(late)), (15, true));
        // enough again: as many go on as can until they end, and those that went on already
        assert_eq!(go(2 * GIB, 16, 15, None), (13, false));
        assert_eq!(go(2 * GIB, 16, 10, None), (10, false));
        // one always goes on
        assert_eq!(go(0, 1, 0, None), (0, false));
        assert_eq!(go(0, 0, 3, None), (0, false));
    }
}
