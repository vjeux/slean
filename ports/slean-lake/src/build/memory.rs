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
//!
//! A module that needs a process of its own (one whose package has a native library, say) builds all it
//! imports there, a gigabyte or two. It is one of the runs too: it begins once there is room for what
//! the last ones of its package held ([`apart`]), is stopped where a session waits, and is ended
//! where a session leaves.

use slean_base::sync::{Arc, Mutex, OnceLock};
use slean_rt::session::Session;
use std::cmp::Reverse;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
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

/// The modules' runs.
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
    /// What the last modules in processes of their own held at most, with their packages.
    held_apart: VecDeque<(Arc<str>, u64)>,
}

#[derive(Clone)]
struct Running {
    run: AModule,
    file: Arc<str>,
}

/// Where a module runs.
#[derive(Clone)]
enum AModule {
    /// A session of this process.
    Here(Arc<Session>),
    /// A `lean` of its own.
    Apart(Arc<Apart>),
}

/// A module's `lean`.
struct Apart {
    package: Arc<str>,
    /// Its number, 0 until it started, and where it notes that it changed something outside (spec 044 FR41).
    program: OnceLock<(u32, Option<slean_rt::runs::Run>)>,
    /// What it is expected to need, what it holds, and the most it held, in bytes.
    needs: u64,
    holds: AtomicU64,
    most: AtomicU64,
    /// Whether it is stopped, and whether it was ended to start over.
    stopped: AtomicBool,
    left: AtomicBool,
    /// As a session's ([`Session::freed`]).
    freed: Arc<AtomicU64>,
}

impl Running {
    /// What it holds.
    fn holds(&self) -> u64 {
        match &self.run {
            AModule::Here(session) => session.taken(),
            AModule::Apart(lean) => lean.holds.load(Ordering::Relaxed),
        }
    }

    /// Whether it left, and hasn't ended yet.
    fn left(&self) -> bool {
        match &self.run {
            AModule::Here(session) => session.left_for() == FOR_MEMORY,
            AModule::Apart(lean) => lean.left.load(Ordering::Relaxed),
        }
    }

    /// Has it leave, if it can: 0 until all it held is freed.
    fn leave(&self) -> Option<Arc<AtomicU64>> {
        match &self.run {
            AModule::Here(session) => session.leave(FOR_MEMORY).then(|| session.freed()),
            AModule::Apart(lean) => lean.leave().then(|| lean.freed.clone()),
        }
    }

    /// The number of the session it is.
    fn session(&self) -> Option<u64> {
        match &self.run {
            AModule::Here(session) => Some(session.id()),
            AModule::Apart(_) => None,
        }
    }
}

impl Apart {
    /// Looks at what it holds: the processor time it took so far.
    fn look(&self) -> Duration {
        let used = (self.program.get()).and_then(|&(pid, _)| slean_base::mem::process_use(pid));
        let (holds, cpu) = used.unwrap_or_default();
        self.holds.store(holds, Ordering::Relaxed);
        self.most.fetch_max(holds, Ordering::Relaxed);
        cpu
    }

    /// (With [`STATE`] locked: its number is its own until it is taken out of [`State::running`].)
    fn signal(&self, signal: Signal) -> bool {
        let Some((pid, _)) = self.program.get() else {
            return false;
        };
        #[cfg(unix)]
        return nix::sys::signal::kill(
            // fits: a process's number
            nix::unistd::Pid::from_raw(*pid as i32),
            signal,
        )
        .is_ok();
        #[cfg(not(unix))]
        return (*pid, signal).1 == signal && false;
    }

    /// It stops where it is, or goes on.
    fn stop(&self, stops: bool) {
        if self.stopped.load(Ordering::Relaxed) != stops
            && self.signal(if stops { STOP } else { CONTINUE })
        {
            self.stopped.store(stops, Ordering::Relaxed);
        }
    }

    /// Ends it, if it has changed nothing outside. (It stands still, so it doesn't either while this looks.)
    fn leave(&self) -> bool {
        let Some((pid, Some(run))) = self.program.get() else {
            return false;
        };
        let ends = self.stopped.load(Ordering::Relaxed)
            && stands_still(*pid)
            && !run.had_effects()
            && self.signal(END);
        self.left.fetch_or(ends, Ordering::Relaxed) || ends
    }
}

#[cfg(unix)]
use nix::sys::signal::Signal;
#[cfg(unix)]
const STOP: Signal = Signal::SIGSTOP;
#[cfg(unix)]
const CONTINUE: Signal = Signal::SIGCONT;
#[cfg(unix)]
const END: Signal = Signal::SIGKILL;

/// (elsewhere the memory that is left isn't known, and none is sent)
#[cfg(not(unix))]
type Signal = u8;
#[cfg(not(unix))]
const STOP: Signal = 0;
#[cfg(not(unix))]
const CONTINUE: Signal = 1;
#[cfg(not(unix))]
const END: Signal = 2;

/// Whether every thread of the process `pid` is stopped (one that a signal just reached may still run).
fn stands_still(pid: u32) -> bool {
    let Ok(threads) = std::fs::read_dir(format!("/proc/{pid}/task")) else {
        return false;
    };
    let state = |t: &std::fs::DirEntry| {
        let stat = std::fs::read_to_string(t.path().join("stat")).ok()?;
        stat.rsplit_once(") ")?.1.chars().next()
    };
    threads.flatten().all(|t| state(&t) == Some('T'))
}

static STATE: Mutex<State> = Mutex::new(State {
    running: Vec::new(),
    leaving: Vec::new(),
    waiting: VecDeque::new(),
    next: 0,
    again: Vec::new(),
    held_back: 0,
    watched: false,
    held_apart: VecDeque::new(),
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
    /// What the runs that began again, and those in processes of their own, will still take.
    fn soon_taken(&mut self) -> u64 {
        let still = |(at, needs): &(Instant, u64)| still_to_take(*needs, at.elapsed());
        self.again.retain(|a| still(a) > 0);
        let apart = self.running.iter().map(|r| match &r.run {
            AModule::Here(_) => 0,
            AModule::Apart(lean) => lean.needs.saturating_sub(r.holds()),
        });
        self.again.iter().map(still).sum::<u64>() + apart.sum::<u64>()
    }

    /// A run begins.
    fn begins(&mut self, run: AModule, file: &str) {
        self.running.push(Running {
            run,
            file: file.into(),
        });
        if !std::mem::replace(&mut self.watched, true) {
            let watch = std::thread::Builder::new().name("lake-memory".into());
            // (without it the build has what the lanes leave)
            let _ = watch.spawn(watch_memory);
        }
    }

    /// What a module of `package` in a process of its own is expected to need.
    fn expected_apart(&self, package: &str) -> u64 {
        let of = |package: Option<&str>| {
            let its = |h: &&(Arc<str>, u64)| package.is_none_or(|p| &*h.0 == p);
            let last = self.held_apart.iter().rev().filter(its);
            expected_from(&last.take(8).map(|h| h.1).collect::<Vec<_>>())
        };
        let known = self.held_apart.iter().any(|h| &*h.0 == package);
        of(known.then_some(package))
    }
}

/// A module's run in this process, until dropped: from then on it can't be told to leave any more.
pub struct Run(Arc<Session>);

/// `session` begins the run of the module `file`.
pub fn running(session: &Arc<Session>, file: &str) -> Run {
    state().begins(AModule::Here(session.clone()), file);
    Run(session.clone())
}

impl Drop for Run {
    fn drop(&mut self) {
        let mut s = state();
        s.running
            .retain(|r| !matches!(&r.run, AModule::Here(s) if Arc::ptr_eq(s, &self.0)));
    }
}

/// A module's run in a process of its own, from before it starts until dropped.
pub(crate) struct RunApart(Arc<Apart>);

/// The module `file` of `package` is to run in a process of its own: waits until there is memory for it, or nothing else
/// runs.
pub(crate) fn apart(file: &str, package: &str) -> RunApart {
    slean_rt::runs::on_end_of_program(|pid| {
        // from here on its number may be another's: no signal is sent any more
        let its = |r: &Running| matches!(&r.run, AModule::Apart(lean) if lean.program.get().is_some_and(|p| p.0 as i32 == pid));
        state().running.retain(|r| !its(r));
    });
    loop {
        let left = left().map(|(left, _)| left);
        let mut s = state();
        let needs = s.expected_apart(package);
        let soon = s.soon_taken();
        if left.is_none_or(|left| left >= soon + needs + short()) || s.running.is_empty() {
            let lean = Arc::new(Apart {
                package: package.into(),
                program: OnceLock::new(),
                needs,
                holds: AtomicU64::new(0),
                most: AtomicU64::new(0),
                stopped: AtomicBool::new(false),
                left: AtomicBool::new(false),
                freed: Default::default(),
            });
            s.begins(AModule::Apart(lean.clone()), file);
            return RunApart(lean);
        }
        drop(s);
        std::thread::sleep(LOOK);
    }
}

impl RunApart {
    /// It is the process `pid`, whose effects `run` has.
    pub(crate) fn is(&self, pid: u32, run: Option<slean_rt::runs::Run>) {
        // (with the lock: it isn't stopped before that is known)
        let _s = state();
        let _ = self.0.program.set((pid, run));
    }

    /// Once it ended: whether it is to start over, once there is memory for it: it was ended for that.
    pub(crate) fn starts_over(self, times: u32) -> bool {
        let lean = self.0.clone();
        let left = lean.left.load(Ordering::Relaxed);
        drop(self);
        if left {
            wait_to_start_over(times, &lean.freed);
        }
        left
    }
}

impl Drop for RunApart {
    fn drop(&mut self) {
        let mut s = state();
        s.running
            .retain(|r| !matches!(&r.run, AModule::Apart(lean) if Arc::ptr_eq(lean, &self.0)));
        let most = self.0.most.load(Ordering::Relaxed);
        self.0.freed.store(most + 1, Ordering::Release);
        if !self.0.left.load(Ordering::Relaxed) && most > 0 {
            if s.held_apart.len() == 64 {
                s.held_apart.pop_front();
            }
            s.held_apart.push_back((self.0.package.clone(), most));
        }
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

    /// Whether the runs held back are to go on all the same; `apart` is the processor time that those in processes of
    /// their own took so far, and `others` tells the numbers of the sessions that go on.
    fn is(&mut self, apart: Duration, others: impl Fn(u64) -> bool) -> bool {
        let (now, cpu) = (Instant::now(), slean_rt::pace::cpu_time() + apart);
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
    let (mut lately, mut stuck, mut looks) = (Lately::default(), Stuck::new(), 0u64);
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
        // (reading that takes 10 us for each: not at every look while there is enough)
        looks += 1;
        let apart_too = s.held_back > 0 || soon < 2 * short || looks % 8 == 0;
        let apart = s
            .running
            .iter()
            .filter(|_| apart_too)
            .map(|r| match &r.run {
                AModule::Here(_) => Duration::ZERO,
                AModule::Apart(lean) => lean.look(),
            });
        let apart: Duration = apart.sum();
        // those that hold the most first, and those that left last: they are about to end
        let mut runs = s.running.clone();
        runs.sort_by_key(|r| (r.left(), Reverse(r.holds()), r.session()));
        let fits = if s.held_back == 0 {
            runs.len()
        } else {
            let taken: Vec<u64> = runs.iter().map(Running::holds).collect();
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
        let waits =
            !wait.is_empty() && !stuck.is(apart, |s| go_on.iter().any(|r| r.session() == Some(s)));
        let each = (go_on.iter().map(|r| (r, false))).chain(wait.iter().map(|r| (r, waits)));
        slean_rt::pace::hold_back(each.clone().filter_map(|(r, waits)| match &r.run {
            AModule::Here(session) => Some((&**session, waits)),
            AModule::Apart(_) => None,
        }));
        for (r, stops) in each {
            if let AModule::Apart(lean) = &r.run {
                lean.stop(stops);
            }
        }
        slean_rt::task::more_workers(slean_rt::pace::waiting());
        if p.one_leaves
            && let Some((r, freed)) = one_leaves(&runs)
        {
            s.leaving.push((freed, Instant::now()));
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
            // (the system ends a process of its own, which Lake says of its module)
            if let AModule::Here(session) = &r.run {
                slean_rt::runs::out_of_memory(session);
            }
        }
    }
}

/// Has the run that holds the least leave, of those that can, but never the one that holds the most, the first.
fn one_leaves(runs: &[Running]) -> Option<(&Running, Arc<AtomicU64>)> {
    let mut others = runs.iter().skip(1).rev().filter(|r| !r.left());
    others.find_map(|r| Some((r, r.leave()?)))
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
