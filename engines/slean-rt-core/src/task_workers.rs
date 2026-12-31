//! The task manager's standard workers: the threads that run what the queues of all sessions have let begin ([`Queue`]), and how many of these tasks
//! compute at once. All of it goes by one lock, which a worker needs only where it has no next task of its own queue, or where others wait
//! ([`Pool::may_go_on`]). What its own task has let begin for others may lie in its pocket ([`Pocket`]), without that lock.
//! proofs/TaskWakeups.lean: nothing that may run is left lying.

use crate::task_queue::{Apart, Claim, Queue, SC, lock};
use slean_base::hash::table::FxHashMap;
use slean_base::slots::Slots;
use slean_base::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::atomic::{
    AtomicBool, AtomicI64, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering, fence,
};
use std::time::{Duration, Instant};

/// A thread for tasks: a standard worker.
pub(crate) struct Worker {
    me: usize,
    thread: OnceLock<std::thread::Thread>,
    /// [`COMES`] or [`IS_TOLD`]: it sleeps no more.
    woken: AtomicU8,
    /// What it was told to do before it sleeps ([`Pool::tells`]).
    told: AtomicU8,
    /// It has lost its seat to the clock (spec 010 FR77).
    is_long: AtomicBool,
    /// When its task began, in nanoseconds since the pool was made.
    since: AtomicU64,
    /// When it looks again though nobody has told it anything.
    until: Mutex<Option<Instant>>,
    /// Where it sleeps among the others ([`All::sleepers`]).
    rank: AtomicI64,
    /// Which one is its pocket, and 1 more. (0: none, as it has no task that computes.)
    has: AtomicU32,
    asks: Apart<Asks>,
}

/// What a worker asks whose task has ended, and the answer, which it may get from another one that asks just then ([`Pool::asks`]).
#[derive(Default)]
struct Asks {
    /// [`ASKED`], [`SLEEPS`] or [`ANSWERED`].
    state: AtomicU8,
    /// Who has asked before it and hasn't been answered either: its number and 1 more. (0: nobody.)
    before: AtomicUsize,
    says: Mutex<Option<Says>>,
}
const ASKED: u8 = 1;
/// It sleeps until it's woken.
const SLEEPS: u8 = 2;
const ANSWERED: u8 = 3;
enum Says {
    /// Its task of this queue has ended, and that's claimed for the next one.
    HasEnded(Arc<Queue>, Option<Since>),
    /// What it runs next, if there's something for it; what it has to do for others first; and that queue, which it lets go of without a lock.
    Gets(Option<(Arc<Queue>, Claim)>, Act, Arc<Queue>),
}

/// spec 010 FR96: one claim that the worker's task has let begin for others, and that no thread has yet. The worker goes on with it when its task ends,
/// unless somebody with nothing to do has taken it by then. It's full only while such a one is on its way ([`All::coming`]), or while its worker is about
/// to ask for one ([`Pool::wakes_if_owed`]).
///
/// A worker has one from its task's begin to its end, but not while that waits. So there are never more than tasks that compute at once, however many threads there are, and
/// whoever looks into all of them ([`Pool::pockets`]) goes through no more than that.
#[derive(Default)]
struct Pocket {
    /// How often it was filled and emptied: odd while it's full. So the same number twice is the same claim.
    turn: AtomicU64,
    its: Mutex<Option<(Arc<Queue>, Since)>>,
}
/// A claim, and when it was put into the list or into a pocket, or its worker got it: in a session they come in that order (spec 010 FR83).
pub(crate) type Since = (Instant, Claim);

impl Pocket {
    /// Its worker puts the claim there, unless there's one.
    fn puts(&self, queue: &Arc<Queue>, claim: Claim, now: Instant) -> Result<(), Claim> {
        let mut its = lock(&self.its);
        if its.is_some() {
            return Err(claim);
        }
        *its = Some((queue.clone(), (now, claim)));
        self.turn.fetch_add(1, SC);
        Ok(())
    }
    fn takes(&self) -> Option<(Arc<Queue>, Since)> {
        if !self.is_full() {
            return None;
        }
        let mut its = lock(&self.its);
        let is = its.take();
        if is.is_some() {
            self.turn.fetch_add(1, SC);
        }
        is
    }
    fn is_full(&self) -> bool {
        self.turn.load(SC) % 2 == 1
    }
}

thread_local! {
    /// The calling thread has put claims somewhere, and hasn't asked yet who comes for them ([`Pool::wakes_if_owed`]).
    static OWES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The calling thread, if it's a worker.
    static ME: RefCell<Option<Arc<Worker>>> = const { RefCell::new(None) };
}
/// [`Pool::tells`]: it gives its memory back now, for `collect_all` (spec 010 FR16), before it runs anything else.
pub(crate) const SWEEPS: u8 = 4;
/// Woken for what has begun, and counted in [`All::coming`].
const COMES: u8 = 1;
const IS_TOLD: u8 = 2;

/// Whether a running task counts among the seats.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Seat {
    Taken,
    /// It waits for another task (`Task.get`), and Lean's runtime has one more worker for that time.
    Gets,
    /// Code of slean's own waits in it (spec 010 FR47): one more worker for that time, too.
    Lends,
    /// It waits for something else, in a `lean` (spec 010 FR77).
    Waits,
    /// spec 010 FR77: it held back the others for too long.
    Long,
    /// spec 044 FR39: its session has ended.
    Over,
}
impl Seat {
    fn computes(self) -> bool {
        matches!(self, Seat::Taken | Seat::Long)
    }
}

/// What the tasks of one queue do: those claimed that have no thread yet, and how many compute.
struct Row {
    queue: Arc<Queue>,
    claims: VecDeque<Since>,
    /// When it last had its turn.
    round: u64,
    compute: usize,
    /// Those of them that have a seat.
    taken: usize,
    /// Since when a module has no task that computes and none that's claimed, and it had one before ([`KEPT_FOR`]).
    idle_since: Option<Instant>,
    /// Its place in [`All::order`].
    at: Option<At>,
}
impl Row {
    /// The claim is among the others from now on, in its place: it may have lain in a pocket for a while.
    fn puts(&mut self, its: Since) {
        let at = self.claims.partition_point(|c| c.0 <= its.0);
        self.claims.insert(at, its);
    }
}

/// spec 010 FR83: whose turn it is. First those of sessions that have ended, which take nobody's seat (spec 044 FR39: `false`), then who has the
/// fewest that compute, then who had its last turn the longest ago; and the queue.
type At = (bool, usize, u64, u64);

struct Run {
    queue: Arc<Queue>,
    seat: Seat,
    who: Arc<Worker>,
}

/// What the pool's one lock guards.
#[derive(Default)]
struct All {
    /// By their queues' numbers: those with claims, with tasks that compute, or for which a seat is kept ([`All::changes`]).
    rows: FxHashMap<u64, Row>,
    /// Those with claims.
    order: BTreeSet<At>,
    /// Those with [`Row::idle_since`].
    idle: BTreeSet<(Instant, u64)>,
    round: u64,
    /// A `lean` has had tasks here, a module's or the process's.
    has_leans: bool,
    /// The claims of all rows.
    owed: usize,
    taken: usize,
    long: usize,
    lent: usize,
    /// Threads on their way to the lock: woken or new ones, or one that looks on. While there's one, nobody else is woken.
    coming: usize,
    /// Since when nothing that's owed was taken.
    held_since: Option<Instant>,
    /// How many of the pockets may be full: those that somebody has are among so many first ones ([`Pool::pockets`]).
    pockets: u32,
    /// Those of them that nobody has.
    unused: BTreeSet<u32>,
    workers: Vec<Option<Arc<Worker>>>,
    /// The numbers of those that have left.
    free: Vec<usize>,
    /// What each of them runs.
    runs: Vec<Option<Run>>,
    /// spec 010 FR37: those that sleep, by rank, which is each one's own: the last one had a task most recently.
    sleepers: BTreeMap<i64, Arc<Worker>>,
    /// The ranks of the warmest and of the coldest that ever slept.
    ranks: (i64, i64),
    /// The one that looks by the clock, by its rank, and when.
    watcher: Option<(i64, Instant)>,
    alive: usize,
    is_over: bool,
    /// Queues that the caller lets go of without the lock: the last owner of one frees tasks.
    past: Vec<Arc<Queue>>,
}

/// spec 010 FR83: how long a seat is kept for a module none of whose tasks computes any more.
const KEPT_FOR: Duration = Duration::from_millis(100);
/// spec 010 FR77: how long what's owed is held back until one more runs than there are seats, at first and at most.
const HELD_BACK: Duration = Duration::from_secs(1);
const HELD_BACK_AT_MOST: Duration = Duration::from_secs(60);
/// spec 010 FR96: how long one that has just run a task looks on before it sleeps, one at a time: waking a thread takes longer.
const LOOKS_ON: Duration = Duration::from_micros(20);

impl All {
    /// The one place where a row changes: `f` does it, and then the row stands where it belongs, or is gone if there's nothing in it any more.
    fn changes<R>(&mut self, queue: &Arc<Queue>, f: impl FnOnce(&mut Row) -> R) -> R {
        let id = queue.id;
        let row = self.rows.entry(id).or_insert_with(|| {
            self.round += 1;
            Row {
                queue: queue.clone(),
                claims: VecDeque::new(),
                round: self.round,
                compute: 0,
                taken: 0,
                idle_since: None,
                at: None,
            }
        });
        let (computed, was_idle) = (row.compute > 0, row.idle_since);
        let r = f(row);
        let is_empty = row.compute == 0 && row.claims.is_empty();
        if !is_empty || row.queue.is_left() {
            row.idle_since = None;
        } else if computed && row.queue.is_a_leans.load(Ordering::Relaxed) {
            row.idle_since = Some(Instant::now());
        }
        if row.idle_since != was_idle {
            was_idle.map(|since| self.idle.remove(&(since, id)));
            row.idle_since.map(|since| self.idle.insert((since, id)));
        }
        let at =
            (!row.claims.is_empty()).then(|| (!row.queue.is_left(), row.compute, row.round, id));
        if row.at != at {
            row.at.map(|at| self.order.remove(&at));
            at.map(|at| self.order.insert(at));
            row.at = at;
        }
        if is_empty && row.idle_since.is_none() {
            let row = self.rows.remove(&id);
            self.past.extend(row.map(|r| r.queue));
        }
        r
    }

    /// The task of a worker sits so from now on (none: it has none), and `also` is done to its queue's row in the same change.
    fn count<R>(
        &mut self,
        queue: &Arc<Queue>,
        from: Option<Seat>,
        to: Option<Seat>,
        also: impl FnOnce(&mut Row) -> R,
    ) -> R {
        let change =
            |n: &mut usize, had: bool, has: bool| *n = *n + usize::from(has) - usize::from(had);
        let is = |s: Option<Seat>, what: Seat| s == Some(what);
        change(&mut self.taken, is(from, Seat::Taken), is(to, Seat::Taken));
        change(&mut self.long, is(from, Seat::Long), is(to, Seat::Long));
        change(&mut self.lent, is(from, Seat::Lends), is(to, Seat::Lends));
        // (it has one more worker for those two)
        let is_one = |s: Option<Seat>| s.is_some_and(|s| !matches!(s, Seat::Gets | Seat::Lends));
        let more = i64::from(is_one(to)) - i64::from(is_one(from));
        queue.sit.fetch_add(more, SC);
        let computes = |s: Option<Seat>| s.is_some_and(Seat::computes);
        self.has_leans |= queue.is_a_leans.load(Ordering::Relaxed);
        self.changes(queue, |row| {
            // (one that computes has its row)
            change(&mut row.taken, is(from, Seat::Taken), is(to, Seat::Taken));
            change(&mut row.compute, computes(from), computes(to));
            also(row)
        })
    }

    /// The task of the worker `w` sits so from now on. How it did before; none if it runs none.
    fn sits(&mut self, w: usize, to: Seat) -> Option<Seat> {
        let r = self.runs.get_mut(w)?.as_mut()?;
        let (queue, from) = (r.queue.clone(), core::mem::replace(&mut r.seat, to));
        r.who.is_long.store(to == Seat::Long, SC);
        self.count(&queue, Some(from), Some(to), |_| ());
        Some(from)
    }

    /// The first claim of the queue `id` is the worker's.
    fn takes(&mut self, me: &Arc<Worker>, id: u64, now: Instant) -> (Arc<Queue>, Claim) {
        self.held_since = Some(now);
        self.owed -= 1;
        self.round += 1;
        let round = self.round;
        let queue = self.rows[&id].queue.clone();
        let seat = match queue.is_left() {
            true => Seat::Over,
            false => Seat::Taken,
        };
        self.has_a_pocket(me);
        let claim = self.count(&queue, None, Some(seat), |row| {
            row.round = round;
            row.claims.pop_front().expect("it's there").1
        });
        self.runs[me.me] = Some(Run {
            queue: queue.clone(),
            seat,
            who: me.clone(),
        });
        (queue, claim)
    }

    /// The task of the worker `w` has ended, and that's claimed for the next one of its queue.
    fn ends(&mut self, w: usize, claim: Option<Since>) {
        let r = self.runs[w].take().expect("it ran one");
        r.who.is_long.store(false, SC);
        self.is_owed(usize::from(claim.is_some()));
        self.count(&r.queue, Some(r.seat), None, |row| {
            claim.into_iter().for_each(|its| row.puts(its))
        });
        self.past.push(r.queue);
    }

    fn is_owed(&mut self, n: usize) {
        if self.owed == 0 && n > 0 {
            self.held_since = Some(Instant::now());
        }
        self.owed += n;
    }

    /// Whether there's a seat for one more of the queue `id`; if not, how long until there is one though nothing changes (spec 010 FR83: a module
    /// one of whose tasks computes leaves a seat for each other one whose last task has just ended, as that one may be about to queue the next).
    fn has_seat(&self, id: u64, seats: usize, now: Instant) -> Result<(), Option<Duration>> {
        let r = &self.rows[&id];
        if self.taken >= seats {
            // Where nobody else computes, its queue has let it begin, for which that has a limit of its own, which isn't above this one. So either
            // some have come back from a wait: that may be more than there are seats, as in Lean's runtime, and they don't take the place of one
            // that has begun. Or a thread has ended its task, for all that can be asked, and comes here for the next one: nobody else is needed.
            let its_own = r.taken == self.taken && r.queue.most.load(Ordering::Relaxed) <= seats;
            if !its_own {
                return Err(None);
            }
            // (As many come at least: of those that have ended their task one may go on with what lies in its pocket, and each such one is among those that run.)
            let mine = r.queue.sit.load(SC) + r.claims.len() as i64;
            let come = (mine - r.queue.running()).max(0);
            return match r.claims.len() as i64 > come {
                true => Ok(()),
                false => Err(None),
            };
        }
        match self.idle.first() {
            Some((since, _)) if r.compute > 0 && self.taken + self.idle.len() >= seats => {
                let since = now.saturating_duration_since(*since);
                Err(Some(KEPT_FOR.saturating_sub(since)))
            }
            _ => Ok(()),
        }
    }

    /// The queue whose first claim gets a thread now ([`At`]). If none may, how long until the clock allows one (none: until something changes).
    fn next(&mut self, seats: usize, now: Instant) -> Result<u64, Option<Duration>> {
        while let Some(&(since, id)) = self.idle.first()
            && now.saturating_duration_since(since) >= KEPT_FOR
        {
            let queue = self.rows[&id].queue.clone();
            self.changes(&queue, |r| r.idle_since = None);
        }
        let &(has_a_session, _, _, next) = self.order.first().ok_or(None)?;
        if self.is_over || !has_a_session {
            return Ok(next);
        }
        let kept_for = match self.has_seat(next, seats, now) {
            Ok(()) => return Ok(next),
            Err(kept_for) => kept_for,
        };
        // spec 010 FR77: a module's task may never end, and what has begun has to run all the same. When none was taken for some time, the
        // module's task that has run the longest has no seat any more, or, where Lake's own hold them all, a module's runs beside those.
        if !self.has_leans {
            return Err(kept_for);
        }
        let times = 2u32.saturating_pow(self.long as u32);
        let after = HELD_BACK.saturating_mul(times).min(HELD_BACK_AT_MOST);
        let held = self
            .held_since
            .map_or(Duration::ZERO, |s| now.saturating_duration_since(s));
        if let Some(left) = after.checked_sub(held).filter(|l| !l.is_zero()) {
            return Err(Some(kept_for.map_or(left, |k| k.min(left))));
        }
        let is_a_leans = |q: &Queue| q.is_a_leans.load(Ordering::Relaxed);
        let is_seated = |r: &&Run| r.seat == Seat::Taken && is_a_leans(&r.queue);
        let longest = self.runs.iter().flatten().filter(is_seated);
        let longest = longest.min_by_key(|r| r.who.since.load(Ordering::Relaxed));
        let Some(longest) = longest.map(|r| r.who.me) else {
            let of_a_lean = |at: &&At| is_a_leans(&self.rows[&at.3].queue);
            return self
                .order
                .iter()
                .find(of_a_lean)
                .map(|at| at.3)
                .ok_or(kept_for);
        };
        if self.taken >= seats {
            self.sits(longest, Seat::Long);
        }
        Ok(next)
    }

    /// The worker sleeps no more. Whether it did.
    fn gets_up(&mut self, w: &Worker) -> bool {
        let rank = w.rank.load(Ordering::Relaxed);
        self.watcher.take_if(|x| x.0 == rank);
        let it = self.sleepers.remove(&rank);
        it.map(|w| *lock(&w.until) = None).is_some()
    }

    /// The worker has a pocket from now on, the first that nobody has: so whoever looks into all goes no further than the most that somebody had at once lately.
    fn has_a_pocket(&mut self, w: &Worker) {
        if w.has.load(Ordering::Relaxed) == 0 {
            let number = self.unused.pop_first().unwrap_or(self.pockets);
            self.pockets = self.pockets.max(number + 1);
            w.has.store(number + 1, Ordering::Relaxed);
        }
    }

    /// It has none any more. (There's nothing in it.)
    fn has_no_pocket(&mut self, w: &Worker) {
        if let Some(number) = w.has.swap(0, Ordering::Relaxed).checked_sub(1) {
            self.unused.insert(number);
            while self.unused.last().is_some_and(|n| n + 1 == self.pockets) {
                self.unused.pop_last();
                self.pockets -= 1;
            }
        }
    }

    /// These are claimed for whoever comes.
    fn claims(&mut self, queue: &Arc<Queue>, claims: Vec<Claim>) {
        self.has_leans |= queue.is_a_leans.load(Ordering::Relaxed);
        self.is_owed(claims.len());
        let now = Instant::now();
        let claims = claims.into_iter().map(|claim| (now, claim));
        self.changes(queue, |row| row.claims.extend(claims));
    }

    /// This one was in a pocket, and is for whoever comes from now on: those that were put here after it stand behind it.
    fn claims_one(&mut self, queue: &Arc<Queue>, its: Since) {
        self.has_leans |= queue.is_a_leans.load(Ordering::Relaxed);
        self.is_owed(1);
        self.changes(queue, |row| row.puts(its));
    }
}

/// The threads that run what all queues have claimed. A hold of its lock ends with [`Pool::looks`]: what's owed, may run and has nobody who comes
/// for it gets a thread. So nothing is left lying. Whoever holds the lock takes no other one, and runs and frees nothing.
pub(crate) struct Pool {
    /// How many tasks compute at once.
    seats: usize,
    all: Mutex<All>,
    /// [`All::owed`], for who doesn't have the lock.
    owed: Apart<AtomicUsize>,
    /// [`All::coming`], for the same.
    coming: Apart<AtomicUsize>,
    /// The pockets, by their numbers ([`Worker::has`]).
    pockets: Slots<Apart<Pocket>, 5>,
    /// [`All::pockets`], for who looks on.
    so_many: Apart<AtomicU32>,
    /// The last one that has asked and isn't answered yet ([`Asks::before`]).
    asked: Apart<AtomicUsize>,
    /// How many seats no task that computes has ([`crate::task::workers_left`]).
    left: Apart<AtomicUsize>,
    /// Whether one that has its next task has to ask here whether it's its turn.
    is_tight: Apart<AtomicBool>,
    begun: Instant,
    gone: Condvar,
    /// By their numbers.
    handles: Mutex<Vec<Option<slean_base::thread::JoinHandle<()>>>>,
    pub(crate) own: Arc<Queue>,
}

/// What's to be done once the lock is given back.
enum Act {
    Nothing,
    Unparks(Arc<Worker>),
    /// (`true`: no other task computes)
    Starts(Arc<Worker>, bool),
}

/// What a thread does next.
pub(crate) enum Next {
    Runs(Arc<Queue>, Claim),
    /// It does what it was told ([`Pool::tells`]), and asks again.
    Told(u8),
    /// It was idle for long: it gives its memory back, and asks again.
    Idle,
    Ends,
}

/// A worker's own.
pub(crate) struct Mine {
    /// It's one of [`All::coming`].
    is_counted: bool,
    /// Where it sleeps next (spec 010 FR37).
    rank: Option<i64>,
    is_warm: bool,
    has_looked: bool,
    /// When it gives its memory back.
    pub(crate) idle_at: Option<Instant>,
}

/// Starts the worker's thread, and waits for one if `true` and the system refuses it for now.
pub(crate) type Starts<'a> =
    &'a dyn Fn(Arc<Worker>, bool) -> std::io::Result<slean_base::thread::JoinHandle<()>>;

impl Mine {
    pub(crate) fn new() -> Mine {
        Mine {
            is_counted: true,
            rank: None,
            is_warm: false,
            has_looked: true,
            idle_at: None,
        }
    }
    /// It goes below the others.
    pub(crate) fn is_cold(&mut self) {
        self.rank = None;
    }
}

impl Pool {
    pub(crate) fn new(seats: u32) -> Pool {
        Pool {
            seats: seats as usize,
            all: Mutex::default(),
            owed: Apart(AtomicUsize::new(0)),
            coming: Apart(AtomicUsize::new(0)),
            pockets: Slots::new(),
            so_many: Apart(AtomicU32::new(0)),
            asked: Apart(AtomicUsize::new(0)),
            left: Apart(AtomicUsize::new(seats as usize)),
            is_tight: Apart(AtomicBool::new(false)),
            begun: Instant::now(),
            gone: Condvar::new(),
            handles: Mutex::default(),
            own: Queue::new(0, seats),
        }
    }

    pub(crate) fn number(me: &Worker) -> usize {
        me.me
    }

    pub(crate) fn seats(&self) -> usize {
        self.seats
    }

    pub(crate) fn seats_left(&self) -> usize {
        self.left.0.load(Ordering::Relaxed)
    }

    fn since(&self, now: Instant) -> u64 {
        now.saturating_duration_since(self.begun).as_nanos() as u64
    }

    /// The calling thread's hold of the lock ends: who has to be woken, if anybody.
    fn looks(&self, all: MutexGuard<'_, All>) -> (Act, Vec<Arc<Queue>>) {
        self.looks_for(all, false)
    }

    /// The same; `is_any`: something lies in a pocket.
    fn looks_for(&self, mut all: MutexGuard<'_, All>, is_any: bool) -> (Act, Vec<Arc<Queue>>) {
        let act = self.looks_in(&mut all, is_any);
        let past = core::mem::take(&mut all.past);
        self.says(&all);
        (act, past)
    }

    /// For who doesn't have the lock.
    fn says(&self, all: &All) {
        if self.owed.0.load(Ordering::Relaxed) != all.owed {
            self.owed.0.store(all.owed, SC);
        }
        if self.coming.0.load(Ordering::Relaxed) != all.coming {
            self.coming.0.store(all.coming, SC);
        }
        if self.so_many.0.load(Ordering::Relaxed) != all.pockets {
            self.so_many.0.store(all.pockets, SC);
        }
        let left = self.seats.saturating_sub(all.taken + all.long);
        if self.left.0.load(Ordering::Relaxed) != left {
            self.left.0.store(left, Ordering::Relaxed);
        }
        // Whoever goes on without asking keeps its seat. So it may where there's one for each claim, with a thread that comes for them, and for each
        // module for which one is kept.
        let wants = all.owed + all.idle.len();
        let is_tight =
            all.owed > 0 && all.coming == 0 || wants > 0 && all.taken + wants > self.seats;
        if self.is_tight.0.load(Ordering::Relaxed) != is_tight {
            self.is_tight.0.store(is_tight, SC);
        }
    }

    /// The worker's pocket, if it has one.
    fn pocket_of(&self, w: &Worker) -> Option<&Pocket> {
        let number = w.has.load(Ordering::Relaxed).checked_sub(1)?;
        Some(&self.pockets.slot(number).0)
    }

    /// The `n` first pockets. (Where `n` is what [`All::pockets`] was in a hold of the lock in which somebody said that he doesn't come any more, those are all that may be full
    /// by relying on him: one that has a higher number has got it after that, and what it asks then is who comes besides.)
    fn first(&self, n: u32) -> impl Iterator<Item = &Pocket> {
        (0..n).map(|number| &self.pockets.slot(number).0)
    }

    /// (Without the lock.) The calling thread was on its way and isn't any more ([`All::coming`]), in a hold of the lock in which there were `n` pockets: whoever has filled one meanwhile
    /// has relied on it. So it looks there now. (Each of the two says first what it has done and reads what the other one says after that: so one of them sees the other.)
    fn looks_after(&self, n: u32, starts: Starts<'_>) {
        fence(SC);
        if self.coming.0.load(SC) == 0 && self.first(n).any(Pocket::is_full) {
            self.sees_to_pockets(lock(&self.all), starts);
        }
    }

    /// Something lies in a pocket. If nobody comes for it, one that sleeps is woken or a new one started. Where no seat is free all that lies in pockets is
    /// owed instead ([`All::owed`]), so that whoever ends a task asks.
    fn sees_to_pockets(&self, mut all: MutexGuard<'_, All>, starts: Starts<'_>) {
        let is_free = self.has_one_free(&all);
        if all.coming == 0 && !is_free {
            self.empties(&mut all);
        }
        let act = self.looks_for(all, is_free);
        self.does(act, starts, false);
    }

    /// Whether there's a seat for one more than has begun already.
    fn has_one_free(&self, all: &All) -> bool {
        all.taken + all.owed + all.idle.len() < self.seats && !all.is_over
    }

    /// What lies in all pockets is owed from now on. (First it's said how many come. Whoever fills one after it was looked at asks by that, and doesn't rely on
    /// somebody who's here.)
    fn empties(&self, all: &mut All) {
        self.says(all);
        fence(SC);
        for pocket in self.first(all.pockets) {
            Self::empties_one(all, pocket);
        }
    }

    fn empties_one(all: &mut All, pocket: &Pocket) {
        if let Some((queue, its)) = pocket.takes() {
            all.claims_one(&queue, its);
        }
    }

    /// The task of the calling worker has ended by `now`: the claim that it goes on with. That's the one in its pocket, if it's still there; for `own`, which it
    /// has by that end itself, has begun later, or in the same step. That one lies in the pocket then.
    pub(crate) fn goes_on_with(&self, own: Option<Claim>, now: Instant) -> Option<Since> {
        ME.with_borrow(|me| {
            let pocket = self.pocket_of(me.as_ref()?);
            let Some((pocket, (queue, first))) = pocket.and_then(|p| Some((p, p.takes()?))) else {
                return own.map(|own| (now, own));
            };
            if let Some(own) = own {
                pocket.puts(&queue, own, now).expect("just emptied");
                OWES.set(true);
            }
            Some(first)
        })
    }

    /// One that has nothing to do looks on, one at a time (spec 010 FR96): as long as pockets are filled, and for a moment after that, unless it finds one to take.
    fn looks_on(&self) {
        let mut before = Vec::new();
        let mut since = Instant::now();
        while self.owed.0.load(Ordering::Relaxed) == 0 {
            let Some(is_any) = self.looks_once(&mut before) else {
                return;
            };
            let now = Instant::now();
            if is_any {
                since = now;
            } else if now - since > LOOKS_ON {
                return;
            }
            (0..64).for_each(|_| core::hint::spin_loop());
        }
    }

    /// One look into all pockets that there are now: whether something lies there. None: it lay there at the look before, too, so that one's worker has more to do before it comes to
    /// it, and it's owed from now on. `before`: each one's turn at that look. (There can be more pockets each time: a task that doesn't wait any more gets one, and what it lets begin
    /// relies on who looks on, too.)
    fn looks_once(&self, before: &mut Vec<u64>) -> Option<bool> {
        let n = self.so_many.0.load(SC);
        before.resize(before.len().max(n as usize), 0);
        let mut is_any = false;
        for (pocket, before) in self.first(n).zip(before) {
            let turn = pocket.turn.load(Ordering::Relaxed);
            if turn % 2 == 0 {
                continue;
            }
            is_any = true;
            if core::mem::replace(before, turn) == turn
                && let Some((queue, its)) = pocket.takes()
            {
                let mut all = lock(&self.all);
                all.claims_one(&queue, its);
                self.says(&all);
                return None;
            }
        }
        Some(is_any)
    }

    fn looks_in(&self, all: &mut All, is_any: bool) -> Act {
        if all.owed == 0 && !is_any || all.coming > 0 {
            return Act::Nothing;
        }
        let now = Instant::now();
        let left = match all.next(self.seats, now) {
            _ if is_any => None,
            Ok(_) => None,
            Err(None) => return Act::Nothing,
            Err(left) => left,
        };
        if let Some(left) = left {
            // one of them looks by the clock
            let until = now + left;
            if all.watcher.is_some_and(|w| w.1 <= until) {
                return Act::Nothing;
            }
            let w = match all.watcher {
                Some((rank, _)) => all.sleepers.get_key_value(&rank),
                None => all.sleepers.first_key_value(),
            };
            if let Some((rank, w)) = w.map(|(rank, w)| (*rank, w.clone())) {
                *lock(&w.until) = Some(until);
                all.watcher = Some((rank, until));
                return Act::Unparks(w);
            }
        } else if let Some(w) = all.sleepers.last_key_value().map(|s| s.1.clone()) {
            all.gets_up(&w);
            all.coming += 1;
            w.woken.store(COMES, SC);
            return Act::Unparks(w);
        }
        let is_alone = all.taken + all.long == 0;
        let me = all.free.pop().unwrap_or_else(|| {
            all.workers.push(None);
            all.runs.push(None);
            all.workers.len() - 1
        });
        let w = Arc::new(Worker {
            me,
            thread: OnceLock::new(),
            woken: AtomicU8::new(0),
            told: AtomicU8::new(0),
            is_long: AtomicBool::new(false),
            since: AtomicU64::new(0),
            until: Mutex::new(None),
            rank: AtomicI64::new(0),
            has: AtomicU32::new(0),
            asks: Apart(Asks::default()),
        });
        all.workers[me] = Some(w.clone());
        all.alive += 1;
        all.coming += 1;
        Act::Starts(w, is_alone)
    }

    /// (Without any lock.) `for_me`: the caller runs what's owed itself where the system refuses a thread. Whether it doesn't have to.
    fn does(
        &self,
        (mut act, mut past): (Act, Vec<Arc<Queue>>),
        starts: Starts<'_>,
        for_me: bool,
    ) -> bool {
        loop {
            drop(past);
            let (w, waits) = match act {
                Act::Nothing => return true,
                Act::Unparks(w) => {
                    w.thread.get().expect("it has slept").unpark();
                    return true;
                }
                Act::Starts(w, is_alone) => (w, is_alone && !for_me),
            };
            match starts(w.clone(), waits) {
                Ok(h) => {
                    let before = {
                        let mut handles = lock(&self.handles);
                        if handles.len() <= w.me {
                            handles.resize_with(w.me + 1, || None);
                        }
                        handles[w.me].replace(h)
                    };
                    // (one that had this number, and has left)
                    drop(before);
                    return true;
                }
                // spec 010 FR91: what's owed waits for one that computes. With none of those the thread is waited for, and if there's none in the
                // end, that's an error, as in Lean's runtime.
                Err(e) if waits => crate::stop::no_thread(&e),
                Err(_) => {
                    let mut all = lock(&self.all);
                    all.coming -= 1;
                    self.is_gone(&mut all, w.me);
                    all.free.push(w.me);
                    // (who has filled a pocket by now has relied on that thread)
                    self.empties(&mut all);
                    if for_me || all.sleepers.is_empty() && all.taken + all.long > 0 {
                        self.says(&all);
                        return false;
                    }
                    // (meanwhile one has lain down, who's woken now, or nobody computes any more)
                    (act, past) = self.looks(all);
                }
            }
        }
    }

    /// `queue` has claimed these for others. (The caller asks who comes once it holds no lock: [`Pool::wakes_if_owed`].)
    pub(crate) fn owes(&self, queue: &Arc<Queue>, mut claims: Vec<Claim>) {
        OWES.set(true);
        if claims.len() == 1 && !self.is_tight.0.load(Ordering::Relaxed) {
            let put = |claim| {
                // (the place that a claim has says something in its own queue alone, and that's where its worker looks for it)
                ME.with_borrow(|me| match me.as_ref().and_then(|me| self.pocket_of(me)) {
                    Some(pocket) if crate::task::serves(queue) => {
                        pocket.puts(queue, claim, Instant::now())
                    }
                    _ => Err(claim),
                })
            };
            match put(claims.remove(0)) {
                Ok(()) => return,
                Err(claim) => claims.push(claim),
            }
        }
        let mut all = lock(&self.all);
        all.claims(queue, claims);
        self.says(&all);
    }

    /// (Without any lock.) If the calling thread has put claims somewhere, one that sleeps is woken for them, or a new one started, unless somebody comes.
    pub(crate) fn wakes_if_owed(&self, starts: Starts<'_>) {
        if OWES.take() {
            self.wakes(starts);
        }
    }

    fn wakes(&self, starts: Starts<'_>) {
        // (after it was put there: [`Pool::looks_after`])
        fence(SC);
        let its = |me: &Option<Arc<Worker>>| self.pocket_of(me.as_ref()?).map(Pocket::is_full);
        if self.coming.0.load(SC) == 0 && ME.with_borrow(its) == Some(true) {
            self.sees_to_pockets(lock(&self.all), starts);
        } else if self.owed.0.load(SC) > 0 {
            let act = self.looks(lock(&self.all));
            self.does(act, starts, false);
        }
    }

    /// Whether the worker, whose task has ended and which has its next one, of the same queue, runs that at once.
    pub(crate) fn may_go_on(&self, me: &Worker) -> bool {
        !self.is_tight.0.load(Ordering::Relaxed)
            && me.told.load(Ordering::Relaxed) & SWEEPS == 0
            && !me.is_long.load(Ordering::Relaxed)
            && !crate::init::would_get_more_stack()
    }

    /// The task of the worker begins now.
    pub(crate) fn begins(&self, me: &Worker, now: Instant) {
        me.since.store(self.since(now), Ordering::Relaxed);
    }

    /// The worker's task has ended, and that's claimed for the next one of its queue, if that is: what it runs next. (None: it looks as one that has
    /// nothing to do.)
    ///
    /// Where many ask at once, the first one asks for all who have by the time that it has the lock, one after the other, as if each had it by itself. So
    /// what they need stays in one processor's cache.
    fn asks(
        &self,
        me: &Arc<Worker>,
        ended: (Arc<Queue>, Option<Since>),
        starts: Starts<'_>,
    ) -> Option<(Arc<Queue>, Claim)> {
        let asks = &me.asks.0;
        *lock(&asks.says) = Some(Says::HasEnded(ended.0, ended.1));
        asks.state.store(ASKED, Ordering::Relaxed);
        let mut before = self.asked.0.load(Ordering::Relaxed);
        loop {
            asks.before.store(before, Ordering::Relaxed);
            let put =
                (self.asked.0).compare_exchange_weak(before, me.me + 1, SC, Ordering::Relaxed);
            match put {
                Ok(_) => break,
                Err(is) => before = is,
            }
        }
        if before == 0 {
            self.answers();
        } else {
            let is_answered = || asks.state.load(Ordering::Acquire) == ANSWERED;
            if !slean_base::sync::comes_soon(is_answered) {
                let sleeps = (asks.state).compare_exchange(ASKED, SLEEPS, SC, Ordering::Acquire);
                while sleeps.is_ok() && !is_answered() {
                    std::thread::park();
                }
            }
        }
        let Some(Says::Gets(next, act, queue)) = lock(&asks.says).take() else {
            unreachable!("it's answered")
        };
        self.does((act, vec![queue]), starts, false);
        next
    }

    /// All who have asked by now get their answers.
    fn answers(&self) {
        let mut all = lock(&self.all);
        let now = Instant::now();
        let mut last = self.asked.0.swap(0, SC);
        let mut these = Vec::new();
        while last > 0 {
            let w = all.workers[last - 1].clone().expect("it asks");
            last = w.asks.0.before.load(Ordering::Relaxed);
            these.push(w);
        }
        let mut sleep = Vec::new();
        for w in these.into_iter().rev() {
            let asks = &w.asks.0;
            let Some(Says::HasEnded(queue, claim)) = lock(&asks.says).take() else {
                unreachable!("it has asked")
            };
            all.ends(w.me, claim);
            self.leaves_its_own(&mut all, &w);
            let is_told = w.told.load(SC) & SWEEPS != 0 && !all.is_over;
            let next = match is_told {
                true => None,
                false => all.next(self.seats, now).ok(),
            };
            let next = next.map(|id| all.takes(&w, id, now));
            match next {
                Some(_) => self.begins(&w, now),
                None => all.has_no_pocket(&w),
            }
            let act = self.looks_in(&mut all, false);
            self.says(&all);
            *lock(&asks.says) = Some(Says::Gets(next, act, queue));
            if asks.state.swap(ANSWERED, SC) == SLEEPS {
                sleep.push(w);
            }
        }
        let past = core::mem::take(&mut all.past);
        drop(all);
        for w in sleep {
            w.thread.get().expect("it runs").unpark();
        }
        drop(past);
    }

    /// What a worker does next that has no task, or whose task has `ended`, with the next one if that has claimed one.
    pub(crate) fn gets(
        &self,
        me: &Arc<Worker>,
        mine: &mut Mine,
        mut ended: Option<(Arc<Queue>, Option<Since>)>,
        starts: Starts<'_>,
    ) -> Next {
        if me.thread.set(std::thread::current()).is_ok() {
            ME.set(Some(me.clone()));
        }
        let mut was_coming = false;
        let mut ends = ended.is_some() && crate::init::would_get_more_stack();
        if !ends && let Some(ended) = ended.take() {
            (mine.is_warm, mine.has_looked) = (true, false);
            if let Some((queue, claim)) = self.asks(me, ended, starts) {
                return Next::Runs(queue, claim);
            }
        }
        loop {
            let mut all = lock(&self.all);
            if core::mem::take(&mut mine.is_counted) {
                all.coming -= 1;
                was_coming = true;
            }
            if let Some((queue, claim)) = ended.take() {
                all.ends(me.me, claim);
                self.leaves_its_own(&mut all, me);
                all.has_no_pocket(me);
                (mine.is_warm, mine.has_looked) = (true, false);
                all.past.push(queue);
            }
            let pockets = all.pockets;
            let told = me.told.load(SC);
            if told & SWEEPS != 0 && !all.is_over {
                me.told.store(0, SC);
                let act = self.looks(all);
                self.does(act, starts, false);
                if was_coming {
                    self.looks_after(pockets, starts);
                }
                return Next::Told(told);
            }
            // spec 010 FR21: there's room now for the stack that a task expects, and the next one gets a worker that has one
            if core::mem::take(&mut ends) && !all.is_over {
                let act = self.looks(all);
                if self.does(act, starts, true) {
                    return self.leaves_for_good(me, lock(&self.all), starts);
                }
                continue;
            }
            let now = Instant::now();
            if let Ok(id) = all.next(self.seats, now) {
                let (queue, claim) = all.takes(me, id, now);
                self.begins(me, now);
                let act = self.looks(all);
                self.does(act, starts, false);
                if was_coming {
                    self.looks_after(pockets, starts);
                }
                return Next::Runs(queue, claim);
            }
            if all.is_over {
                self.empties(&mut all);
                if all.owed > 0 {
                    continue;
                }
                return self.leaves_for_good(me, all, starts);
            }
            if told != 0 {
                me.told.store(0, SC);
                let act = self.looks(all);
                self.does(act, starts, false);
                if was_coming {
                    self.looks_after(pockets, starts);
                }
                return Next::Told(told);
            }
            if !mine.has_looked && all.owed == 0 && all.coming == 0 {
                // spec 010 FR96
                mine.has_looked = true;
                mine.is_counted = true;
                all.coming += 1;
                let _nothing = self.looks(all);
                self.looks_on();
                continue;
            }
            // it sleeps
            let rank = match (core::mem::take(&mut mine.is_warm), mine.rank) {
                (true, _) => {
                    all.ranks.0 += 1;
                    all.ranks.0
                }
                (false, Some(rank)) => rank,
                (false, None) => {
                    all.ranks.1 -= 1;
                    all.ranks.1
                }
            };
            mine.rank = Some(rank);
            me.rank.store(rank, Ordering::Relaxed);
            me.woken.store(0, SC);
            all.sleepers.insert(rank, me.clone());
            let act = self.looks(all);
            self.does(act, starts, false);
            if core::mem::take(&mut was_coming) {
                // (once more, now that it's on the list and nobody relies on it)
                fence(SC);
                if self.coming.0.load(SC) == 0 && self.first(pockets).any(Pocket::is_full) {
                    let mut all = lock(&self.all);
                    if all.coming == 0 {
                        // (it's on its way again, whether it slept or was told something meanwhile: so it looks there once more whatever it finds first. With no seat for
                        // what lies there it would find the same again and again, until that one's task ends: so that's owed, and it sleeps then.)
                        if !self.has_one_free(&all) {
                            self.empties(&mut all);
                        }
                        all.gets_up(me);
                        (mine.has_looked, mine.is_counted) = (false, true);
                        all.coming += 1;
                        self.says(&all);
                        continue;
                    }
                }
            }
            loop {
                match me.woken.load(SC) {
                    0 => {}
                    woken => {
                        mine.is_counted = woken == COMES;
                        mine.has_looked &= woken != COMES;
                        break;
                    }
                }
                let until = *lock(&me.until);
                let now = Instant::now();
                match until.into_iter().chain(mine.idle_at).min() {
                    None => std::thread::park(),
                    Some(at) if at > now => std::thread::park_timeout(at - now),
                    Some(_) => {
                        // (somebody may just have woken it)
                        if !lock(&self.all).gets_up(me) {
                            continue;
                        }
                        if mine.idle_at.is_some_and(|at| at <= now) {
                            mine.idle_at = None;
                            return Next::Idle;
                        }
                        break;
                    }
                }
            }
        }
    }

    fn leaves_for_good(
        &self,
        me: &Worker,
        mut all: MutexGuard<'_, All>,
        starts: Starts<'_>,
    ) -> Next {
        self.is_gone(&mut all, me.me);
        let act = self.looks(all);
        self.does(act, starts, false);
        Next::Ends
    }

    /// There's no worker of that number any more. The last one is told to who waits for that.
    fn is_gone(&self, all: &mut All, w: usize) {
        all.alive -= 1;
        all.workers[w] = None;
        if all.alive == 0 {
            self.gone.notify_all();
        }
    }

    /// The worker's thread, which has left, does nothing of Lean's any more: its number is the next one's.
    pub(crate) fn is_through(&self, me: &Worker) {
        lock(&self.all).free.push(me.me);
    }

    /// The task of the worker `w` waits for another one from now on. How it ran before.
    pub(crate) fn waits(&self, w: usize, starts: Starts<'_>) -> Option<Seat> {
        let mut all = lock(&self.all);
        let its = all.runs.get(w).and_then(Option::as_ref);
        let its = its.map(|r| (r.who.clone(), r.seat));
        if let Some((who, _)) = &its {
            self.leaves_its_own(&mut all, who);
            all.has_no_pocket(who);
        }
        let from = match its {
            None | Some((_, Seat::Gets | Seat::Over)) => None,
            Some(_) => all.sits(w, Seat::Gets),
        };
        let act = self.looks(all);
        self.does(act, starts, false);
        from
    }

    /// It goes on as it ran before, unless its session has ended. (More may compute than there are seats, until some end.)
    pub(crate) fn goes_on(&self, w: usize, before: Seat, starts: Starts<'_>) {
        let mut all = lock(&self.all);
        let is_over = |r: &&Run| r.seat == Seat::Over;
        let its = all.runs[w].as_ref().filter(|r| !is_over(r));
        if let Some(who) = its.map(|r| r.who.clone()) {
            if before == Seat::Taken {
                self.begins(&who, Instant::now());
            }
            if before.computes() {
                all.has_a_pocket(&who);
            }
            all.sits(w, before);
        }
        let act = self.looks(all);
        self.does(act, starts, false);
    }

    /// The task of the worker `w` gives up its seat for a wait, if it has one and may. Whether it does, and whether it has one then. (Either way what lay in its
    /// pocket is owed now, and whoever had come for that may find it empty: so this asks, too.)
    pub(crate) fn lends(
        &self,
        w: usize,
        to: Seat,
        however_many: bool,
        starts: Starts<'_>,
    ) -> (bool, bool) {
        let mut all = lock(&self.all);
        let who = all.runs.get(w).and_then(Option::as_ref);
        let who = who.map(|r| r.who.clone());
        if let Some(who) = &who {
            self.leaves_its_own(&mut all, who);
        }
        let is_free = to != Seat::Lends || however_many || all.lent < self.seats;
        let has_one = |all: &All| {
            let r = all.runs.get(w).and_then(Option::as_ref);
            r.is_some_and(|r| r.seat == Seat::Taken)
        };
        let gives = is_free && has_one(&all) && all.sits(w, to).is_some();
        if let Some(who) = who.filter(|_| gives) {
            all.has_no_pocket(&who);
        }
        let has_one = has_one(&all);
        let act = self.looks(all);
        self.does(act, starts, false);
        (gives, has_one)
    }

    /// What lies in the pocket of the worker `w`, whose task has ended or is about to wait, is in the list from now on.
    fn leaves_its_own(&self, all: &mut All, w: &Worker) {
        if let Some(pocket) = self.pocket_of(w) {
            Self::empties_one(all, pocket);
        }
    }

    /// spec 044 FR58: the worker `w` does that before it sleeps, or now, if it does.
    pub(crate) fn tells(&self, its: impl IntoIterator<Item = usize>, what: u8) {
        let mut woken = Vec::new();
        {
            let mut all = lock(&self.all);
            for w in its {
                let Some(w) = all.workers.get(w).cloned().flatten() else {
                    continue;
                };
                w.told.fetch_or(what, SC);
                if all.gets_up(&w) {
                    w.woken.store(IS_TOLD, SC);
                    woken.push(w);
                }
            }
        }
        for w in woken {
            w.thread.get().expect("it has slept").unpark();
        }
    }

    pub(crate) fn tells_all(&self, what: u8) {
        let n = lock(&self.all).workers.len();
        self.tells(0..n, what);
    }

    /// spec 044 FR39: the session of `queue` has ended: its claims, for the caller, and its tasks sit on no seats.
    pub(crate) fn lets_go_of(&self, queue: &Arc<Queue>, starts: Starts<'_>) -> VecDeque<Claim> {
        let mut all = lock(&self.all);
        self.empties(&mut all);
        let its = all.changes(queue, |row| core::mem::take(&mut row.claims));
        let its: VecDeque<Claim> = its.into_iter().map(|(_, claim)| claim).collect();
        all.owed -= its.len();
        for w in 0..all.runs.len() {
            let is_its = |r: &Run| Arc::ptr_eq(&r.queue, queue);
            if all.runs[w].as_ref().is_some_and(is_its) {
                all.sits(w, Seat::Over);
            }
        }
        let act = self.looks(all);
        self.does(act, starts, false);
        its
    }

    /// The process ends: no worker is made any more but for what has begun, and none is held back. `says` is done in the step in which the queue
    /// is closed.
    pub(crate) fn ends(&self, starts: Starts<'_>, says: impl FnOnce()) {
        let own = &self.own;
        let others = own.ends(says);
        if !others.is_empty() {
            self.owes(own, others);
        }
        let mut all = lock(&self.all);
        all.is_over = true;
        let sleepers = core::mem::take(&mut all.sleepers);
        all.watcher = None;
        for w in sleepers.values() {
            w.woken.store(IS_TOLD, SC);
        }
        let act = self.looks(all);
        self.does(act, starts, false);
        for w in sleepers.into_values() {
            w.thread.get().expect("it has slept").unpark();
        }
    }

    /// Waits until all threads have left ([`Pool::ends`]).
    pub(crate) fn waits_for_all(&self) {
        let mut all = lock(&self.all);
        while all.alive > 0 {
            all = self.gone.wait(all).unwrap_or_else(|e| e.into_inner());
        }
        drop(all);
        let handles = core::mem::take(&mut *lock(&self.handles));
        if crate::ending::is_work_done() {
            // (they've ended their tasks, but what their thread-locals hold, a module's whole environment for one, goes with the process. A handle
            // that's dropped waits for a thread past its work.)
            return core::mem::forget(handles);
        }
        for h in handles.into_iter().flatten() {
            let _ = h.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn comes_true(what: &str, is: impl Fn() -> bool) {
        let from = Instant::now();
        while !is() {
            assert!(from.elapsed() < Duration::from_secs(20), "{what}");
            std::thread::yield_now();
        }
    }

    /// How long all threads of the process have computed.
    fn computed() -> Duration {
        let [user, system, ..] = crate::uv::sys::getrusage().expect("the system says it");
        Duration::from_millis(user + system)
    }

    /// A pool whose workers have no thread of the task manager's: each says what it got first, and goes on with what `then` does with it, or sleeps for good.
    struct Tried {
        pool: Pool,
        got: Mutex<Vec<usize>>,
        then: fn(&'static Tried, &Arc<Worker>, &mut Mine, Arc<Queue>, Claim),
    }

    impl Tried {
        fn new(
            seats: u32,
            then: fn(&'static Tried, &Arc<Worker>, &mut Mine, Arc<Queue>, Claim),
        ) -> &'static Tried {
            Box::leak(Box::new(Tried {
                pool: Pool::new(seats),
                got: Mutex::default(),
                then,
            }))
        }
        fn starts(
            &'static self,
            me: Arc<Worker>,
        ) -> std::io::Result<slean_base::thread::JoinHandle<()>> {
            slean_base::thread::Builder::new().spawn(move || {
                let (starts, mut mine) = (|me: Arc<Worker>, _| self.starts(me), Mine::new());
                if let Next::Runs(queue, claim) = self.pool.gets(&me, &mut mine, None, &starts) {
                    self.has(claim);
                    (self.then)(self, &me, &mut mine, queue, claim);
                    loop {
                        std::thread::park();
                    }
                }
            })
        }
        fn has(&self, claim: Claim) {
            if let Claim::Urgent(n) = claim {
                lock(&self.got).push(n);
            }
        }
        fn has_got(&self, n: usize) -> bool {
            lock(&self.got).contains(&n)
        }
        /// The queue has let that begin.
        fn owes(&'static self, queue: &Arc<Queue>, n: usize) {
            let mut all = lock(&self.pool.all);
            all.claims(queue, vec![Claim::Urgent(n)]);
            self.pool.says(&all);
            drop(all);
            self.pool.wakes(&|me, _| self.starts(me));
        }
        /// The pocket of the worker `n`, which has a task that computes.
        fn pocket(&self, n: usize) -> &Pocket {
            let its = lock(&self.pool.all).workers[n].clone();
            let pocket = self.pool.pocket_of(&its.expect("it's there"));
            pocket.expect("its task computes")
        }
    }

    /// spec 010 FR96: only a task that computes has a pocket. So whoever looks into all of them goes past no more than that, though thousands wait. (Each theorem by `decide +kernel` is a task that waits
    /// for the one before it: 20,000 of them in a build of 100 modules, whose threads all went past each other's pockets, one after the other, for half a minute.)
    #[test]
    fn only_a_task_that_computes_has_a_pocket() {
        let tried = Tried::new(64, |_, _, _, _, _| ());
        let (pool, queue) = (&tried.pool, Queue::new(1, 64));
        let starts = |me: Arc<Worker>, _: bool| tried.starts(me);
        let pockets = || {
            let all = lock(&pool.all);
            (all.pockets, all.unused.iter().copied().collect::<Vec<_>>())
        };
        for n in 0..40 {
            tried.owes(&queue, n);
            comes_true("it runs", || {
                tried.has_got(n) && pool.coming.0.load(SC) == 0
            });
            assert_eq!(pockets(), (1, vec![]), "{n}");
            assert_eq!(pool.waits(n, &starts), Some(Seat::Taken));
            assert_eq!(pockets(), (0, vec![]), "{n}");
        }
        for n in 10..13 {
            pool.goes_on(n, Seat::Taken, &starts);
        }
        assert_eq!(pockets(), (3, vec![]));
        pool.waits(10, &starts);
        assert_eq!(pockets(), (3, vec![0]));
        pool.goes_on(20, Seat::Taken, &starts);
        assert_eq!(pockets(), (3, vec![]));
        pool.waits(12, &starts);
        assert_eq!(pockets(), (2, vec![]));
    }

    /// spec 010 FR96: what lay in a worker's pocket gets a thread when its task begins to wait, and what it lets begin while it waits goes to no pocket. (Its code may wait for something else in between:
    /// it gives up no seat then, having none.)
    #[test]
    fn what_lay_in_the_pocket_of_one_who_waits_gets_a_thread() {
        let tried = Tried::new(2, |_, _, _, _, _| ());
        let (pool, queue) = (&tried.pool, Queue::new(1, 8));
        tried.owes(&queue, 0);
        comes_true("it runs", || {
            tried.has_got(0) && pool.coming.0.load(SC) == 0
        });
        let starts = |me: Arc<Worker>, _: bool| tried.starts(me);
        let put = (tried.pocket(0)).puts(&queue, Claim::Urgent(1), Instant::now());
        put.expect("it was empty");
        assert_eq!(pool.waits(0, &starts), Some(Seat::Taken));
        comes_true("the one from the pocket runs", || tried.has_got(1));
        assert_eq!(pool.lends(0, Seat::Lends, false, &starts), (false, false));
        let its = lock(&pool.all).workers[0].clone().expect("it's there");
        assert!(pool.pocket_of(&its).is_none());
        pool.goes_on(0, Seat::Taken, &starts);
        assert!(pool.pocket_of(&its).is_some_and(|p| !p.is_full()));
    }

    /// spec 010 FR96: one that has nothing to do looks on for as long as another worker has one small task after the other, each of which lets something begin that it does itself. Meanwhile a task
    /// that has waited goes on, gets a later pocket than all that there were, and lets something begin, too: it relies on the one that looks on, who finds it there. (By as many pockets as there were
    /// when it began to look, it lay there until that task ended: 32 ms beside a chain of tiny ones, and 9 µs now.)
    #[test]
    fn who_looks_on_finds_what_lies_in_a_later_pocket() {
        let tried = Tried::new(8, |_, _, _, _, _| ());
        let (pool, queue) = (&tried.pool, Queue::new(1, 8));
        let starts = |me: Arc<Worker>, _: bool| tried.starts(me);
        for n in 0..2 {
            tried.owes(&queue, n);
            comes_true("it runs", || {
                tried.has_got(n) && pool.coming.0.load(SC) == 0
            });
        }
        assert_eq!(pool.waits(1, &starts), Some(Seat::Taken));
        let puts = |w, n| (tried.pocket(w)).puts(&queue, Claim::Urgent(n), Instant::now());
        let mut before = Vec::new();
        let mut looks = |n| {
            // (the first one's next small task: what lay there it did itself)
            tried.pocket(0).takes();
            puts(0, n).expect("just emptied");
            pool.looks_once(&mut before)
        };
        assert_eq!([looks(10), looks(11), looks(12)], [Some(true); 3]);
        pool.goes_on(1, Seat::Taken, &starts);
        puts(1, 7).expect("it's a new one");
        assert_eq!([looks(13), looks(14)], [Some(true), None]);
        let mut all = lock(&pool.all);
        let id = all.next(pool.seats, Instant::now()).expect("one is owed");
        let row = all.rows.get_mut(&id).expect("that's its queue");
        let its: Vec<Claim> = row.claims.drain(..).map(|c| c.1).collect();
        assert!(matches!(its[..], [Claim::Urgent(7)]));
    }

    /// spec 010 FR96: a worker is on its way for a claim, and another one, whose task goes on for long, relies on it for what lies in its pocket. The task that it came for goes on for long,
    /// too: before it begins, somebody else is on his way for the pocket.
    #[test]
    fn who_comes_and_has_something_to_do_sees_to_the_pockets_first() {
        let tried = Tried::new(3, |_, _, _, _, _| ());
        let (pool, queue) = (&tried.pool, Queue::new(1, 8));
        tried.owes(&queue, 0);
        comes_true("it runs", || {
            tried.has_got(0) && pool.coming.0.load(SC) == 0
        });
        // who's on his way for the next one is a thread of this test's
        let comes = Mutex::new(None);
        let late = |me: Arc<Worker>, _: bool| {
            *lock(&comes) = Some(me);
            slean_base::thread::Builder::new().spawn(|| ())
        };
        let mut all = lock(&pool.all);
        all.claims(&queue, vec![Claim::Urgent(1)]);
        pool.says(&all);
        drop(all);
        pool.wakes(&late);
        let me = lock(&comes).take().expect("one is started");
        let put = (tried.pocket(0)).puts(&queue, Claim::Urgent(2), Instant::now());
        put.expect("it was empty");
        let starts = |me: Arc<Worker>, _: bool| tried.starts(me);
        assert_eq!(pool.coming.0.load(SC), 1, "nobody else is asked for");
        let it_is_there = move || match pool.gets(&me, &mut Mine::new(), None, &starts) {
            Next::Runs(_, claim) => assert!(matches!(claim, Claim::Urgent(1)), "{claim:?}"),
            _ => panic!("it came for one"),
        };
        let thread = slean_base::thread::Builder::new().spawn(it_is_there);
        thread.unwrap().join().unwrap();
        comes_true("the one from the pocket runs", || tried.has_got(2));
    }

    /// spec 010 FR83: a worker's task ends, and it has two claims, one that has lain in its pocket for a while and one by that end; and another one came into the list in between. It has to
    /// ask, and all three are in the list then: they come in the order in which they began.
    #[test]
    fn a_workers_two_claims_come_in_their_order() {
        let tried = Tried::new(1, |tried, me, mine, queue, _| {
            // (with one seat it gets all of them itself)
            let early = Instant::now() - Duration::from_millis(1);
            let pocket = tried.pool.pocket_of(me).expect("its task computes");
            let put = pocket.puts(&queue, Claim::Urgent(1), early);
            put.expect("it was empty");
            // (somebody else's: he asks for himself who comes)
            {
                let mut all = lock(&tried.pool.all);
                all.claims(&queue, vec![Claim::Urgent(2)]);
                tried.pool.says(&all);
            }
            let mut next = tried
                .pool
                .goes_on_with(Some(Claim::Urgent(3)), Instant::now());
            assert!(matches!(next, Some((_, Claim::Urgent(1)))) && pocket.is_full());
            let starts = |me: Arc<Worker>, _| tried.starts(me);
            for _ in 1..=3 {
                let ended = Some((queue.clone(), next.take()));
                let Next::Runs(_, claim) = tried.pool.gets(me, mine, ended, &starts) else {
                    panic!("there's a seat for it");
                };
                tried.has(claim);
            }
        });
        tried.owes(&Queue::new(1, 8), 0);
        comes_true("all run", || {
            tried.has_got(3) && lock(&tried.got).len() == 4
        });
        assert_eq!(*lock(&tried.got), [0, 1, 2, 3]);
    }

    /// spec 010 FR96: a worker comes for a claim, and by the time that it's there the last seat is taken; and another one, whose task goes on for long, has relied on it
    /// for what lies in its pocket. It lies down, and doesn't go round and round until that task ends.
    #[test]
    fn who_finds_no_seat_lies_down_beside_a_full_pocket() {
        let name = "who_finds_no_seat_lies_down_beside_a_full_pocket";
        crate::task::tests::alone_in("task_workers", name, lies_down_beside_a_full_pocket);
    }

    fn lies_down_beside_a_full_pocket() {
        static IS_OPEN: AtomicBool = AtomicBool::new(true);
        fn starts(
            pool: &'static Pool,
            me: Arc<Worker>,
        ) -> std::io::Result<slean_base::thread::JoinHandle<()>> {
            slean_base::thread::Builder::new().spawn(move || {
                comes_true("the gate opens", || IS_OPEN.load(SC));
                let starts = |me: Arc<Worker>, _| starts(pool, me);
                if let Next::Runs(..) = pool.gets(&me, &mut Mine::new(), None, &starts) {
                    // (a task that never ends)
                    loop {
                        std::thread::park();
                    }
                }
            })
        }
        let pool: &'static Pool = Box::leak(Box::new(Pool::new(2)));
        let (one, two) = (Queue::new(1, 8), Queue::new(2, 8));
        let starts = |me: Arc<Worker>, _: bool| starts(pool, me);
        let claims = |queue: &Arc<Queue>, n: usize| {
            let mut all = lock(&pool.all);
            all.claims(queue, vec![Claim::Urgent(n)]);
            pool.says(&all);
            drop(all);
            pool.wakes(&starts);
        };
        // each of the two sessions has a task that computes; the second one's waits for another one then, and somebody comes for what that session has begun
        for (n, queue) in [&one, &two].into_iter().enumerate() {
            claims(queue, n);
            comes_true("it runs", || {
                lock(&pool.all).runs.get(n).is_some_and(Option::is_some)
            });
        }
        pool.waits(1, &starts);
        IS_OPEN.store(false, SC);
        claims(&two, 2);
        assert_eq!(pool.coming.0.load(SC), 1);
        // the first one's queues a task, and relies on that one
        let first = lock(&pool.all).workers[0].clone().expect("it's there");
        assert!(!pool.is_tight.0.load(SC));
        let first = pool.pocket_of(&first).expect("its task computes");
        let put = first.puts(&one, Claim::Urgent(3), Instant::now());
        put.expect("it was empty");
        pool.wakes(&starts);
        // the second one's goes on, and now that one comes
        pool.goes_on(1, Seat::Taken, &starts);
        IS_OPEN.store(true, SC);
        comes_true("it has come", || pool.coming.0.load(SC) == 0);
        std::thread::sleep(Duration::from_millis(50));
        let before = computed();
        std::thread::sleep(Duration::from_millis(500));
        let took = computed() - before;
        assert!(took < Duration::from_millis(100), "{took:?} in 500 ms");
        // and both claims are there for whoever ends a task
        assert_eq!((pool.owed.0.load(SC), pool.is_tight.0.load(SC)), (2, true));
        assert!(!first.is_full());
    }
}
