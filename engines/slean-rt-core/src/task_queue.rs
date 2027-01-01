//! Which of a session's tasks begins when (spec 010 FR110, FR114): as Lean's task manager would have it for a `lean` of its own.
//!
//! Once Lean's runtime would have made all of its workers one number says who begins: how many more tasks there are than may run. So whoever queues
//! some adds to it, and so does whoever ends one, each in one step with the tasks' places ([`Word`]); and that's where many threads queue at once.
//! What has a priority, and who waits for another task, go by the queue's lock. proofs/tasks-as-leans has the rules.
//!
//! What was claimed for a thread that has yet to come has begun by that, for all that can be asked, and lies with the workers of all queues
//! ([`Pool`]). So a module's task that waits for a processor runs, as it would in a process of its own.

use crate::layout::lean_task_object;
use crate::task_workers::{Pool, Starts};
use core::ptr::null_mut;
use slean_base::hash::table::FxHashMap;
use slean_base::sync::{Arc, Mutex, MutexGuard, OnceLock};
use std::collections::{BTreeSet, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicPtr, AtomicU64, AtomicUsize, Ordering};

pub(crate) type T = *mut lean_task_object;
pub(crate) const SC: Ordering = Ordering::SeqCst;
const SLOTS: usize = 1 << 12;

/// On a line of the processors' caches of its own.
#[repr(align(128))]
#[derive(Default)]
pub(crate) struct Apart<X>(pub X);

struct Slot {
    task: AtomicPtr<lean_task_object>,
    /// The place that it's for and 1 more; 0: empty.
    place: AtomicU64,
}

/// [`Queue::word`], where none with a priority is queued, and for each task that may still begin there's an idle worker: so Lean's runtime makes no
/// worker, and nothing is queued as long as one may begin. How many places were ever drawn (on top, 37 bits of it, which may wrap), and how many more
/// tasks there are than may run: so many are queued, live and nobody's yet, or, below 0, so many more may begin (26 bits, 2^25 more than it is).
/// Else [`OPEN`]: all goes by the lock, and what's added to it meanwhile is void.
#[derive(Clone, Copy)]
struct Word(u64);
const OPEN: u64 = 1;
const ONE: u64 = 1 << 1;
const PLACE: u64 = 1 << 27;
const MIDDLE: i64 = 1 << 25;
/// With more than that queued, or with more workers, or with more handed in at once, it goes by the lock, which has no such bounds. (Four each from as
/// many threads as Linux ever has at once, 2^22, and once more from each after the one that got there first, still fit between this and 2^25.)
const MANY: i64 = (1 << 24) - 8;
const MANY_AT_ONCE: i64 = 4;
/// [`Queue::runs`] while whoever has opened the word works it out.
const NOT_YET: i64 = i64::MIN;
impl Word {
    fn new(tail: u64, over: i64) -> Word {
        Word(tail.wrapping_mul(PLACE) | (over + MIDDLE) as u64 * ONE)
    }
    /// What's added to it for `n` more places and `over` more tasks than may run.
    fn adds(n: i64, over: i64) -> u64 {
        (n as u64)
            .wrapping_mul(PLACE)
            .wrapping_add((over as u64).wrapping_mul(ONE))
    }
    fn is_open(self) -> bool {
        self.0 & OPEN != 0
    }
    /// How many more tasks there are than may run.
    fn over(self) -> i64 {
        (self.0 / ONE % (1 << 26)) as i64 - MIDDLE
    }
    /// The next place, as tasks and slots know it ([`low`]).
    fn next(self) -> u64 {
        self.0 / PLACE
    }
}

/// [`Queue::free`], where nothing is queued and more tasks may begin than Lean's runtime has idle workers for: so whatever is queued by itself begins at
/// once, by an idle worker or by one more that's made for it. How many may begin, and how many workers are idle; or [`OPEN`].
#[derive(Clone, Copy)]
struct Free(u64);
const IDLE: u64 = 1 << 1;
const MAY: u64 = 1 << 32;
impl Free {
    fn new(places: i64, idle: i64) -> Free {
        Free(places as u64 * MAY | idle as u64 * IDLE)
    }
    fn is_open(self) -> bool {
        self.0 & OPEN != 0
    }
    fn places(self) -> u64 {
        self.0 / MAY
    }
    fn idle(self) -> u64 {
        self.0 % MAY / IDLE
    }
}

/// The part of a place that [`Word`] has: that's how a task and its slot know it, so that nobody has to look at `head` for it.
fn low(place: u64) -> u64 {
    place % (1 << 37)
}
/// The place of which that's the part, and which is less than 2^36 away from `head`. (More tasks don't fit into any memory.)
fn whole(low: u64, head: u64) -> u64 {
    head.wrapping_add(((low.wrapping_sub(head) << 27) as i64 >> 27) as u64)
}

/// What a queue's lock guards.
#[derive(Default)]
struct List {
    /// `tail`, `queued`, `idle` and `places` hold, not [`Queue::word`].
    is_open: bool,
    /// [`Queue::free`] holds, not [`Queue::word`].
    is_free: bool,
    tail: u64,
    queued: i64,
    /// The workers that Lean's runtime would have made and that have nothing to do.
    idle: i64,
    /// How many more tasks may run.
    places: i64,
    /// How many workers it makes at most.
    most: i64,
    /// Lean's runtime makes no more workers, and holds none back: the process ends, or the session has ended.
    is_over: bool,
    is_left: bool,
    /// Those with a priority.
    waits: [VecDeque<usize>; 9],
    /// The places of dead ones that nobody has drawn yet.
    gone: BTreeSet<u64>,
    /// And of those that somebody has, whose memory nobody has freed yet.
    graves: Vec<u64>,
}
impl List {
    fn many(&self) -> i64 {
        self.waits.iter().map(|q| q.len() as i64).sum()
    }
    fn first(&mut self) -> Option<usize> {
        self.waits.iter_mut().rev().find_map(VecDeque::pop_front)
    }
}

/// Where a queued task is, in its second word ([`Where::word`]). (0: nowhere, or it has begun.)
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Where {
    Nowhere,
    OnItsWay,
    Place(u64),
    Listed,
    Claimed,
}
impl Where {
    pub(crate) fn word(self) -> usize {
        match self {
            Where::Nowhere => 0,
            Where::OnItsWay => 1,
            Where::Listed => 2,
            Where::Claimed => 4,
            Where::Place(p) => (p as usize) << 3 | 3,
        }
    }
    pub(crate) fn of(w: usize) -> Where {
        match w & 7 {
            1 => Where::OnItsWay,
            2 => Where::Listed,
            4 => Where::Claimed,
            3 => Where::Place((w >> 3) as u64),
            _ => Where::Nowhere,
        }
    }
}

/// What a thread does with the counts.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum How {
    Queues,
    /// Its task has ended, and it takes the next one.
    Ends,
    /// Its task waits for another one.
    Waits,
}

/// What was claimed.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Claim {
    Place(u64),
    Urgent(usize),
}

/// What's handed in at once.
#[derive(Default)]
pub(crate) struct Hands<'a> {
    pub ordinary: &'a [T],
    pub urgent: &'a [(u32, T)],
    /// Dead ones, for which Lean's runtime makes workers all the same.
    pub dead: i64,
    pub is_end: bool,
}

pub(crate) fn lock<X>(m: &Mutex<X>) -> MutexGuard<'_, X> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Neighbours lie on lines of their own.
fn slot_of(place: u64) -> usize {
    let i = place as usize % SLOTS;
    i % (SLOTS / 8) * 8 + i / (SLOTS / 8)
}

/// How often its tasks were let go on, and came to rest: whoever changes one of these changes another soon, so they lie on one line.
#[derive(Default)]
struct Moves {
    /// One that has given up its place was told to go on, and has it back ([`Queue::goes_on`], [`Queue::has_gone_on`]).
    told: AtomicI64,
    went_on: AtomicI64,
    /// One has come to rest and kept its place, and was woken from that ([`Queue::rests`], [`Queue::wakes`]).
    fell: AtomicI64,
    woke: AtomicI64,
    /// One that goes on asks in vain, and doesn't any more ([`Queue::asks_in_vain`], [`Queue::has_an_answer`]).
    in_vain: AtomicI64,
    answered: AtomicI64,
}

/// A thread that asks whether anybody goes on ([`Queue::asks`]).
pub(crate) struct Asker {
    thread: std::thread::Thread,
    /// Nobody did. (From then on he counts as one that goes on himself, until he's through with that.)
    pub(crate) is_told: AtomicBool,
    /// He's told only if a task has come to rest after this many did: what was so by then he knows.
    after: Option<u64>,
    /// How many had as he was told.
    at: AtomicU64,
}

/// Who asks whether any of a queue's tasks goes on ([`Queue::asks`]), and how many do, with those that will ask again ([`Queue::counts_rests`]).
#[derive(Default)]
struct Askers {
    many: AtomicUsize,
    /// How often a task has come to rest while there were any ([`Queue::has_come_to_rest`]).
    rests: AtomicU64,
    all: Mutex<Vec<Arc<Asker>>>,
}

/// The tasks of one session, or of the process's own code (0).
pub(crate) struct Queue {
    pub(crate) id: u64,
    word: Apart<AtomicU64>,
    free: Apart<AtomicU64>,
    /// The next place that's claimed: whoever claims one draws it at once.
    head: Apart<AtomicU64>,
    is_left: AtomicBool,
    /// Whether they're a `lean`'s, a module's or the process's.
    pub(crate) is_a_leans: AtomicBool,
    /// [`List::most`], for who doesn't have the lock.
    pub(crate) most: AtomicUsize,
    /// [`Queue::running`], where [`Queue::word`] is open; or [`NOT_YET`].
    runs: AtomicI64,
    /// [`Queue::tasks`], as of when the lock was given back last.
    had: AtomicI64,
    moves: Apart<Moves>,
    askers: Apart<Askers>,
    /// How many of those a worker's thread runs, as far as the workers know ([`Pool`]): one that ends a task tells them after that.
    pub(crate) sit: AtomicI64,
    /// How many places there are in [`List::gone`].
    any_gone: AtomicUsize,
    any_graves: AtomicBool,
    slots: OnceLock<Box<[Slot]>>,
    /// The tasks that found their slots full, by their places, and how many.
    map: Mutex<FxHashMap<u64, usize>>,
    more: AtomicUsize,
    list: Mutex<List>,
}

impl Queue {
    pub(crate) fn new(id: u64, places: u32) -> Arc<Queue> {
        let list = List {
            is_open: true,
            places: i64::from(places),
            most: i64::from(places),
            ..List::default()
        };
        Arc::new(Queue {
            id,
            word: Apart(AtomicU64::new(OPEN)),
            free: Apart(AtomicU64::new(OPEN)),
            head: Apart(AtomicU64::new(0)),
            is_left: AtomicBool::new(false),
            is_a_leans: AtomicBool::new(false),
            most: AtomicUsize::new(places as usize),
            runs: AtomicI64::new(0),
            had: AtomicI64::new(0),
            moves: Apart::default(),
            askers: Apart::default(),
            sit: AtomicI64::new(0),
            any_gone: AtomicUsize::new(0),
            any_graves: AtomicBool::new(false),
            slots: OnceLock::new(),
            map: Mutex::default(),
            more: AtomicUsize::new(0),
            list: Mutex::new(list),
        })
    }

    /// The lock, with all that it guards.
    fn opens(&self) -> MutexGuard<'_, List> {
        let mut l = lock(&self.list);
        if !l.is_open {
            // (nobody finds the word open beside what was so when it was closed)
            self.runs.store(NOT_YET, SC);
            if core::mem::take(&mut l.is_free) {
                let w = Free(self.free.0.swap(OPEN, SC));
                (l.places, l.idle) = (w.places() as i64, w.idle() as i64);
                l.is_open = true;
                self.runs.store(l.most - l.places, SC);
                return l;
            }
            let w = Word(self.word.0.swap(OPEN, SC));
            l.tail = whole(w.next(), self.head.0.load(SC));
            l.queued = w.over().max(0);
            // (who begins is idle no more, and who ends a task is, if there's none for him)
            let places = (-w.over()).max(0);
            l.idle += places - l.places;
            l.places = places;
            l.is_open = true;
            self.runs.store(l.most - l.places, SC);
        }
        l
    }

    /// The caller gives the lock back. Where one number says who begins ([`Word`]), others need it no more. (What they've added to the word meanwhile was
    /// void.)
    fn closes(&self, mut l: MutexGuard<'_, List>) {
        let runs = l.most - l.places;
        self.had.store(runs.max(0) + l.queued + l.many(), SC);
        self.runs.store(runs, SC);
        let is_far = l.tail.saturating_sub(self.head.0.load(SC)) >= 1 << 35;
        let has_idle = (0..=l.idle).contains(&l.places) && !l.is_over;
        // (no more may ever begin than workers are made, so the number stays between -`MANY` and what's queued)
        let fits = l.most <= MANY && l.queued < MANY && !is_far;
        if has_idle && l.many() == 0 && fits {
            debug_assert!(l.queued == 0 || l.places == 0);
            l.is_open = false;
            self.word
                .0
                .store(Word::new(l.tail, l.queued - l.places).0, SC);
        } else if l.places > l.idle
            && l.queued == 0
            && l.many() == 0
            && !l.is_over
            && l.most <= MANY
        {
            (l.is_open, l.is_free) = (false, true);
            self.free.0.store(Free::new(l.places, l.idle).0, SC);
        }
    }

    /// How many of its tasks have begun and neither ended nor wait for another one: all that somebody has done who has told the workers since is in it.
    /// (Without the lock: whoever asks has the workers'.)
    pub(crate) fn running(&self) -> i64 {
        let mut waits = slean_base::sync::Spinning::new();
        loop {
            let w = Free(self.free.0.load(SC));
            if !w.is_open() {
                return self.most.load(SC) as i64 - w.places() as i64;
            }
            let w = Word(self.word.0.load(SC));
            if !w.is_open() {
                return self.most.load(SC) as i64 + w.over().min(0);
            }
            match self.runs.load(SC) {
                NOT_YET => waits.pause(),
                n => return n,
            }
        }
    }

    /// (before any task is queued)
    pub(crate) fn may_have(&self, places: u32) {
        self.is_a_leans.store(true, SC);
        self.most.store(places as usize, SC);
        let mut l = self.opens();
        let was = core::mem::replace(&mut l.most, i64::from(places));
        l.places += i64::from(places) - was;
        self.closes(l);
    }

    fn slot(&self, place: u64) -> &Slot {
        let slot = || Slot {
            task: AtomicPtr::new(null_mut()),
            place: AtomicU64::new(0),
        };
        let all = self
            .slots
            .get_or_init(|| std::iter::repeat_with(slot).take(SLOTS).collect());
        &all[slot_of(place)]
    }

    fn put(&self, place: u64, t: T) {
        let place = low(place);
        let slot = self.slot(place);
        let empty =
            (slot.task).compare_exchange(null_mut(), t, Ordering::Acquire, Ordering::Relaxed);
        if empty.is_ok() {
            return slot.place.store(place + 1, Ordering::Release);
        }
        lock(&self.map).insert(place, t.addr());
        self.more.fetch_add(1, SC);
    }

    fn read(&self, place: u64) -> T {
        let place = low(place);
        let slot = self.slot(place);
        let mut waits = slean_base::sync::Spinning::new();
        loop {
            if slot.place.load(Ordering::Acquire) == place + 1 {
                slot.place.store(0, Ordering::Relaxed);
                return slot.task.swap(null_mut(), Ordering::AcqRel);
            }
            if self.more.load(Ordering::Acquire) > 0
                && let Some(t) = lock(&self.map).remove(&place)
            {
                self.more.fetch_sub(1, SC);
                return t as T;
            }
            waits.pause();
        }
    }

    /// The next living one's place, for a claim. It's drawn at once, dead ones and all: who kills a task waits, with its lock held, until all
    /// that's claimed is drawn, and a claim's thread may wait for just that lock.
    fn draws(&self, list: Option<&mut List>) -> u64 {
        let mut mine = None;
        let l = match list {
            Some(l) => l,
            None => {
                let place = self.head.0.fetch_add(1, SC);
                // (whoever kills one says so before anybody can claim behind it)
                if self.any_gone.load(SC) == 0 {
                    return place;
                }
                let l = mine.insert(lock(&self.list));
                if !self.is_gone(l, place) {
                    return place;
                }
                l
            }
        };
        loop {
            let place = self.head.0.fetch_add(1, SC);
            if !self.is_gone(l, place) {
                return place;
            }
        }
    }

    /// Whether nobody runs what has that place, which the caller has drawn. (Its memory is freed by a thread that holds no lock.)
    fn is_gone(&self, l: &mut List, place: u64) -> bool {
        let is = l.gone.remove(&place);
        if is {
            self.any_gone.store(l.gone.len(), SC);
            l.graves.push(place);
            self.any_graves.store(true, Ordering::Release);
        }
        is
    }

    /// The task that was claimed. (The caller holds no lock.)
    pub(crate) fn takes(&self, claim: Claim) -> T {
        if self.any_graves.load(Ordering::Relaxed) {
            let all = {
                let mut l = lock(&self.list);
                self.any_graves.store(false, Ordering::Relaxed);
                std::mem::take(&mut l.graves)
            };
            all.into_iter()
                .for_each(|place| crate::task::was_killed(self.read(place)));
        }
        match claim {
            Claim::Urgent(t) => t as T,
            Claim::Place(place) => self.read(place),
        }
    }

    /// How many of its tasks are queued or have a place, where one number says so without the lock.
    fn counted(&self) -> Option<i64> {
        let most = self.most.load(SC) as i64;
        let (f, w) = (Free(self.free.0.load(SC)), Word(self.word.0.load(SC)));
        match (f.is_open(), w.is_open()) {
            (false, _) => Some(most - f.places() as i64),
            (_, false) => Some(most + w.over()),
            _ => None,
        }
    }

    /// How many of its tasks are queued, or have begun and don't wait for another one, for who holds no lock and takes none: as it is, or,
    /// while somebody has the lock, as it was when that was given back last.
    pub(crate) fn tasks(&self) -> usize {
        let had = || self.had.load(SC);
        self.counted().unwrap_or_else(had).max(0) as usize
    }

    /// How many of its tasks go on, as it is now: those that are queued or have a place, with those that waited and are about to go on, and without those that rest ([`Queue::rests`]) or ask in vain
    /// ([`Queue::asks_in_vain`]).
    pub(crate) fn busy(&self) -> usize {
        self.goes_by(|rest, in_vain| rest + in_vain)
    }

    /// The same with those that ask in vain: they sleep or compute, and end by themselves, for all that's known.
    pub(crate) fn at_work(&self) -> usize {
        self.goes_by(|rest, _| rest)
    }

    /// How many of them are queued or have a place.
    fn has_begun_or_will(&self) -> i64 {
        // (not [`Queue::tasks`]: whoever has the lock may only look, and others have ended since it was given back last)
        let with_the_lock = || {
            let l = self.opens();
            let n = l.queued + l.many() + (l.most - l.places).max(0);
            self.closes(l);
            n
        };
        self.counted().unwrap_or_else(with_the_lock)
    }

    /// How many of its tasks go on, where `less` says how many of those that are queued or have a place don't, by how many rest and how many ask in vain. It's never fewer: whoever has another one go on says
    /// so while he still counts himself (`told`, `woke`), one that has an answer says so as it goes on, and one that takes its place back is off `told` only once it has that. So where none of the three went up
    /// from the first look to the last one, none is missed. One that comes to rest meanwhile may be counted all the same: it looks itself after that ([`Queue::looks`]).
    fn goes_by(&self, less: fn(i64, i64) -> i64) -> usize {
        let m = &self.moves.0;
        let let_on = || [&m.told, &m.woke, &m.answered].map(|n| n.load(SC));
        loop {
            let before = let_on();
            let [told, woke, answered] = before;
            let on_their_way = told - m.went_on.load(SC);
            let less = less(m.fell.load(SC) - woke, m.in_vain.load(SC) - answered);
            let n = self.has_begun_or_will();
            if let_on() == before {
                return (n + on_their_way - less).max(0) as usize;
            }
        }
    }

    /// One of its tasks that has given up its place may go on: said before whoever lets it is counted out. (Or it goes on without one: `crate::task::blocking`, and a task that has a thread of its own.)
    pub(crate) fn goes_on(&self) {
        self.moves.0.told.fetch_add(1, SC);
    }

    /// It has gone on, and its place back.
    pub(crate) fn has_gone_on(&self) {
        self.moves.0.went_on.fetch_add(1, SC);
    }

    /// One that went on without a place does so no longer: it's over, or counted in the queue from before that.
    pub(crate) fn is_through(&self) {
        self.has_gone_on();
        self.has_come_to_rest();
    }

    /// One of its tasks sleeps until another one wakes it, and keeps its place.
    pub(crate) fn rests(&self) {
        self.moves.0.fell.fetch_add(1, SC);
        self.has_come_to_rest();
    }

    /// That one is woken: said once for each [`Queue::rests`], before whoever wakes it is counted out, and maybe before it sleeps.
    pub(crate) fn wakes(&self) {
        self.moves.0.woke.fetch_add(1, SC);
    }

    /// One of its tasks goes on, and asks in vain for what another one may change ([`crate::task::asks_in_vain`]).
    pub(crate) fn asks_in_vain(&self) {
        self.moves.0.in_vain.fetch_add(1, SC);
        self.has_come_to_rest();
    }

    /// It does so no longer.
    pub(crate) fn has_an_answer(&self) {
        self.moves.0.answered.fetch_add(1, SC);
    }

    /// spec 010 FR128: `f`, given the calling thread as one who is told as soon as none of its tasks goes on: none is queued, and each that has begun has ended or sleeps until another one wakes it.
    /// Nobody looks from time to time: whoever comes to rest looks if somebody asks. (He counts himself out and then looks for those who ask, and who asks says so and then counts: so one of the
    /// two sees the other.)
    ///
    /// With `after`, what's so already doesn't count: he's told once a task has come to rest after so many did, and none goes on then. Beside `f`'s answer: how many had as he was told, if he was.
    pub(crate) fn asks<R>(
        &self,
        after: Option<u64>,
        f: impl FnOnce(&Asker) -> R,
    ) -> (R, Option<u64>) {
        let me = Arc::new(Asker {
            thread: std::thread::current(),
            is_told: AtomicBool::new(false),
            after,
            at: AtomicU64::new(0),
        });
        lock(&self.askers.0.all).push(me.clone());
        self.askers.0.many.fetch_add(1, SC);
        self.looks();
        let r = f(&me);
        self.askers.0.many.fetch_sub(1, SC);
        lock(&self.askers.0.all).retain(|a| !Arc::ptr_eq(a, &me));
        let is_told = me.is_told.load(SC);
        if is_told {
            // (it may be no task's, and another one may have asked meanwhile. No task has come to rest by that.)
            self.has_gone_on();
            self.looks();
        }
        (r, is_told.then(|| me.at.load(SC)))
    }

    /// From now on, until [`Queue::counts_no_rests`], it's counted how often a task comes to rest: for who asks again and again ([`Queue::asks`]), so that he hears of each that did between two times.
    pub(crate) fn counts_rests(&self) {
        self.askers.0.many.fetch_add(1, SC);
    }

    pub(crate) fn counts_no_rests(&self) {
        self.askers.0.many.fetch_sub(1, SC);
    }

    /// One of its tasks has ended, has come to rest, or died in the queue: those who ask are told if none goes on now.
    pub(crate) fn has_come_to_rest(&self) {
        if self.askers.0.many.load(SC) > 0 {
            // (after it was counted out: whoever finds that nobody goes on, and not this, leaves it to this thread)
            self.askers.0.rests.fetch_add(1, SC);
            self.looks();
        }
    }

    /// Those who ask are told if none of its tasks goes on now. (Once its session has ended none does for anybody.)
    fn looks(&self) {
        let nobody = || self.is_left() || self.busy() == 0;
        if self.askers.0.many.load(SC) == 0 || !nobody() {
            return;
        }
        // (and once more, now that nobody else begins to ask: whoever has asked since then hears of what's so by now)
        let askers = lock(&self.askers.0.all);
        // (read before that: one that comes to rest meanwhile counts for the next time, too)
        let rests = self.askers.0.rests.load(SC);
        if nobody() {
            let hears = |a: &&Arc<Asker>| {
                let is_new = self.is_left() || a.after.is_none_or(|n| rests > n);
                is_new && !a.is_told.load(SC)
            };
            for asker in askers.iter().filter(hears) {
                // (he goes on from now on, whatever he is, and may say that he's through with it as soon as he knows)
                self.goes_on();
                asker.at.store(rests, SC);
                asker.is_told.store(true, SC);
                asker.thread.unpark();
            }
        }
    }

    /// One step of Lean's: `new` were queued in it, dead ones with them, and the caller does `how`. After it nothing is queued beside an idle worker
    /// that may run. What was claimed for others, and for the caller, places not drawn yet.
    fn claims(&self, l: &mut List, new: i64, how: How) -> (Vec<Claim>, i64, Option<Claim>) {
        let mut above = l.many();
        if how == How::Waits {
            l.places += 1;
            l.idle += i64::from(l.idle == 0 && !l.is_over);
        }
        if l.idle == 0 && !l.is_over {
            l.idle += new.min(l.places).max(0);
        }
        let begins = (l.queued + above).min(l.idle).min(l.places.max(0));
        let first = begins.min(above);
        l.idle -= begins;
        l.places -= begins;
        above -= first;
        l.queued -= begins - first;
        let mut own = None;
        if how == How::Ends {
            l.places += 1;
            if l.places > 0 && above + l.queued > 0 {
                own = Some(above > 0);
                l.places -= 1;
                l.queued -= i64::from(above == 0);
            } else if !l.is_over {
                l.idle += 1;
            }
        }
        // (the caller gets the most urgent one: he's there)
        let own = own.map(|is_urgent| match is_urgent {
            true => Claim::Urgent(l.first().expect("counted")),
            false => Claim::Place(0),
        });
        let urgent = |_| Claim::Urgent(l.first().expect("counted"));
        ((0..first).map(urgent).collect(), begins - first, own)
    }

    /// `n` more of those that others have claimed get their places: from here on they have begun.
    fn begin(&self, others: &mut Vec<Claim>, n: i64, l: &mut List) {
        for c in &*others {
            if let Claim::Urgent(t) = c {
                crate::task::is_at(*t as T, Where::Claimed);
            }
        }
        others.extend((0..n).map(|_| Claim::Place(self.draws(Some(l)))));
    }

    /// All in one step where one number says who begins ([`Word`]): the first place of `n` that are queued; how many begin by that, for others; and
    /// whether the caller, if he ends a task, has his next one. None: nothing is done, and it goes by the lock.
    fn adds(&self, n: i64, how: How) -> Option<(u64, i64, bool)> {
        let ends = i64::from(how == How::Ends);
        if n > MANY_AT_ONCE {
            return None;
        }
        // (without a look before: the line would come twice)
        let w = Word(self.word.0.fetch_add(Word::adds(n, n - ends), SC));
        if w.is_open() {
            return None;
        }
        if w.over() >= MANY {
            self.closes(self.opens());
        }
        let others = n.min((-w.over()).max(0));
        Some((w.next(), others, ends > 0 && w.over() + n > 0))
    }

    /// The same where nothing is queued and [`Queue::free`] holds: `n` is queued by itself, or none. It has begun after that, and a caller who ends a task has
    /// it himself. None: as there.
    fn begins_at_once(&self, n: i64, how: How) -> Option<()> {
        let mut w = Free(self.free.0.load(SC));
        if w.is_open() || n > 1 {
            return None;
        }
        if n == 0 {
            // (his worker is idle now, and one more may begin)
            w = Free(self.free.0.fetch_add(MAY + IDLE, SC));
            return (!w.is_open()).then_some(());
        }
        loop {
            // (the worker whose task ends takes it, but one that's idle was woken for it, or made)
            let (places, idle) = (w.places(), w.idle());
            let next = match how {
                How::Ends if places == 0 || idle > 0 => return Some(()),
                How::Ends => Free::new(places as i64, 1),
                _ if places == 0 => return None,
                _ => Free::new(places as i64 - 1, idle.saturating_sub(1) as i64),
            };
            match self.free.0.compare_exchange_weak(w.0, next.0, SC, SC) {
                Ok(_) => return Some(()),
                Err(is) => w = Free(is),
            }
            if w.is_open() {
                return None;
            }
        }
    }

    /// These are queued; `stores` is done; and what was claimed for others is the pool's. The caller's next one, if he `Ends` a worker's task.
    pub(crate) fn hands(
        self: &Arc<Queue>,
        pool: &Pool,
        its: &Hands<'_>,
        how: How,
        stores: impl FnOnce(),
    ) -> Option<Claim> {
        let _held = slean_base::sync::holding();
        let n = its.ordinary.len() as i64;
        let new = n + its.urgent.len() as i64 + its.dead;
        if new == 0 && how == How::Queues {
            stores();
            return None;
        }
        if its.urgent.is_empty()
            && its.dead == 0
            && how != How::Waits
            && self.begins_at_once(n, how).is_some()
        {
            let claim = its.ordinary.first().map(|&t| {
                crate::task::is_at(t, Where::Claimed);
                Claim::Urgent(t.addr())
            });
            stores();
            if its.is_end {
                crate::task::owes();
            }
            if how == How::Ends {
                return claim;
            }
            pool.owes(self, claim.into_iter().collect());
            return None;
        }
        let added = match its.urgent.is_empty() && how != How::Waits {
            true => self.adds(n, how),
            false => None,
        };
        // (They're there once they're counted: one that was killed before would be counted all the same.)
        let says = |first: u64| {
            for (i, &t) in its.ordinary.iter().enumerate() {
                crate::task::is_at(t, Where::Place(low(first + i as u64)));
            }
        };
        let (first, mut others, mut own) = if let Some((first, others, has_one)) = added {
            says(first);
            stores();
            let draws = |_| Claim::Place(self.draws(None));
            let others: Vec<Claim> = (0..others).map(draws).collect();
            let own = has_one.then(|| draws(0));
            if its.is_end {
                crate::task::owes();
            }
            (first, others, own)
        } else {
            let mut l = self.opens();
            let first = l.tail;
            l.tail += n as u64;
            l.queued += n;
            for &(prio, t) in its.urgent {
                l.waits[prio as usize].push_back(t.addr());
                crate::task::is_at(t, Where::Listed);
            }
            let (mut others, more, mut own) = self.claims(&mut l, new, how);
            says(first);
            stores();
            self.begin(&mut others, more, &mut l);
            match own {
                Some(Claim::Urgent(t)) => crate::task::is_at(t as T, Where::Claimed),
                Some(Claim::Place(_)) => own = Some(Claim::Place(self.draws(Some(&mut l)))),
                None => {}
            }
            if its.is_end {
                crate::task::owes();
            }
            self.closes(l);
            (first, others, own)
        };
        if own.is_none() && how == How::Ends && !others.is_empty() {
            // (it was claimed for one that's idle. Which of them is it stays open, and this one is there: the other one goes on sleeping)
            own = Some(others.remove(0));
        }
        if !others.is_empty() {
            pool.owes(self, others);
        }
        for (i, &t) in its.ordinary.iter().enumerate() {
            self.put(first + i as u64, t);
        }
        own
    }

    pub(crate) fn is_left(&self) -> bool {
        self.is_left.load(SC)
    }

    /// No worker is made any more, and none is held back: `idle` more of them than there are take what's queued. What begins by that, for others.
    fn is_over(&self, l: &mut List, idle: i64) -> Vec<Claim> {
        l.is_over = true;
        // (`most` with it, so that those that run stay counted)
        l.most += 1 << 40;
        l.places += 1 << 40;
        l.idle += idle;
        let (mut others, more, _) = self.claims(l, 0, How::Queues);
        self.begin(&mut others, more, l);
        others
    }

    /// The process ends, and `says` is done in that step. (Whoever has queued something and doesn't find that said yet has done so before.) Those of
    /// Lean's workers that have nothing to do take what's queued, for the caller, or leave. So what's queued beyond that, or later, begins as tasks end.
    pub(crate) fn ends(&self, says: impl FnOnce()) -> Vec<Claim> {
        let mut l = self.opens();
        says();
        let others = self.is_over(&mut l, 0);
        l.idle = 0;
        self.closes(l);
        others
    }

    /// Its session has ended: all that nobody has begun, for the caller; and its tasks take nobody's processor.
    pub(crate) fn leaves(self: &Arc<Queue>, pool: &Pool, starts: Starts<'_>) -> Vec<Claim> {
        let mut l = self.opens();
        if core::mem::replace(&mut l.is_left, true) {
            return Vec::new();
        }
        self.is_left.store(true, SC);
        let mut others = self.is_over(&mut l, 1 << 40);
        self.closes(l);
        self.looks();
        others.extend(pool.lets_go_of(self, starts));
        others
    }

    pub(crate) fn begins_to_wait(self: &Arc<Queue>, pool: &Pool) {
        self.hands(pool, &Hands::default(), How::Waits, || ());
        self.has_come_to_rest();
    }

    pub(crate) fn wait_is_over(&self) {
        let mut l = self.opens();
        l.places -= 1;
        self.closes(l);
    }

    /// Whether the queued task `t` has begun, whose lock the caller holds. None: it's on its way, or claimed, and its place about to be drawn.
    pub(crate) fn has_begun(&self, t: T) -> Option<bool> {
        let p = match crate::task::is_where(t) {
            Where::OnItsWay => return None,
            Where::Claimed | Where::Nowhere => return Some(true),
            Where::Listed => {
                let _list = lock(&self.list);
                let is_listed = crate::task::is_where(t) == Where::Listed;
                return is_listed.then_some(false);
            }
            Where::Place(p) => p,
        };
        let head = self.head.0.load(SC);
        let p = whole(p, head);
        if head > p {
            return Some(true);
        }
        // (in this order: whoever kills one says so before others can count it)
        let is_any_gone = self.any_gone.load(SC) > 0;
        let w = Word(self.word.0.load(SC));
        let (tail, queued, gone) = match is_any_gone || w.is_open() {
            false => (whole(w.next(), head), w.over().max(0), 0),
            true => {
                let l = self.opens();
                let r = (l.tail, l.queued, l.gone.range(p..).count());
                self.closes(l);
                r
            }
        };
        (tail as i64 - p as i64 - gone as i64 <= queued).then_some(false)
    }

    /// The last reference to the queued task `t` is gone: whether it never runs. Then its closure is taken by `takes`, and an urgent one is in no list
    /// any more. Else it has begun. (Whoever drops one that's claimed waits until its place is drawn, and one that's on its way until it's counted.)
    pub(crate) fn kills(&self, t: T, prio: usize, takes: impl FnOnce()) -> bool {
        let mut waits = slean_base::sync::Spinning::new();
        loop {
            match crate::task::is_where(t) {
                Where::OnItsWay => {}
                Where::Claimed | Where::Nowhere => return false,
                Where::Listed => {
                    let mut l = self.opens();
                    let is_listed = crate::task::is_where(t) == Where::Listed;
                    if is_listed {
                        l.waits[prio].retain(|x| *x != t.addr());
                        takes();
                    }
                    self.closes(l);
                    return is_listed;
                }
                Where::Place(p) => {
                    let head = self.head.0.load(SC);
                    let p = whole(p, head);
                    if head > p {
                        return false;
                    }
                    let mut l = self.opens();
                    let gone = l.gone.range(p..).count();
                    if l.tail as i64 - p as i64 - gone as i64 <= l.queued {
                        takes();
                        l.gone.insert(p);
                        self.any_gone.store(l.gone.len(), SC);
                        l.queued -= 1;
                        self.closes(l);
                        return true;
                    }
                    self.closes(l);
                }
            }
            waits.pause();
        }
    }
}

impl Drop for Queue {
    /// (dead ones lie there until somebody draws their places)
    fn drop(&mut self) {
        let l = std::mem::take(&mut *lock(&self.list));
        for place in l.graves.into_iter().chain(l.gone) {
            crate::task::was_killed(self.read(place));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR128: a task comes to rest while another thread has the queue's lock, and is the last one. What can be read without the lock is from before two others ended: so it goes by the lock, and
    /// whoever asks is told.
    #[test]
    fn who_comes_to_rest_beside_who_has_the_lock_counts() {
        let queue = Queue::new(0, 4);
        queue.closes(queue.opens());
        (0..3).for_each(|_| queue.begins_at_once(1, How::Queues).expect("closed"));
        queue.closes(queue.opens());
        (0..2).for_each(|_| queue.begins_at_once(0, How::Ends).expect("closed"));
        assert_eq!((queue.had.load(SC), queue.busy()), (3, 1));
        queue.asks(None, |me| {
            assert!(!me.is_told.load(SC), "one goes on");
            let looks = queue.opens();
            let its = queue.clone();
            let rests = slean_base::thread::spawn(move || its.rests());
            // (it has said so, and has had time to look)
            while queue.moves.0.fell.load(SC) == 0 {
                std::thread::yield_now();
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
            queue.closes(looks);
            rests.join().unwrap();
            assert!(me.is_told.load(SC), "nobody goes on");
        });
        // (the one that was told goes on until it's through with that)
        assert_eq!(queue.busy(), 0);
        queue.wakes();
        assert_eq!(queue.busy(), 1);
    }
}
