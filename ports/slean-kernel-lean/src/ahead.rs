//! Theorems checked beside one another (spec 014 FR107).
//!
//! A file's declarations get into its environment one after another, and each check waits for the one before it. But Lean hands a
//! theorem over as soon as it's elaborated ([`ask`]). Where the checks are the slower part, theorems stand in a row that could be
//! checked side by side. So while one is checked in its turn, others check some of those that wait, in the same environment
//! ([`Theorems::help`]): that has every constant that an earlier check of the file has accepted. A yes is kept with all that its check asked
//! of the environment ([`Asked`]). When the theorem's turn comes, it stands for the check if the environment has the very same constants by
//! then ([`turn`]). Whatever else came of it is forgotten, and the theorem is checked in its turn.
//!
//! So nothing is said, and no environment made, that wouldn't be with each check in its turn: `proofs/kernel-beside`.
//!
//! **And nobody is held up by it.** A check may take any time, or never end, and in stock Lean it begins in its turn alone. So whoever checks ahead is no task of Lean's: that would take
//! a worker which stock Lean has for the file's own tasks, and with as many endless checks as workers a file stood still. He's a thread of slean's own, and has no place among
//! those either ([`desks::without_a_place`]), since a build's modules need theirs. And a turn that waits for him keeps its worker, as in stock Lean, where it checks.

use crate::environment::{Environment, Imports};
use crate::interrupt::{self, Scopes};
use crate::open::Open;
use crate::records::{Read, Record, Records};
use lean_obj::session::SessionLocal;
use lean_obj::{Obj, Shared};
use lean_types::lean::declaration::{Declaration, DeclarationView};
use slean_base::concurrency;
use slean_base::desks::{self, Kind};
use slean_base::hash::Digest;
use slean_base::hash::table::FxHashMap;
use slean_base::regions;
use slean_base::sync::{Condvar, Mutex, MutexGuard, OnceLock};
use slean_kernel::nbe::{Claim, Gate};
use std::collections::VecDeque;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// What a yes comes with: what the kernel read of the declaration's constants, and what's to be asked of them yet.
type Yes = (Vec<Read>, Option<Arc<Open>>);

/// A check: the kernel's yes to a declaration in an environment, or `None`, whatever else it came to ([`crate::nbe_bridge::yes`]).
type Check = fn(&Environment, &Declaration) -> Option<Yes>;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// What a check asked its environment for: constants of the file's own, by the fingerprints of their names, and what was there. (The
/// imported ones are the same wherever the imports are.)
#[derive(Default)]
pub(crate) struct Asked(Mutex<Notes>);

#[derive(Default)]
struct Notes {
    of: FxHashMap<Digest, Option<Arc<Record>>>,
    /// Somebody looked at all of them, so an answer holds in no other environment.
    all: bool,
    /// Constants that the declaration names and that aren't there yet.
    missing: Vec<Digest>,
    /// It had to stop for the memory, at so many bytes.
    put_off: Option<usize>,
}

impl Asked {
    /// The environment was asked for the constant `name`, and had `found`.
    pub(crate) fn note(&self, name: Digest, found: Option<&Arc<Record>>) {
        let mut notes = lock(&self.0);
        notes.of.entry(name).or_insert_with(|| found.cloned());
    }

    /// The environment was asked for all that it has.
    pub(crate) fn all(&self) {
        lock(&self.0).all = true;
    }

    /// The check had to stop for the memory, where it says at how many bytes.
    pub(crate) fn ends(&self, put_off: Option<usize>) {
        lock(&self.0).put_off = put_off;
    }

    /// The declaration names the constant `name`, which isn't there: its check comes to nothing, and stops.
    pub(crate) fn lacks(&self, name: Digest) {
        interrupt::give_up(true);
        lock(&self.0).missing.push(name);
    }
}

/// A yes that was found ahead of its turn.
pub(crate) struct Found {
    /// The imported constants of the environment that it was found in ([`Imports::imports_identity`]).
    imports: Shared<Obj>,
    asked: FxHashMap<Digest, Option<Arc<Record>>>,
    pub(crate) says: Yes,
}

impl Found {
    /// Whether the check says the same in `env`: that one has each constant that was asked for, the very same, and none where there was none.
    fn holds_in(&self, env: &Environment) -> bool {
        let same = |(n, was): (&Digest, &Option<Arc<Record>>)| match (env.own().get(n), was) {
            (Some(r), Some(was)) => Arc::ptr_eq(r, was),
            (r, was) => r.is_none() && was.is_none(),
        };
        env.imports_identity().ptr_eq(self.imports.get()) && self.asked.iter().all(same)
    }
}

/// How far a theorem's check is.
enum State {
    /// Nobody is at it. It's to be begun once the environment has each of these, and, where its check had to stop for the memory at so many bytes (0: it
    /// never had to), once there's room for what it needs ([`Gate::claim`]).
    Waits(Vec<Digest>, usize),
    /// Somebody is at it.
    AtWork,
    /// Its turn has to decide.
    Nothing,
    Found(Found),
}

impl State {
    /// Whether it can be begun in an environment of the constants `own`.
    fn is_ready(&self, own: &Records) -> bool {
        matches!(self, State::Waits(names, _) if names.iter().all(|n| own.get(n).is_some()))
    }
}

/// A theorem that waits for its turn, and the limits that its check has then.
struct Waiting {
    /// Its number among those of all sessions, in the order in which they were handed over.
    number: usize,
    decl: Shared<Declaration>,
    limits: [usize; 2],
    cancel_tk: Option<Shared<Obj>>,
    check: Check,
    state: Mutex<State>,
    /// Somebody who was at it isn't any more.
    done: Condvar,
    /// Nobody waits for who is at it any more.
    left: AtomicBool,
}

impl Waiting {
    /// At how many bytes its check had to stop, if somebody may begin it, now or later ([`State::Waits`]).
    fn reached(&self) -> Option<usize> {
        match *lock(&self.state) {
            State::Waits(_, reached) => Some(reached),
            _ => None,
        }
    }

    /// Whether somebody may begin it, now or later.
    fn is_open(&self) -> bool {
        self.reached().is_some()
    }

    /// Whether it can be begun in an environment of the constants `own`.
    fn is_ready(&self, own: &Records) -> bool {
        lock(&self.state).is_ready(own)
    }

    /// Begins it, if it can be begun there and `gate` has room for it: its claim. (By one look: its turn, which waited for somebody who was at it, can
    /// go on in between, and then it was checked twice.)
    fn begins(&self, own: &Records, gate: &Gate) -> Option<Claim> {
        let mut state = lock(&self.state);
        let claim = match &*state {
            State::Waits(_, reached) if state.is_ready(own) => gate.claim(self.number, *reached)?,
            _ => return None,
        };
        *state = State::AtWork;
        Some(claim)
    }

    /// Its turn has come: nobody begins it from now on, and what was found is in its state, unless somebody is at it.
    fn comes(&self) {
        let mut state = lock(&self.state);
        if matches!(*state, State::Waits(..)) {
            *state = State::Nothing;
        }
    }

    /// What its check in `env` comes to, before its turn, with this claim.
    fn check(self: &Arc<Self>, env: &Environment, claim: Claim) -> State {
        let asked = Arc::new(Asked::default());
        let cancel_tk = self.cancel_tk.as_ref().map(Shared::get);
        let scopes = Scopes::new(self.limits[0], self.limits[1], cancel_tk);
        AHEAD.set(Some(Ahead {
            of: self.clone(),
            claim: Some(claim),
        }));
        // (whoever waits for it is told in any case)
        let check = || (self.check)(&env.asking(asked.clone()), self.decl.get());
        let says = std::panic::catch_unwind(std::panic::AssertUnwindSafe(check));
        drop(AHEAD.take());
        drop(scopes);
        interrupt::give_up(false);
        let notes = std::mem::take(&mut *lock(&asked.0));
        match says {
            Ok(Some(says)) if !notes.all => State::Found(Found {
                imports: Shared::new(env.imports_identity()),
                asked: notes.of,
                says,
            }),
            _ if !notes.missing.is_empty() => State::Waits(notes.missing, 0),
            _ => (notes.put_off).map_or(State::Nothing, |at| State::Waits(vec![], at)),
        }
    }

    /// What was found of it, now that its turn has come ([`Waiting::comes`]). Somebody may be at it: that's waited for, unless the turn goes by
    /// nothing of it.
    fn found(&self, alone: bool) -> Option<Found> {
        let is_at_work = |s: &mut State| matches!(s, State::AtWork);
        let mut state = lock(&self.state);
        if is_at_work(&mut state) {
            if alone {
                self.left.store(true, Ordering::Relaxed);
                return None;
            }
            // (It keeps its worker and its processor: whoever is at it has neither, and computes in its place. A program can tell whether another task gets that worker.)
            let wait = || self.done.wait_while(state, is_at_work);
            state = gate()
                .waiting(self.number, wait)
                .unwrap_or_else(|e| e.into_inner());
        }
        match std::mem::replace(&mut *state, State::Nothing) {
            State::Found(found) => Some(found),
            _ => None,
        }
    }
}

/// The check that this thread makes ahead of its turn.
struct Ahead {
    of: Arc<Waiting>,
    /// Until the kernel has it ([`claim`]).
    claim: Option<Claim>,
}

thread_local! {
    static AHEAD: std::cell::RefCell<Option<Ahead>> = const { std::cell::RefCell::new(None) };
    /// The theorem's check that this thread is at.
    static SINCE: std::cell::Cell<Option<Since>> = const { std::cell::Cell::new(None) };
}

slean_base::noted! {
    /// The check that this thread makes ahead of its turn, and since when it makes one, noted before an evaluation (`slean_base::scoped`).
    pub fn note { ahead: none(AHEAD), since: empty(SINCE) }
}

/// How long a check has gone on, but for what it read constants for ([`reading`]): that's what whoever makes one with a store that hasn't got them
/// pays, and says nothing of the others.
#[derive(Clone, Copy)]
struct Since {
    /// When it began, and later by what it has read for.
    began: Instant,
    /// When it said last that it goes on ([`goes_on`]), the same.
    said: Instant,
    read: Duration,
    /// The bytes that it held at its end ([`holds`]).
    holds: Option<usize>,
}

/// A theorem's check that this thread makes, for as long as it lives. (It may be inside another one: code that runs in the middle of a check can add a
/// theorem. That one goes on after it.)
struct Checking(Option<Since>);

impl Checking {
    fn begins() -> Checking {
        let now = Instant::now();
        Checking(SINCE.replace(Some(Since {
            began: now,
            said: now,
            read: Duration::ZERO,
            holds: None,
        })))
    }

    /// What it held at its end, where it came to one.
    fn held(&self) -> Option<usize> {
        SINCE.get().expect("this check's").holds
    }

    /// What it took so far, and what it read for beside that.
    fn took(&self) -> [Duration; 2] {
        let since = SINCE.get().expect("this check's");
        [since.began.elapsed(), since.read]
    }
}

/// This thread's check holds `bytes` at its end.
pub(crate) fn holds(bytes: usize) {
    SINCE.set(SINCE.get().map(|since| Since {
        holds: Some(bytes),
        ..since
    }));
}

impl Drop for Checking {
    fn drop(&mut self) {
        SINCE.set(self.0);
    }
}

/// What `read` gives, which reads a constant for this thread's check.
pub(crate) fn reading<T>(read: impl FnOnce() -> T) -> T {
    let from = SINCE.get().map(|since| (Instant::now(), since.read));
    let it = read();
    if let (Some((from, before)), Some(since)) = (from, SINCE.get()) {
        // (but for what was read within it, which is counted)
        let within = since.read.saturating_sub(before);
        let took = from.elapsed().saturating_sub(within);
        SINCE.set(Some(Since {
            began: since.began + took,
            said: since.said + took,
            read: since.read + took,
            ..since
        }));
    }
    it
}

/// This thread's check goes on, as it says from time to time. Once it has taken what makes a helper worth its task, those that wait may take as
/// long. While nobody has seen what they take, all get their helpers. Else there's one more for each such time: twice as many each time where they
/// all are long ones, and hardly any where this is the only one.
pub(crate) fn goes_on() {
    if let Some(since) = SINCE.get()
        && since.said.elapsed() >= WORTH
    {
        let theorems = THEOREMS.get();
        let mut row = theorems.row();
        if since.said.elapsed() >= row.worth_of_one() {
            let said = Instant::now();
            SINCE.set(Some(Since { said, ..since }));
            row.goes_on();
            theorems.begin(row);
        }
    }
}

/// Whether the check of this thread is made ahead of a turn that has come by now, and nobody waits for it; or that never comes, as the file is over.
pub(crate) fn is_left() -> bool {
    let is_so = |a: &Ahead| a.of.left.load(Ordering::Relaxed) || slean_rt::session::over();
    AHEAD.with(|a| a.borrow().as_ref().is_some_and(is_so))
}

/// For a check that's made ahead of its turn, which begins now: its claim on the memory that those have together.
pub(crate) fn claim() -> Option<Claim> {
    AHEAD.with(|a| a.borrow_mut().as_mut()?.claim.take())
}

/// The least that the waiting checks have to take together, by the last ones, for another helper to be worth its task.
const WORTH: Duration = Duration::from_millis(3);

/// How many times as long as a helper reads constants the checks take that it's begun for. (With less, a hundred helpers read the same constants
/// for a file whose theorems are short ones: 21 s of processor time for its 15. With more, nothing changes.)
const TIMES: u32 = 4;

/// What a check is taken to need as long as a session has made none. (The first one of a file may be a long one, and others wait.)
const UNKNOWN: Duration = Duration::from_millis(1);

/// The least that one is taken to need.
const LEAST: Duration = Duration::from_micros(10);

/// How many of the theorems that wait for a constant are asked at each turn whether it's there by now: the others wait behind these.
const LOOKED_AT: usize = 64;

/// What a check is taken to hold as long as a session has made none, and the least that it's taken to hold.
const HOLDS: [usize; 2] = [128 << 20, 32 << 20];

/// The helpers of all sessions, in one word: how many there are ([`A_HELPER`] each), and below that the bytes that they're taken to hold together.
static HELD: AtomicU64 = AtomicU64::new(0);

/// One helper in [`HELD`], above 256 TiB.
const A_HELPER: u64 = 1 << 48;

/// How many theorems were handed over in the process, whichever session's.
static COUNT: AtomicUsize = AtomicUsize::new(0);

/// What the checks that are made ahead may hold by what they've grown to, those of all sessions together. (One for each session let two files with large
/// proofs have three quarters of the memory each.)
fn gate() -> &'static Gate {
    static GATE: OnceLock<Gate> = OnceLock::new();
    GATE.get_or_init(Gate::for_run)
}

/// What the helpers of all sessions may be taken to hold together: a third of [`gate`]'s, and so a quarter of the memory that there would be without
/// them, for a check may hold more than the last ones did. (By the memory that there is now, or was a moment ago: whoever asks reads some files.)
fn part() -> usize {
    static LOOKED: Mutex<Option<Instant>> = Mutex::new(None);
    let mut looked = lock(&LOOKED);
    if looked.is_none_or(|at| at.elapsed() >= Duration::from_secs(1)) {
        gate().renew();
        *looked = Some(Instant::now());
    }
    gate().budget() / 3
}

/// What one helper's part of that is, until it's over or dropped. (A task that a session leaves behind never runs.)
struct Holds {
    /// It begins with a store that has no constants.
    is_new: bool,
    is_over: AtomicBool,
    bytes: usize,
    /// [`HELD`]
    all: &'static AtomicU64,
}

impl Holds {
    /// Those of up to `most` helpers with `each` bytes: so many that there are no more than `at_once` with those that `all` counts, and as many as `part` has room for beside them. By one
    /// step, since several sessions ask at the same time.
    fn of(
        all: &'static AtomicU64,
        most: usize,
        at_once: usize,
        each: usize,
        part: usize,
    ) -> Vec<Holds> {
        // (what the word has room for: nobody has as many threads, or as much memory)
        let (at_once, each, part) = (at_once.min(1 << 15), each.min(1 << 40), part.min(1 << 47));
        let fits = |all: u64| {
            let (there, held) = ((all / A_HELPER) as usize, (all % A_HELPER) as usize);
            // (one in any case: what the last checks held says nothing for certain of the next, and nobody would find out)
            let least = usize::from(there == 0);
            let has_room = (part.saturating_sub(held) / each.max(1)).max(least);
            most.min(at_once.saturating_sub(there)).min(has_room)
        };
        let took = all.try_update(Ordering::Relaxed, Ordering::Relaxed, |all| {
            Some(all + fits(all) as u64 * (A_HELPER + each as u64))
        });
        let one = || Holds {
            is_over: AtomicBool::new(false),
            is_new: false,
            bytes: each,
            all,
        };
        let took = took.map_or(0, fits);
        std::iter::repeat_with(one).take(took).collect()
    }

    fn is_over(&self) {
        if !self.is_over.swap(true, Ordering::Relaxed) {
            let its = A_HELPER + self.bytes as u64;
            self.all.fetch_sub(its, Ordering::Relaxed);
        }
    }
}

impl Drop for Holds {
    fn drop(&mut self) {
        self.is_over();
    }
}

/// How long the checks take at least that a helper is begun for, if it reads constants for `price`.
fn worth_what(price: Duration) -> Duration {
    WORTH.max(price * TIMES)
}

/// How many helpers have as much to do as makes one worth what it costs, `each`, where `open` theorems wait whose checks take `pace` each, by the
/// last ones.
fn worth(open: usize, pace: Duration, each: Duration) -> usize {
    let each = each.as_nanos().div_ceil(pace.as_nanos().max(1));
    open / usize::try_from(each).unwrap_or(usize::MAX)
}

/// How many helpers a session has at most, where somebody asks for a number (`SLEAN_TUNE=theorems-ahead`), whatever else the machine does.
fn most_ahead() -> Option<usize> {
    static MOST: OnceLock<Option<usize>> = OnceLock::new();
    *MOST.get_or_init(|| slean_base::tune("theorems-ahead"))
}

/// Puts `w` where it belongs among `waiting`, which are in the order in which they were handed over.
fn in_order(waiting: &mut VecDeque<Arc<Waiting>>, w: Arc<Waiting>) {
    let at = waiting.partition_point(|o| o.number < w.number);
    waiting.insert(at, w);
}

/// The theorems of a session that wait, and those who help with them.
#[derive(Default)]
struct Row {
    /// By the addresses of their declarations.
    all: FxHashMap<usize, Arc<Waiting>>,
    /// Those of them that somebody may begin, in the order in which they were handed over; and some that aren't open any more, since their turn
    /// has come.
    open: VecDeque<Arc<Waiting>>,
    /// Those whose checks had to stop for the memory, in that order: each is begun again once there's room for it.
    large: VecDeque<Arc<Waiting>>,
    /// Those that wait for a constant that they name, in that order, too.
    behind: VecDeque<Arc<Waiting>>,
    /// Those that somebody is at.
    at_work: Vec<Arc<Waiting>>,
    /// How many were handed over.
    count: usize,
    /// How many stayed when it was looked last whether each still has a turn to come.
    stayed: usize,
    /// What a theorem's check takes, by the last ones if there were any: about as many took longer as took less. (Their mean would say of a
    /// hundred short ones that they're long, as soon as one was.)
    pace: Option<Duration>,
    /// One more helper is worth its task, whatever the last ones took: a check is a long one ([`goes_on`]).
    one_more: bool,
    /// The bytes that one holds, by the last ones: at once more where one held more, and less by and by.
    holds: Option<usize>,
    /// The helpers that were begun and haven't ended.
    helpers: usize,
    /// How many there were at once at most: so many stores they left for those that come.
    stores: usize,
    /// What a helper read constants for, by the last ones, and by the last ones with a new store: at once more where one read for longer, and less
    /// by and by.
    price: [Duration; 2],
    /// How many processors had nothing to do when the system was asked last, less the helpers begun since, and when that was.
    idle: usize,
    looked: Option<Instant>,
    /// The environment of the turn that it is, or of the last one if some wait still.
    env: Option<(Shared<Obj>, Records)>,
    /// How many regions had been freed when the first of them came ([`regions::generation`]).
    freed: u64,
}

impl Row {
    /// Lets go of what's held. Where a region was freed since the first came, that may lie in it: then it's forgotten.
    fn let_go(&mut self) {
        let at_work = self.at_work.iter();
        at_work.for_each(|w| w.left.store(true, Ordering::Relaxed));
        let theorems = (
            std::mem::take(&mut self.all),
            std::mem::take(&mut self.open),
            std::mem::take(&mut self.large),
            std::mem::take(&mut self.behind),
        );
        regions::let_go(self.freed, (theorems, self.env.take()));
        self.freed = regions::generation();
        self.stores = 0;
    }

    /// Now and then: lets go of those that nobody else has any more, which never get their turn. (Not where a region is being freed: whoever asks next
    /// lets go of all, [`Theorems::row`].)
    fn tidies(&mut self) {
        if self.all.len() <= 2 * self.stayed + LOOKED_AT {
            return;
        }
        regions::letting_go(self.freed, |may_read| {
            if !may_read {
                return;
            }
            let has_turn = |w: &Arc<Waiting>| !w.decl.get().obj().is_likely_unshared();
            self.all.retain(|_, w| has_turn(w));
            self.open.retain(has_turn);
            self.large.retain(has_turn);
            self.behind.retain(has_turn);
            self.stayed = self.all.len();
        });
    }

    /// The first theorem that can be begun in an environment of the constants `own` and has room by `gate`, which is begun now, and its claim: one
    /// whose check had to stop before the others, and one that needs more than there is keeps nobody from beginning.
    fn next(&mut self, own: &Records, gate: &Gate) -> Option<(Arc<Waiting>, Claim)> {
        let mut large = self.large.iter().enumerate();
        let next = match large.find_map(|(k, w)| Some((k, w.begins(own, gate)?))) {
            Some((k, claim)) => (self.large.remove(k)?, claim),
            None => loop {
                let w = self.open.pop_front()?;
                if let Some(claim) = w.begins(own, gate) {
                    break (w, claim);
                }
                if w.is_open() {
                    self.behind.push_back(w);
                }
            },
        };
        self.at_work.push(next.0.clone());
        Some(next)
    }

    /// `w`, which somebody was at, came to `state`.
    fn put(&mut self, w: Arc<Waiting>, state: State) {
        self.at_work.retain(|other| !Arc::ptr_eq(other, &w));
        let is_left = w.left.load(Ordering::Relaxed);
        *lock(&w.state) = if is_left { State::Nothing } else { state };
        w.done.notify_all();
        match w.reached() {
            None => {}
            Some(0) => self.behind.push_back(w),
            Some(_) => in_order(&mut self.large, w),
        }
    }

    /// The next turn is one in `env`: some of those that wait for a constant may be begun there. Gives the environment of the turn before.
    fn comes(&mut self, env: (Shared<Obj>, Records)) -> Option<(Shared<Obj>, Records)> {
        for _ in 0..self.behind.len().min(LOOKED_AT) {
            let Some(w) = self.behind.pop_front() else {
                break;
            };
            if w.is_ready(&env.1) {
                in_order(&mut self.open, w);
            } else if w.is_open() {
                self.behind.push_back(w);
            }
        }
        self.env.replace(env)
    }

    /// How many more helpers the theorems that wait are worth, by the room that `gate` has.
    fn worth(&mut self, gate: &Gate) -> usize {
        // (those whose turn came before anybody began them are none any more)
        while self.open.front().is_some_and(|w| !w.is_open()) {
            self.open.pop_front();
        }
        self.large.retain(|w| w.is_open());
        if self.env.is_none() {
            return 0;
        }
        let open = self.open.len();
        // (one whose check had to stop for the memory is a long one, and worth a helper by itself. There's hardly ever any.)
        let reached: Vec<usize> = self.large.iter().filter_map(|w| w.reached()).collect();
        let large = match &reached[..] {
            [] => 0,
            reached => gate.fits(reached),
        };
        let pace = self.pace.unwrap_or(UNKNOWN);
        let free = self.helpers.saturating_sub(self.at_work.len());
        let one_more = std::mem::take(&mut self.one_more) && free < open;
        let more = |price| {
            let each = worth_what(price);
            // (a helper that's at a theorem goes on with these where one alone isn't worth a helper, and takes none where each is)
            let come = if pace < each { self.helpers } else { free };
            worth(open, pace, each).saturating_sub(come)
        };
        let [old, new] = self.price.map(more);
        let left = self.stores.saturating_sub(self.helpers);
        let more = new.max(old.min(left)).max(usize::from(one_more));
        more.max(large.saturating_sub(free))
    }

    /// What makes another helper worth its task.
    fn worth_of_one(&self) -> Duration {
        worth_what(self.price[usize::from(self.helpers >= self.stores)])
    }

    /// A check of this session goes on for longer than makes a helper worth its task.
    fn goes_on(&mut self) {
        match self.pace {
            None => self.pace = Some(WORTH),
            Some(_) => self.one_more = true,
        }
    }

    /// The helpers to begin now: as many as the theorems that wait are worth, on processors that have nothing to do, with memory for them, and no more of all sessions together than Lean's
    /// workers leave of the threads that the process was given (`-j n`).
    fn wants(&mut self) -> Vec<Holds> {
        let set = most_ahead();
        // (Where nobody is free to begin one they'd only lie there, and hold what a file has that's over by then. It's asked again at the next turn, and while a check goes on.)
        if set.is_none() && !desks::is_anybody_free() {
            return Vec::new();
        }
        let most = set.unwrap_or(concurrency::share().saturating_sub(1));
        let more = self.worth(gate()).min(most.saturating_sub(self.helpers));
        // (the answer is some system calls away: once in a while is enough)
        if more > 0 && self.looked.is_none_or(|at| at.elapsed() >= WORTH) {
            // (of the machine's)
            let idle = concurrency::idle(concurrency::processors()).unwrap_or(most);
            self.idle = set.map_or(idle, |_| usize::MAX);
            self.looked = Some(Instant::now());
        }
        let more = more.min(self.idle);
        if more == 0 {
            return Vec::new();
        }
        // (one word, which is asked each time: the workers have other tasks from one moment to the next)
        let left = match set {
            Some(_) => usize::MAX,
            None => slean_rt::task::workers_left().unwrap_or(usize::MAX),
        };
        let mut all = Holds::of(&HELD, more, left, self.each(), part());
        self.idle -= all.len();
        for holds in &mut all {
            self.helpers += 1;
            holds.is_new = self.helpers > self.stores;
            self.stores = self.stores.max(self.helpers);
        }
        all
    }

    /// What a check is taken to hold.
    fn each(&self) -> usize {
        let [unknown, least] = HOLDS;
        self.holds.map_or(unknown, |holds| holds.max(least))
    }

    /// A theorem's check took `time`, and held `bytes`, where that's known.
    fn took(&mut self, time: Duration, bytes: Option<usize>) {
        let by_half = |pace: Duration| if time > pace { pace * 2 } else { pace / 2 };
        self.pace = Some(self.pace.map_or(time, by_half).max(LEAST));
        if let Some(bytes) = bytes {
            self.held(bytes);
        }
    }

    /// One held `bytes`.
    fn held(&mut self, bytes: usize) {
        let less = self.holds.map_or(bytes, |holds| holds / 2 + bytes / 2);
        self.holds = Some(bytes.max(less));
    }

    /// A theorem's check had to stop for the memory after `time`, at `reached` bytes: it takes longer, and holds more.
    fn is_long(&mut self, time: Duration, reached: usize) {
        self.pace = self.pace.max(Some(time.max(LEAST)));
        self.held(2 * reached);
    }

    /// A helper is over that began with a new store, or with one that others had left (`is_new`), and read constants for `read`.
    fn ends(&mut self, read: Duration, is_new: bool) {
        let price = &mut self.price[usize::from(is_new)];
        *price = read.max(*price / 2);
        self.helpers -= 1;
        // (its thread's processor; there's no end of them where somebody asks for a number of helpers)
        self.idle = self.idle.saturating_add(1);
    }
}

impl Drop for Row {
    /// (With its session. What lies in a region that was freed is forgotten then, too.)
    fn drop(&mut self) {
        self.let_go();
    }
}

/// A session's [`Row`].
#[derive(Default)]
struct Theorems {
    row: Mutex<Row>,
    /// Somebody who was at a theorem isn't any more.
    done: Condvar,
}

static THEOREMS: SessionLocal<Theorems> = SessionLocal::new();

impl Theorems {
    fn row(&self) -> MutexGuard<'_, Row> {
        let mut row = lock(&self.row);
        if row.freed != regions::generation() {
            row.let_go();
        }
        row
    }

    fn ask(
        self: &Arc<Self>,
        decl: &Declaration,
        limits: [usize; 2],
        cancel_tk: Option<&Obj>,
        check: Check,
    ) {
        let mut row = self.row();
        row.tidies();
        row.count += 1;
        let w = Arc::new(Waiting {
            number: COUNT.fetch_add(1, Ordering::Relaxed),
            decl: Shared::new(decl.clone()),
            limits,
            cancel_tk: cancel_tk.map(|tk| Shared::new(tk.clone())),
            check,
            state: Mutex::new(State::Waits(Vec::new(), 0)),
            done: Condvar::new(),
            left: AtomicBool::new(false),
        });
        row.all.insert(decl.obj().addr(), w.clone());
        row.open.push_back(w);
        // (the turn that it is now began with the helpers that it was worth then)
        self.begin(row);
    }

    /// [`turn`]
    fn turn<T>(
        self: &Arc<Self>,
        env: &Environment,
        decl: &Declaration,
        alone: bool,
        yes: impl FnOnce(Found) -> T,
        check: impl FnOnce() -> T,
    ) -> T {
        let found = self.take(env, decl, alone);
        let answer = match found.filter(|f| f.holds_in(env)) {
            Some(found) => yes(found),
            None if matches!(decl.view(), DeclarationView::ThmDecl { .. }) => {
                // (where nobody was ever handed over there's nothing to ask for)
                let is_asked = (self.row().count > 0).then(Checking::begins);
                let answer = check();
                if let Some(check) = &is_asked {
                    self.row().took(check.took()[0], check.held());
                }
                answer
            }
            None => check(),
        };
        self.is_over();
        answer
    }

    /// A turn is over. Its environment is held for those that wait, and for nobody else; and what was in the row when none waits any more is
    /// done.
    fn is_over(&self) {
        let mut row = self.row();
        let gone = row.all.is_empty().then(|| {
            let rows = (
                std::mem::take(&mut row.open),
                std::mem::take(&mut row.large),
                std::mem::take(&mut row.behind),
            );
            (rows, row.env.take())
        });
        let since = row.freed;
        drop(row);
        regions::let_go(since, gone);
    }

    /// What was found of `decl` before its turn, which has come, in `env`. (Meanwhile, and until the next turn, others help with the rest.)
    fn take(self: &Arc<Self>, env: &Environment, decl: &Declaration, alone: bool) -> Option<Found> {
        let mut row = self.row();
        if row.count == 0 {
            return None;
        }
        let w = row.all.remove(&decl.obj().addr());
        if let Some(w) = &w {
            w.comes();
        }
        // (An environment that this thread has for itself stays its own: shared, Lean copies a part of it at the next constant. One that a
        // theorem goes into came from another task.)
        if !alone && env.obj().rc() <= 0 {
            // (for those that are handed over while it's checked, too)
            let env = (Shared::new(env.obj().clone()), env.own().clone());
            let was = row.comes(env);
            let since = row.freed;
            self.begin(row);
            regions::let_go(since, was);
        } else {
            drop(row);
        }
        let w = w?;
        let found = w.found(alone || w.limits != interrupt::given());
        found.filter(|_| w.limits == interrupt::given() && !alone)
    }

    /// The turn of `decl` came and went without a check.
    fn past(&self, decl: &Declaration) {
        let w = self.row().all.remove(&decl.obj().addr());
        if let Some(w) = w {
            w.comes();
            w.left.store(true, Ordering::Relaxed);
            self.is_over();
        }
    }

    /// Checks the first theorem that waits and can be begun, in the environment that the last turn went into: what it read constants for, if there
    /// was one.
    fn check_next(&self) -> Option<Duration> {
        let mut row = self.row();
        let env = row.env.as_ref().map(|(object, own)| {
            let imports = Imports::from_obj(object.get().clone());
            Environment::of_records(imports, own.clone())
        });
        let ((w, claim), env) = env.and_then(|env| Some((row.next(env.own(), gate())?, env)))?;
        drop(row);
        let check = Checking::begins();
        let state = w.check(&env, claim);
        let ([took, read], held) = (check.took(), check.held());
        drop((check, env));
        let mut row = lock(&self.row);
        match &state {
            State::Found(_) => row.took(took, held),
            State::Waits(_, reached) if *reached > 0 => row.is_long(took, *reached),
            _ => {}
        }
        row.put(w, state);
        self.done.notify_all();
        Some(read)
    }

    /// A helper: checks theorems for as long as makes it worth its while, one at least. Another one goes on after it, if a processor has nothing to do by then.
    fn help(self: &Arc<Self>, holds: &Holds) {
        // (what there is by now is what the checks go by)
        part();
        let from = Instant::now();
        // (nobody needs one of a file that's over)
        let next = || match slean_rt::session::over() {
            true => None,
            false => self.check_next(),
        };
        let mut one = next();
        let mut read = one.unwrap_or_default();
        while one.is_some() && from.elapsed() < WORTH + read {
            one = next();
            read += one.unwrap_or_default();
        }
        let was_one = one.is_some();
        holds.is_over();
        let mut row = self.row();
        row.ends(read, holds.is_new);
        if was_one {
            self.begin(row);
        }
    }

    /// Begins as many helpers as the row is worth.
    fn begin(self: &Arc<Self>, mut row: MutexGuard<'_, Row>) {
        let more = if slean_rt::session::over() {
            Vec::new()
        } else {
            row.wants()
        };
        drop(row);
        more.into_iter().for_each(|holds| self.gets_a_helper(holds));
    }

    /// One that was counted as begun ([`Row::wants`]) begins, as soon as somebody is free.
    fn gets_a_helper(self: &Arc<Self>, holds: Holds) {
        let its = self.clone();
        let help = move || desks::without_a_place(|| its.help(&holds));
        drop(desks::later(Kind::default().ahead(), help));
    }

    /// [`let_go`]
    fn let_go(&self) {
        let mut row = lock(&self.row);
        row.let_go();
        drop(
            self.done
                .wait_while(row, |row: &mut Row| !row.at_work.is_empty()),
        );
    }
}

/// A theorem `decl` will be handed to the kernel in its turn, with these limits ([`Scopes`]).
pub fn ask(
    decl: &Declaration,
    max_heartbeat: usize,
    max_rec_depth: usize,
    cancel_tk: Option<&Obj>,
) {
    // (What a check reads is told to whoever records it: those are made in their turn. And a process that has a limit of memory, its own or the
    // system's, holds one check's at a time.)
    let is_theorem = matches!(decl.view(), DeclarationView::ThmDecl { .. });
    let alone = most_ahead().unwrap_or(concurrency::budget() - 1) == 0
        || !slean_rt::task::has_workers()
        || slean_record::active()
        || slean_rt::init::memory_limit().is_some()
        || slean_base::stack::is_limited();
    if is_theorem && !alone {
        let limits = [max_heartbeat, max_rec_depth];
        let check = crate::nbe_bridge::yes;
        THEOREMS.get().ask(decl, limits, cancel_tk, check);
    }
}

/// The turn of `decl` in `env`: the yes that was found ahead of it goes to `yes`, where it's the one that a check would give now; else it's what
/// `check` says, always if it's `alone`. Meanwhile helpers check some of the theorems that wait.
pub(crate) fn turn<T>(
    env: &Environment,
    decl: &Declaration,
    alone: bool,
    yes: impl FnOnce(Found) -> T,
    check: impl FnOnce() -> T,
) -> T {
    let alone = alone || slean_record::active();
    THEOREMS.get().turn(env, decl, alone, yes, check)
}

/// The turn of `decl` has come, and it's over before a check: cancelled, or out of heartbeats.
pub(crate) fn past(decl: &Declaration) {
    THEOREMS.get().past(decl);
}

/// Lets go of all that wait: a program frees a region ([`regions::at_free`]), in which what they hold may lie. Whoever is at one of them gives
/// up at the next poll, which is waited for.
pub(crate) fn let_go() {
    THEOREMS.get().let_go();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::records::tests::a_record;
    use lean_obj::Nat;
    use lean_types::init::prelude::Name;
    use lean_types::lean::declaration::{ConstantVal, TheoremVal};
    use lean_types::lean::environment::{Diagnostics, DiagnosticsApi};
    use lean_types::lean::expr::{Expr, ExprView};
    use lean_types::lean::level::Level;
    use lean_types::prelude::*;
    use slean_base::random::Random;
    use std::fmt::Write as _;

    /// A check, as a tree of questions: it says yes or no in the end, and goes on by whether the constant of a name is there, and whether that's
    /// an even or an odd one ([`a_check`]).
    enum Tree {
        Says(bool),
        /// It looks at all constants, and says yes.
        All,
        /// It takes Lean's object of the environment, and says yes.
        Object,
        Asks(u64, [Box<Tree>; 3]),
    }

    impl Tree {
        fn random(r: &mut Random, names: u64, depth: u32) -> Tree {
            if depth == 0 || r.chance(1, 5) {
                return match r.below(12) {
                    0..=2 => Tree::Says(false),
                    3 => Tree::All,
                    4 => Tree::Object,
                    _ => Tree::Says(true),
                };
            }
            let name = r.below(names);
            Tree::Asks(
                name,
                [0; 3].map(|_| Box::new(Tree::random(r, names, depth - 1))),
            )
        }

        /// As a term, which a declaration has as its proof.
        fn term(&self) -> Expr {
            let var = |i| Expr::bvar(Nat::from_u64(i));
            match self {
                Tree::Says(yes) => var(u64::from(*yes)),
                Tree::All => var(2),
                Tree::Object => var(3),
                Tree::Asks(name, on) => on
                    .iter()
                    .fold(var(4 + name), |f, next| Expr::app(f, next.term())),
            }
        }

        fn say(&self, to: &mut String) {
            let _ = match self {
                Tree::Says(false) => write!(to, "no "),
                Tree::Says(true) | Tree::All | Tree::Object => write!(to, "yes "),
                Tree::Asks(name, _) => write!(to, "ask {name} "),
            };
            if let Tree::Asks(_, on) = self {
                on.iter().for_each(|t| t.say(to));
            }
        }
    }

    /// The fingerprint of a name.
    fn key(name: u64) -> Digest {
        a_record(name, 0).fingerprint.name
    }

    /// The `which`th declaration, `name`, whose check is `tree`.
    fn a_theorem(name: u64, which: u8, tree: &Tree) -> Declaration {
        let n = Name::num(
            Name::num(Name::anonymous(), Nat::from_u64(name)),
            Nat::from_u64(which.into()),
        );
        let val = ConstantVal::mk(
            n,
            lean_types::List::from_vec(Vec::new()),
            Expr::sort(Level::zero()),
        );
        let all = lean_types::List::from_vec(Vec::new());
        Declaration::thm_decl(TheoremVal::mk(val, tree.term(), all))
    }

    /// What `d` is: its name, and which one it is.
    fn of(d: &Declaration) -> (u64, u8) {
        use lean_types::init::prelude::NameView::Num;
        let DeclarationView::ThmDecl { val } = d.view() else {
            unreachable!("a theorem")
        };
        let Num { pre, i: which } = val.to_constant_val().name().view() else {
            unreachable!("two numbers")
        };
        let Num { i: name, .. } = pre.view() else {
            unreachable!("two numbers")
        };
        let n = |n: &Nat| n.to_u64().expect("small");
        (n(name), n(which) as u8)
    }

    /// The constants of an environment, or those that a check was given: by their names, which ones.
    type Constants = Vec<(u64, Option<u8>)>;

    /// The yes that a check found ahead: of which declaration, in which environment, and what the kernel noted of it.
    struct Early {
        which: u8,
        env: usize,
        read: Constants,
    }

    /// Those of the row that is tested now, on each thread that helps with it.
    static EARLY: Mutex<Vec<Early>> = Mutex::new(Vec::new());

    /// The check of a declaration that has a [`Tree`] for its proof.
    fn a_check(env: &Environment, d: &Declaration) -> Option<Yes> {
        let DeclarationView::ThmDecl { val } = d.view() else {
            unreachable!("a theorem")
        };
        let (name, which) = of(d);
        let mut at = val.value().clone();
        loop {
            // (as the kernel's poll does; and others get on meanwhile)
            if interrupt::stop_at_start().is_some() {
                return None;
            }
            std::thread::yield_now();
            let mut on = Vec::new();
            while let ExprView::App { r#fn, arg } = at.view() {
                on.push(arg.clone());
                at = r#fn.clone();
            }
            let ExprView::Bvar { de_bruijn_index: i } = at.view() else {
                unreachable!("a tree")
            };
            let asks = match i.to_u64().expect("small") {
                0 => return None,
                says @ 1..=3 => {
                    match says {
                        2 => drop(env.own().clone()),
                        3 => drop(env.obj().clone()),
                        _ => {}
                    }
                    if let Some(asked) = env.asked() {
                        // (now and then it had to stop for the memory, and is made again)
                        static STOPS: AtomicUsize = AtomicUsize::new(0);
                        if STOPS.fetch_add(1, Ordering::Relaxed) % 8 == 5 {
                            asked.ends(Some(1));
                            return None;
                        }
                        let notes = lock(&asked.0);
                        let which_is = |r: &Arc<Record>| r.fingerprint.statement[0];
                        // (the names are few)
                        let read = (0..NAMES).filter_map(|n| {
                            let read = notes.of.get(&key(n))?;
                            Some((n, read.as_ref().map(which_is)))
                        });
                        if !notes.all {
                            // (its address alone, which the check doesn't go by: as an environment's, that would be noted)
                            let env = Imports::obj(env).addr();
                            let read = read.collect();
                            lock(&EARLY).push(Early { which, env, read });
                        }
                    }
                    return Some((vec![a_record(name, which).read()], None));
                }
                i => i - 4,
            };
            let found = env.own_of(&key(asks)).cloned();
            // (a declaration names some of what it asks for: its check can't begin before those are there)
            if found.is_none()
                && asks % 3 == 0
                && let Some(asked) = env.asked()
            {
                asked.lacks(key(asks));
                return None;
            }
            // (the last one that was put there is the first of the three)
            at = match found.map(|r| r.fingerprint.statement[0] % 2) {
                None => on.swap_remove(2),
                Some(0) => on.swap_remove(1),
                Some(_) => on.swap_remove(0),
            };
        }
    }

    /// spec 014 FR107: how many helpers are worth their tasks: one for each 3 ms of checks that wait. What a check takes is known by the last ones;
    /// and by one that isn't over yet, as soon as that has taken so long: sixteen theorems of a second each had five helpers until the first of
    /// them was over.
    #[test]
    fn a_long_check_gets_the_others_their_helpers() {
        let ms = Duration::from_millis;
        let waits = |n: usize, paces: [Duration; 4]| paces.map(|pace| worth(n, pace, WORTH));
        let paces = [Duration::from_micros(10), ms(1), ms(3), ms(1300)];
        assert_eq!(waits(16, paces), [0, 5, 16, 16]);
        assert_eq!(waits(2, paces), [0, 0, 2, 2]);
        assert_eq!(waits(900, paces), [3, 300, 900, 900]);
        assert_eq!(worth(5, Duration::ZERO, WORTH), 0);
        let pace = || THEOREMS.get().row().pace;
        {
            let check = Checking::begins();
            goes_on();
            assert_eq!(pace(), None, "a short one says nothing");
            // (what it reads constants for says nothing of the others)
            reading(|| std::thread::sleep(WORTH));
            goes_on();
            assert_eq!(pace(), None);
            assert!(check.took()[1] >= WORTH);
            std::thread::sleep(WORTH);
            goes_on();
            assert_eq!(pace(), Some(WORTH));
        }
        assert!(SINCE.get().is_none(), "and it's over");
        // (about as many take longer as take less: one long one among many says nothing of the others)
        let mut row = Row::default();
        let mut after = |times: &[u64]| {
            times.iter().for_each(|&t| row.took(ms(t), None));
            (row.pace, row.each())
        };
        assert_eq!(after(&[4]), (Some(ms(4)), HOLDS[0]));
        assert_eq!(after(&[900]).0, Some(ms(8)));
        assert_eq!(after(&[1, 1, 1, 1]).0, Some(ms(1) / 2));
        assert_eq!(after(&[0; 9]).0, Some(LEAST));
    }

    /// spec 014 FR107: many short theorems get helpers for 3 ms of work each, and no more while these are at them; and one more each time that a
    /// check says that it's a long one, whatever the others took.
    #[test]
    fn short_theorems_share_their_helpers() {
        let imports = slean_rt::containers::const_map::empty();
        let env = an_environment(&imports, Records::default());
        let env = (Shared::new(env.obj().clone()), Records::default());
        let says = Tree::Says(true);
        let theorems = (0..100).map(|n| Shared::new(a_theorem(0, n, &says)));
        let decls: Vec<_> = theorems.collect();
        let mut row = Row::default();
        row.comes(env);
        for d in &decls {
            row.open
                .push_back(waits(d.get(), State::Waits(Vec::new(), 0)));
        }
        row.took(Duration::from_micros(100), None);
        let begin = |row: &mut Row| {
            let more = row.worth(gate());
            row.helpers += more;
            more
        };
        assert_eq!(begin(&mut row), 3, "100 of 0.1 ms, 30 for each");
        let own = Records::default();
        for _ in 0..3 {
            assert!(row.next(&own, gate()).is_some());
        }
        assert_eq!((row.at_work.len(), begin(&mut row)), (3, 0), "each goes on");
        row.goes_on();
        assert_eq!([(); 2].map(|()| begin(&mut row)), [1, 0], "a long one");
        row.goes_on();
        assert_eq!(
            begin(&mut row),
            1,
            "the last one isn't at a theorem yet, and there are others"
        );
        row.took(WORTH, None);
        row.pace = Some(WORTH);
        assert_eq!(
            begin(&mut row),
            95,
            "long ones: each its own, but for the two that come"
        );
    }

    /// spec 014 FR107: what a helper reads constants for is its price, and says nothing of how long theorems take: one is begun for four times as much.
    /// For one that finds a store of an earlier helper's, that's what the last such one read, and there are only as many of these as there are stores.
    /// (A new one's first check reads some hundred constants, for 40 ms where a hundred begin at once. Taken for the theorem's own time, that made
    /// all others look long, and each got a helper.)
    #[test]
    fn a_helper_is_worth_what_it_has_to_read() {
        let ms = Duration::from_millis;
        let imports = slean_rt::containers::const_map::empty();
        let env = an_environment(&imports, Records::default());
        let says = Tree::Says(true);
        let theorems = (0..120).map(|n| Shared::new(a_theorem(0, n, &says)));
        let decls: Vec<_> = theorems.collect();
        let mut row = Row::default();
        row.env = Some((Shared::new(env.obj().clone()), Records::default()));
        row.pace = Some(ms(1));
        for d in &decls {
            row.open
                .push_back(waits(d.get(), State::Waits(Vec::new(), 0)));
        }
        let mut worth = |stores, price| {
            (row.stores, row.price) = (stores, price);
            row.worth(gate())
        };
        let nothing = Duration::ZERO;
        assert_eq!(worth(0, [nothing, nothing]), 40, "3 ms for each");
        assert_eq!(worth(0, [nothing, ms(10)]), 3, "40 ms for each");
        assert_eq!(worth(8, [nothing, ms(10)]), 8, "there are stores for these");
        assert_eq!(worth(8, [ms(5), ms(10)]), 6);
        assert_eq!(worth(0, [nothing, ms(200)]), 0);
        // the last ones say it: one that read for longer at once, and one that read less by and by
        row.price = [ms(5), nothing];
        (row.helpers, row.idle) = (5, usize::MAX - 1);
        for (read, price) in [(8, 8), (2, 4), (0, 2), (30, 30)] {
            row.ends(ms(read), true);
            assert_eq!(row.price, [ms(5), ms(price)]);
        }
        row.ends(ms(1), false);
        assert_eq!(row.price, [ms(5) / 2, ms(30)]);
        assert_eq!((row.helpers, row.idle), (0, usize::MAX));
        // and what's read within a check is counted once
        let check = Checking::begins();
        reading(|| reading(|| std::thread::sleep(ms(20))));
        let [took, read] = check.took();
        assert!(read >= ms(20) && read < ms(40), "{read:?}");
        assert!(took < read, "{took:?}");
        // a check that's made in the middle of it takes nothing from it
        let inner = Checking::begins();
        assert!(inner.took()[1].is_zero());
        holds(7);
        assert_eq!((inner.held(), check.held()), (Some(7), Some(7)));
        drop(inner);
        assert_eq!((check.took()[1], check.held()), (read, None));
    }

    /// The theorem `decl`, handed over and in this state.
    fn waits(decl: &Declaration, state: State) -> Arc<Waiting> {
        Arc::new(Waiting {
            number: 0,
            decl: Shared::new(decl.clone()),
            limits: [0, 0],
            cancel_tk: None,
            check: a_check,
            state: Mutex::new(state),
            done: Condvar::new(),
            left: AtomicBool::new(false),
        })
    }

    /// spec 014 FR107: a helper that's at a theorem takes none of those that wait: with sixteen handed over one after another, and each begun at
    /// once, there's one helper for each. And one that waits for a constant is begun in the first turn that has it, before those handed over
    /// later.
    #[test]
    fn who_is_at_work_takes_nothing_else() {
        let imports = slean_rt::containers::const_map::empty();
        let says = Tree::Says(true);
        let theorems = (0..20).map(|n| Shared::new(a_theorem(0, n, &says)));
        let decls: Vec<_> = theorems.collect();
        let waits = |n: u8, state| {
            let w = waits(decls[usize::from(n)].get(), state);
            Arc::new(Waiting {
                number: n.into(),
                ..Arc::into_inner(w).unwrap()
            })
        };
        let in_an_environment = |own: Records| {
            let env = an_environment(&imports, own.clone());
            (Shared::new(env.obj().clone()), own)
        };
        let mut row = Row::default();
        row.took(WORTH, None);
        row.comes(in_an_environment(Records::default()));
        let mut helpers = Vec::new();
        for n in 0..16 {
            row.open.push_back(waits(n, State::Waits(Vec::new(), 0)));
            let own = Records::default();
            // (without the bounds that the machine sets)
            let more = row.worth(gate());
            row.helpers += more;
            helpers.push(more);
            assert_eq!(row.next(&own, gate()).map(|w| w.0.number), Some(n.into()));
        }
        assert_eq!(helpers, [1; 16]);
        assert_eq!(row.worth(gate()), 0, "nobody waits");
        let record = a_record(3, 0);
        let missing = record.fingerprint.name;
        row.open
            .push_back(waits(16, State::Waits(vec![missing], 0)));
        assert!(row.next(&Records::default(), gate()).is_none());
        assert_eq!((row.open.len(), row.behind.len()), (0, 1));
        row.open.push_back(waits(17, State::Waits(Vec::new(), 0)));
        row.comes(in_an_environment(Records::default()));
        assert_eq!((row.open.len(), row.behind.len()), (1, 1));
        let own = Records::default().with(record);
        row.comes(in_an_environment(own.clone()));
        let next = [0; 3].map(|_| row.next(&own, gate()).map(|w| w.0.number));
        assert_eq!(next, [Some(16), Some(17), None]);
    }

    /// spec 014 FR28, FR107: a theorem whose check had to stop for the memory is begun again once there's room for twice what it had reached, before the
    /// others, and each is worth a helper for which there's room. One that needs more than there is keeps nobody else from beginning.
    #[test]
    fn who_had_to_stop_is_begun_again_where_there_is_room() {
        let imports = slean_rt::containers::const_map::empty();
        let says = Tree::Says(true);
        let own = Records::default();
        let env = an_environment(&imports, own.clone());
        let its = (0..5).map(|n| {
            let d = a_theorem(0, n, &says);
            let w = Arc::into_inner(waits(&d, State::Waits(Vec::new(), 0)))
                .expect("nobody else has it");
            Arc::new(Waiting {
                number: n.into(),
                ..w
            })
        });
        let its: Vec<Arc<Waiting>> = its.collect();
        let mut row = Row::default();
        (row.env, row.pace) = (
            Some((Shared::new(env.obj().clone()), own.clone())),
            Some(WORTH),
        );
        let gate = Gate::of(100);
        let begins = |row: &mut Row| row.next(&own, &gate).map(|(w, claim)| (w.number, claim));
        // four are begun, all have to stop, and meanwhile the turn of the last one comes
        row.open.extend(its[..4].iter().cloned());
        for n in 0..4 {
            assert_eq!(begins(&mut row).map(|b| b.0), Some(n));
        }
        its[3].comes();
        for (n, reached) in [(3, 5), (1, 20), (2, 45), (0, 10)] {
            row.put(its[n].clone(), State::Waits(Vec::new(), reached));
        }
        assert!(row.at_work.is_empty());
        assert!(its[3].found(false).is_none(), "its turn is to decide");
        assert_eq!(
            row.worth(&gate),
            2,
            "20 and 40 of 100, and not 90 beside them"
        );
        let numbers = |row: &Row| row.large.iter().map(|w| w.number).collect::<Vec<_>>();
        assert_eq!(numbers(&row), [0, 1, 2], "in their order, without the last");
        row.helpers = 1;
        assert_eq!(row.worth(&gate), 1, "somebody comes already");
        row.open.push_back(its[4].clone());
        let [first, second, light] = [0; 3].map(|_| begins(&mut row).expect("one that has room"));
        assert_eq!(
            [first.0, second.0, light.0],
            [0, 1, 4],
            "one that needs none after them"
        );
        assert!(begins(&mut row).is_none(), "90 of 40");
        drop(second);
        assert!(begins(&mut row).is_none(), "90 of 80");
        drop(first);
        assert_eq!(begins(&mut row).map(|b| b.0), Some(2));
        assert_eq!((row.large.len(), row.at_work.len()), (0, 4));
    }

    /// spec 014 FR107: the helpers of all sessions together are taken to hold a quarter of the memory that there would be without them, each what
    /// the last checks held: where one held more, that much at once, and less by and by. What a helper that never runs would have held is given back.
    #[test]
    fn helpers_have_a_quarter_of_the_memory() {
        const GIB: usize = 1 << 30;
        let mut row = Row::default();
        let mut holds = |bytes| {
            row.took(WORTH, Some(bytes));
            row.each()
        };
        assert_eq!(
            [3 * GIB, GIB, GIB].map(&mut holds),
            [3 * GIB, 2 * GIB, 3 * GIB / 2]
        );
        assert_eq!([4 * GIB, 0, 0].map(&mut holds), [4 * GIB, 2 * GIB, GIB]);
        assert_eq!(std::array::from_fn::<_, 9, _>(|_| holds(0))[8], HOLDS[1]);
        // (one that had to stop holds more than that, and takes longer: as often as that may be)
        for _ in 0..200 {
            row.is_long(WORTH, GIB);
        }
        assert_eq!((row.each(), row.pace), (2 * GIB, Some(WORTH)));
        row.is_long(3 * WORTH, GIB / 4);
        assert_eq!((row.each(), row.pace), (5 * GIB / 4, Some(3 * WORTH)));
        // (a count of its own: other tests of this process begin helpers, too)
        static HELD: AtomicU64 = AtomicU64::new(0);
        const ANY: usize = usize::MAX;
        let there = |all: &AtomicU64| {
            let all = all.load(Ordering::Relaxed);
            ((all / A_HELPER) as usize, (all % A_HELPER) as usize)
        };
        let held = || there(&HELD).1 / GIB;
        let begin = |most, part| Holds::of(&HELD, most, ANY, GIB, part * GIB);
        let three = begin(9, 3);
        assert_eq!((three.len(), held()), (3, 3));
        assert_eq!(
            (begin(9, 3).len(), begin(9, 2).len(), held()),
            (0, 0, 3),
            "no more fit"
        );
        let two = begin(2, 9);
        assert_eq!((two.len(), held()), (2, 5), "no more are wanted");
        assert_eq!(
            Holds::of(&HELD, 9, ANY, GIB, GIB - 1).len(),
            0,
            "a part that holds none"
        );
        // (where nobody has any there's one all the same: a large check says nothing of the small ones behind it)
        static NOBODY: AtomicU64 = AtomicU64::new(0);
        let one = Holds::of(&NOBODY, 9, ANY, GIB, GIB - 1);
        assert_eq!(
            [one.len(), Holds::of(&NOBODY, 9, ANY, GIB, GIB - 1).len()],
            [1, 0]
        );
        drop(one);
        assert_eq!(Holds::of(&NOBODY, 0, ANY, GIB, GIB - 1).len(), 0);
        // (no more at once than there are threads for them, those of other sessions among these, whatever memory there is)
        let of = |at_once, gib| Holds::of(&NOBODY, 9, at_once, GIB, gib * GIB);
        let its = of(3, 90);
        assert_eq!([its.len(), of(3, 90).len(), of(0, 90).len()], [3, 0, 0]);
        assert_eq!(of(5, 90).len(), 2);
        assert_eq!(of(5, 4).len(), 1);
        its[0].is_over();
        assert_eq!(of(3, 90).len(), 1);
        drop(its);
        assert_eq!(there(&NOBODY), (0, 0));
        // one runs, and others never do
        three[0].is_over();
        assert_eq!(held(), 4);
        drop(three);
        assert_eq!(held(), 2);
        drop(two);
        assert_eq!(there(&HELD), (0, 0));
        // several sessions at the same time get no more than there's room for
        let most = AtomicUsize::new(0);
        slean_base::sync::scope(|s| {
            for _ in 0..8 {
                s.spawn(|| {
                    for _ in 0..2_000 {
                        let its = begin(3, 5);
                        most.fetch_max(held(), Ordering::Relaxed);
                        its.iter().for_each(Holds::is_over);
                    }
                });
            }
        });
        assert_eq!(there(&HELD), (0, 0));
        assert!((3..=5).contains(&most.load(Ordering::Relaxed)), "{most:?}");
    }

    /// The names of the constants in a row.
    const NAMES: u64 = 6;

    /// Ends the helpers of a row, also where the test fails.
    struct End<'a>(&'a AtomicBool);

    impl Drop for End<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }

    /// An environment over the imported constants `imports`, as another object than any other one.
    fn an_environment(imports: &lean_types::compat::KernelConstants, own: Records) -> Environment {
        let no_objects = || lean_obj::LArray::<Obj>::from_vec(Vec::new());
        let header = crate::headers::tests::header(false, &[], &[]);
        let env = lean_types::compat::kernel_env_mk(
            imports.clone(),
            false,
            Diagnostics::mk(Obj::boxed(0), false),
            slean_rt::containers::const_map::empty_const_mod_idx(),
            no_objects(),
            no_objects(),
            lean_obj::LArray::from_vec(Vec::new()),
            Nat::small(0),
            header,
        );
        // (as one that comes from another task)
        let env = Shared::new(env.into_obj());
        Environment::of_records(Imports::from_obj(env.get().clone()), own)
    }

    fn say(constants: &Constants, to: &mut String) {
        for (name, which) in constants {
            let _ = match which {
                Some(which) => write!(to, "{name} {which} "),
                None => write!(to, "{name} none "),
            };
        }
    }

    /// spec 014 FR107, spec 044 FR39: once its file is over nobody checks ahead for it any more: who is at one gives up at the next poll, and no helper is begun. (One that never ends had
    /// computed on until the build was over, and held all that the file had.)
    #[test]
    fn a_check_ahead_ends_with_its_file() {
        let session = slean_rt::session::Session::new();
        let decl = Shared::new(a_theorem(0, 0, &Tree::Says(true)));
        let ran = session.run(|| {
            assert!(!is_left(), "nobody checks ahead here");
            let of = waits(decl.get(), State::AtWork);
            AHEAD.set(Some(Ahead { of, claim: None }));
            assert!(!is_left() && interrupt::stop_at_start().is_none());
            // (by its own thread, as whoever holds its lock would)
            let theorems = Arc::new(Theorems::default());
            {
                let mut row = theorems.row();
                row.open
                    .push_back(waits(decl.get(), State::Waits(Vec::new(), 0)));
                let imports = slean_rt::containers::const_map::empty();
                let env = an_environment(&imports, Records::default());
                row.env = Some((Shared::new(env.obj().clone()), Records::default()));
                row.pace = Some(Duration::from_secs(1));
            }
            slean_rt::session::current().expect("this one").end();
            let is_so = is_left() && interrupt::stop_at_start().is_some();
            AHEAD.take();
            theorems.begin(theorems.row());
            (is_so, theorems.row().helpers)
        });
        assert_eq!(ran.ok(), Some((true, 0)));
    }

    /// spec 014 FR107, spec 044 FR10: a helper that's at a check without an end, while its file is stopped in the middle or its shell returns: it ends, and nothing of the file is at work
    /// after that.
    #[test]
    fn a_helper_ends_with_a_file_that_is_stopped() {
        // (in a process of its own, which runs sessions: what ends a process ends its session alone there)
        let alone = slean_base::env::SLEAN_INTERNAL_TEST_ALONE;
        if alone.get().is_none() {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "ahead::tests::a_helper_ends_with_a_file_that_is_stopped",
                ])
                .args(["--nocapture", "--test-threads=1"])
                .env(alone.name, "1")
                .output()
                .unwrap();
            let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
            assert!(out.status.success() && said.contains("1 passed"), "{said}");
            return;
        }
        slean_rt::session::enable();
        /// How many are at such a check now, and were at one.
        static AT_ONE: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];
        fn never_ends(_: &Environment, _: &Declaration) -> Option<Yes> {
            AT_ONE
                .iter()
                .for_each(|n| _ = n.fetch_add(1, Ordering::SeqCst));
            while interrupt::stop_at_start().is_none() {
                std::thread::yield_now();
            }
            AT_ONE[0].fetch_sub(1, Ordering::SeqCst);
            None
        }
        let there = || AT_ONE.each_ref().map(|n| n.load(Ordering::SeqCst));
        let from = Instant::now();
        let until = |is_so: &dyn Fn() -> bool| {
            while !is_so() {
                assert!(from.elapsed() < Duration::from_secs(60), "{:?}", there());
                std::thread::sleep(Duration::from_millis(1));
            }
        };
        for (n, is_stopped) in [(1, true), (2, false)] {
            let session = slean_rt::session::Session::new();
            let ran = slean_rt::stop::run_apart(&session, move || {
                let decl = Shared::new(a_theorem(0, 0, &Tree::Says(true)));
                let of = waits(decl.get(), State::Waits(Vec::new(), 0));
                let of = Waiting {
                    check: never_ends,
                    ..Arc::into_inner(of).expect("nobody else's")
                };
                let theorems = THEOREMS.get();
                let mut row = theorems.row();
                let imports = slean_rt::containers::const_map::empty();
                let env = an_environment(&imports, Records::default());
                row.env = Some((Shared::new(env.obj().clone()), Records::default()));
                row.open.push_back(Arc::new(of));
                drop(row);
                theorems.row().helpers += 1;
                theorems.gets_a_helper(Holds::of(&HELD, 1, usize::MAX, 1, 1).remove(0));
                while AT_ONE[1].load(Ordering::SeqCst) < n {
                    std::thread::yield_now();
                }
                if is_stopped {
                    slean_base::panic::abort();
                }
            });
            let ran = ran.expect("a thread");
            assert_eq!(ran.is_err(), is_stopped);
            until(&|| there() == [0, n]);
        }
    }

    /// spec 014 FR107, spec 006 FR19: what the row says of each theorem, whose checks several threads make ahead of their turns, is what
    /// `proofs/kernel-beside` proves right: `beside_right`, in stock Lean, on no axiom. Its model makes the same checks one after the other, and
    /// gives the same answers and the same constants at the end; and what the kernel notes of each yes that it finds ahead is what the
    /// theorem asks of it: what the check read, in an environment that gives that yes.
    #[test]
    fn the_row_is_the_proved_one() {
        let imports = slean_rt::containers::const_map::empty();
        let mut trace = String::new();
        let [mut used, mut unused, mut nothing] = [0; 3];
        for case in 0..400 {
            let r = &mut Random::of_case(107, case);
            lock(&EARLY).clear();
            let theorems = Arc::new(Theorems::default());
            let count = 4 + r.below(28u8);
            let decls: Vec<(u64, Tree)> = (0..count)
                .map(|_| (r.below(NAMES), Tree::random(r, NAMES, 4)))
                .collect();
            let objects: Vec<Shared<Declaration>> = (decls.iter().zip(0..))
                .map(|((name, tree), which)| Shared::new(a_theorem(*name, which, tree)))
                .collect();
            let limits = [1000, 100];
            let is_over = AtomicBool::new(false);
            let _ = writeln!(trace, "row {NAMES}");
            slean_base::sync::scope(|s| {
                for _ in 0..3 {
                    s.spawn(|| {
                        while !is_over.load(Ordering::Relaxed) {
                            if theorems.check_next().is_none() {
                                std::thread::yield_now();
                            }
                        }
                    });
                }
                let _end = End(&is_over);
                let mut envs = vec![(an_environment(&imports, Records::default()), Vec::new())];
                let mut handed_over = 0;
                for (which, d) in (0u8..).zip(&objects) {
                    // some that come later are handed over, and some never are
                    while handed_over < objects.len() && r.chance(4, 5) {
                        if r.chance(9, 10) {
                            let d = objects[handed_over].get();
                            let heartbeats = slean_leanobj::abi::heartbeats();
                            theorems.ask(d, limits, None, a_check);
                            // (helpers run here at once: a test has no other thread for a task)
                            assert_eq!(slean_leanobj::abi::heartbeats(), heartbeats);
                        }
                        handed_over += 1;
                    }
                    if r.chance(1, 12) {
                        // (its turn comes, and is over before a check; or it never comes)
                        if r.chance(1, 2) {
                            theorems.past(d.get());
                        }
                        continue;
                    }
                    if r.chance(1, 2) {
                        for _ in 0..r.below(12) {
                            theorems.check_next();
                        }
                    }
                    let (env, there): &(Environment, Constants) = envs.last().expect("one");
                    let (alone, other) = (r.chance(1, 15), r.chance(1, 15));
                    let limits = if other { [2000, 100] } else { limits };
                    let scopes = Scopes::new(limits[0], limits[1], None);
                    let (name, tree) = &decls[usize::from(which)];
                    let was_found = std::cell::Cell::new(false);
                    let yes = |f: Found| {
                        was_found.set(true);
                        Some(f.says)
                    };
                    let says = theorems.turn(env, d.get(), alone, yes, || a_check(env, d.get()));
                    drop(scopes);
                    let is_used = was_found.get();
                    assert!(!is_used || !(alone || other), "nobody goes by it");
                    let _ = write!(trace, "turn {name} {which} ");
                    tree.say(&mut trace);
                    let word = if says.is_some() { "yes" } else { "no" };
                    let early = lock(&EARLY);
                    // (the last check of it: another one before that came to nothing)
                    let early = early
                        .iter()
                        .rfind(|e| e.which == which && !(alone || other));
                    match early {
                        None => {
                            assert!(!is_used, "somebody found it");
                            nothing += 1;
                            let _ = writeln!(trace, "nothing {word}");
                        }
                        Some(e) => {
                            [&mut unused, &mut used][usize::from(is_used)].add_assign(1);
                            let how = if is_used { "used" } else { "not" };
                            let _ = write!(trace, "ahead {how} {word} ");
                            say(&e.read, &mut trace);
                            let its =
                                |(env, _): &&(Environment, Constants)| env.obj().addr() == e.env;
                            let (_, there) = envs.iter().find(its).expect("one of the row's");
                            trace.push_str("/ ");
                            say(there, &mut trace);
                            trace.push('\n');
                        }
                    }
                    if let Some((read, _)) = says {
                        let record = a_record(*name, which);
                        assert_eq!(read[0].fingerprint, record.fingerprint, "another one's");
                        let mut there = there.clone();
                        there.retain(|(n, _)| n != name);
                        there.push((*name, Some(which)));
                        let own = env.own().with(record);
                        envs.push((an_environment(&imports, own), there));
                    }
                }
                trace.push_str("end ");
                say(&envs.last().expect("one").1, &mut trace);
                trace.push('\n');
            });
        }
        let (theorems, said) = slean_test_env::tied("kernel-beside", &trace);
        let of_nothing = "'KernelBeside.beside_right' does not depend on any axioms";
        assert!(
            matches!(&theorems[..], [t] if t.ends_with(of_nothing)),
            "{theorems:?}"
        );
        println!("{said}used {used}, not used {unused}, nothing found {nothing}");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        assert!([used, unused, nothing].iter().all(|&n| n > 500), "{said}");
    }

    use std::ops::AddAssign as _;
}
