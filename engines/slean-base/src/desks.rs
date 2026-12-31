//! spec 010 FR116: the one way in which slean's own code shares out work, waits for it, and starts threads.
//!
//! **What there is:**
//! - [`each`], [`each_with`], [`both`]: many pieces of one kind, or two things. They borrow from the caller, who does them himself; whoever has nothing to do
//!   cuts off half of what's left.
//! - [`steps`]: many steps that borrow as well, each after some earlier ones: a pipeline over a file's blocks.
//! - [`later`], [`after`]: begun as soon as somebody is free, and fetched later ([`Later::get`]). Whoever fetches one that nobody has begun does it himself.
//! - [`promised`]: over as soon as anybody says so ([`Says::is`]): the end of a child, of a download, of a run whose thread was lost.
//! - [`rests`]: a wait for anything else, said anywhere in the middle of a piece, on any thread. Another thread works meanwhile.
//! - [`may_begin_ahead`]: what's done ahead of whoever needs it, and may never end ([`MayBegin::begins`]). It computes beside all others and holds up nobody
//!   ([`without_a_place`]), and only as many are begun as there's room for.
//! - [`Run::part`]: one try of several, of which each may never end: whoever waits for it gives it up by itself, and it holds up nobody after that.
//! - [`outside`]: a thread of its own, with a name and a reason, for what isn't work: it waits for something outside of the process, for all its life.
//!
//! Nobody says how many threads, how small a piece may be, or how long to wait.
//!
//! **How a place moves over:**
//! 1. Threads that take the next index: `each(n, |i| …)`; the results come in order. With something of each thread's own (a decoder, a buffer):
//!    `each_with(n, init, |own, i| …)`, which goes when its thread is done. Items may be tiny. (Where that borrows from something else of the thread's own: [`each_by`].)
//! 2. Two halves: `both(a, b)`, in a recursion as well. (A call costs 1 to 1.5 µs, by `what_a_call_costs` below; an item 6 to 20 ns. Where halves get smaller than
//!    that, the recursion does them by itself.)
//! 3. A thread that's started early and joined later: `let x = later(kind, f); … x.get()`. Dropped, it's done once somebody is free, and holds up nobody.
//! 4. A stage that waits for another one's messages: there's no such thing here. With three stages, its step on block `k` is number `3 * k + 1` of [`steps`], and
//!    needs `3 * k`, the block read, and `3 * k - 2`, itself on the block before. That one stage isn't too far ahead of another is said the same way.
//!    Where nothing is borrowed: `after(&[&read[k], &names[k - 1]], kind, f)`.
//!    And a piece that finds new ones calls `each` on them, in the piece: others help, and it's over with all that it found.
//! 5. A wait on a condition variable, a pipe, a lock that's held for long: `rests(|| …)` around the wait and nothing else. It costs a thread for as long as it
//!    lasts. Where many pieces may wait for one thing (memory that others give back), the rest of each is `after` a promise.
//! 6. Whose run it is comes along, and so does "this is the install's own". What else a thread's variable says does by [`carries`], said once, where that variable is.
//! 7. A least size, a number of threads, a pause: they go, with the comments that explained them.
//! 8. A panic of a piece comes out of `each`, `both` and `get` once all pieces are over. (In a release a panic ends the run, as everywhere.) Something that another
//!    run may have begun is fetched by [`Later::try_get`]: there's none if that run was ended in the middle of it. What nobody needs any more [`Later::gives_up`].
//! 9. A piece that needs a deep stack says so, [`Kind::with_stack`], and finds just as much, whichever thread it's on.
//! 10. Then delete the old way, in the same commit.
//!
//! **What comes first.** What needs a thread, since nobody does it where he is: a run, a module, any [`later`]; by rank, and of one rank the oldest. Only then help for those who are at
//! their own work. So an endless [`each`] holds up nobody.
//!
//! **Who may hold what.** Whoever hands in work that he does himself as well may hold a lock meanwhile, if none of its pieces takes that. He waits for nobody but those who are at it: a
//! thread that helps has let go of all that it kept of another run before it takes a piece, and what one leaves he does. For what he can't do himself (a run of its own, [`Kind::apart`],
//! or what needs a deeper stack than he has) he waits without one.
//!
//! **Who may wait for what.** A piece may wait for work that it handed in itself, for a [`Later`] or a promise that doesn't wait for it, and by [`rests`] for
//! what doesn't wait for it. While it waits it does pieces of just that, and of its own run alone. So on each stack every piece waits for the one above it, and
//! nobody has something on his stack that others wait for and he doesn't need.
//!
//! **Whose work it is.** All that a thread hands in is of the [`Run`] that it's in, and counts for it: its number of threads (`-j n`), its heartbeats, what
//! the run holds until it's over, and its end where one of its threads is lost.

use crate::sync::{Mutex, MutexGuard, OnceLock, PoisonError};
use slean_os::lend::{Loan, lend};
use std::any::Any;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BinaryHeap};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;
use std::sync::atomic::{
    AtomicBool, AtomicI64, AtomicIsize, AtomicU64, AtomicUsize, Ordering, fence,
};
use std::sync::{Arc, Weak};
use std::thread::Thread;
use std::time::Instant;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// What's to be known of some work before it's begun, where that matters.
#[derive(Clone, Copy, Default)]
pub struct Kind {
    stack: usize,
    rank: u64,
    memory: u64,
    is_on_its_own: bool,
    is_apart: bool,
    is_a_run: bool,
    is_ahead: bool,
}

impl Kind {
    /// ([`Kind::with_rank`])
    pub fn ranked(rank: u64) -> Kind {
        Kind::default().with_rank(rank)
    }

    /// ([`Kind::with_stack`])
    pub fn deep(stack: usize) -> Kind {
        Kind::default().with_stack(stack)
    }

    /// How much other work waits behind it. Of what needs a thread the highest comes first, and of one rank the oldest; and so it is for help, once nothing needs a thread
    /// ([`Level`]). What a piece hands in has that piece's rank at least. (Work that no piece lends has none to hand on. So what an item of that hands in may wait behind others: who needs
    /// it waits for it by [`Later::get`], which does it or puts it to the front, and not by a channel of his own. Two can't, since they look at a clock or at a session's end as well:
    /// slean-rt-core's `run_apart` and `attempt::side_by_side`. What they wait for comes in its turn, and they rest meanwhile.)
    pub fn with_rank(self, rank: u64) -> Kind {
        let rank = rank.min(Level::FIRST - 1);
        Kind { rank, ..self }
    }

    /// The bytes of stack that a piece may need, where it needs more than any thread has (2 MiB): it finds just as much, whichever thread it's on, so that "too
    /// deep" comes at the same depth everywhere.
    pub fn with_stack(self, stack: usize) -> Kind {
        Kind { stack, ..self }
    }

    /// Only a thread of the desks begins it, with nothing else on its stack, and never somebody who waits for it: he has the clock to look at, or hears that nobody needs it any more. Where
    /// the system gives no thread, and none is at work that comes for it later, it's over without having begun ([`Later::is_refused`]). (For a [`later`] alone: what somebody
    /// lends he's at himself.)
    pub fn on_its_own(self) -> Kind {
        Kind {
            is_on_its_own: true,
            ..self
        }
    }

    /// It's no part of the run that hands it in, but the process's own work, which no run is kept for. (On its own, too: [`Kind::on_its_own`].)
    pub fn apart(self) -> Kind {
        Kind {
            is_apart: true,
            ..self.on_its_own()
        }
    }

    /// A whole run, which binds its own session: apart, too, and its thread lets go of all that it keeps for its work after it, and gives its free memory back ([`as_one_lets_go`]).
    pub fn a_run(stack: usize) -> Kind {
        Kind {
            is_a_run: true,
            ..Kind::deep(stack).apart()
        }
    }

    /// A [`later`] that's done ahead of whoever needs it, by somebody who has nothing else to do: he does it himself if nobody has begun it by then ([`Later::get`], [`Later::gives_up`]).
    /// So it's help, and comes after all that needs a thread ([`Level`]).
    pub fn ahead(self) -> Kind {
        Kind {
            is_ahead: true,
            ..self
        }
    }

    /// Each thread at it holds so many bytes: no more threads come to help than there was room for as it began. That's a guess, and the last one of its kind: the
    /// purse (step 4 of the design) takes it away. `concurrency-check` lets nobody new have it, and [`later`] doesn't look at it.
    pub fn until_the_purse_holds(memory: u64) -> Kind {
        Kind {
            memory,
            ..Kind::default()
        }
    }
}

/// How urgent something is, in one number. **What needs a thread comes before help, whatever their ranks:** what's lent to others its maker does himself, sooner or later, and
/// a [`later`] nobody does unless a thread comes for it (nor what's lent by somebody who has too little stack for it). So a thread that's free takes those first, and one that helps leaves
/// for any of them between two items. Else whoever calls [`each`] again and again, in whatever run, could hold up another run for good.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Level(u64);

impl Level {
    const NEEDS_A_THREAD: u64 = 1 << 63;
    /// The highest rank: what's to come before all that has one ([`Kind::with_rank`]). (With [`Level::above`] each level has a number, and nothing is 0.)
    const FIRST: u64 = Level::NEEDS_A_THREAD - 2;

    fn of(needs_a_thread: bool, rank: u64) -> Level {
        let first = if needs_a_thread {
            Level::NEEDS_A_THREAD
        } else {
            0
        };
        Level(first | rank)
    }

    /// The least number that says that something is above this ([`HIGHEST`]).
    fn above(self) -> u64 {
        self.0 + 1
    }
}

// ---- Whose work it is -------------------------------------------------------------------------------------------------------------------------------

/// What a run is to the desks (a module's session). None of these is called with a lock of the desks' held.
pub trait Runs: Send + Sync {
    /// `f`, with the calling thread in this run.
    fn within(&self, f: &mut dyn FnMut());
    /// Something of it was handed in that nobody may wait for: the run keeps what it holds until as many are over ([`Runs::is_done`]). `false` where it keeps nothing any more, and
    /// doesn't count this one.
    fn is_begun(&self) -> bool;
    fn is_done(&self);
    /// The system gives no thread for something of it that nobody waits for by itself: whoever waits for all of the run does it ([`does_what_nobody_comes_for`]).
    fn is_refused(&self);
}

/// Whose work something is: all that a thread hands in is of the run that it's in ([`in_run`]). Each piece carries it, and no thread begins one that is of
/// another run than its own is ([`Pass`]).
pub struct Run {
    /// How many more threads may be at its work: `most` and 1, less each of its own that's in it and doesn't wait ([`In`]), and each that's about to come and help; and one
    /// more for each that's there besides these, and waits.
    room: AtomicIsize,
    /// What `room` began with.
    most: AtomicIsize,
    /// How many of its pieces lie in the queue.
    queued: AtomicUsize,
    /// A thread of it stopped for good: nobody begins anything of it any more.
    is_over: AtomicBool,
    /// Nobody needs it any more, and it goes on ([`Run::is_given_up`]).
    is_let_be: AtomicBool,
    /// The run that this one is a part of, if it's one, and what parts a run has ([`Run::part`]).
    of: Option<Arc<Run>>,
    parts: Mutex<Vec<Weak<Run>>>,
    /// What was promised in it: over, once it is, as its threads can't say it any more.
    promised: Mutex<Vec<Weak<Job>>>,
    /// None for the process's own work.
    is: Option<Arc<dyn Fn() -> Option<Arc<dyn Runs>> + Send + Sync>>,
    /// Says how many of Lean's tasks in it compute, or wait for a thread to do that ([`Run::has_tasks`]).
    tasks: OnceLock<Box<dyn Fn() -> usize + Send + Sync>>,
    /// How many are at work in it, and in its parts, ahead of whoever needs them ([`may_begin_ahead`]).
    ahead: AtomicUsize,
    /// What the machine's processors do; and for how many of these there were some as somebody of the run asked last, and when that was.
    processors: Mutex<(slean_os::Load, Option<(Instant, usize)>)>,
}

/// As good as no bound.
const ANY: isize = isize::MAX / 2;

impl Run {
    fn with(
        is: Option<Arc<dyn Fn() -> Option<Arc<dyn Runs>> + Send + Sync>>,
        of: Option<Arc<Run>>,
    ) -> Arc<Run> {
        Arc::new(Run {
            room: AtomicIsize::new(ANY + 1),
            most: AtomicIsize::new(ANY),
            queued: AtomicUsize::new(0),
            is_over: AtomicBool::new(false),
            is_let_be: AtomicBool::new(false),
            of,
            parts: Mutex::default(),
            promised: Mutex::default(),
            is,
            tasks: OnceLock::new(),
            ahead: AtomicUsize::new(0),
            processors: Mutex::new((slean_os::Load::new(), None)),
        })
    }

    /// `is` gives what it is, for as long as that's there.
    pub fn new(is: impl Fn() -> Option<Arc<dyn Runs>> + Send + Sync + 'static) -> Arc<Run> {
        Run::with(Some(Arc::new(is)), None)
    }

    /// A part of the run that the calling thread is in: one try of several, which may never end. It's that run's work in all, but whoever waits for it can give it up by itself
    /// ([`Run::is_given_up`]), which leaves the others as they are. It has as many threads as that run was given, or as there are, and not some of that run's: one that's given up may keep them.
    /// (Then what it hands in may wait for good, as all of its threads may be at something without an end. So nobody in another part may wait for that.)
    pub fn part() -> Arc<Run> {
        let whole = here().whole().clone();
        let part = Run::with(whole.is.clone(), Some(whole.clone()));
        part.keep_to(whole.threads().unwrap_or_else(crate::concurrency::threads));
        {
            let mut parts = lock(&whole.parts);
            // (now and then those go that nobody has any more)
            if parts.len() == parts.capacity() {
                parts.retain(|p| p.strong_count() > 0);
            }
            parts.push(Arc::downgrade(&part));
        }
        // (whoever ends that run says so before he looks at its parts)
        if whole.is_over.load(Ordering::SeqCst) {
            part.is_lost();
        }
        part
    }

    /// Nobody needs it any more, and it goes on all the same, as nothing can stop it. None of its threads has a place from now on, those that are there by now and those that come later: so it
    /// holds up nobody, whatever it still does. (There are never more of them than it was given.)
    pub fn is_given_up(&self) {
        // (whoever comes into it says so before he asks for this: `Desk::is_in`)
        self.is_let_be.store(true, Ordering::SeqCst);
        self.gives_its_places();
    }

    /// The run that it's a part of, or itself.
    fn whole(self: &Arc<Run>) -> &Arc<Run> {
        self.of.as_ref().unwrap_or(self)
    }

    fn its_parts(&self) -> Vec<Arc<Run>> {
        lock(&self.parts).iter().filter_map(Weak::upgrade).collect()
    }

    /// It was given `n` threads of its own (`-j n`), whoever is in it among them.
    pub fn keep_to(&self, n: usize) {
        let most = isize::try_from(n).unwrap_or(ANY).clamp(1, ANY) - 1;
        let before = self.most.swap(most, Ordering::AcqRel);
        self.room.fetch_add(most - before, Ordering::AcqRel);
        self.has_more_room();
    }

    /// How many threads it has, the one that runs it among them; none where nobody said.
    fn threads(&self) -> Option<usize> {
        let most = self.most.load(Ordering::Relaxed);
        (most < ANY).then_some(most.unsigned_abs() + 1)
    }

    /// Nobody waits for it any more, whatever its threads still do in it: they have no places from now on, and others work there. One that comes out of it has a place
    /// again.
    pub fn gives_its_places(&self) {
        // (whoever enters it says so before he asks whether it's over: `in_run`)
        fence(Ordering::SeqCst);
        for desk in &DESKS[..USED.load(Ordering::Acquire)] {
            desk.gives_its_place(number_of(self));
        }
        (self.its_parts().iter()).for_each(|part| part.gives_its_places());
        looks_for_one();
    }

    /// A thread of it was lost ([`is_lost`]), and so the run: nobody begins more of it, who waits for some of it in another run is told, and what its other threads are
    /// still at takes no place.
    pub fn is_lost(&self) {
        self.is_over.store(true, Ordering::SeqCst);
        // (what lies there of it and of its parts goes before any place comes back: else whoever comes for that one begins some of it, and nobody would wait for that)
        let parts = self.its_parts();
        for part in &parts {
            part.is_over.store(true, Ordering::SeqCst);
        }
        let all_of_it = std::iter::once(self).chain(parts.iter().map(|part| &**part));
        let gone: Vec<_> =
            in_queue(|all| all_of_it.flat_map(|run| all.takes_all_of(run)).collect());
        self.gives_its_places();
        // (nor does what's ahead of whoever needs it count any more: [`IsAhead`])
        AHEAD.fetch_sub(self.ahead.swap(0, Ordering::Relaxed), Ordering::Relaxed);
        gone.iter().for_each(|p| p.job.ends(Some(Failed::Lost)));
        parts.iter().for_each(|part| part.is_lost());
        // (one that's promised after this finds the run over: `promised`)
        let promised = std::mem::take(&mut *lock(&self.promised));
        let promised = promised.iter().filter_map(Weak::upgrade);
        promised.for_each(|job| job.ends(Some(Failed::Lost)));
        looks_again();
    }

    /// `job` was promised in it, or is up to it.
    fn promises(&self, job: &Arc<Job>) {
        let mut all = lock(&self.promised);
        // (now and then those go that nobody has any more)
        if all.len() == all.capacity() {
            all.retain(|j| j.strong_count() > 0);
        }
        all.push(Arc::downgrade(job));
        drop(all);
        if self.is_over.load(Ordering::SeqCst) {
            job.ends(Some(Failed::Lost));
        }
    }

    fn has_room(&self) -> bool {
        self.room.load(Ordering::Relaxed) > 0
    }

    /// So many of its threads are at something else, or at nothing.
    fn gives(&self, n: isize) {
        self.room.fetch_add(n, Ordering::AcqRel);
        self.has_more_room();
    }

    fn has_more_room(&self) {
        if self.most.load(Ordering::Relaxed) >= ANY {
            // (it always has)
            return;
        }
        // (the room is given back before this looks: [`Queue::puts`])
        fence(Ordering::SeqCst);
        if self.queued.load(Ordering::Acquire) > 0 {
            // (what of it lies there may begin now)
            in_queue(|_| ());
        }
        looks_for_one();
    }
}

thread_local! {
    /// The run that this thread is in now: said by whoever binds a session to it, and by nobody else.
    static RUN: RefCell<Option<Arc<Run>>> = const { RefCell::new(None) };
}

/// What a thread is in: a run, or none.
pub struct In {
    run: Option<Arc<Run>>,
    /// Whether it's one of the threads that the run was given ([`Run::keep_to`]). Lean's own, for its tasks, are there besides these, as in Lean's runtime.
    is_one_of_its: bool,
    /// Whether it does something there now ([`HAS_ROOM`]).
    is_at_work: bool,
}

impl From<Option<Arc<Run>>> for In {
    fn from(run: Option<Arc<Run>>) -> In {
        // (whoever binds his session once more in the middle of a part of it stays in that)
        let here = here();
        let is_its = |whole: &Arc<Run>| Arc::ptr_eq(whole, run.as_ref().unwrap_or(&nobodys()));
        let run = match here.of.as_ref().is_some_and(is_its) {
            true => Some(here),
            false => run,
        };
        In {
            run,
            is_one_of_its: true,
            is_at_work: true,
        }
    }
}

impl In {
    /// For a thread that a run has besides those that it was given.
    pub fn beside(run: Option<Arc<Run>>) -> In {
        In {
            is_one_of_its: false,
            ..In::from(run)
        }
    }
}

thread_local! {
    /// Whether this thread is at work in the run that it's in, and doesn't rest there: then it has one of its places ([`Run::room`]), or one that it has brought along.
    static HAS_ROOM: Cell<bool> = const { Cell::new(true) };
    /// ([`In::is_one_of_its`])
    static IS_ONE_OF_ITS: Cell<bool> = const { Cell::new(true) };
}

/// From now on the calling thread is in that run, or in none; what it was in comes back. (Whoever says so gives that back at the end.) It has a place in the run that it's in
/// and in no other: what the one before has handed in goes on without it.
pub fn in_run(to: impl Into<In>) -> In {
    let to = to.into();
    let (was, is) = (here(), to.run.clone().unwrap_or_else(nobodys));
    let before = In {
        run: RUN.replace(to.run),
        is_one_of_its: IS_ONE_OF_ITS.get(),
        is_at_work: HAS_ROOM.get(),
    };
    if Arc::ptr_eq(&was, &is) {
        // (it goes on as what it is there)
        return before;
    }
    let is_free = desk_here().is_some_and(|desk| desk.is_in(&is));
    IS_ONE_OF_ITS.set(to.is_one_of_its);
    HAS_ROOM.set(to.is_at_work);
    if to.is_one_of_its && to.is_at_work {
        // (it doesn't wait for a place there: there may be one more at work for a moment)
        is.room.fetch_sub(1, Ordering::AcqRel);
    }
    if before.is_one_of_its && before.is_at_work {
        was.gives(1);
    }
    if is_free {
        looks_for_one();
    }
    before
}

/// The process's own work is a run, too.
pub fn nobodys() -> Arc<Run> {
    static NOBODYS: OnceLock<Arc<Run>> = OnceLock::new();
    NOBODYS.get_or_init(|| Run::with(None, None)).clone()
}

/// The run that the calling thread is in. (None, as at first, for one that's about to be gone and lets go of what it had: what it hands in then is nobody's.)
fn here() -> Arc<Run> {
    let its = RUN.try_with(|run| run.borrow().clone());
    its.ok().flatten().unwrap_or_else(nobodys)
}

/// The job of whose items the calling thread is at one. (None for one that's about to be gone.)
fn at_now() -> Option<Arc<Job>> {
    CURRENT.try_with(|c| c.borrow().clone()).ok().flatten()
}

/// How many threads that one was given ([`Run::keep_to`]), if it was.
pub(crate) fn threads_of_this_run() -> Option<usize> {
    RUN.with_borrow(|run| run.as_ref().and_then(|run| run.threads()))
}

/// That the calling thread may begin pieces of a job. Nothing is begun without one ([`works_at`]), and there are two ways to get it.
struct Pass(());

impl Pass {
    /// For a thread of the desks that has nothing on its stack: it goes into whatever run that is.
    fn at_the_bottom(_: &Bottom) -> Pass {
        Pass(())
    }

    /// For a thread in the middle of something that waits for `this`, by the run that it's in now: one that goes to another run's work lets go of all that it keeps of this one, and
    /// takes this one with it where it overflows its stack there. What it lends itself it does on whatever stack it has, also what another one has left of that: whether it can was settled
    /// as it handed that in.
    fn for_one_who_waits(job: &Job, this: &Job) -> Option<Pass> {
        let is_its_own = !job.needs_a_thread && std::ptr::eq(job, this);
        let has_enough = || is_its_own || fits(&job.kind) || job.is_refused.load(Ordering::Acquire);
        let may = Arc::ptr_eq(&here(), &job.whose) && !job.kind.is_on_its_own && has_enough();
        may.then_some(Pass(()))
    }
}

/// (Only [`sits`] has one.)
struct Bottom(());

// ---- Pieces -----------------------------------------------------------------------------------------------------------------------------------------

/// Some of a job's items, that one thread is at. Whoever is free cuts from it.
struct Piece {
    job: Arc<Job>,
    /// The next item and the end, in one word: both are read and changed together. The one only grows and the other only gets less, so no value comes twice.
    range: AtomicU64,
    /// Whether it's none of that, but all that can begin of [`steps`] ([`Job::ready`]).
    is_the_list: bool,
    /// Where in the queue it lies, if it does: written with the queue's lock held.
    at: Mutex<Option<At>>,
    /// Whether its maker has it on his desk until all is over (a list alone), so that whoever looks finds it there.
    is_on_a_desk: AtomicBool,
}

const fn range(from: u32, to: u32) -> u64 {
    (from as u64) << 32 | to as u64
}

/// The next item and the end.
const fn ends(r: u64) -> (u32, u32) {
    ((r >> 32) as u32, r as u32)
}

impl Piece {
    fn new(job: &Arc<Job>, from: u32, to: u32) -> Arc<Piece> {
        Arc::new(Piece {
            job: job.clone(),
            range: AtomicU64::new(range(from, to)),
            is_the_list: false,
            at: Mutex::new(None),
            is_on_a_desk: AtomicBool::new(false),
        })
    }

    fn the_list(job: &Arc<Job>) -> Arc<Piece> {
        Arc::new(Piece {
            job: job.clone(),
            range: AtomicU64::new(0),
            is_the_list: true,
            at: Mutex::new(None),
            is_on_a_desk: AtomicBool::new(false),
        })
    }

    /// Changes the range to what `f` makes of it, if that's anything: what it was.
    fn changes(&self, f: impl Fn(u32, u32) -> Option<u64>) -> Option<(u32, u32)> {
        let new = |r| {
            let (from, to) = ends(r);
            (from < to).then(|| f(from, to)).flatten()
        };
        let was = (self.range).try_update(Ordering::AcqRel, Ordering::Relaxed, new);
        was.ok().map(ends)
    }

    /// The next item, which is the caller's.
    #[inline]
    fn next(&self) -> Option<usize> {
        if self.is_the_list {
            return self.job.ready.first().map(|i| i as usize);
        }
        let was = self.changes(|from, to| Some(range(from + 1, to)));
        was.map(|(from, _)| from as usize)
    }

    /// Half of what's left, for somebody else.
    fn cut(self: &Arc<Piece>) -> Option<Arc<Piece>> {
        if self.is_the_list {
            // (whoever comes takes one after the other)
            return (!self.is_empty()).then(|| self.clone());
        }
        let half = |from: u32, to: u32| (to - from).div_ceil(2);
        let (from, to) = self.changes(|from, to| Some(range(from, to - half(from, to))))?;
        Some(Piece::new(&self.job, to - half(from, to), to))
    }

    /// All that's left, as a piece of its own.
    fn takes_all(&self) -> Option<Arc<Piece>> {
        let (from, to) = self.changes(|_, _| Some(0))?;
        Some(Piece::new(&self.job, from, to))
    }

    fn is_empty(&self) -> bool {
        if self.is_the_list {
            return self.job.ready.count.load(Ordering::Acquire) == 0;
        }
        let (from, to) = ends(self.range.load(Ordering::Acquire));
        from >= to
    }
}

/// The items that one thread gets of a job. (The count is the thread's, not the piece's: two may have one piece, whoever took it from the queue and whoever
/// fetches it.)
struct Items {
    lies: Rc<Lies>,
    job: Arc<Job>,
    begun: Cell<usize>,
    /// Of a thread of the desks: it leaves the rest to others for what's above this.
    helps: Option<Level>,
    /// Whether the piece was another's, or lay in the queue.
    is_cut: bool,
}

impl Items {
    /// The next one: of the piece, or of what others of the same job have left. So whatever a thread has for itself is made once for a job.
    #[inline]
    fn next(&self) -> Option<usize> {
        if let Some(level) = self.helps
            && self.begun.get() > 0
            && self.is_wanted_elsewhere(level)
        {
            self.leaves();
            return None;
        }
        let next = self.lies.with(|piece| piece.next());
        let i = next.or_else(|| self.next_of_others())?;
        self.begun.set(self.begun.get() + 1);
        // (the piece that this thread cut lies on its own desk by now: what's left of it is for others, and nobody else says so)
        if self.is_cut && self.begun.get() == 1 {
            arrives();
            looks_for_one();
        }
        Some(i)
    }

    /// Whether a thread that helps should leave this between two items: for something more urgent, because one too many is at work, or because nobody needs it
    /// any more.
    #[inline]
    fn is_wanted_elsewhere(&self, level: Level) -> bool {
        is_outranked(level)
            || places().count > most()
            || self.job.whose.is_over.load(Ordering::Relaxed)
    }

    /// What's left here is for whoever is free next, or for its maker, if he waits by now: the others may need what he holds before they can come ([`is_another_s`]).
    #[cold]
    fn leaves(&self) {
        let piece = self.lies.with(Clone::clone);
        let is_there = match piece.takes_all() {
            Some(rest) => queues(rest),
            // (its maker's desk has it, and he does it. Or he has none, or too little stack to do it: then it's for whoever comes next)
            None if !piece.is_empty() => {
                match self.job.needs_a_thread || !piece.is_on_a_desk.load(Ordering::Acquire) {
                    true => queues_once(piece),
                    false => Ok(()),
                }
            }
            None => return,
        };
        if is_there.is_err() {
            return self.job.ends(Some(Failed::Lost));
        }
        // (after it's there, [`wait_for`]; and before others are woken, which can take a while where the system gives none)
        self.job.wakes_who_waits();
        wakes();
    }

    #[cold]
    fn next_of_others(&self) -> Option<usize> {
        // (one item each: there are no others. And a list has all that there is)
        if !matches!(self.job.does, Does::Lent(_)) || self.lies.with(|piece| piece.is_the_list) {
            return None;
        }
        loop {
            let queued = || self.job.takes_queued();
            let more = cut_from_a_desk(Looks::Within(&self.job)).or_else(queued)?;
            let i = more.next();
            self.lies.is_now(more);
            looks_for_one();
            // (somebody may have cut all of it by now)
            if i.is_some() {
                return i;
            }
        }
    }
}

// ---- Jobs -------------------------------------------------------------------------------------------------------------------------------------------

/// How a job's pieces are done.
enum Does {
    /// By what its caller lends.
    Lent(Arc<Loan<Items>>),
    /// One item, once.
    Own(Mutex<Option<Box<dyn FnOnce() + Send>>>),
    /// By nobody here: somebody says that it's over.
    Promised,
}

/// Those of a job's steps that can begin, the lowest first.
#[derive(Default)]
struct Ready {
    count: AtomicUsize,
    all: Mutex<BinaryHeap<std::cmp::Reverse<u32>>>,
}

impl Ready {
    fn first(&self) -> Option<u32> {
        if self.count.load(Ordering::Acquire) == 0 {
            return None;
        }
        let mut all = lock(&self.all);
        let first = all.pop();
        self.count.store(all.len(), Ordering::Release);
        first.map(|i| i.0)
    }

    fn come(&self, these: impl Iterator<Item = u32>) {
        let mut all = lock(&self.all);
        all.extend(these.map(std::cmp::Reverse));
        self.count.store(all.len(), Ordering::Release);
    }
}

/// Why something is over that nobody came to the end of.
enum Failed {
    /// (in a build that unwinds)
    Panic(Box<dyn Any + Send>),
    /// Its thread stopped for good ([`is_lost`]), or its run did.
    Lost,
    /// All who could say what was promised are gone.
    Unsaid,
    /// It needs a thread of the desks for itself ([`Kind::on_its_own`]), and the system gives none.
    Refused,
}

impl Failed {
    /// Whoever waited for it in the same run ends as well.
    fn goes_on(self) -> ! {
        match self {
            Failed::Panic(p) => resume_unwind(p),
            Failed::Lost => {
                crate::panic::ends_with_its_run("a thread that worked on this was lost")
            }
            Failed::Unsaid => panic!("this was promised, and nobody said it"),
            Failed::Refused => panic!("{}", crate::thread::REFUSED),
        }
    }
}

/// Work that somebody waits for as a whole.
struct Job {
    does: Does,
    /// (its rank at least that of the work that it was made in)
    kind: Kind,
    whose: Arc<Run>,
    /// Nobody does it where he is: neither who made it, nor (as far as anybody knows) who waits for it ([`Level`]).
    needs_a_thread: bool,
    /// Whether the run counts it ([`Runs::is_begun`]), and hasn't been told that it's over.
    is_counted: AtomicBool,
    /// How many more threads there's memory for, by what there was as it began ([`Kind::until_the_purse_holds`]).
    room: Option<AtomicIsize>,
    /// How many pieces of it lie in the queue.
    queued: AtomicUsize,
    /// (of [`steps`] alone)
    ready: Ready,
    /// Whether the system gave no thread for it while somebody waited: he does it, on the stack that he has.
    is_refused: AtomicBool,
    /// How many of its items aren't over.
    left: AtomicUsize,
    /// The job in one of whose items it was made, and how many there are up there.
    above: Option<Arc<Job>>,
    depth: usize,
    marks: Marks,
    /// The heartbeats of those who did some of it for its maker.
    heartbeats: AtomicU64,
    ends: Mutex<Ends>,
}

/// What a job's end goes by.
#[derive(Default)]
struct Ends {
    is_over: bool,
    /// What its run is, until it's over. (None from the start where nobody can say it: a run that's only a number of threads.)
    run: Option<Arc<dyn Runs>>,
    /// Who waits for it.
    waiting: Vec<Thread>,
    /// Who is told if the system gives no thread for it, and hears of its end from somebody else ([`Later::tells_if_refused`]).
    if_refused: Option<Thread>,
    /// What can begin once it's over ([`after`]).
    next: Vec<Arc<Held>>,
    failed: Option<Failed>,
}

/// One that waits for others to be over ([`after`]).
struct Held {
    piece: Arc<Piece>,
    /// For how many still, and one more until all are noted.
    waits: AtomicUsize,
    /// These, until all are over.
    needs: Mutex<Vec<Arc<Held>>>,
}

impl Held {
    /// One that it waited for is over: its piece, if that was the last one and nobody has begun it.
    fn one_less(&self) -> Option<Arc<Piece>> {
        if self.waits.fetch_sub(1, Ordering::AcqRel) > 1 {
            return None;
        }
        drop(std::mem::take(&mut *lock(&self.needs)));
        (!self.piece.is_empty()).then(|| self.piece.clone())
    }
}

/// How many more threads may be at something.
fn takes_one(of: &AtomicIsize) -> bool {
    let take = |n: isize| (n > 0).then_some(n - 1);
    of.try_update(Ordering::AcqRel, Ordering::Relaxed, take)
        .is_ok()
}

impl Job {
    fn new(does: Does, kind: Kind, items: usize) -> Job {
        crate::step::spoils("another thread");
        let whose = if kind.is_apart { nobodys() } else { here() };
        let (is_lent, above) = match does {
            Does::Lent(_) => (true, at_now()),
            Does::Own(_) | Does::Promised => (false, None),
        };
        // (What's lent by no piece comes before all that waits, since its thread is there and at it. One with too little stack for it waits, and another one has his place: so that holds up
        // nobody else's either. That's so because its maker is at it, and is nothing that an item of it could hand on: what waits by itself has the rank that it says, or that of the piece
        // that hands it in, if that's higher.)
        let made_by = at_now().map(|job| job.kind.rank);
        let least = match is_lent {
            true => made_by.unwrap_or(Level::FIRST),
            false => made_by.filter(|rank| *rank < Level::FIRST).unwrap_or(0),
        };
        let kind = Kind {
            rank: kind.rank.max(least),
            memory: if is_lent { kind.memory } else { 0 },
            ..kind
        };
        // (one with too little stack for it waits for those that have enough; what says nothing is his own code, as if he called it)
        let needs_a_thread = !(is_lent || kind.is_ahead) || !is_mine(&kind);
        // (nobody works at a promise, and the run may keep it itself)
        let is_promise = matches!(does, Does::Promised);
        let run = whose
            .is
            .as_ref()
            .filter(|_| !is_promise)
            .and_then(|is| is());
        Job {
            does,
            kind,
            whose,
            needs_a_thread,
            is_counted: AtomicBool::new(false),
            room: (kind.memory > 0).then(|| {
                let all = isize::try_from(crate::mem::available() / kind.memory).unwrap_or(ANY);
                // (its maker is one of them, where he can do it; one does it in any case)
                AtomicIsize::new((all - 1).max(isize::from(needs_a_thread)))
            }),
            queued: AtomicUsize::new(0),
            ready: Ready::default(),
            is_refused: AtomicBool::new(false),
            left: AtomicUsize::new(items),
            depth: above.as_ref().map_or(0, |job| job.depth + 1),
            above,
            marks: if kind.is_apart {
                Marks::none()
            } else {
                Marks::here()
            },
            heartbeats: AtomicU64::new(0),
            ends: Mutex::new(Ends {
                run,
                ..Ends::default()
            }),
        }
    }

    /// How urgent it is in the queue. (What lies on a desk is for whoever wants to help: [`Level::of`] with false.)
    fn level(&self) -> Level {
        Level::of(self.needs_a_thread, self.kind.rank)
    }

    fn is_over(&self) -> bool {
        // (that all items are done is enough, and `ends` may not say so yet: whoever says it is about to)
        self.left.load(Ordering::Acquire) == 0 || lock(&self.ends).is_over
    }

    /// Whether it's `other`, or was made by one of its items, or by one of such a one's.
    fn is_of(&self, other: &Job) -> bool {
        let mut at = Some(self);
        while let Some(job) = at.filter(|job| job.depth >= other.depth) {
            if std::ptr::eq(job, other) {
                return true;
            }
            at = job.above.as_deref();
        }
        false
    }

    /// `n` of its items are over.
    fn done(&self, n: usize) {
        if n > 0 && self.left.fetch_sub(n, Ordering::AcqRel) == n {
            self.ends(None);
        }
    }

    /// It's over, once: who waits goes on, and what comes after it begins. Or is over as well, and what comes after that, where their run was lost: one after the other, since a
    /// chain of them may be as long as a file.
    fn ends(&self, failed: Option<Failed>) {
        let mut over = self.is_over_now(failed);
        while let Some(held) = over.pop() {
            match held.one_less().map(queues) {
                Some(Ok(())) => wakes(),
                Some(Err(piece)) => over.extend(piece.job.is_over_now(Some(Failed::Lost))),
                None => {}
            }
        }
    }

    /// The same, but for what comes after it.
    fn is_over_now(&self, failed: Option<Failed>) -> Vec<Arc<Held>> {
        let mut ends = lock(&self.ends);
        if ends.is_over {
            return Vec::new();
        }
        ends.is_over = true;
        if let Some(failed) = failed {
            ends.failed.get_or_insert(failed);
        }
        let waiting = std::mem::take(&mut ends.waiting);
        let next = std::mem::take(&mut ends.next);
        // (who still has this doesn't keep the run for it, and nobody begins a piece of it: `work`)
        let run = ends.run.take();
        drop(ends);
        if let Some(run) = run.filter(|_| self.is_counted.swap(false, Ordering::AcqRel)) {
            run.is_done();
        }
        waiting.iter().for_each(Thread::unpark);
        next
    }

    fn failed(&self) -> Option<Failed> {
        lock(&self.ends).failed.take()
    }

    /// Somebody has left something of it, which is there for whoever waits.
    fn wakes_who_waits(&self) {
        let waiting = std::mem::take(&mut lock(&self.ends).waiting);
        waiting.iter().for_each(Thread::unpark);
    }

    /// The calling thread is unparked once it's over, or once somebody has left something of it. Whether it's over already.
    fn notes_who_waits(&self) -> bool {
        let me = std::thread::current();
        let mut ends = lock(&self.ends);
        if !ends.is_over && ends.waiting.iter().all(|t| t.id() != me.id()) {
            ends.waiting.push(me);
        }
        ends.is_over
    }

    fn has_room(&self) -> bool {
        let has = |room: &AtomicIsize| room.load(Ordering::Relaxed) > 0;
        self.whose.has_room() && self.room.as_ref().is_none_or(has)
    }

    /// Whether one more thread may work at it, which does then: the place is kept for it until it's in that run ([`Job::is_there`]).
    fn takes_room(&self) -> bool {
        if !takes_one(&self.whose.room) {
            return false;
        }
        if !self.room.as_ref().is_none_or(takes_one) {
            self.whose.room.fetch_add(1, Ordering::AcqRel);
            return false;
        }
        true
    }

    /// One that took a place to help is in the run now, and has its place there, or doesn't come: the one that was kept for it is free.
    fn is_there(&self) {
        self.whose.gives(1);
    }

    /// One that came to help is gone. (Its place in the run went as it left that.)
    fn is_left(&self) {
        let Some(room) = &self.room else { return };
        room.fetch_add(1, Ordering::AcqRel);
        // (as in [`Run::has_more_room`])
        fence(Ordering::SeqCst);
        if self.queued.load(Ordering::Acquire) > 0 {
            in_queue(|_| ());
        }
        looks_for_one();
    }

    /// One of its pieces that lie in the queue.
    fn takes_queued(&self) -> Option<Arc<Piece>> {
        let any = self.queued.load(Ordering::Acquire) > 0;
        let its = |p: &Piece| std::ptr::eq(&*p.job, self) && !p.is_empty();
        let run = number_of(&self.whose);
        any.then(|| in_queue(|all| all.first_of(run, its).and_then(|at| all.takes(run, &at))))
            .flatten()
    }
}

// ---- What comes along --------------------------------------------------------------------------------------------------------------------------------

/// Runs a function where a mark of the thread that made the work holds.
pub type Under = Arc<dyn Fn(&mut dyn FnMut()) + Send + Sync>;

/// Gives the calling thread's mark; none where there's nothing to say.
pub type Marker = fn() -> Option<Under>;

static MARKERS: Slots<Marker> = Slots::new();

/// Every piece runs with what `mark` says on the thread that made it, beside its run ([`Runs::within`]). Said once, before the first piece that needs it.
pub fn carries(mark: Marker) {
    MARKERS.has(mark, |a, b| std::ptr::fn_addr_eq(*a, *b));
}

/// A few things that are set once and stay, for whoever asks without a lock.
struct Slots<T>([OnceLock<T>; 8]);

impl<T> Slots<T> {
    const fn new() -> Slots<T> {
        Slots([const { OnceLock::new() }; 8])
    }

    fn has(&self, t: T, is_same: impl Fn(&T, &T) -> bool) {
        let mut t = Some(t);
        for slot in &self.0 {
            let there = slot.get_or_init(|| t.take().expect("kept until a slot has it"));
            if t.as_ref().is_none_or(|t| is_same(t, there)) {
                return;
            }
        }
        panic!("more than there's room for");
    }

    fn each(&self) -> impl Iterator<Item = &T> {
        self.0.iter().map_while(OnceLock::get)
    }
}

struct Marks {
    /// This is an install's own work ([`crate::fsgate`]).
    is_exempt: bool,
    others: Vec<Under>,
}

impl Marks {
    /// (a run has its own)
    fn none() -> Marks {
        Marks {
            is_exempt: false,
            others: Vec::new(),
        }
    }

    fn here() -> Marks {
        Marks {
            is_exempt: crate::fsgate::is_exempt(),
            others: MARKERS.each().filter_map(|m| m()).collect(),
        }
    }

    /// `f` with all of them.
    fn with(&self, f: &mut dyn FnMut()) {
        fn go(all: &[Under], f: &mut dyn FnMut()) {
            match all.split_first() {
                None => f(),
                Some((first, rest)) => first(&mut || go(rest, f)),
            }
        }
        crate::fsgate::with_exempt(self.is_exempt, || go(&self.others, f));
    }
}

/// How a thread's heartbeats are read and set.
type Heartbeats = (fn() -> u64, fn(u64));
static HEARTBEATS: OnceLock<Heartbeats> = OnceLock::new();

/// By what Lean's code counts how long it works. Whoever hands in what he waits for ([`each`], [`both`], [`steps`]) is charged for all of it, whichever threads did it; a
/// [`later`] has a count of its own, as a task has.
pub fn counts_heartbeats(get: fn() -> u64, set: fn(u64)) {
    let _ = HEARTBEATS.set((get, set));
}

/// What `f` takes, and the thread's own count is as before.
fn heartbeats_of(f: impl FnOnce()) -> u64 {
    let Some((get, set)) = HEARTBEATS.get() else {
        f();
        return 0;
    };
    let before = get();
    set(0);
    f();
    let took = get();
    set(before);
    took
}

// ---- The desks --------------------------------------------------------------------------------------------------------------------------------------

/// The pieces that a thread is at, the oldest first: an item of one may make another job, whose piece lies on top. (Each on a cache line of its own: its
/// owner writes there all the time.)
#[repr(align(128))]
struct Desk {
    /// How many lie there. (Whoever looks for work reads this alone, of nearly all.)
    count: AtomicUsize,
    pieces: Mutex<Pieces>,
    is_somebodys: AtomicBool,
    /// Whether its thread stays where it is for good, and nobody has looked after that ([`looks_again`]).
    is_lost: AtomicBool,
    /// Whether its own thread has the lock of `pieces`, or is about to: one that's lost with it has it for good.
    is_its_owners: AtomicBool,
    /// What [`PLACES`] has of its thread ([`Place`]), and the run that the thread is in: so that whoever ends that run can give the place away.
    place: AtomicU64,
    run: AtomicUsize,
}

/// What [`PLACES`] has of a thread, in one word.
#[derive(Clone, Copy)]
struct Place {
    /// 1 for one of the desks' at work, and less or more as it waits or works beside others.
    count: i16,
    /// Whether it's one of the desks' threads ([`AT_WORK`]).
    is_desks: bool,
    /// It was given away: the thread's own count ([`COUNTED`]) goes on, and holds again once it comes out of that run.
    is_gone: bool,
    /// How often the thread has gone from one run to another: who gives a place away means the run that he has read.
    turn: u64,
}

impl Place {
    const fn word(self) -> u64 {
        self.count as u16 as u64
            | (self.is_desks as u64) << 16
            | (self.is_gone as u64) << 17
            | self.turn << 18
    }

    const fn of(word: u64) -> Place {
        Place {
            count: word as u16 as i16,
            is_desks: word >> 16 & 1 == 1,
            is_gone: word >> 17 & 1 == 1,
            turn: word >> 18,
        }
    }
}

impl Desk {
    /// `f`, by the desk's own thread, with what lies there.
    fn has_its_own<R>(&self, f: impl FnOnce(&mut Pieces) -> R) -> R {
        self.is_its_owners.store(true, Ordering::Release);
        let r = f(&mut lock(&self.pieces));
        self.is_its_owners.store(false, Ordering::Release);
        r
    }

    /// `f` changes what's said of its thread's place, if that gives anything: what it was.
    fn changes(&self, f: impl Fn(Place) -> Option<Place>) -> Option<Place> {
        let new = |word| f(Place::of(word)).map(Place::word);
        let was = (self.place).try_update(Ordering::SeqCst, Ordering::SeqCst, new);
        was.ok().map(Place::of)
    }

    /// Its thread, the caller, goes into `run`. A place that was given away with the one that it was in is its own again, though there may be one too many at work for a
    /// moment. Whether another one may have a place now, for whom the caller looks then: the run is over or given up, and has none for this thread, or this one rests and lends its own again.
    #[must_use]
    fn is_in(&self, run: &Run) -> bool {
        let number = number_of(run);
        if self.run.load(Ordering::Relaxed) == number {
            return false;
        }
        self.run.store(number, Ordering::SeqCst);
        let count = COUNTED.get();
        let was = self.changes(|p| {
            Some(Place {
                // fits: a few guards of one thread
                count: count as i16,
                is_gone: false,
                turn: p.turn + 1,
                ..p
            })
        });
        let more = was.filter(|p| p.is_gone).map_or(0, |was| {
            let more = count - isize::from(was.count);
            adds(was.is_desks, more);
            more
        });
        // (whoever ends that run says so before he looks here)
        fence(Ordering::SeqCst);
        let has_none = run.is_over.load(Ordering::SeqCst) || run.is_let_be.load(Ordering::SeqCst);
        if has_none {
            self.gives_its_place(number);
        }
        has_none || more < 0
    }

    /// Its thread has no place any more, if it's in that run.
    fn gives_its_place(&self, run: usize) {
        let turn = Place::of(self.place.load(Ordering::SeqCst)).turn;
        if self.run.load(Ordering::SeqCst) != run {
            return;
        }
        // (another turn by now: it has come out of it)
        let was = self.changes(|p| {
            (p.turn == turn && !p.is_gone).then_some(Place {
                // (what one that rests has lent to another is over as well)
                count: 0,
                is_gone: true,
                ..p
            })
        });
        if let Some(was) = was {
            adds(was.is_desks, -isize::from(was.count));
        }
    }
}

struct Pieces {
    all: Vec<Arc<Piece>>,
    /// All before this one are empty, and stay so. (A recursion that shares out work at each level has one there for each.)
    from: usize,
}

impl Pieces {
    /// The first piece from the `i`th on for which `is_it` says so, and which it is.
    fn first(&mut self, i: usize, is_it: impl Fn(&Piece) -> bool) -> Option<(usize, Arc<Piece>)> {
        let is_done = |p: &Arc<Piece>| !p.is_the_list && p.is_empty();
        while self.all.get(self.from).is_some_and(is_done) {
            self.from += 1;
        }
        let from = i.max(self.from);
        let at = from + self.all.get(from..)?.iter().position(|p| is_it(p))?;
        Some((at, self.all[at].clone()))
    }
}

/// (No bound on threads: what one hands in that gets none goes into the queue.)
const MOST_DESKS: usize = 1024;
static DESKS: [Desk; MOST_DESKS] = [const {
    Desk {
        count: AtomicUsize::new(0),
        pieces: Mutex::new(Pieces {
            all: Vec::new(),
            from: 0,
        }),
        is_somebodys: AtomicBool::new(false),
        is_lost: AtomicBool::new(false),
        is_its_owners: AtomicBool::new(false),
        place: AtomicU64::new(0),
        run: AtomicUsize::new(0),
    }
}; MOST_DESKS];

/// None behind this one was ever used.
static USED: AtomicUsize = AtomicUsize::new(0);

/// A thread's desk, for as long as it lives.
struct Mine(Cell<Option<usize>>);

impl Mine {
    fn new() -> Mine {
        let free = |d: &Desk| !d.is_somebodys.swap(true, Ordering::AcqRel);
        let at = DESKS.iter().position(free);
        if let Some(at) = at {
            USED.fetch_max(at + 1, Ordering::AcqRel);
            AT.set(at + 1);
            let (count, is_desks) = (COUNTED.get(), IS_DESKS.get());
            DESKS[at].changes(|p| {
                Some(Place {
                    // fits: a few guards of one thread
                    count: count as i16,
                    is_desks,
                    is_gone: false,
                    turn: p.turn + 1,
                })
            });
            DESKS[at].run.store(0, Ordering::SeqCst);
            // (it counts for nothing yet)
            let _ = DESKS[at].is_in(&here());
        }
        Mine(Cell::new(at))
    }
}

impl Drop for Mine {
    fn drop(&mut self) {
        if let Some(at) = self.0.get() {
            DESKS[at].is_somebodys.store(false, Ordering::Release);
        }
    }
}

thread_local! {
    static MINE: Mine = Mine::new();
    /// Its desk's place among [`DESKS`] and 1 more, 0 for none so far: for a signal handler.
    static AT: Cell<usize> = const { Cell::new(0) };
    /// The job of whose items this thread is at one.
    static CURRENT: RefCell<Option<Arc<Job>>> = const { RefCell::new(None) };
    /// Whether it's one of the desks' threads.
    static IS_DESKS: Cell<bool> = const { Cell::new(false) };
    /// Whether this thread is at work, so that another one can have its place while it waits.
    static WORKS: Cell<bool> = const { Cell::new(true) };
    /// What [`PLACES`] has of this thread, unless that was given away ([`Place`]).
    static COUNTED: Cell<isize> = const { Cell::new(0) };
    /// Whether it said that it works beside others ([`occupies`]).
    static OCCUPIES: Cell<bool> = const { Cell::new(false) };
}

/// The caller's desk, if it has one by now.
fn desk_here() -> Option<&'static Desk> {
    let at = AT.try_with(Cell::get).ok()?.checked_sub(1)?;
    DESKS.get(at)
}

/// The caller's desk, unless there are more threads than desks, or the thread is about to be gone.
fn mine() -> Option<&'static Desk> {
    let at = MINE.try_with(|m| m.0.get()).ok().flatten()?;
    DESKS.get(at)
}

/// A piece that lies on this thread's desk until this is dropped. (With no desk it isn't there.)
struct Lies(Option<&'static Desk>, RefCell<Arc<Piece>>);

impl Lies {
    fn there(piece: &Arc<Piece>) -> Rc<Lies> {
        let desk = mine();
        if let Some(desk) = desk {
            desk.has_its_own(|there| there.all.push(piece.clone()));
            desk.count.fetch_add(1, Ordering::Release);
        } else {
            // (no desk says what this thread is at, if it's lost: its run does)
            piece.job.whose.promises(&piece.job);
        }
        Rc::new(Lies(desk, RefCell::new(piece.clone())))
    }

    fn with<R>(&self, f: impl FnOnce(&Arc<Piece>) -> R) -> R {
        f(&self.1.borrow())
    }

    /// Another one lies there in its place.
    fn is_now(&self, piece: Arc<Piece>) {
        let was = self.1.replace(piece.clone());
        if let Some(desk) = self.0 {
            desk.has_its_own(|there| {
                if let Some(at) = there.all.iter().rposition(|p| Arc::ptr_eq(p, &was)) {
                    there.all[at] = piece;
                    there.from = there.from.min(at);
                }
            });
        }
    }
}

impl Drop for Lies {
    fn drop(&mut self) {
        let Some(desk) = self.0 else { return };
        let mine = self.1.get_mut();
        // (what it has goes without the lock)
        let gone = desk.has_its_own(|there| {
            let at = there.all.iter().rposition(|p| Arc::ptr_eq(p, mine))?;
            there.from = there.from.min(at);
            Some(there.all.remove(at))
        });
        if gone.is_some() {
            desk.count.fetch_sub(1, Ordering::Release);
        }
    }
}

// ---- The queue --------------------------------------------------------------------------------------------------------------------------------------

/// The most urgent first, and of these the oldest, by its number.
type At = (std::cmp::Reverse<Level>, u64);

/// What nobody is at: those of [`later`] and [`after`] that can begin, and what somebody had to leave. For each run its own: one that has no room now is passed by
/// as a whole, however much it has there.
static QUEUE: Mutex<Queue> = Mutex::new(Queue(BTreeMap::new()));
/// How many were ever put there.
static NUMBER: AtomicU64 = AtomicU64::new(0);
/// The highest level there of what may begin ([`Job::has_room`]) and 1 more, 0 with nothing there: written with [`QUEUE`]'s lock held.
static HIGHEST: Apart<AtomicU64> = Apart(AtomicU64::new(0));

/// On a cache line of its own: all threads read it between two items, and hardly anybody writes it.
#[repr(align(128))]
pub(crate) struct Apart<T>(pub(crate) T);

/// (by each run's address: what lies there keeps it)
struct Queue(BTreeMap<usize, BTreeMap<At, Arc<Piece>>>);

fn number_of(run: &Run) -> usize {
    std::ptr::from_ref(run).addr()
}

impl Queue {
    fn puts(&mut self, level: Level, piece: Arc<Piece>) {
        let at = (
            std::cmp::Reverse(level),
            NUMBER.fetch_add(1, Ordering::Relaxed),
        );
        *lock(&piece.at) = Some(at);
        piece.job.queued.fetch_add(1, Ordering::AcqRel);
        piece.job.whose.queued.fetch_add(1, Ordering::AcqRel);
        let its = self.0.entry(number_of(&piece.job.whose)).or_default();
        its.insert(at, piece);
        // (That it lies there is said before anybody asks here whether its run and its job have room, and whoever gives room back looks after that whether anything lies there:
        // [`Run::has_more_room`], [`Job::is_left`]. So one of the two sees what the other one did.)
        fence(Ordering::SeqCst);
    }

    fn takes(&mut self, run: usize, at: &At) -> Option<Arc<Piece>> {
        let its = self.0.get_mut(&run)?;
        let piece = its.remove(at)?;
        if its.is_empty() {
            self.0.remove(&run);
        }
        *lock(&piece.at) = None;
        piece.job.queued.fetch_sub(1, Ordering::AcqRel);
        piece.job.whose.queued.fetch_sub(1, Ordering::AcqRel);
        Some(piece)
    }

    /// All of the run's.
    fn takes_all_of(&mut self, run: &Run) -> Vec<Arc<Piece>> {
        let run = number_of(run);
        let ats: Vec<At> = (self.0.get(&run).into_iter().flatten())
            .map(|(at, _)| *at)
            .collect();
        ats.iter().filter_map(|at| self.takes(run, at)).collect()
    }

    /// The first of the run's for which `is_it` says so.
    fn first_of(&self, run: usize, is_it: impl Fn(&Piece) -> bool) -> Option<At> {
        let its = self.0.get(&run)?;
        its.iter().find(|(_, p)| is_it(p)).map(|(at, _)| *at)
    }

    /// The first of the run's, or of one of its parts', that nobody has begun and whoever is in it may do. (What somebody lends to others he's at himself, and only a thread of the desks
    /// begins what's on its own.)
    fn first_of_his(&self, run: &Arc<Run>) -> Option<Arc<Piece>> {
        let is_own = |p: &Piece| matches!(p.job.does, Does::Own(_));
        let first = |of: &Arc<Run>| {
            let of = number_of(of);
            let is_his = |p: &Piece| !p.is_empty() && !p.job.kind.is_on_its_own && is_own(p);
            let at = self.first_of(of, is_his)?;
            self.0.get(&of)?.get(&at).cloned()
        };
        first(run).or_else(|| run.its_parts().iter().find_map(first))
    }

    /// The first of all that may begin and for which `is_it` says so, and its run.
    fn first(&self, is_it: impl Fn(&Piece) -> bool) -> Option<(At, usize)> {
        let has_room = |its: &BTreeMap<At, Arc<Piece>>| {
            its.values().next().is_some_and(|p| p.job.whose.has_room())
        };
        let may = |p: &Piece| !p.is_empty() && p.job.has_room() && is_it(p);
        let runs = self.0.iter().filter(|(_, its)| has_room(its));
        runs.filter_map(|(&run, _)| Some((self.first_of(run, may)?, run)))
            .min()
    }

    /// Those that were fetched meanwhile, up to the first of each run that wasn't.
    fn fetched(&mut self) -> Vec<Arc<Piece>> {
        let mut gone = Vec::new();
        let runs: Vec<usize> = self.0.keys().copied().collect();
        for run in runs {
            while let Some((&at, p)) = self.0.get(&run).and_then(|its| its.first_key_value())
                && p.is_empty()
                && !p.is_the_list
            {
                gone.extend(self.takes(run, &at));
            }
        }
        gone
    }
}

/// Whoever reads or changes the queue. (What nobody needs any more there goes after the lock: a piece may have anything.)
fn in_queue<R>(f: impl FnOnce(&mut Queue) -> R) -> R {
    let mut all = lock(&QUEUE);
    let r = f(&mut all);
    let gone = all.fetched();
    let first = all.first(|_| true);
    let highest = first.map_or(0, |((level, _), _)| level.0.above());
    HIGHEST.0.store(highest, Ordering::Release);
    drop(all);
    drop(gone);
    r
}

/// `piece` is for whoever is free, whom the caller wakes; or it comes back, where its run is over.
fn queues(piece: Arc<Piece>) -> Result<(), Arc<Piece>> {
    in_queue(|all| {
        // (`Run::is_lost` says so before it looks here)
        if piece.job.whose.is_over.load(Ordering::SeqCst) {
            return Err(piece);
        }
        all.puts(piece.job.level(), piece);
        Ok(())
    })
}

/// The same for one that others may have put there meanwhile, or that's over by now: then nothing.
#[cold]
fn queues_once(piece: Arc<Piece>) -> Result<(), Arc<Piece>> {
    in_queue(|all| {
        if piece.job.whose.is_over.load(Ordering::SeqCst) {
            return Err(piece);
        }
        let is_new = lock(&piece.at).is_none() && !piece.job.is_over();
        if is_new {
            all.puts(piece.job.level(), piece);
        }
        Ok(())
    })
}

/// `piece` is for whoever is free, who's woken for it; or it's over, where its run is.
fn queue(piece: Arc<Piece>) {
    match queues(piece) {
        Ok(()) => wakes(),
        Err(piece) => piece.job.ends(Some(Failed::Lost)),
    }
}

/// Whether something waits that's above this, and may begin.
fn is_outranked(level: Level) -> bool {
    HIGHEST.0.load(Ordering::Relaxed) > level.above()
}

/// The first of the queue that a thread of the desks may begin here, which does then; or only what needs one.
fn from_the_queue(last: usize, needs_a_thread: bool) -> Option<Next> {
    let least = Level::of(needs_a_thread, 0);
    if needs_a_thread && HIGHEST.0.load(Ordering::Acquire) < least.above() {
        return None;
    }
    in_queue(|all| {
        // (its room may be gone since it was looked at)
        while let Some((at, run)) = all.first(|_| true).filter(|(at, _)| at.0.0 >= least) {
            let piece = all.0.get(&run).and_then(|its| its.get(&at))?;
            if is_another_s(piece, last) {
                return Some(Next::OfAnother);
            }
            if piece.job.takes_room() {
                let level = piece.job.level();
                return all.takes(run, &at).map(|piece| Next::Is(piece, level));
            }
        }
        None
    })
}

/// Somebody waits for `piece`, and can't do it where he is: it's the next one.
fn is_urgent(piece: &Arc<Piece>) {
    in_queue(|all| {
        let at = *lock(&piece.at);
        let there = at.and_then(|at| all.takes(number_of(&piece.job.whose), &at));
        if let Some(piece) = there {
            all.puts(Level::of(true, Level::FIRST), piece);
        }
    });
}

// ---- Who does what next -----------------------------------------------------------------------------------------------------------------------------

/// For whom something is looked for.
#[derive(Clone, Copy)]
enum Looks<'a> {
    /// Somebody who is at this job: only its own pieces.
    Within(&'a Job),
    /// Somebody who waits for this job: only what belongs to it, and that he may begin.
    For(&'a Job),
    /// A thread of the desks: what nothing in the queue is more urgent than, or whatever there is. `last`: the run that it keeps something of ([`is_another_s`]).
    Any { is_first: bool, last: usize },
}

/// A part of what somebody is at, for whoever waits or is at the same job.
fn cut_from_a_desk(looks: Looks<'_>) -> Option<Arc<Piece>> {
    match looks_at_the_desks(looks)? {
        Next::Is(piece, _) => Some(piece),
        Next::OfAnother => unreachable!("only a thread of the desks looks for others' work"),
    }
}

/// What's there for a thread that looks for work.
enum Next {
    /// It has that, and leaves it for what's above this.
    Is(Arc<Piece>, Level),
    /// Something of another run than it has done something of, which it leaves there.
    OfAnother,
}

thread_local! {
    /// The run that this thread, one of the desks', has done something of since it let go of what it kept for its work ([`Sleeper::leaves`]), or of whose parts: what it keeps is the same
    /// for all of these. (Held and not only named: runs are told apart by where they lie, and another one could lie there once this is gone.)
    static KEEPS_OF: RefCell<Option<Arc<Run>>> = const { RefCell::new(None) };
}

/// Whether a thread that keeps something of the run `last` ([`number_of`], 0 for none) lets go of that before it takes `piece`, of another one's. **Not after that:** from then on whoever made
/// it waits for this thread, and he may hold something that nobody else has meanwhile (a lock, or what every free of a region waits for). What a thread lets go of runs a program's code
/// now and then, which can need just that. (And what nobody is at he does himself: [`wait_for`], [`Items::leaves`].)
fn is_another_s(piece: &Piece, last: usize) -> bool {
    last != 0 && last != number_of(piece.job.whose.whole())
}

fn looks_at_the_desks(looks: Looks<'_>) -> Option<Next> {
    let used = USED.load(Ordering::Acquire);
    let me = MINE.try_with(|m| m.0.get()).ok().flatten().unwrap_or(0);
    for k in 1..=used {
        let desk = &DESKS[(me + k) % used];
        if desk.count.load(Ordering::Relaxed) == 0 {
            continue;
        }
        let is_it = |piece: &Piece| {
            let job = &piece.job;
            let help = Level::of(false, job.kind.rank);
            let is_it = match looks {
                Looks::Within(this) => std::ptr::eq(&**job, this),
                Looks::For(this) => job.is_of(this) && Pass::for_one_who_waits(job, this).is_some(),
                Looks::Any { is_first, .. } => {
                    !(is_first && is_outranked(help)) && !job.whose.is_over.load(Ordering::Relaxed)
                }
            };
            is_it && !piece.is_empty()
        };
        // (the oldest first: the largest parts, nearest to what others wait for)
        let mut i = 0;
        loop {
            // (a statement of its own: the lock goes with it, and what's done below may look at this desk again)
            let found = lock(&desk.pieces).first(i, is_it);
            let Some((at, piece)) = found else { break };
            i = at + 1;
            let job = &piece.job;
            if let Looks::Any { last, .. } = looks
                && is_another_s(&piece, last)
            {
                if job.has_room() {
                    return Some(Next::OfAnother);
                }
                // (it isn't taken, also where a place comes back just now: whoever gives that back looks for somebody after it)
                continue;
            }
            // (whoever waits for that job is one of its threads already)
            let helps = matches!(looks, Looks::Any { .. });
            if helps && !job.takes_room() {
                continue;
            }
            if let Some(mine) = piece.cut() {
                return Some(Next::Is(mine, Level::of(false, job.kind.rank)));
            }
            if helps {
                job.is_there();
                job.is_left();
            }
        }
    }
    None
}

/// What a thread of the desks does next: what needs a thread; else it helps, with a part of what somebody is at if nothing that waits is more urgent, or with the first of the queue
/// that may begin.
fn next() -> Option<Next> {
    let last = KEEPS_OF.with_borrow(|run| run.as_deref().map_or(0, number_of));
    let any = |is_first| looks_at_the_desks(Looks::Any { is_first, last });
    from_the_queue(last, true)
        .or_else(|| any(true))
        .or_else(|| from_the_queue(last, false))
        .or_else(|| any(false))
}

/// Whether there is something that a thread of the desks could begin ([`next`]).
fn is_anything() -> bool {
    let could = |p: &Piece| {
        !p.is_empty() && p.job.has_room() && !p.job.whose.is_over.load(Ordering::Relaxed)
    };
    let used = USED.load(Ordering::Acquire);
    let has = |d: &Desk| {
        let there = |d: &Desk| lock(&d.pieces).first(0, could).is_some();
        d.count.load(Ordering::Acquire) > 0 && there(d)
    };
    HIGHEST.0.load(Ordering::Acquire) > 0 || DESKS[..used].iter().any(has)
}

/// The stack that a piece may need which says nothing of it: a thread's, wherever that was started.
const ORDINARY: usize = 2 << 20;

/// Whether this thread's stack has what pieces of this kind may need, in the middle of something. (A thread of the desks with nothing on it has enough for each, or as much
/// as the system gives: [`with_enough`].)
fn fits(kind: &Kind) -> bool {
    let needs = if kind.stack == 0 {
        ORDINARY
    } else {
        kind.stack
    };
    crate::stack::left() >= needs
}

/// Whether the calling thread does pieces that it hands in itself, and doesn't leave them to those that have enough stack. (What says nothing is his own code, as if he
/// called it.)
fn is_mine(kind: &Kind) -> bool {
    kind.stack == 0 || fits(kind)
}

/// What a thread is to the work that it's at.
#[derive(Clone, Copy, PartialEq)]
enum As {
    /// It handed it in, on its stack.
    Maker,
    /// It waits for it, or for what it belongs to.
    Waiter,
    /// It's one of the desks' threads, and leaves it for what's above this.
    Helper(Level),
}

/// Does what's left of the piece that `lies` on the thread's desk, so that others may cut from it, and then of what others have.
fn work(lies: &Rc<Lies>, as_: As, _: Pass) {
    let job = lies.with(|piece| piece.job.clone());
    let run = {
        let ends = lock(&job.ends);
        if ends.is_over {
            // (its run was lost, and there's nothing any more that a piece could be done in)
            return;
        }
        ends.run.clone()
    };
    // (an evaluation of Lean's that was begun further up can't be left from here: somebody waits for this)
    let _held = crate::sync::holding();
    let above = CURRENT.replace(Some(job.clone()));
    let items = Items {
        lies: lies.clone(),
        job: job.clone(),
        begun: Cell::new(0),
        helps: match as_ {
            As::Helper(level) => Some(level),
            As::Maker | As::Waiter => None,
        },
        is_cut: as_ != As::Maker,
    };
    let mut all = || match &job.does {
        // (what's done inside is over before the count says so: `lend`)
        Does::Lent(loan) => {
            if let Some(inside) = loan.enter() {
                inside.call(&items);
            }
        }
        Does::Own(f) => {
            // (a statement of its own: the lock goes with it)
            let f = items.next().and_then(|_| lock(f).take());
            if let Some(f) = f {
                f();
            }
        }
        Does::Promised => {}
    };
    let mut ended = Ok(());
    let mut runs = || {
        let kept = (job.kind.stack > 0).then(|| crate::stack::keep_to(job.kind.stack));
        ended = catch_unwind(AssertUnwindSafe(&mut all));
        if let Some(before) = kept {
            crate::stack::back(before);
        }
    };
    if as_ == As::Maker {
        // (all is as it was when it made this)
        runs();
    } else {
        let mut marked = || job.marks.with(&mut runs);
        // (one who waits is in that run)
        let mut within = || match (&run, as_) {
            (Some(run), As::Helper(_)) => run.within(&mut || _ = charges(&job, &mut marked)),
            _ => charges(&job, &mut marked),
        };
        within();
    }
    CURRENT.set(above);
    if let Err(panic) = ended {
        // (nobody begins what it had left. Steps are all gone through, and not begun: `steps`)
        let is_the_list = lies.with(|piece| piece.is_the_list);
        while !is_the_list && items.next().is_some() {}
        (lock(&job.ends).failed).get_or_insert(Failed::Panic(panic));
    }
    job.done(items.begun.get());
}

/// `f`, whose heartbeats are the maker's of `job`.
fn charges(job: &Job, f: &mut dyn FnMut()) {
    let took = heartbeats_of(f);
    job.heartbeats.fetch_add(took, Ordering::Relaxed);
}

/// [`work`], with the piece on the thread's desk.
fn works_at(piece: &Arc<Piece>, as_: As, pass: Pass) {
    let lies = Lies::there(piece);
    work(&lies, as_, pass);
}

/// Until `job` is over: works on what belongs to it, else another thread has this one's place. So what he waits for somebody is at.
fn wait_for(job: &Arc<Job>) {
    let mut is_noted = false;
    while !job.is_over() {
        let its = |job: &Arc<Job>| {
            let may = Pass::for_one_who_waits(job, job).is_some();
            may.then(|| job.takes_queued()).flatten()
        };
        let piece = cut_from_a_desk(Looks::For(job)).or_else(|| its(job));
        if let Some(piece) = piece {
            // (that's asked once more where it's begun)
            if let Some(pass) = Pass::for_one_who_waits(&piece.job, job) {
                works_at(&piece, As::Waiter, pass);
            } else {
                queue(piece);
            }
            is_noted = false;
            continue;
        }
        if !is_noted {
            if job.notes_who_waits() {
                return;
            }
            is_noted = true;
            // (Once more after that: whoever leaves something of it looks who waits after it's there, [`Items::leaves`].)
            let is_there = |n: &AtomicUsize| n.load(Ordering::Acquire) > 0;
            if is_there(&job.queued) || is_there(&job.ready.count) {
                continue;
            }
        }
        // (That's no wait for a lock, which `sync::waiting` would note: a piece may be long, and one whose thread is lost is over: `looks_again`. Woken before it's
        // over, he looks again: `is_refused`.)
        rests(std::thread::park);
        is_noted = false;
    }
}

// ---- The threads ------------------------------------------------------------------------------------------------------------------------------------

/// How many threads are at work, and how many of them are on their way ([`Places`]).
static PLACES: Apart<AtomicI64> = Apart(AtomicI64::new(0));

/// What [`PLACES`] says, in one word: who wakes another one goes by both.
#[derive(Clone, Copy)]
struct Places {
    /// How many threads are at work besides the one that everybody is counted without: those of the desks, and others that say so ([`occupies`]), less those that wait
    /// ([`rests`]).
    count: isize,
    /// How many of the desks' among them were woken or started, and haven't looked for anything yet.
    coming: isize,
}

/// One more at work, and one more that's on its way.
const A_PLACE: i64 = 1 << 32;
const ONE_COMES: i64 = 1;

impl Places {
    const fn of(word: i64) -> Places {
        Places {
            count: (word >> 32) as isize,
            coming: (word & (A_PLACE - 1)) as isize,
        }
    }
}

fn places() -> Places {
    Places::of(PLACES.0.load(Ordering::SeqCst))
}

/// How many work beside others now ([`occupies`]).
static BESIDE: AtomicIsize = AtomicIsize::new(0);

/// How many of the desks' threads neither sleep nor rest: they look into the queue before they do.
static AT_WORK: AtomicIsize = AtomicIsize::new(0);

/// So much more there, for a thread that is one of the desks' or isn't.
fn adds(is_desks: bool, by: isize) {
    if is_desks {
        AT_WORK.fetch_add(by, Ordering::SeqCst);
    }
    PLACES.0.fetch_add(by as i64 * A_PLACE, Ordering::SeqCst);
}

/// The calling thread counts for so much more there. (One without a desk is counted, too, and keeps that whatever becomes of its run: there are more than 1,024 threads
/// then.)
fn counts(by: isize) {
    // (It has a desk from here on, though nothing may ever lie there: whoever ends its run finds there what this thread counts for. And before that's changed, as a desk begins
    // with it.)
    let desk = mine();
    let _ = COUNTED.try_with(|c| c.set(c.get() + by));
    let was = desk.and_then(|desk| {
        desk.changes(|p| {
            Some(Place {
                // fits: a few guards of one thread
                count: if p.is_gone {
                    p.count
                } else {
                    p.count + by as i16
                },
                ..p
            })
        })
    });
    if was.is_none_or(|p| !p.is_gone) {
        adds(IS_DESKS.try_with(Cell::get) == Ok(true), by);
    }
}

/// The threads of the desks that sleep, and have no place.
static SLEEPERS: Mutex<Vec<Arc<Sleeper>>> = Mutex::new(Vec::new());

/// Of a thread of the desks, for whoever ends it. (None before it's there, and once that is so.)
type Handle = Arc<Mutex<Option<crate::thread::Started>>>;

/// What a thread was to do that the system refuses, and with how much stack ([`goes_over`]).
struct Over {
    stack: usize,
    f: Box<dyn FnOnce() + Send>,
}

struct Sleeper {
    thread: Thread,
    handle: Handle,
    /// How large its stack is.
    size: usize,
    is_woken: AtomicBool,
    /// It's on the list and won't look any more before somebody wakes it. (Before that, what lies there may be its to find.)
    is_asleep: AtomicBool,
    /// It's off the list, and none of the desks' any more: a process needs its room ([`one_ends`]), or it does what `over` says.
    is_to_end: AtomicBool,
    over: Mutex<Option<Over>>,
    /// Where the system says that it's there, once it ends.
    is_at: Mutex<Option<std::path::PathBuf>>,
    /// It was told that what a run left is freed that it did something of ([`Told::lets_go`]), and hasn't given that back yet.
    is_told: AtomicBool,
}

/// How many threads may be at work besides the caller.
fn most() -> isize {
    crate::concurrency::threads().cast_signed() - 1
}

fn has_a_place() -> bool {
    places().count < most()
}

fn takes_a_place() -> bool {
    let take = |word| (Places::of(word).count < most()).then_some(word + A_PLACE);
    (PLACES.0)
        .try_update(Ordering::SeqCst, Ordering::SeqCst, take)
        .is_ok()
}

/// Whether one more may be woken, who's on his way then and has a place. Only one is at any time: whoever comes and finds something wakes the next one, if there's more. So as
/// many come as find something, however short that is; and where it's over before anybody is there, one has come for nothing.
///
/// **The order of the steps is what this rests on** (all others that look much the same lose a thread for good: alloc-proof's search, `Looks.lean`):
/// 1. Whoever puts something down puts it down, and *then* reads who's on his way.
/// 2. Whoever comes and finds something lays it onto his desk, says that he isn't on his way any more ([`arrives`]), and *then* looks whether there's more.
/// 3. Whoever comes and finds nothing goes onto the list of those that sleep, says it, and *then* looks once more.
/// 4. Whoever wants to wake somebody and gets nobody says so, and *then* looks at that list once more.
fn one_comes() -> bool {
    let take = |word| {
        let p = Places::of(word);
        (p.count < most() && p.coming == 0).then_some(word + A_PLACE + ONE_COMES)
    };
    (PLACES.0)
        .try_update(Ordering::SeqCst, Ordering::SeqCst, take)
        .is_ok()
}

thread_local! {
    /// Whether this thread was woken or started, and hasn't said yet that it's there ([`arrives`]).
    static COMES: Cell<bool> = const { Cell::new(false) };
}

/// The calling thread isn't on its way any more, if it was. Whoever put something down before that has perhaps woken nobody, as this one was coming: so it looks again after this,
/// to wake the next one or as it goes to sleep.
fn arrives() {
    if COMES.replace(false) {
        PLACES.0.fetch_sub(ONE_COMES, Ordering::SeqCst);
        fence(Ordering::SeqCst);
    }
}

/// Places that threads have which aren't the desks'. (For those that still start their own: [`crate::concurrency::acquire_for_work`].)
pub(crate) fn lends(n: usize) -> usize {
    (0..n).take_while(|_| takes_a_place()).count()
}

pub(crate) fn has_back(n: usize) {
    PLACES.0.fetch_sub(n as i64 * A_PLACE, Ordering::SeqCst);
    looks_for_one();
}

/// Whether a thread has nothing to do now, and would help. For what costs more where several do it.
pub fn is_anybody_free() -> bool {
    has_a_place() && here().has_room()
}

/// Something was put on a desk or into the queue, or a place is free: one that sleeps is woken, or begun where none sleeps, unless one is on his way already. He gets his place
/// from whoever wakes him, so there are never more of them than places.
fn wakes() {
    // (whoever goes to sleep or comes says so first, and then looks once more)
    fence(Ordering::SeqCst);
    while one_comes() {
        let one = lock(&SLEEPERS).pop();
        if let Some(one) = one {
            one.is_woken.store(true, Ordering::Release);
            one.thread.unpark();
            return;
        }
        if starts_one() {
            return;
        }
        PLACES.0.fetch_sub(A_PLACE + ONE_COMES, Ordering::SeqCst);
        fence(Ordering::SeqCst);
        // (one that lay down meanwhile has looked while this one was said to come)
        let all = lock(&SLEEPERS);
        if all.is_empty() {
            // (Each thread that is there is on the list, on its way or at work, and goes from one of these to the next only once it's in that: onto the list and off it with this lock. So
            // none is missed, asked in this order. Another one that wakes somebody and gets nobody is "on its way" as well, and says it then of all that's there.)
            let nobody_comes = places().coming == 0 && AT_WORK.load(Ordering::SeqCst) == 0;
            drop(all);
            return is_refused(nobody_comes);
        }
    }
}

/// The system gives no thread now: whoever waits for something that nobody has begun does it, on the stack that he has. And where no thread of the desks is at work, one that
/// waits for something that he may not do himself ([`Kind::on_its_own`]) is told that it won't be done. (Each of those threads comes by here before it rests, or takes that itself.)
/// Of what nobody waits for its run is told ([`Runs::is_refused`]), and it stays in the queue, for whoever comes next: who comes to wait for it later asks the system again ([`rests`],
/// [`Later::wakes_me`]).
#[cold]
fn is_refused(nobody_comes: bool) {
    let all: Vec<Arc<Piece>> = in_queue(|all| {
        let of_each = all.0.values();
        of_each.flat_map(|its| its.values().cloned()).collect()
    });
    for piece in all {
        let job = &piece.job;
        if job.kind.is_on_its_own && !nobody_comes {
            continue;
        }
        let (waiting, run) = {
            let mut ends = lock(&job.ends);
            let mut waiting = std::mem::take(&mut ends.waiting);
            waiting.extend(ends.if_refused.take());
            (waiting, ends.run.clone())
        };
        if waiting.is_empty() {
            // (what somebody lends he's at himself)
            let run = run.filter(|_| matches!(job.does, Does::Own(_)));
            run.iter().for_each(|run| run.is_refused());
            continue;
        }
        if !job.kind.is_on_its_own {
            job.is_refused.store(true, Ordering::Release);
        } else if piece.next().is_some() {
            // (nobody has it: the queue lets go of it as whoever looks next finds it empty)
            job.ends(Some(Failed::Refused));
        }
        waiting.iter().for_each(Thread::unpark);
    }
}

/// A place may be free, or something there that nobody was woken for.
fn looks_for_one() {
    // (whoever puts something down looks for a place after that)
    fence(Ordering::SeqCst);
    if has_a_place() && is_anything() {
        wakes();
    }
}

/// Whether somebody comes for what lies in the queue: a thread of the desks is at work, which looks there before it sleeps, or the system gives one for it now. Else it stays there.
/// (Where all places are taken, a yes says that one is looked for when a place comes back. The system may refuse it then, which is told: [`is_refused`].)
fn does_anybody_come() -> bool {
    // (whoever is at work lays that down, and then looks at the queue once more)
    fence(Ordering::SeqCst);
    if AT_WORK.load(Ordering::SeqCst) > 0 || !has_a_place() {
        return true;
    }
    // This is before all that waits there, and nobody but a thread of the desks may do it: so it's done as soon as one is there, or it's refused.
    let before_all = Kind {
        rank: Level::FIRST,
        ..Kind::default()
    };
    let first = later(before_all.apart(), || ());
    // (one that came before it was laid down may be at something long)
    if AT_WORK.load(Ordering::SeqCst) > 0 {
        first.gives_up();
        return true;
    }
    first.try_get().is_some()
}

/// For whoever waits for all that his run has handed in, and not for each piece by itself ([`later`]): does what lies in the queue of it, or waits for it. Returns once nothing does.
pub fn does_what_lies_there() {
    while let Some(piece) = in_queue(|all| all.first_of_his(&here())) {
        waits_for(&piece);
    }
}

/// The same for who has something else to do as well: only what nobody comes for, as the system gives no thread. (Asked again as long as he waits, or when his run is told:
/// [`Runs::is_refused`].)
pub fn does_what_nobody_comes_for() {
    while let Some(piece) = in_queue(|all| all.first_of_his(&here()))
        && !does_anybody_come()
    {
        // (on the stack that he has, whatever it asks for)
        piece.job.is_refused.store(true, Ordering::Release);
        waits_for(&piece);
    }
}

/// Runs `f` on a thread of the desks with nothing below it: with all of the stack where the piece needs more than one of Lean's threads has.
fn with_enough(kind: &Kind, f: impl FnOnce()) {
    if kind.stack <= crate::stack::leans() {
        return f();
    }
    crate::stack::is_whole();
    notes_the_stack();
    f();
    crate::stack::is_as_leans();
    notes_the_stack();
}

/// The stack of a thread of the desks: as much as a piece may need ([`Kind::with_stack`]), and what's below that. Only what's used of it is memory.
const WHOLE: usize = (4 << 30) + (16 << 20) + crate::stack::MARGIN;

/// Less than this isn't begun with: what Lean's own threads fall back to where there's no room for more, or what Lean was told to give them, if that's less.
fn least() -> usize {
    crate::stack::leans().min((8 << 20) + crate::stack::MARGIN)
}

/// What there's room for now. A limit on the address space counts all of a stack, used or not (`ulimit -v`): there all of these threads together take less than half of what
/// there is.
fn has_room_for() -> usize {
    crate::stack::share_of(WHOLE, 2 * crate::concurrency::threads()).max(least())
}

/// Whether one that was begun with a stack of `size` bytes, when there was no room for more, would get twice as much now.
fn would_get_more(size: usize) -> bool {
    size < WHOLE && {
        let now = has_room_for();
        now / 2 >= size && crate::stack::has_room_for(now)
    }
}

/// One more, if the system gives one. (Nothing is kept of a "no": it's asked again for the next one.)
fn starts_one() -> bool {
    let mut size = has_room_for();
    loop {
        let handle = Arc::new(Mutex::new(None));
        let its = handle.clone();
        // (it's there for whoever asks: [`one_ends`])
        let mut there = lock(&handle);
        let started = crate::thread::Builder::new()
            .name("slean-desk".into())
            .stack_size(size)
            .of_the_desks()
            .spawn(move || {
                let _signals = crate::stack::started_with(size);
                crate::stack::is_as_leans();
                sits(size, its, &Bottom(()));
                crate::stack::is_whole();
            });
        // (it says the same for a stack that it has no room for and for a thread that it doesn't start)
        match started {
            Ok(thread) => {
                *there = Some(thread.itself());
                return true;
            }
            Err(_) if size <= least() || crate::stack::has_room_for(size) => return false,
            Err(_) => size = (size / 2).max(least()),
        }
    }
}

/// Whether `s`, who is on the list of those that sleep, may be taken off it for something else than work of the desks'.
///
/// (Whoever is about to sleep and looks once more before that may not: whoever put something down meanwhile may have left it to that look.)
fn is_asleep(s: &Sleeper) -> bool {
    s.is_asleep.load(Ordering::Acquire)
}

/// `f`, which a thread was to do with a stack of `stack` bytes that the system refuses, is done by one of the desks' that sleeps and has as much: none of theirs from now on, but
/// what a new thread would be, and it ends after `f`. None if there's no such one. The caller waits for nobody, so he may hold any lock but the desks' own.
pub(crate) fn goes_over(
    stack: usize,
    f: impl FnOnce() + Send + 'static,
) -> Option<crate::thread::Started> {
    let one = {
        let mut all = lock(&SLEEPERS);
        let at = all.iter().position(|s| is_asleep(s) && s.size >= stack)?;
        all.remove(at)
    };
    let f = Box::new(f);
    *lock(&one.over) = Some(Over { stack, f });
    let its = lock(&one.handle).take();
    one.is_to_end.store(true, Ordering::Release);
    one.thread.unpark();
    Some(its.expect("kept until it ends or goes over"))
}

/// The largest stack that one has who sleeps, for whoever would take less than he asked for.
pub fn stack_of_one() -> Option<usize> {
    let all = lock(&SLEEPERS);
    all.iter().filter(|s| is_asleep(s)).map(|s| s.size).max()
}

/// One of the desks' threads that sleeps ends, for a process that the system refuses ([`crate::thread::with_room`]), and has ended once this returns. Whether
/// there was one.
pub(crate) fn one_ends() -> bool {
    end(1) > 0
}

/// All that sleep now end: another process of the same user's was refused a thread, and the system counts these with its own.
pub fn all_that_sleep_end() {
    end(usize::MAX);
}

/// At most `most` of those that sleep end, first who sleeps longest. How many did. None where the caller holds a lock ([`crate::sync::holds_a_lock`]).
fn end(most: usize) -> usize {
    if crate::sync::holds_a_lock() {
        return 0;
    }
    let these: Vec<Arc<Sleeper>> = {
        let mut all = lock(&SLEEPERS);
        all.extract_if(.., |s| is_asleep(s)).take(most).collect()
    };
    for one in &these {
        one.is_to_end.store(true, Ordering::Release);
        one.thread.unpark();
    }
    for one in &these {
        let its = lock(&one.handle).take();
        if let Some(thread) = its {
            let _waiting = crate::sync::waiting();
            let _ = thread.join();
        }
        // (That's its last word, and the system counts one less a moment later, of which it tells nobody. On Linux it's gone from the list of threads by then.)
        let at = lock(&one.is_at).take();
        let is_gone = || at.as_ref().is_none_or(|at| !at.exists());
        while !crate::sync::comes_soon(is_gone) {}
    }
    these.len()
}

/// A thread of the desks, which has a place now, and a stack of `size` bytes: works while there's something, and sleeps.
fn sits(size: usize, handle: Handle, bottom: &Bottom) {
    let me = Arc::new(Sleeper {
        thread: std::thread::current(),
        handle,
        size,
        is_woken: AtomicBool::new(false),
        is_told: AtomicBool::new(false),
        is_asleep: AtomicBool::new(false),
        is_to_end: AtomicBool::new(false),
        over: Mutex::default(),
        is_at: Mutex::default(),
    });
    THREAD.with(|t| t.set(me.clone()).is_ok());
    IS_DESKS.set(true);
    let _ = mine();
    notes_the_stack();
    loop {
        // (whoever woke it has taken its place)
        PLACES.0.fetch_sub(A_PLACE, Ordering::SeqCst);
        counts(1);
        WORKS.set(true);
        COMES.set(true);
        loop {
            let mut has_worked = false;
            // (where others came back from a wait, there may be one too many at work)
            while places().count <= most()
                && let Some(next) = next()
            {
                has_worked = true;
                let Next::Is(piece, level) = next else {
                    is_away_for(Sleeper::leaves);
                    continue;
                };
                #[cfg(test)]
                tests::has_cut(&piece);
                let whole = piece.job.whose.whole();
                let last = KEEPS_OF.replace(Some(whole.clone()));
                debug_assert!(
                    last.is_none_or(|last| Arc::ptr_eq(&last, whole)),
                    "it has let go of another run's before that"
                );
                // (in that run from here on, whatever becomes of it: so whoever ends it finds this thread there)
                let before = in_run(Some(piece.job.whose.clone()));
                piece.job.is_there();
                with_enough(&piece.job.kind, || {
                    works_at(&piece, As::Helper(level), Pass::at_the_bottom(bottom));
                });
                drop(in_run(before));
                piece.job.is_left();
                if piece.job.kind.is_a_run {
                    // (the next one is another's, and this thread may not sleep for as long as a build lasts)
                    is_away_for(|| me.lets_go());
                }
            }
            if !has_worked {
                break;
            }
            // (before it lies down, so that whoever wakes it doesn't wait for this)
            is_away_for(|| me.lets_go());
        }
        if !me.sleeps() {
            // (it has no place, and nothing of any run: it let go of that before it slept)
            let over = lock(&me.over).take();
            if let Some(over) = over {
                return me.does(over);
            }
            let its = std::fs::read_link("/proc/thread-self").ok();
            *lock(&me.is_at) = its.map(|its| std::path::Path::new("/proc").join(its));
            return;
        }
        if would_get_more(size) {
            // (another one comes, which is asked for with all of its stack. This one lets go of itself while it's still at work: `thread.rs`)
            drop(lock(&me.handle).take());
            PLACES.0.fetch_sub(A_PLACE + ONE_COMES, Ordering::SeqCst);
            return looks_for_one();
        }
    }
}

/// `f`, by a thread of the desks that looks for work after that: it lets go of something, or tells somebody something. Nobody waits for that, and it can take any time or never end, as it may run a
/// program's code. So the thread isn't on its way any more and has no place meanwhile, and whatever it has seen or not looked at yet is another one's, if there's a place.
pub fn is_away_for(f: impl FnOnce()) {
    arrives();
    looks_for_one();
    // (It's at work all the same, as it comes back and looks into the queue then: where the system gives no other thread, nobody is told that none comes, [`is_refused`].)
    if IS_DESKS.get() && !IS_AWAY.get() {
        goes_away();
        let _comes_back = AtTheEnd(comes_back);
        return without_a_place(f);
    }
    without_a_place(f);
}

thread_local! {
    /// Whether this thread lets go of something and has no place, but counts among those at work ([`goes_away`]).
    static IS_AWAY: Cell<bool> = const { Cell::new(false) };
}

/// The calling thread of the desks counts among those at work for what it does without a place, as it looks into the queue after that ([`wakes`]).
fn goes_away() {
    IS_AWAY.set(true);
    AT_WORK.fetch_add(1, Ordering::SeqCst);
}

/// It isn't away any more, or is lost there.
fn comes_back() {
    if IS_AWAY.try_with(|a| a.replace(false)) == Ok(true) {
        AT_WORK.fetch_sub(1, Ordering::SeqCst);
    }
}

impl Sleeper {
    /// Until somebody wakes it, with a place, or it finds something itself. Or not: it's to end ([`one_ends`]).
    fn sleeps(self: &Arc<Sleeper>) -> bool {
        self.is_woken.store(false, Ordering::Relaxed);
        self.lies_down(|| {
            WORKS.set(false);
            counts(-1);
        });
        while !self.is_woken.load(Ordering::Acquire) {
            if self.is_to_end.load(Ordering::Acquire) {
                return false;
            }
            // (what it was told: whoever wakes it meanwhile takes another one. It's at work for that, as it comes back and looks once more: where there's no other thread, nobody is told that
            // none comes, [`wakes`])
            if self.is_told.load(Ordering::Acquire) && self.gets_up(goes_away) {
                self.lets_go();
                self.lies_down(comes_back);
            } else {
                std::thread::park();
            }
        }
        true
    }

    /// It's on the list of those that sleep, isn't on its way any more, and looks once more after that: whoever put something down before that found no place, or nobody on
    /// the list, or one that was coming. ([`one_comes`]: in just this order.)
    fn lies_down(self: &Arc<Sleeper>, gives_its_place: impl FnOnce()) {
        // (before anybody finds it there)
        self.is_asleep.store(false, Ordering::Relaxed);
        lock(&SLEEPERS).push(self.clone());
        // (after that: whoever has the place finds this one, and starts no other)
        gives_its_place();
        #[cfg(test)]
        tests::before_the_last_look();
        arrives();
        fence(Ordering::SeqCst);
        if has_a_place() && is_anything() && one_comes() {
            match self.gets_up(|| ()) {
                true => self.is_woken.store(true, Ordering::Relaxed),
                // (somebody woke it meanwhile, with a place, and so it looks once more)
                false => _ = PLACES.0.fetch_sub(A_PLACE + ONE_COMES, Ordering::SeqCst),
            }
        }
        self.is_asleep.store(true, Ordering::Release);
    }

    /// What another thread was to do, as that one would: from here on nothing says that this one was one of the desks'.
    fn does(&self, over: Over) {
        if self.is_told.load(Ordering::Acquire) {
            self.lets_go();
        }
        IS_DESKS.set(false);
        if let Some(desk) = desk_here() {
            let is_desks = false;
            desk.changes(|p| Some(Place { is_desks, ..p }));
        }
        WORKS.set(true);
        if let Some((_, set)) = HEARTBEATS.get() {
            set(0);
        }
        crate::stack::is_whole();
        crate::stack::ends_below(over.stack);
        notes_the_stack();
        (over.f)();
    }

    /// It takes itself off the list, and says what it is from then on. Whether it was there: else somebody has woken it.
    fn gets_up(self: &Arc<Sleeper>, says: impl FnOnce()) -> bool {
        let mut all = lock(&SLEEPERS);
        let at = all.iter().rposition(|s| Arc::ptr_eq(s, self));
        at.map(|at| all.remove(at)).map(|_| says()).is_some()
    }

    /// The calling thread lets go of what it kept of the run that it did something of, as if it went into another one.
    fn leaves() {
        LEAVES.each().for_each(|f| f());
        drop(KEEPS_OF.take());
    }

    /// It lets go of what it kept for its last work, and gives its free memory back.
    fn lets_go(&self) {
        // (told after this, it does so once more; and told right before, it sees by this what was freed)
        self.is_told.swap(false, Ordering::AcqRel);
        Sleeper::leaves();
        LETS_GO.each().for_each(|f| f());
    }
}

thread_local! {
    /// This thread, if it's one of the desks'.
    static THREAD: OnceCell<Arc<Sleeper>> = const { OnceCell::new() };
}

/// A thread of the desks, for whoever wants to tell it something ([`Told::lets_go`]).
#[derive(Clone)]
pub struct Told(Arc<Sleeper>);

// (by which thread it is)
impl PartialEq for Told {
    fn eq(&self, other: &Told) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Told {}

impl PartialOrd for Told {
    fn partial_cmp(&self, other: &Told) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Told {
    fn cmp(&self, other: &Told) -> std::cmp::Ordering {
        Arc::as_ptr(&self.0).cmp(&Arc::as_ptr(&other.0))
    }
}

/// The calling thread, if it's one of the desks'.
pub fn this_one() -> Option<Told> {
    if IS_DESKS.try_with(Cell::get) != Ok(true) {
        return None;
    }
    (THREAD.try_with(|t| t.get().cloned()).ok())
        .flatten()
        .map(Told)
}

impl Told {
    /// What a run left is freed that it did something of, some of it into its heap: it gives that back ([`as_one_lets_go`]) before it sleeps, or gets up for it.
    pub fn lets_go(&self) {
        self.0.is_told.store(true, Ordering::Release);
        self.0.thread.unpark();
    }
}

static STACKS: Slots<fn()> = Slots::new();
static LETS_GO: Slots<fn()> = Slots::new();
static LEAVES: Slots<fn()> = Slots::new();

/// `f` runs on each thread of the desks wherever its stack ends somewhere else from then on ([`crate::stack::end`]): as it starts, and round a piece that needs more than
/// Lean's threads have. (Said before the first of them starts.)
pub fn as_a_stack_changes(f: fn()) {
    STACKS.has(f, |a, b| std::ptr::fn_addr_eq(*a, *b));
}

fn notes_the_stack() {
    STACKS.each().for_each(|f| f());
}

/// `f` runs on each thread of the desks before it takes something of another run than it did something of: it lets go of all that it would let go of as it goes into that, and nobody
/// waits for it yet. (And before what [`as_one_lets_go`] says.)
pub fn as_one_leaves(f: fn()) {
    LEAVES.has(f, |a, b| std::ptr::fn_addr_eq(*a, *b));
}

/// `f` runs on each thread of the desks before it sleeps, once it has worked: it does what the end of a thread would, lets go of what it kept for that work and gives its free
/// memory back. So it does after a whole run ([`Kind::a_run`]), and once it's told that others have freed what it made ([`Told::lets_go`]). No time and no count says when.
pub fn as_one_lets_go(f: fn()) {
    LETS_GO.has(f, |a, b| std::ptr::fn_addr_eq(*a, *b));
}

/// Does that when it's dropped, a panic's way too.
pub(crate) struct AtTheEnd<F: FnMut()>(pub(crate) F);

impl<F: FnMut()> Drop for AtTheEnd<F> {
    fn drop(&mut self) {
        (self.0)();
    }
}

/// `f`, a wait for something that no piece of work is: a pipe, a child, a lock that's held for long. Said anywhere, also in the middle of a piece, and on any
/// thread. Another one has this one's place meanwhile, in its run as well.
pub fn rests<R>(f: impl FnOnce() -> R) -> R {
    crate::stack::has_some();
    // (the process's places go by whether this thread works at all, its run's by whether it's in that run)
    let works = WORKS.try_with(|w| w.replace(false)) == Ok(true);
    let has_room = HAS_ROOM.try_with(|h| h.replace(false)) == Ok(true);
    if !works && !has_room {
        // (it rests already. What it waits for may be something that the system gave no thread for, before anybody waited: `is_refused`)
        looks_for_one();
        return f();
    }
    let whose = here();
    let back = {
        let whose = whose.clone();
        move || {
            // (it doesn't wait for a place: there may be one more at work for a moment)
            if has_room {
                whose.room.fetch_sub(1, Ordering::AcqRel);
                let _ = HAS_ROOM.try_with(|h| h.set(true));
            }
            if works {
                counts(1);
                let _ = WORKS.try_with(|w| w.set(true));
            }
        }
    };
    if works {
        counts(-1);
    }
    // (also where an error of Lean's leaves the evaluation that waits: spec 015 FR90)
    let _back = crate::scoped::if_left(back.clone());
    let _back = AtTheEnd(back);
    if has_room {
        whose.gives(1);
    }
    looks_for_one();
    f()
}

/// `f`, which may take any time or never end: beside all that have places, and not in the place of one. So whatever needs a thread or helps goes on as if this weren't there, but for the
/// processors that the system shares out. (With a place in its hand it would hold up what somebody waits for: for good, where it has no end.)
fn without_a_place<R>(f: impl FnOnce() -> R) -> R {
    rests(f)
}

/// How many are at work ahead of whoever needs them, those of all runs ([`Run::ahead`]); and how many of these nobody has begun yet.
static AHEAD: AtomicUsize = AtomicUsize::new(0);
static COMING: AtomicUsize = AtomicUsize::new(0);

/// One of [`AHEAD`], and of its run's, for as long as this lives.
struct IsAhead(Arc<Run>);

impl Drop for IsAhead {
    fn drop(&mut self) {
        // (those of a run that was lost were taken off together: [`Run::is_lost`])
        let less = |n: usize| n.checked_sub(1);
        let ahead = &self.0.ahead;
        if (ahead.try_update(Ordering::Relaxed, Ordering::Relaxed, less)).is_ok() {
            AHEAD.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

/// One of [`COMING`], for as long as this lives.
struct IsComing;

impl Drop for IsComing {
    fn drop(&mut self) {
        COMING.fetch_sub(1, Ordering::Relaxed);
    }
}

/// That one thing may begin ahead of whoever needs it: it counts as at work from now on, until it's over or this is dropped.
#[must_use = "it counts as at work for as long as this is there"]
pub struct MayBegin(IsAhead, IsComing);

impl MayBegin {
    /// `f`, which may take any time or never end (a check of the kernel's), by a thread that has nothing else to do, [`without_a_place`]. Once it's over and counts no more, `then` with what
    /// it gave.
    pub fn begins<R>(
        self,
        f: impl FnOnce() -> R + Send + 'static,
        then: impl FnOnce(R) + Send + 'static,
    ) {
        let MayBegin(is_ahead, comes) = self;
        let one = move || {
            drop(comes);
            let r = without_a_place(f);
            drop(is_ahead);
            then(r);
        };
        drop(later(Kind::default().ahead(), one));
    }
}

/// How many threads Lean's tasks leave, those of all runs, of those that the process was given (`-j n`). These aren't the desks': the runtime says it, and how many are at work in a run
/// ([`Run::has_tasks`]). (A thread whose task waits is another task's meanwhile, if there's one. So it isn't at work, and it's no free one either: what counts is how many threads the
/// process and the run were given, and not how many there are.)
static LEFT_BY_TASKS: OnceLock<fn() -> Option<usize>> = OnceLock::new();

/// ([`LEFT_BY_TASKS`]: said once)
pub fn knows_what_tasks_leave(left: fn() -> Option<usize>) {
    let _ = LEFT_BY_TASKS.set(left);
}

impl Run {
    /// It has tasks of Lean's from now on, and `count` says how many of them compute at that moment, or wait for a thread to do that. (Said once. Whoever asks holds no lock for it, and `count` takes none.)
    pub fn has_tasks(&self, count: impl Fn() -> usize + Send + Sync + 'static) {
        let _ = self.tasks.set(Box::new(count));
    }

    /// ([`Run::has_tasks`])
    pub fn tasks(&self) -> usize {
        self.tasks.get().map_or(0, |count| count())
    }
}

/// Up to `most` things that may begin now ahead of whoever needs them, in the run that the calling thread is in: as many as there are processors with nothing to do; and no more than that
/// run has threads ([`crate::concurrency::share`]) besides its tasks and what's at work in it so, nor than the process was given besides those of all runs. Nobody else counts them, and
/// whoever has something to begin says only how much of it is worth that.
pub fn may_begin_ahead(most: usize) -> Vec<MayBegin> {
    begin_ahead(most, || {
        let run = here();
        let (load, said) = &mut *lock(&run.whole().processors);
        let is = said.filter(|(at, _)| at.elapsed() < slean_os::Load::HOLDS);
        let ask = || {
            (
                Instant::now(),
                processors_for_ahead(crate::concurrency::idle(load)),
            )
        };
        said.insert(is.unwrap_or_else(ask)).1
    })
}

/// For how many there are processors where `idle` have nothing to do, if the system tells: for those, and for all that are at work already. (It doesn't know yet of any that nobody has begun.)
fn processors_for_ahead(idle: Option<usize>) -> usize {
    let [all, coming] = [&AHEAD, &COMING].map(|n| n.load(Ordering::Relaxed));
    idle.map_or(usize::MAX, |idle| idle + all.saturating_sub(coming))
}

/// So many of them, whatever else there is: for tests, which would have none on a machine that's busy.
pub fn may_begin_all_the_same(n: usize) -> Vec<MayBegin> {
    takes_ahead(n, [usize::MAX; 2])
}

/// [`may_begin_ahead`], where there are processors `for_all` of them.
fn begin_ahead(most: usize, for_all: impl FnOnce() -> usize) -> Vec<MayBegin> {
    // (Where nobody is free to begin one it would only lie there, and hold what a run has that's over by then.)
    if most == 0 || !is_anybody_free() {
        return Vec::new();
    }
    let has_room = |n: &AtomicUsize, of: usize| n.load(Ordering::Relaxed) < of;
    let left = LEFT_BY_TASKS.get().and_then(|left| left());
    let left = left.unwrap_or(usize::MAX);
    let run = here();
    let its = crate::concurrency::share().saturating_sub(run.whole().tasks());
    match has_room(&AHEAD, left) && has_room(&run.whole().ahead, its) {
        // (the processors last: that's some system calls away)
        true => takes_ahead(most, [its, left.min(for_all())]),
        false => Vec::new(),
    }
}

/// Up to `most`, so that there are no more than `of` in the calling thread's run and in all. (Others take some at the same time.)
fn takes_ahead(most: usize, of: [usize; 2]) -> Vec<MayBegin> {
    let run = here().whole().clone();
    let takes = |n: &AtomicUsize, most: usize, of: usize| {
        let fits = |n: usize| most.min(of.saturating_sub(n));
        fits(n.update(Ordering::Relaxed, Ordering::Relaxed, |n| n + fits(n)))
    };
    // (Counted in all before it is in its run, and longer: so there are never fewer in all than in a run.)
    let in_all = takes(&AHEAD, most, of[1]);
    let n = takes(&run.ahead, in_all, of[0]);
    AHEAD.fetch_sub(in_all - n, Ordering::Relaxed);
    COMING.fetch_add(n, Ordering::Relaxed);
    let one = || MayBegin(IsAhead(run.clone()), IsComing);
    std::iter::repeat_with(one).take(n).collect()
}

/// `f`, which works beside others for as long as that takes (a module's session), on a thread that has one place for that: the one that it has already, as one of the desks' at
/// work or having said this before, and else one more. (With two of them, and one thread, it rested with one and kept the other, and nobody came.) Who only looked so far, resting, works
/// now, and rests again after it.
pub fn occupies<R>(f: impl FnOnce() -> R) -> R {
    let (works, said) = (WORKS.replace(true), OCCUPIES.replace(true));
    let more = isize::from(!works || !said && COUNTED.get() <= 0);
    counts(more);
    BESIDE.fetch_add(1, Ordering::Relaxed);
    let _leaves = AtTheEnd(|| {
        BESIDE.fetch_sub(1, Ordering::Relaxed);
        WORKS.set(works);
        OCCUPIES.set(said);
        counts(-more);
        looks_for_one();
    });
    f()
}

/// How many do that ([`occupies`]). (For those that still start threads of their own: [`crate::concurrency::share`].)
pub(crate) fn beside() -> usize {
    BESIDE.load(Ordering::Relaxed).max(0).unsigned_abs()
}

/// The calling thread stops for good, in the middle of a piece or not (spec 044 FR10): its place is free. Takes no lock and allocates nothing: what's to be done
/// for others is done by whoever ends that run ([`Run::is_lost`]), and by whoever looks again from time to time once a thread was lost ([`looks_again`]).
pub fn is_lost() {
    comes_back();
    // (nor is it on its way any more, if it was: whoever looks after it wakes another one, `looks_again`)
    if COMES.try_with(|c| c.replace(false)) == Ok(true) {
        PLACES.0.fetch_sub(ONE_COMES, Ordering::SeqCst);
    }
    let at = AT.try_with(Cell::get).unwrap_or(0);
    if let Some(desk) = at.checked_sub(1).and_then(|at| DESKS.get(at)) {
        // (nobody else writes that. What lies there is of a run that's over: nobody begins more of it)
        desk.count.store(0, Ordering::Release);
        desk.gives_its_place(desk.run.load(Ordering::SeqCst));
        desk.is_lost.store(true, Ordering::Release);
        return;
    }
    let counted = COUNTED.try_with(|c| c.replace(0)).unwrap_or(0);
    adds(IS_DESKS.try_with(Cell::get) == Ok(true), -counted);
}

/// After threads were lost ([`is_lost`]): all that they were at is over, without an end. Who waits for it is told: in the same run he's lost as well, and
/// another one makes it himself ([`Later::try_get`]). And another thread is woken for the place.
pub fn looks_again() {
    for desk in &DESKS[..USED.load(Ordering::Acquire)] {
        if !desk.is_lost.swap(false, Ordering::AcqRel) {
            continue;
        }
        // (One that was lost with its own desk's lock in its hands has it for good, and the desk. Whoever else has it only looks what's there, and gives it back.)
        if desk.is_its_owners.load(Ordering::Acquire) {
            continue;
        }
        let pieces = {
            let mut there = lock(&desk.pieces);
            there.from = 0;
            std::mem::take(&mut there.all)
        };
        desk.is_somebodys.store(false, Ordering::Release);
        pieces.iter().for_each(|p| p.job.ends(Some(Failed::Lost)));
    }
    looks_for_one();
}

/// A thread of its own for what isn't work: it waits for something outside of the process, for as long as it lives (a signal, a child's answers, a clock).
/// `why` says what that is; `concurrency-check` lists all of them.
pub fn outside<T: Send + 'static>(
    name: &str,
    _why: &'static str,
    f: impl FnOnce() -> T + Send + 'static,
) -> std::io::Result<crate::thread::JoinHandle<T>> {
    let thread = crate::thread::Builder::new().name(name.into());
    thread.spawn(move || {
        // (it never works, so nobody works in its place; a run that it binds has it for one of its threads all the same)
        WORKS.set(false);
        f()
    })
}

// ---- What's handed in -------------------------------------------------------------------------------------------------------------------------------

/// What a job is given out as.
enum Out<'a> {
    /// All of its items, by ranges.
    Range,
    /// The same, for others alone at first: its maker has something else to do.
    Beside,
    /// These first, and others as they can begin ([`steps`]).
    List(&'a [u32]),
}

/// `n` items, given out once each, to `gets` on this thread and on others. This thread does `first` before that, and what that gives comes back.
fn all_of<X>(
    n: usize,
    kind: Kind,
    out: Out<'_>,
    gets: &(dyn Fn(&Items) + Sync),
    first: impl FnOnce() -> X,
) -> X {
    crate::stack::has_some();
    debug_assert!(!kind.is_on_its_own, "whoever lends it is at it himself");
    let items = u32::try_from(n).expect("fewer items than 2^32");
    if items == 0 {
        return first();
    }
    let (x, failed) = lend(gets, |loan| {
        let job = Arc::new(Job::new(Does::Lent(loan.clone()), kind, n));
        // (how many there are for others, who are woken for them)
        let (piece, others) = match out {
            Out::Range => (Piece::new(&job, 0, items), n - 1),
            Out::Beside => (Piece::new(&job, 0, items), n),
            Out::List(first) => {
                job.ready.come(first.iter().copied());
                (Piece::the_list(&job), first.len() - 1)
            }
        };
        // (until all is over: others cut from it, or look into the list)
        let lies = Lies::there(&piece);
        piece
            .is_on_a_desk
            .store(lies.0.is_some(), Ordering::Release);
        if lies.0.is_none() || job.needs_a_thread {
            // (nobody would find it, or nobody might be woken for one item)
            queue(piece.clone());
        }
        if others > 0 {
            wakes();
        }
        let x = first();
        if !job.needs_a_thread {
            // (its maker made it in the run that he's in)
            work(&lies, As::Maker, Pass(()));
        }
        wait_for(&job);
        if piece.is_the_list {
            // (it's empty whenever nothing can begin, so nobody else can tell that nothing comes any more)
            let run = number_of(&job.whose);
            in_queue(|all| {
                let at = *lock(&piece.at);
                drop(at.and_then(|at| all.takes(run, &at)));
            });
        }
        if let Some((get, set)) = HEARTBEATS.get() {
            set(get().wrapping_add(job.heartbeats.load(Ordering::Relaxed)));
        }
        let failed = job.failed();
        if matches!(failed, Some(Failed::Lost)) {
            // (here, where the loan is open still: that thread is inside for good)
            Failed::Lost.goes_on();
        }
        (x, failed)
    });
    if let Some(failed) = failed {
        failed.goes_on();
    }
    x
}

/// `f(i)` for each `i` below `n`, on this thread and on all that have nothing to do; the results in order.
pub fn each<R: Send>(n: usize, f: impl Fn(usize) -> R + Sync) -> Vec<R> {
    each_with(n, || (), |(), i| f(i))
}

/// [`each`], where each thread has a state of its own, made as it begins.
pub fn each_with<S, R: Send>(
    n: usize,
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, usize) -> R + Sync,
) -> Vec<R> {
    each_of(Kind::default(), n, init, f)
}

/// [`each_with`], for pieces of a kind that needs something.
pub fn each_of<S, R: Send>(
    kind: Kind,
    n: usize,
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, usize) -> R + Sync,
) -> Vec<R> {
    if kind.stack == 0 && (n < 2 || most() == 0) {
        let mut own = None;
        return (0..n)
            .map(|i| f(own.get_or_insert_with(&init), i))
            .collect();
    }
    // The results that a thread has made, as runs of items that lie one after the other, each by its first.
    let runs: Mutex<Vec<(usize, Vec<R>)>> = Mutex::default();
    each_by(kind, n, |items| {
        let (mut state, mut got) = (None, Vec::<(usize, Vec<R>)>::new());
        for i in items {
            let r = f(state.get_or_insert_with(&init), i);
            match got.last_mut() {
                Some((first, run)) if *first + run.len() == i => run.push(r),
                _ => got.push((i, vec![r])),
            }
        }
        drop(state);
        lock(&runs).append(&mut got);
    });
    let mut runs = runs.into_inner().unwrap_or_else(PoisonError::into_inner);
    // order: each run begins at another item
    runs.sort_unstable_by_key(|(first, _)| *first);
    let mut runs = runs.into_iter();
    let mut all = runs.next().map_or_else(Vec::new, |(_, run)| run);
    all.reserve_exact(n - all.len());
    runs.for_each(|(_, mut run)| all.append(&mut run));
    assert_eq!(all.len(), n, "each item is done once");
    all
}

/// The items of [`each_by`] that one thread is given.
pub struct Given<'a> {
    items: &'a Items,
    is_over: bool,
}

impl Iterator for Given<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        // (a thread that heard once that there's none leaves, also where one comes after that)
        let i = (!self.is_over).then(|| self.items.next()).flatten();
        self.is_over = i.is_none();
        i
    }
}

/// [`each_of`], for whoever keeps something from one item to the next that no value can hold, as it borrows from what lies beside it on his stack: `f` runs once on each thread that
/// comes, and does those that it's given, for as long as there are any for it. It does all of them, since nobody else does.
pub fn each_by(kind: Kind, n: usize, f: impl Fn(&mut Given<'_>) + Sync) {
    let gets = |items: &Items| {
        let is_over = false;
        let mut given = Given { items, is_over };
        f(&mut given);
        assert!(given.is_over, "whoever is given items does all of them");
    };
    all_of(n, kind, Out::Range, &gets, || ());
}

/// `n` steps, each done once: step `i` by `f(own, i)`, once all that `needs(i)` names are over; those have lower numbers. Of those that can begin the lowest comes
/// first. `own` is what each thread has for itself, as in [`each_with`]. (If one panics, those that haven't begun don't.)
pub fn steps<S, I: IntoIterator<Item = usize>>(
    kind: Kind,
    n: usize,
    needs: impl Fn(usize) -> I,
    own: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, usize) + Sync,
) {
    let (mut waits, mut first) = (Vec::with_capacity(n), Vec::new());
    let mut behind: Vec<Vec<u32>> = vec![Vec::new(); n];
    for i in 0..n {
        let number = u32::try_from(i).expect("fewer steps than 2^32");
        let mut all = 0;
        for need in needs(i) {
            assert!(
                need < i,
                "step {i} needs {need}, which isn't an earlier one"
            );
            behind[need].push(number);
            all += 1;
        }
        waits.push(AtomicUsize::new(all));
        if all == 0 {
            first.push(number);
        }
    }
    let is_wrong = AtomicBool::new(false);
    let gets = |items: &Items| {
        let mut state = None;
        while let Some(i) = items.next() {
            // (also after a panic: whoever waits for all of them has to come to the end)
            let _over = AtTheEnd(|| {
                let is_free = |k: &u32| waits[*k as usize].fetch_sub(1, Ordering::AcqRel) == 1;
                let free: Vec<u32> = behind[i].iter().copied().filter(is_free).collect();
                items.job.ready.come(free.iter().copied());
                // (one of them is this thread's)
                if free.len() > 1 {
                    wakes();
                }
            });
            if !is_wrong.load(Ordering::Relaxed) {
                let wrong = AtTheEnd(|| is_wrong.store(true, Ordering::Relaxed));
                f(state.get_or_insert_with(&own), i);
                std::mem::forget(wrong);
            }
        }
    };
    all_of(n, kind, Out::List(&first), &gets, || ());
}

/// `(a(), b())`: `a` here and now, and `b` after it, unless somebody has begun it meanwhile.
pub fn both<A, B: Send>(a: impl FnOnce() -> A, b: impl FnOnce() -> B + Send) -> (A, B) {
    if most() == 0 {
        return (a(), b());
    }
    let (b, rb) = (Mutex::new(Some(b)), Mutex::new(None));
    let gets = |items: &Items| {
        while items.next().is_some() {
            let f = lock(&b).take().expect("begun once");
            let r = f();
            *lock(&rb) = Some(r);
        }
    };
    let ra = all_of(1, Kind::default(), Out::Beside, &gets, a);
    let rb = rb.into_inner().unwrap_or_else(PoisonError::into_inner);
    (ra, rb.expect("done"))
}

/// Something that's begun when somebody is free, or by whoever needs it ([`later`]), or that somebody says ([`promised`]). Dropped, it's begun all the same once
/// somebody is free (with `-j1`, once the one thread waits for something), and holds up nobody, the process's end neither; its run keeps what it holds until
/// then. Whoever needs that it's done waits for it.
pub struct Later<T> {
    held: Arc<Held>,
    out: Arc<Mutex<Option<T>>>,
}

/// What [`after`] can wait for.
pub trait Before {
    #[doc(hidden)]
    fn over(&self) -> Token;
}

/// (what a [`Later`] is to others, and nobody else can make)
#[doc(hidden)]
pub struct Token(Arc<Held>);

impl<T> Before for Later<T> {
    fn over(&self) -> Token {
        Token(self.held.clone())
    }
}

/// `f`, begun as soon as somebody is free: the highest rank first, and of one rank the oldest.
pub fn later<T: Send + 'static>(kind: Kind, f: impl FnOnce() -> T + Send + 'static) -> Later<T> {
    after(&[], kind, f)
}

/// [`later`], once all of `these` are over, also where they are already. (A panic of one of them is its own: this begins all the same.)
pub fn after<T: Send + 'static>(
    these: &[&dyn Before],
    kind: Kind,
    f: impl FnOnce() -> T + Send + 'static,
) -> Later<T> {
    crate::stack::has_some();
    let out = Arc::new(Mutex::new(None));
    let to = out.clone();
    let run = move || {
        let r = f();
        *lock(&to) = Some(r);
    };
    let job = Job::new(Does::Own(Mutex::new(Some(Box::new(run)))), kind, 1);
    let run = lock(&job.ends).run.clone();
    if let Some(run) = run {
        job.is_counted.store(run.is_begun(), Ordering::Release);
    }
    let needs: Vec<Arc<Held>> = these.iter().map(|t| t.over().0).collect();
    let held = Arc::new(Held {
        piece: Piece::new(&Arc::new(job), 0, 1),
        waits: AtomicUsize::new(needs.len() + 1),
        needs: Mutex::new(needs.clone()),
    });
    for need in needs {
        let mut ends = lock(&need.piece.job.ends);
        if ends.is_over {
            drop(ends);
            held.one_less().into_iter().for_each(queue);
        } else {
            ends.next.push(held.clone());
        }
    }
    held.one_less().into_iter().for_each(queue);
    Later { held, out }
}

/// Who says what was promised ([`promised`]). The first word counts.
pub struct Says<T>(Arc<Promise<T>>);

struct Promise<T> {
    job: Arc<Job>,
    out: Arc<Mutex<Option<T>>>,
    is_said: AtomicBool,
}

/// Something that's over as soon as anybody says so, on whichever thread: what ends outside of the process, or a run that its own thread may not come to the
/// end of. Where all who could say it are gone and nobody has, it's over without that; so it is where a thread of the run that promised it was lost.
pub fn promised<T: Send + 'static>() -> (Says<T>, Later<T>) {
    crate::stack::has_some();
    let job = Arc::new(Job::new(Does::Promised, Kind::default(), 1));
    job.whose.promises(&job);
    let out = Arc::new(Mutex::new(None));
    let held = Arc::new(Held {
        piece: Piece::new(&job, 0, 0),
        waits: AtomicUsize::new(0),
        needs: Mutex::default(),
    });
    let promise = Promise {
        job,
        out: out.clone(),
        is_said: AtomicBool::new(false),
    };
    (Says(Arc::new(promise)), Later { held, out })
}

impl<T> Clone for Says<T> {
    fn clone(&self) -> Says<T> {
        Says(self.0.clone())
    }
}

impl<T> Says<T> {
    /// It's up to `run` now, which another thread promised: over without that if that run is lost.
    pub fn is_up_to(&self, run: &Run) {
        run.promises(&self.0.job);
    }

    /// It's `t`. Whether that's the first word.
    pub fn is(&self, t: T) -> bool {
        crate::stack::has_some();
        let is_first = !self.0.is_said.swap(true, Ordering::AcqRel);
        if is_first {
            *lock(&self.0.out) = Some(t);
            self.0.job.done(1);
        }
        is_first
    }
}

impl<T> Drop for Promise<T> {
    fn drop(&mut self) {
        if !*self.is_said.get_mut() {
            self.job.ends(Some(Failed::Unsaid));
        }
    }
}

impl<T> Later<T> {
    /// What it gives. Done here, with what it needs, where nobody has begun it.
    pub fn get(self) -> T {
        comes(&self.held);
        let job = &self.held.piece.job;
        if let Some(failed) = job.failed() {
            let is_anothers = !Arc::ptr_eq(&job.whose, &here());
            if is_anothers && matches!(failed, Failed::Lost) {
                panic!("the run that was to make this has ended before (`try_get` says so)");
            }
            failed.goes_on();
        }
        let out = lock(&self.out).take();
        out.expect("it's over, and gave something")
    }

    /// [`Later::get`] for what another run may have begun, or has promised: none where that run was ended before it came to an end, and with it all who could say it.
    pub fn try_get(self) -> Option<T> {
        comes(&self.held);
        match self.held.piece.job.failed() {
            None => {}
            Some(Failed::Lost | Failed::Unsaid | Failed::Refused) => return None,
            Some(failed) => failed.goes_on(),
        }
        lock(&self.out).take()
    }

    /// Nobody needs it any more: if nobody has begun it, nobody will; else this returns when it's over, whatever became of it. Whether it's so that nobody had. (Not for a
    /// promise.)
    pub fn gives_up(&self) -> bool {
        let is_unbegun = self.takes_back();
        wait_for(&self.held.piece.job);
        is_unbegun
    }

    /// The same without the wait: if nobody has begun it, nobody will, and it's over; else it goes on.
    pub fn takes_back(&self) -> bool {
        crate::stack::has_some();
        let job = &self.held.piece.job;
        let Does::Own(f) = &job.does else {
            return false;
        };
        let is_unbegun = self.held.piece.next().is_some();
        if is_unbegun {
            drop(lock(f).take());
            job.done(1);
        }
        is_unbegun
    }

    /// It's over after that, begun here if nobody has begun it: for who needs that it's done, and not what it gives. Whether it came to an end.
    pub fn is_done(&self) -> bool {
        comes(&self.held);
        lock(&self.held.piece.job.ends).failed.is_none()
    }

    pub fn is_over(&self) -> bool {
        self.held.piece.job.is_over()
    }

    /// Whether it's over as nobody has begun it and the system gives no thread for it ([`Kind::on_its_own`]).
    pub fn is_refused(&self) -> bool {
        matches!(
            lock(&self.held.piece.job.ends).failed,
            Some(Failed::Refused)
        )
    }

    /// The calling thread is unparked once it's over: for who waits for something else as well, in a loop that asks [`Later::is_over`], calls this and parks.
    pub fn wakes_me(&self) {
        if self.held.piece.job.notes_who_waits() {
            std::thread::current().unpark();
        }
        // (the system may have given no thread for it before anybody waited)
        looks_for_one();
    }

    /// The thread `who` waits for it, and hears of its end from somebody else: it's unparked if the system refuses it ([`Later::is_refused`]).
    pub fn tells_if_refused(&self, who: Thread) {
        lock(&self.held.piece.job.ends).if_refused = Some(who);
        // (as in `wakes_me`)
        looks_for_one();
    }
}

/// `held` is over after that: what it needs first, then itself, each done here if nobody has begun it.
fn comes(held: &Arc<Held>) {
    crate::stack::has_some();
    // (not by a recursion: a chain of them may be as long as a file)
    let mut all = vec![held.clone()];
    while let Some(one) = all.last().cloned() {
        let is_open = |n: &&Arc<Held>| !n.piece.job.is_over();
        let first = lock(&one.needs).iter().find(is_open).cloned();
        if let Some(first) = first {
            all.push(first);
            continue;
        }
        all.pop();
        waits_for(&one.piece);
    }
}

/// `piece`'s job is over after that, done here if nobody has begun it.
fn waits_for(piece: &Arc<Piece>) {
    let its = &piece.job.whose;
    if its
        .of
        .as_ref()
        .is_some_and(|whole| Arc::ptr_eq(whole, &here()))
    {
        // (what's a part's is the whole run's as well: whoever waits there may do it, in that part)
        let before = in_run(Some(its.clone()));
        waits_for(piece);
        return drop(in_run(before));
    }
    if !piece.is_empty() {
        match Pass::for_one_who_waits(&piece.job, &piece.job) {
            // (whoever finds it in the queue later finds it empty)
            Some(pass) => works_at(piece, As::Waiter, pass),
            None => is_urgent(piece),
        }
    }
    wait_for(&piece.job);
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    /// `f` in a process of its own: for a test that needs all places at once, or that ends what others are at.
    fn alone(name: &str, f: fn()) {
        const MARK: &str = "SLEAN_TEST_ALONE";
        if std::env::var_os(MARK).is_some_and(|n| n == name) {
            return f();
        }
        let mut c = std::process::Command::new(std::env::current_exe().unwrap());
        c.args(["--exact", &format!("desks::tests::{name}"), "--nocapture"]);
        let out = rests(|| c.env(MARK, name).output()).unwrap();
        let said = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{said}");
    }

    /// spec 010 FR116: each item is done once and the results are in order, whatever each item takes, and with work inside of work.
    #[test]
    fn each_item_is_done_once() {
        for n in [0, 1, 2, 3, 100, 10_007] {
            let times: Vec<AtomicUsize> = (0..n).map(|_| AtomicUsize::new(0)).collect();
            let got = each(n, |i| {
                times[i].fetch_add(1, Ordering::Relaxed);
                i * 3
            });
            assert_eq!(got, (0..n).map(|i| i * 3).collect::<Vec<_>>());
            assert!(times.iter().all(|t| t.load(Ordering::Relaxed) == 1));
        }
        let got = each(40, |i| {
            each(i, |k| each(k, |j| j).len()).iter().sum::<usize>()
        });
        let by_hand: Vec<usize> = (0..40).map(|i| (0..i).sum()).collect();
        assert_eq!(got, by_hand);
        fn sum(from: u64, to: u64) -> u64 {
            if to - from < 4 {
                return (from..to).sum();
            }
            let mid = from.midpoint(to);
            let (a, b) = both(|| sum(from, mid), || sum(mid, to));
            a + b
        }
        assert_eq!(sum(0, 20_000), 20_000 * 19_999 / 2);
    }

    /// spec 010 FR116: whoever has nothing to do gets a part, down to the last item: four items that wait for each other to begin are begun by four threads.
    /// (The tests beside this one end some time.)
    #[test]
    fn long_pieces_are_done_beside_one_another() {
        alone("long_pieces_are_done_beside_one_another", || {
            if most() < 3 {
                return;
            }
            for n in [2, 4] {
                let (begun, from) = (AtomicUsize::new(0), Instant::now());
                each(n, |_| {
                    begun.fetch_add(1, Ordering::SeqCst);
                    while begun.load(Ordering::SeqCst) < n {
                        assert!(from.elapsed() < Duration::from_secs(60), "{begun:?} of {n}");
                        std::thread::yield_now();
                    }
                });
            }
        });
    }

    /// spec 010 FR116: what's begun early is done once, by whoever comes first, and after what it needs; and one that nobody fetches is done, too.
    #[test]
    fn what_comes_later_is_done_once_and_in_order() {
        let log = Arc::new(Mutex::new(Vec::new()));
        for round in 0..300_u64 {
            let says = |k: u64| {
                let log = log.clone();
                move || {
                    lock(&log).push((round, k));
                    k
                }
            };
            let a = later(Kind::ranked(1), says(0));
            let b = after(&[&a], Kind::ranked(2), says(1));
            let c = after(&[&a, &b], Kind::ranked(3), says(2));
            let d = after(&[&c], Kind::default(), says(3));
            if round % 2 == 0 {
                assert_eq!(d.get(), 3);
                assert!(a.is_over() && b.is_over() && c.is_over());
            } else {
                let (c, b) = (c.get(), b.get());
                assert_eq!((c, b, a.get(), d.get()), (2, 1, 0, 3));
            }
        }
        let all = lock(&log).clone();
        for round in 0..300 {
            let of: Vec<u64> = all
                .iter()
                .filter(|(r, _)| *r == round)
                .map(|x| x.1)
                .collect();
            assert_eq!(of, [0, 1, 2, 3], "{round}");
        }
        let left = Arc::new(AtomicBool::new(false));
        let to = left.clone();
        drop(later(Kind::default(), move || {
            to.store(true, Ordering::SeqCst)
        }));
        let from = Instant::now();
        while most() > 0 && !left.load(Ordering::SeqCst) {
            assert!(from.elapsed() < Duration::from_secs(20));
            std::thread::yield_now();
        }
    }

    /// spec 010 FR116: each step is done once, after all that it needs, by what it borrows; a pipeline of three stages over blocks among them, and one whose steps
    /// need any earlier ones.
    #[test]
    fn a_step_comes_after_what_it_needs() {
        let mut random = crate::random::Random::new(7);
        let mut below = |n: usize| random.below(n);
        for round in 0..60 {
            let n = [0, 1, 3, 90, 3000][round % 5];
            let all: Vec<Vec<usize>> = (0..n)
                .map(|i| match round % 2 {
                    // read `k` (at most 4 blocks ahead of the names), its names after those before, its expressions
                    0 => match (i / 3, i % 3) {
                        (k, 0) => (k >= 4).then(|| 3 * (k - 4) + 1).into_iter().collect(),
                        (k, 1) => (std::iter::once(i - 1))
                            .chain((k > 0).then(|| i - 3))
                            .collect(),
                        _ => vec![i - 1],
                    },
                    _ => (0..below(4).min(i)).map(|_| below(i)).collect(),
                })
                .collect();
            let over: Vec<AtomicUsize> = (0..n).map(|_| AtomicUsize::new(0)).collect();
            let (all, seen) = (&all, AtomicUsize::new(0));
            let needs = |i: usize| all[i].iter().copied();
            let step = |mine: &mut usize, i: usize| {
                let is_over = |k: &usize| over[*k].load(Ordering::SeqCst) == 1;
                assert!(all[i].iter().all(is_over), "{i}");
                *mine += 1;
                if i % 7 == 0 {
                    std::thread::yield_now();
                }
                over[i].fetch_add(1, Ordering::SeqCst);
                seen.fetch_add(1, Ordering::SeqCst);
            };
            steps(Kind::default(), n, needs, || 0, step);
            assert!(over.iter().all(|o| o.load(Ordering::SeqCst) == 1));
            assert_eq!(seen.load(Ordering::SeqCst), n);
        }
        // (one that panics: the others end, and those that need it don't begin)
        let begun = AtomicUsize::new(0);
        let step = |(): &mut (), i: usize| {
            begun.fetch_add(1, Ordering::SeqCst);
            assert!(i < 50, "fifty");
        };
        let wrong = || steps(Kind::default(), 200, |i| i.checked_sub(1), || (), step);
        assert!(catch_unwind(AssertUnwindSafe(wrong)).is_err());
        assert_eq!(begun.load(Ordering::SeqCst), 51);
    }

    /// spec 010 FR116: a panic comes out where the work was handed in, once everything is over.
    #[test]
    fn a_panic_comes_out_at_the_end() {
        let done = AtomicUsize::new(0);
        let run = || {
            each(100, |i| {
                if i == 17 {
                    panic!("seventeen");
                }
                std::thread::sleep(Duration::from_micros(100));
                done.fetch_add(1, Ordering::SeqCst);
            })
        };
        let ended = catch_unwind(AssertUnwindSafe(run)).unwrap_err();
        assert_eq!(ended.downcast_ref::<&str>(), Some(&"seventeen"));
        let then = done.load(Ordering::SeqCst);
        std::thread::sleep(Duration::from_millis(20));
        assert_eq!(
            done.load(Ordering::SeqCst),
            then,
            "nobody is at it any more"
        );
        let one = later(Kind::default(), || panic!("later"));
        let ended = catch_unwind(AssertUnwindSafe(|| -> () { one.get() })).unwrap_err();
        assert_eq!(ended.downcast_ref::<&str>(), Some(&"later"));
    }

    /// spec 010 FR116: a piece that is a whole run, or says so twice, has one place: while it waits, another one has that, with one thread for all work too.
    #[test]
    fn who_occupies_a_place_has_one() {
        alone("who_occupies_a_place_has_one", || {
            crate::concurrency::set_budget(1);
            let run = || occupies(|| occupies(|| later(Kind::default().apart(), || 7).get()));
            let piece = later(Kind::default(), run);
            // (this thread only looks)
            let from = Instant::now();
            rests(|| {
                while !piece.is_over() {
                    assert!(from.elapsed() < Duration::from_secs(20), "nobody began it");
                    std::thread::sleep(Duration::from_millis(1));
                }
            });
            assert_eq!(piece.try_get(), Some(7));
            let from = Instant::now();
            while places().count != 0 {
                assert!(
                    from.elapsed() < Duration::from_secs(20),
                    "{}",
                    places().count
                );
                std::thread::yield_now();
            }
        });
    }

    /// spec 010 FR116: who only looks what the others do, and then does something himself, has a place for that and gives it back while he waits: with one thread, too.
    #[test]
    fn who_rests_and_then_works_has_a_place() {
        alone("who_rests_and_then_works_has_a_place", || {
            crate::concurrency::set_budget(1);
            let (say, said) = std::sync::mpsc::channel();
            crate::thread::spawn(move || {
                let is_over = said.recv_timeout(Duration::from_secs(20)).is_ok();
                // (he'd wait for ever)
                if !is_over {
                    std::process::abort();
                }
            });
            let run = || later(Kind::default().apart(), || 7).get();
            assert_eq!(rests(|| occupies(run)), 7);
            assert_eq!(rests(|| occupies(|| occupies(run))), 7);
            say.send(()).unwrap();
        });
    }

    /// spec 010 FR116: pieces that wait for something else hold up nobody, however many: what sets them free is behind them.
    #[test]
    fn who_rests_gives_his_place_to_another() {
        alone("who_rests_gives_his_place_to_another", || {
            if most() < 1 {
                return;
            }
            let gate = Arc::new((Mutex::new(false), crate::sync::Condvar::new()));
            let waits: Vec<Later<()>> = (0..most().unsigned_abs())
                .map(|_| {
                    let gate = gate.clone();
                    later(Kind::ranked(5), move || {
                        rests(|| {
                            let mut open = lock(&gate.0);
                            while !*open {
                                open = gate.1.wait(open).unwrap_or_else(PoisonError::into_inner);
                            }
                        });
                    })
                })
                .collect();
            let opens = gate.clone();
            drop(later(Kind::default(), move || {
                *lock(&opens.0) = true;
                opens.1.notify_all();
            }));
            let from = Instant::now();
            while !waits.iter().all(Later::is_over) {
                assert!(from.elapsed() < Duration::from_secs(20), "all stand still");
                std::thread::sleep(Duration::from_millis(1));
            }
        });
    }

    thread_local! { static MARK: Cell<u32> = const { Cell::new(0) }; }

    /// spec 010 FR116: a thread's mark is there in the pieces that it makes, and in theirs, and in nobody else's.
    #[test]
    fn a_mark_comes_along() {
        carries(|| {
            let mark = MARK.get();
            let under = move |f: &mut dyn FnMut()| {
                let _set = crate::scoped::set(&MARK, mark);
                f();
            };
            (mark != 0).then(|| Arc::new(under) as Under)
        });
        crate::sync::scope(|s| {
            for mark in 0..6 {
                s.spawn(move || {
                    MARK.set(mark);
                    for _ in 0..200 {
                        let seen = each(50, |i| (MARK.get(), each(i % 4, |_| MARK.get())));
                        let is_it =
                            |(m, of): &(u32, Vec<u32>)| *m == mark && of.iter().all(|m| *m == mark);
                        assert!(seen.iter().all(is_it));
                        assert_eq!(later(Kind::default(), || MARK.get()).get(), mark);
                    }
                });
            }
        });
    }

    /// spec 010 FR116: a piece that needs a deep stack finds just that much, whoever does it.
    #[test]
    fn a_piece_has_the_stack_that_it_asks_for() {
        let kind = Kind::deep(1 << 30);
        let run = move || each_of(kind, 64, || (), |(), _| crate::stack::left());
        let thread = crate::thread::Builder::new().stack_size(1 << 20);
        let left = thread.spawn(run).unwrap().join().unwrap();
        for l in left {
            assert!((900 << 20..=1 << 30).contains(&l), "{l}");
        }
    }

    /// spec 010 FR116: whoever is given items does all of them. One who left some would leave them to nobody, and whoever waits for them would wait for good: so that ends in a panic.
    #[test]
    fn who_is_given_items_does_all_of_them() {
        let done = AtomicUsize::new(0);
        let kind = Kind::default();
        each_by(kind, 1000, |items| {
            _ = done.fetch_add(items.count(), Ordering::Relaxed)
        });
        assert_eq!(done.into_inner(), 1000);
        let leaves = |items: &mut Given<'_>| assert!(items.next().is_some());
        assert!(catch_unwind(|| each_by(kind, 3, leaves)).is_err());
    }

    /// What a call costs, for the head of this file: `cargo test --release -p slean-base what_a_call_costs -- --ignored --nocapture`.
    #[test]
    #[ignore = "a measurement"]
    fn what_a_call_costs() {
        fn spins(n: u64) -> u64 {
            (0..n).fold(1, |x, i| std::hint::black_box(x * 3 + i))
        }
        let time = |what: &str, times: u32, f: &mut dyn FnMut()| {
            f();
            let from = Instant::now();
            (0..times).for_each(|_| f());
            println!("{what}: {:?}", from.elapsed() / times);
        };
        time("both, of nothing", 20_000, &mut || {
            both(|| (), || ());
        });
        time("each, 2 of nothing", 20_000, &mut || {
            each(2, |_| ());
        });
        time("later and get, of nothing", 20_000, &mut || {
            later(Kind::default(), || ()).get();
        });
        time("each, a million of nothing", 20, &mut || {
            each(1_000_000, |_| ());
        });
        for (n, spin) in [(1000, 1000), (1000, 100_000), (100_000, 1000)] {
            let one = Instant::now();
            (0..n).for_each(|_| {
                spins(spin);
            });
            let one = one.elapsed();
            time(
                &format!("each, {n} of {:?}, {one:?} on one thread", one / n),
                20,
                &mut || {
                    each(n as usize, |_| spins(spin));
                },
            );
        }
    }

    /// spec 010 FR116: many threads hand in at once, and nobody is forgotten.
    #[test]
    fn a_storm_of_work_ends() {
        crate::sync::scope(|s| {
            for t in 0..16_usize {
                s.spawn(move || {
                    for k in 0..400_usize {
                        let n = (t * 7 + k) % 23;
                        assert_eq!(each(n, |i| i).len(), n);
                        let x = later(Kind::ranked(k as u64), move || each(n, |i| i).len());
                        if k % 3 == 0 {
                            assert_eq!(x.get(), n);
                        }
                    }
                });
            }
        });
    }

    /// spec 010 FR116: what's promised is over with the first word, whoever says it, and what comes after it begins then; if nobody can say it any more, whoever
    /// waits is told.
    #[test]
    fn a_promise_is_over_with_the_first_word() {
        let (says, later_) = promised::<u32>();
        let next = after(&[&later_], Kind::default(), || 7);
        std::thread::sleep(Duration::from_millis(5));
        assert!(!later_.is_over() && !next.is_over());
        let also = says.clone();
        let who = crate::thread::spawn(move || (also.is(1), also.is(2)));
        assert_eq!(next.get(), 7);
        assert_eq!(who.join().unwrap(), (true, false));
        assert!(!says.is(3));
        assert_eq!(later_.get(), 1);
        let (says, later_) = promised::<u32>();
        let gone = crate::thread::spawn(move || drop(says));
        assert_eq!(later_.try_get(), None);
        gone.join().unwrap();
    }

    /// spec 010 FR116: what's lent by no piece comes first, and what an item of it hands in waits by the rank that it says, or that of the piece that hands it in, if that's higher. (Red
    /// first: it had the highest rank that there is, and so had whatever that handed in, without an end. All modules of a build came before what was to come first.)
    #[test]
    fn what_lent_work_hands_in_waits_by_its_own_rank() {
        alone("what_lent_work_hands_in_waits_by_its_own_rank", || {
            // (with one thread nothing is lent)
            crate::concurrency::set_budget(2);
            static BEGUN: Mutex<Vec<u64>> = Mutex::new(Vec::new());
            /// What the piece of rank 5 lends has these ranks.
            static LENT_BY_ONE: Mutex<Vec<Option<u64>>> = Mutex::new(Vec::new());
            static IS_AT_IT: AtomicBool = AtomicBool::new(false);
            static MAY_GO_ON: AtomicBool = AtomicBool::new(false);
            let comes = |what: &dyn Fn() -> bool| {
                let from = Instant::now();
                while !what() {
                    assert!(from.elapsed() < Duration::from_secs(60), "{BEGUN:?}");
                    std::thread::yield_now();
                }
            };
            let hands_in = |rank: u64, says: u64| {
                drop(later(Kind::ranked(rank), move || lock(&BEGUN).push(says)));
            };
            let ranks_of_lent = || {
                each(2, |_| {
                    CURRENT.with_borrow(|c| c.as_ref().map(|job| job.kind.rank))
                })
            };
            assert_eq!(ranks_of_lent(), [Some(Level::FIRST); 2]);
            assert_eq!(each(2, |_| ranks_of_lent()), [[Some(Level::FIRST); 2]; 2]);
            // (the other thread is at this until all of them lie there)
            drop(later(Kind::ranked(1000), || {
                IS_AT_IT.store(true, Ordering::SeqCst);
                while !MAY_GO_ON.load(Ordering::SeqCst) {
                    std::thread::yield_now();
                }
            }));
            comes(&|| IS_AT_IT.load(Ordering::SeqCst));
            each(2, |i| {
                if i == 0 {
                    [1, 3, 2].into_iter().for_each(|rank| hands_in(rank, rank));
                }
            });
            each(2, |i| {
                each(2, |k| {
                    if i + k == 0 {
                        drop(later(Kind::ranked(5), move || {
                            lock(&BEGUN).push(5);
                            *lock(&LENT_BY_ONE) = ranks_of_lent();
                            // (that one has this piece's rank, 5: it comes before 3, and behind 6)
                            hands_in(4, 40);
                            hands_in(6, 60);
                        }));
                    }
                });
            });
            MAY_GO_ON.store(true, Ordering::SeqCst);
            comes(&|| lock(&BEGUN).len() == 6);
            assert_eq!(*lock(&BEGUN), [5, 60, 40, 3, 2, 1]);
            assert_eq!(*lock(&LENT_BY_ONE), [Some(5); 2]);
        });
    }

    /// spec 010 FR116: what needs a thread comes before help, whatever their ranks, and after a few items of that at most: here beside threads that ask for help without an end.
    #[test]
    fn what_needs_a_thread_comes_before_help() {
        alone("what_needs_a_thread_comes_before_help", || {
            crate::concurrency::set_budget(3);
            /// Items that a thread of the desks did for others.
            static HELPED: AtomicUsize = AtomicUsize::new(0);
            for _ in 0..6 {
                crate::thread::spawn(|| {
                    loop {
                        each_of(
                            Kind::ranked(1000),
                            400,
                            || (),
                            |(), i| {
                                HELPED.fetch_add(usize::from(IS_DESKS.get()), Ordering::SeqCst);
                                (0..100).fold(i, |x, i| std::hint::black_box(x ^ i))
                            },
                        );
                    }
                });
            }
            while HELPED.load(Ordering::SeqCst) < 10_000 {
                std::thread::yield_now();
            }
            let from = Instant::now();
            let mut helped: Vec<usize> = (0..101)
                .map(|_| {
                    let (tell, told) = std::sync::mpsc::channel();
                    let before = HELPED.load(Ordering::SeqCst);
                    let says = move || tell.send(HELPED.load(Ordering::SeqCst) - before).unwrap();
                    drop(later(Kind::default(), says));
                    let helped = told.recv_timeout(Duration::from_secs(20));
                    assert!(from.elapsed() < Duration::from_secs(60), "{helped:?}");
                    helped.expect("it comes, whatever the others hand in")
                })
                .collect();
            // (the middle one: a thread may stop for a while at any place, and others help on)
            helped.sort_unstable();
            assert!(helped[50] < 1000, "{helped:?} items of help came before it");
        });
    }

    /// spec 010 FR116: how many may begin ahead of whoever needs them: as many as there are processors for, and no more than a run has threads besides its tasks and what's at work so in
    /// it, nor in all runs together than the tasks leave of the process's. Each counts from the moment that it may begin until it's over or never begins, or its run is lost.
    #[test]
    fn no_more_begin_ahead_than_there_is_room_for() {
        alone("no_more_begin_ahead_than_there_is_room_for", || {
            crate::concurrency::set_budget(6);
            /// How many threads the tasks of all runs leave.
            static LEFT: AtomicUsize = AtomicUsize::new(6);
            /// How many of those that began may end, and how many of them ended.
            static ENDS: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];
            let from = Instant::now();
            let until = |is_so: &dyn Fn() -> bool| {
                while !is_so() {
                    assert!(from.elapsed() < Duration::from_secs(60), "it never comes");
                    std::thread::yield_now();
                }
            };
            // (what it may begin is dropped here, and counts no more)
            let may = |most| begin_ahead(most, || usize::MAX).len();
            assert_eq!(may(9), 6, "there are no tasks yet");
            knows_what_tasks_leave(|| Some(LEFT.load(Ordering::SeqCst)));
            let own = here();
            /// How many tasks that run has.
            static TASKS: AtomicUsize = AtomicUsize::new(0);
            let has_tasks = |n| TASKS.store(n, Ordering::SeqCst);
            own.has_tasks(|| TASKS.load(Ordering::SeqCst));
            assert_eq!([0, 1, 4, 9].map(may), [0, 1, 4, 6]);
            assert_eq!([0, 2, 9].map(|n| begin_ahead(9, || n).len()), [0, 2, 6]);
            has_tasks(4);
            assert_eq!(may(9), 2, "its tasks have the others");
            LEFT.store(1, Ordering::SeqCst);
            assert_eq!(may(9), 1, "and those of other runs");
            has_tasks(9);
            assert_eq!(may(9), 0, "more tasks wait than it has threads");
            has_tasks(0);
            LEFT.store(6, Ordering::SeqCst);

            // some that nobody has begun: the system doesn't know of them yet
            let mut all = begin_ahead(2, || usize::MAX);
            assert_eq!((all.len(), may(9)), (2, 4));
            assert_eq!([Some(3), None].map(processors_for_ahead), [3, usize::MAX]);
            all.extend(may_begin_all_the_same(5));
            assert_eq!((all.len(), may(9)), (7, 0));
            all.truncate(1);
            assert_eq!(may(9), 5);

            let begins = |one: MayBegin, ends_well: bool| {
                let does = move || {
                    let one_may = |n: usize| n.checked_sub(1);
                    let (is, set) = (Ordering::SeqCst, &ENDS[0]);
                    while set.try_update(is, is, one_may).is_err() {
                        std::thread::yield_now();
                    }
                    assert!(ends_well, "in the middle of it");
                };
                one.begins(does, |()| _ = ENDS[1].fetch_add(1, Ordering::SeqCst));
            };
            let have_ended = |n: usize| until(&|| ENDS[1].load(Ordering::SeqCst) == n);
            all.drain(..).for_each(|one| begins(one, true));
            assert_eq!(may(9), 5);
            until(&|| processors_for_ahead(Some(3)) == 4);
            ENDS[0].store(1, Ordering::SeqCst);
            have_ended(1);
            assert_eq!(may(9), 6, "whoever is told of its end finds the room");
            // (and one that ends in a panic)
            let one = begin_ahead(1, || usize::MAX);
            one.into_iter().for_each(|one| begins(one, false));
            assert_eq!(may(9), 5);
            ENDS[0].store(1, Ordering::SeqCst);
            until(&|| may(9) == 6);

            // those of two runs, of which one is lost
            let begin = |n| {
                let some = begin_ahead(n, || usize::MAX).into_iter();
                some.for_each(|one| begins(one, true));
            };
            begin(2);
            let run = Run::new(|| None);
            let before = in_run(Some(run.clone()));
            assert_eq!(may(9), 4, "all have six threads together");
            LEFT.store(usize::MAX, Ordering::SeqCst);
            has_tasks(5);
            assert_eq!(may(9), 6, "and each run its own, with its own tasks");
            has_tasks(0);
            begin(1);
            assert_eq!(may(9), 5);
            drop(in_run(before));
            assert_eq!(may(9), 4);
            LEFT.store(6, Ordering::SeqCst);
            assert_eq!(may(9), 3);
            until(&|| COMING.load(Ordering::SeqCst) == 0);
            run.is_lost();
            assert_eq!(may(9), 4, "what a lost run was at counts no more");
            // (all three at once, whichever sees it first)
            ENDS[0].store(3, Ordering::SeqCst);
            have_ended(4);
            assert_eq!(may(9), 6);
            assert_eq!(
                AHEAD.load(Ordering::SeqCst),
                0,
                "nothing is taken off twice"
            );
        });
    }

    /// spec 010 FR116: however many ask at the same time, there are never more than there's room for, in a run and in all, and every place is free again in the end.
    #[test]
    fn who_asks_beside_others_gets_no_more_than_there_is_room_for() {
        alone(
            "who_asks_beside_others_gets_no_more_than_there_is_room_for",
            || {
                let most = [const { AtomicUsize::new(0) }; 2];
                let runs = [Run::new(|| None), Run::new(|| None)];
                crate::sync::scope(|s| {
                    for k in 0..8 {
                        let (runs, most) = (&runs, &most);
                        s.spawn(move || {
                            let before = in_run(Some(runs[k % 2].clone()));
                            for i in 0..20_000 {
                                let some = takes_ahead(1 + (i + k) % 4, [5, 7]);
                                let there = [&runs[k % 2].ahead, &AHEAD];
                                for (n, most) in there.iter().zip(most) {
                                    most.fetch_max(n.load(Ordering::Relaxed), Ordering::Relaxed);
                                }
                                drop(some);
                            }
                            drop(in_run(before));
                        });
                    }
                });
                let most = most.map(|n| n.load(Ordering::Relaxed));
                assert!(most[0] <= 5 && most[1] <= 7 && most[0] > 0, "{most:?}");
                let left = runs.iter().map(|run| run.ahead.load(Ordering::Relaxed));
                assert_eq!(left.sum::<usize>(), 0);
                assert_eq!([&AHEAD, &COMING].map(|n| n.load(Ordering::Relaxed)), [0; 2]);
            },
        );
    }

    /// spec 010 FR116: what's done ahead is help, whatever its rank: a thread that's free takes what needs one first, and whoever fetches it does it himself.
    #[test]
    fn what_is_done_ahead_comes_after_what_needs_a_thread() {
        alone("what_is_done_ahead_comes_after_what_needs_a_thread", || {
            crate::concurrency::set_budget(2);
            static ORDER: Mutex<Vec<u32>> = Mutex::new(Vec::new());
            let says = |n: u32| move || lock(&ORDER).push(n);
            let goes = Arc::new(AtomicBool::new(false));
            let (begun, held) = (Arc::new(AtomicBool::new(false)), goes.clone());
            let to = begun.clone();
            // (it has the one place that there is, until all is handed in)
            let first = later(Kind::default(), move || {
                to.store(true, Ordering::SeqCst);
                while !held.load(Ordering::SeqCst) {
                    std::thread::yield_now();
                }
            });
            while !begun.load(Ordering::SeqCst) {
                std::thread::yield_now();
            }
            let ahead = later(Kind::ranked(1000).ahead(), says(1));
            let fetched = later(Kind::ranked(1).ahead(), says(2));
            let needed = later(Kind::default(), says(3));
            fetched.get();
            assert_eq!(*lock(&ORDER), [2]);
            goes.store(true, Ordering::SeqCst);
            // (without a rest: another one would have this thread's place then, and of two that are at it either may say so first)
            while ![&first, &needed, &ahead].iter().all(|l| l.is_over()) {
                std::thread::yield_now();
            }
            assert_eq!(*lock(&ORDER), [2, 3, 1]);
        });
    }

    /// spec 010 FR116: what's done without a place holds up nobody, however many there are of it and though it never ends: with one place besides the caller's, and three of these on it one
    /// after the other, whatever needs a thread gets it, and `each` has its help.
    #[test]
    fn what_has_no_place_holds_up_nobody() {
        alone("what_has_no_place_holds_up_nobody", || {
            crate::concurrency::set_budget(2);
            let (is_over, there) = (
                Arc::new(AtomicBool::new(false)),
                Arc::new(AtomicUsize::new(0)),
            );
            let endless = [0; 3].map(|_| {
                let (is_over, there) = (is_over.clone(), there.clone());
                later(Kind::default().ahead(), move || {
                    without_a_place(|| {
                        there.fetch_add(1, Ordering::SeqCst);
                        while !is_over.load(Ordering::SeqCst) {
                            std::thread::yield_now();
                        }
                    });
                })
            });
            let from = Instant::now();
            let waits = |is_so: &dyn Fn() -> bool| {
                while !is_so() {
                    assert!(from.elapsed() < Duration::from_secs(60), "it never comes");
                    std::thread::yield_now();
                }
            };
            waits(&|| there.load(Ordering::SeqCst) == 3);
            // (they have none. One who comes for nothing may have it for a moment)
            waits(&|| places().count == 0);
            let needs = [0; 8].map(|_| later(Kind::default(), || ()));
            waits(&|| needs.iter().all(Later::is_over));
            let who = || std::thread::current().id();
            let both_there = std::sync::Barrier::new(2);
            let at_it = each(2, |_| {
                both_there.wait();
                who()
            });
            assert!(at_it.contains(&who()) && at_it[0] != at_it[1]);
            assert!(endless.iter().all(|one| !one.is_over()));
            is_over.store(true, Ordering::SeqCst);
            endless.into_iter().for_each(Later::get);
        });
    }

    /// `f`, begun as something of a new part of the caller's run.
    fn in_a_part<T: Send + 'static>(
        f: impl FnOnce() -> T + Send + 'static,
    ) -> (Arc<Run>, Later<T>) {
        let part = Run::part();
        let before = in_run(Some(part.clone()));
        let its = later(Kind::default(), f);
        drop(in_run(before));
        (part, its)
    }

    /// Until `is_so`, resting.
    fn until(is_so: impl Fn() -> bool) {
        let from = Instant::now();
        rests(|| {
            while !is_so() {
                assert!(from.elapsed() < Duration::from_secs(60), "it never comes");
                std::thread::yield_now();
            }
        });
    }

    /// spec 010 FR118: each of several tries that never end holds up the rest until it's given up, and not after that; nor does what it hands in then, which never ends either. (There's one
    /// place for all of them, as this thread keeps its own.)
    #[test]
    fn a_part_that_is_given_up_holds_up_nobody() {
        alone("a_part_that_is_given_up_holds_up_nobody", || {
            crate::concurrency::set_budget(2);
            let until = |is_so: &dyn Fn() -> bool| {
                let from = Instant::now();
                while !is_so() {
                    assert!(from.elapsed() < Duration::from_secs(20), "it never comes");
                    std::thread::yield_now();
                }
            };
            fn spins(until: &AtomicBool) {
                while !until.load(Ordering::SeqCst) {
                    std::thread::yield_now();
                }
            }
            let is_over = Arc::new(AtomicBool::new(false));
            let mut endless = Vec::new();
            for _ in 0..3 {
                let there: Arc<[AtomicBool; 3]> = Arc::default();
                let (its, over) = (there.clone(), is_over.clone());
                let (part, its) = in_a_part(move || {
                    let [begun, is_given_up, _] = &*its;
                    begun.store(true, Ordering::SeqCst);
                    spins(is_given_up);
                    let (its, until) = (its.clone(), over.clone());
                    let more = later(Kind::default(), move || {
                        its[2].store(true, Ordering::SeqCst);
                        spins(&until);
                    });
                    spins(&over);
                    more.get();
                });
                let [begun, is_given_up, more_begun] = &*there;
                until(&|| begun.load(Ordering::SeqCst));
                let behind = later(Kind::default(), || ());
                std::thread::sleep(Duration::from_millis(20));
                assert!(!behind.is_over(), "the one place is taken");
                part.is_given_up();
                until(&|| behind.is_over());
                is_given_up.store(true, Ordering::SeqCst);
                until(&|| more_begun.load(Ordering::SeqCst));
                let behind = later(Kind::default(), || ());
                until(&|| behind.is_over() && places().count == 0);
                endless.push(its);
            }
            is_over.store(true, Ordering::SeqCst);
            endless.into_iter().for_each(Later::get);
            until(&|| AT_WORK.load(Ordering::SeqCst) == 0);
        });
    }

    /// spec 010 FR118: a thread that lets go of what it kept of its last work has no place meanwhile: that may run a program's code, and never end. It counts as one that comes, as it will look into
    /// the queue after that.
    #[test]
    fn who_lets_go_holds_up_nobody() {
        alone("who_lets_go_holds_up_nobody", || {
            static LETS_GO: AtomicUsize = AtomicUsize::new(0);
            static MAY_END: AtomicBool = AtomicBool::new(false);
            thread_local! { static KEEPS: Cell<bool> = const { Cell::new(false) }; }
            crate::concurrency::set_budget(2);
            as_one_leaves(|| {
                if KEEPS.replace(false) {
                    LETS_GO.fetch_add(1, Ordering::SeqCst);
                    while !MAY_END.load(Ordering::SeqCst) {
                        std::thread::yield_now();
                    }
                }
            });
            let until = |is_so: &dyn Fn() -> bool| {
                let from = Instant::now();
                while !is_so() {
                    assert!(from.elapsed() < Duration::from_secs(20), "it never comes");
                    std::thread::yield_now();
                }
            };
            for n in 1..=3 {
                later(Kind::default(), || KEEPS.set(true)).get();
                until(&|| LETS_GO.load(Ordering::SeqCst) == n);
                // (one who has come for nothing may have a place for a moment, and is at work then. Whoever lets go doesn't end)
                until(&|| places().count == 0);
                until(&|| AT_WORK.load(Ordering::SeqCst) == n as isize);
                let behind = later(Kind::default(), || ());
                until(&|| behind.is_over());
                until(&|| places().count == 0);
            }
            MAY_END.store(true, Ordering::SeqCst);
            // (each takes itself off the one count and then off the other)
            until(&|| AT_WORK.load(Ordering::SeqCst) == 0 && places().count == 0);
        });
    }

    /// spec 010 FR116, FR118: a thread that's told to let go in its sleep is at work for that, and one that's lost there isn't any more: where the system gives no other, nobody waits for that one.
    #[test]
    fn who_is_told_in_its_sleep_is_at_work() {
        alone("who_is_told_in_its_sleep_is_at_work", || {
            static LETS_GO: AtomicUsize = AtomicUsize::new(0);
            static MAY_END: AtomicBool = AtomicBool::new(false);
            thread_local! { static IS_IT: Cell<bool> = const { Cell::new(false) }; }
            crate::concurrency::set_budget(2);
            as_one_lets_go(|| {
                if IS_IT.get() && LETS_GO.fetch_add(1, Ordering::SeqCst) > 0 {
                    until(|| MAY_END.load(Ordering::SeqCst));
                    is_lost();
                    loop {
                        std::thread::park();
                    }
                }
            });
            let one = later(Kind::default(), || {
                IS_IT.set(true);
                this_one().expect("one of the desks'")
            });
            let one = rests(|| one.get());
            let sleeps = || {
                lock(&SLEEPERS)
                    .iter()
                    .any(|s| Arc::ptr_eq(s, &one.0) && is_asleep(s))
            };
            until(|| sleeps() && AT_WORK.load(Ordering::SeqCst) == 0);
            one.lets_go();
            until(|| LETS_GO.load(Ordering::SeqCst) == 2);
            assert_eq!((AT_WORK.load(Ordering::SeqCst), sleeps()), (1, false));
            MAY_END.store(true, Ordering::SeqCst);
            until(|| AT_WORK.load(Ordering::SeqCst) == 0);
            assert!(!sleeps());
            assert_eq!(later(Kind::default(), || 7).get(), 7);
        });
    }

    /// spec 010 FR118: whoever is in a part and binds its run once more stays in it; and one that waits for all of a run does what's left of its parts.
    #[test]
    fn a_part_is_of_its_run() {
        fn is_so() {
            crate::concurrency::set_budget(1);
            let run = Run::new(|| None);
            let before = in_run(Some(run.clone()));
            let part = Run::part();
            assert!(Arc::ptr_eq(part.whole(), &run) && Arc::ptr_eq(run.whole(), &run));
            let was = in_run(Some(part.clone()));
            for again in [Some(run.clone()), Some(part.clone())] {
                let there = in_run(again);
                assert!(Arc::ptr_eq(&here(), &part));
                drop(in_run(there));
            }
            assert!(
                Arc::ptr_eq(Run::part().whole(), &run),
                "and none is a part of a part"
            );
            // (this thread has the one place: nobody comes for it)
            let who = || std::thread::current().id();
            let its = later(Kind::default(), who);
            drop(in_run(was));
            assert!(Arc::ptr_eq(&here(), &run));
            does_what_lies_there();
            assert!(its.is_over() && Arc::ptr_eq(&here(), &run));
            assert_eq!(its.get(), who());
            drop(in_run(before));
        }
        // (with room for a piece on its stack)
        alone("a_part_is_of_its_run", || {
            let on = crate::thread::Builder::new().stack_size(16 << 20);
            on.spawn(is_so).unwrap().join().unwrap();
        });
    }

    /// spec 010 FR118, spec 044 FR10: a part is over with its run, whichever of the two is there first: who waits for it from outside is told, and nothing of it is begun after that. (Many, so
    /// that one who comes for the place that's free then would find something of the last ones, if it came back before all are over.)
    #[test]
    fn a_part_ends_with_its_run() {
        alone("a_part_ends_with_its_run", || {
            crate::concurrency::set_budget(2);
            let run = Run::new(|| None);
            let before = in_run(Some(run.clone()));
            let (goes, is_there) = (
                Arc::new(AtomicBool::new(true)),
                Arc::new(AtomicBool::new(false)),
            );
            let (its_goes, its_there) = (goes.clone(), is_there.clone());
            let (_, first) = in_a_part(move || {
                its_there.store(true, Ordering::SeqCst);
                while its_goes.load(Ordering::SeqCst) {
                    std::thread::yield_now();
                }
            });
            // (without a rest: another one would come for this thread's place, and might begin the second. The first has the only one besides that)
            let from = Instant::now();
            while !is_there.load(Ordering::SeqCst) {
                assert!(from.elapsed() < Duration::from_secs(20), "it never begins");
                std::thread::yield_now();
            }
            let mut others: Vec<_> = (0..100).map(|_| in_a_part(|| ())).collect();
            run.is_lost();
            others.push(in_a_part(|| ()));
            drop(in_run(before));
            let begun = others.into_iter().filter_map(|(_, its)| its.try_get());
            assert_eq!(begun.count(), 0);
            goes.store(false, Ordering::SeqCst);
            until(|| first.is_over());
        });
    }

    /// spec 010 FR116: what's left of something that needs a thread needs one still, steps among it: here one leaves them for something more urgent.
    #[test]
    fn what_is_left_of_that_needs_a_thread_still() {
        alone("what_is_left_of_that_needs_a_thread_still", || {
            crate::concurrency::set_budget(2);
            /// Until `n` of what this test waits for were said.
            fn until(n: usize) {
                while SAID.load(Ordering::SeqCst) < n {
                    std::thread::yield_now();
                }
            }
            static SAID: AtomicUsize = AtomicUsize::new(0);
            let says = || SAID.fetch_add(1, Ordering::SeqCst);
            // (from a piece, with less stack than the steps need: what's lent by somebody who's at none comes before all that has a rank)
            let deep = later(Kind::deep(4 << 20), move || {
                let first = move |i| {
                    if i == 0 {
                        says();
                        until(2);
                    }
                };
                steps(Kind::deep(1 << 30), 3, |_| [], || (), |(), i| first(i));
            });
            until(1);
            let urgent = later(Kind::ranked(1), move || {
                says();
                until(4);
            });
            says();
            until(3);
            let first = in_queue(|all| all.first(|p| p.is_the_list));
            says();
            urgent.get();
            deep.get();
            let (level, _) = first.expect("whoever left the steps put them there").0;
            assert_eq!(level.0.0, Level::of(true, 0).0);
        });
    }

    /// spec 010 FR116: helpers go to what's more urgent between two items, and what they had left is done by somebody else. (Beside other tests something more urgent than this may come all
    /// the time.)
    #[test]
    fn helpers_leave_for_what_is_more_urgent() {
        alone("helpers_leave_for_what_is_more_urgent", || {
            if most() < 2 {
                return;
            }
            let begun = Arc::new(AtomicBool::new(false));
            let to = begun.clone();
            // (one that keeps all threads busy, of rank 1)
            let long = later(Kind::ranked(1), move || {
                let n = 400 * (most().unsigned_abs() + 1);
                let all = each(n, |i| {
                    to.store(true, Ordering::SeqCst);
                    std::thread::sleep(Duration::from_millis(5));
                    i
                });
                all == (0..n).collect::<Vec<_>>()
            });
            while !begun.load(Ordering::SeqCst) {
                std::thread::sleep(Duration::from_millis(1));
            }
            std::thread::sleep(Duration::from_millis(100));
            let done = Arc::new(AtomicUsize::new(0));
            for _ in 0..10 {
                let done = done.clone();
                drop(later(Kind::ranked(2), move || {
                    done.fetch_add(1, Ordering::SeqCst)
                }));
            }
            while done.load(Ordering::SeqCst) < 10 {
                assert!(!long.is_over(), "the long one came before {done:?}");
                std::thread::sleep(Duration::from_millis(1));
            }
            assert!(long.get());
        });
    }

    /// A run for a test: how many of its things are counted, and which thread is in it.
    #[derive(Default)]
    struct Test {
        counted: AtomicIsize,
        /// (a run's threads bind something of their own; here the number of the run)
        number: u64,
    }

    thread_local! { static IS_IN: Cell<u64> = const { Cell::new(0) }; }

    impl Runs for (Arc<Test>, Weak<Run>) {
        fn within(&self, f: &mut dyn FnMut()) {
            let _is_in = crate::scoped::set(&IS_IN, self.0.number);
            let mut before = Some(in_run(self.1.upgrade()));
            let _back = AtTheEnd(|| _ = before.take().map(in_run));
            f();
        }
        fn is_begun(&self) -> bool {
            self.0.counted.fetch_add(1, Ordering::SeqCst);
            true
        }
        fn is_done(&self) {
            self.0.counted.fetch_sub(1, Ordering::SeqCst);
        }
        fn is_refused(&self) {}
    }

    /// `f` on a thread in a run of its own, given `threads`, if that's any.
    fn in_a_run<R: Send>(
        number: u64,
        threads: Option<usize>,
        f: impl FnOnce(&Arc<Test>, &Arc<Run>) -> R + Send,
    ) -> R {
        let test = Arc::new(Test {
            number,
            ..Test::default()
        });
        let run = Arc::new_cyclic(|me: &Weak<Run>| {
            let is = (test.clone(), me.clone());
            Arc::into_inner(Run::new(
                move || Some(Arc::new(is.clone()) as Arc<dyn Runs>),
            ))
            .unwrap()
        });
        if let Some(n) = threads {
            run.keep_to(n);
        }
        let on = |f: Box<dyn FnOnce() -> R + Send + '_>| {
            crate::sync::scope(|s| s.spawn(f).join()).unwrap_or_else(|e| resume_unwind(e))
        };
        on(Box::new(|| {
            IS_IN.set(number);
            in_run(Some(run.clone()));
            let r = f(&test, &run);
            in_run(None);
            r
        }))
    }

    /// spec 010 FR116: a piece is done in its own run and in no other, whoever does it and whoever waits: none is begun by a thread that's in the middle of another run
    /// (of the process's own work neither), also where only a waiter is free.
    #[test]
    fn a_piece_is_done_in_its_own_run() {
        for round in 0..60 {
            let (hands, gets) = std::sync::mpsc::channel();
            crate::sync::scope(|s| {
                s.spawn(move || {
                    in_a_run(100 + round, None, |_, run| {
                        let run = run.clone();
                        let all = later(Kind::default(), move || {
                            assert_eq!(IS_IN.get(), 100 + round);
                            let ins = each(200, |_| {
                                std::thread::yield_now();
                                (IS_IN.get(), std::thread::current().id())
                            });
                            assert!(ins.iter().all(|(r, _)| *r == 100 + round));
                            drop(run);
                            ins
                        });
                        hands.send(all).unwrap();
                    });
                });
                let gets = Mutex::new(gets);
                let waits = || {
                    let all: Later<Vec<_>> = gets.lock().unwrap().recv().unwrap();
                    let ins = all.get();
                    let me = std::thread::current().id();
                    assert!(ins.iter().all(|(_, on)| *on != me), "{round}");
                };
                match round % 2 {
                    0 => waits(),
                    _ => in_a_run(500 + round, None, |_, _| waits()),
                }
            });
        }
    }

    /// spec 010 FR116: a run with `n` threads never has more at its work, whatever it hands in, but for its own one that goes on after a wait. All of it comes to its end, with
    /// one thread, too, and also what nobody fetches; it holds what it has until then, and all its places are free again. (Red once on a slow machine, `3: (0, 4)`, as long as that one
    /// was counted with the others.)
    #[test]
    fn a_run_keeps_to_its_threads() {
        for (round, n) in [1, 2, 4, 1, 3].into_iter().enumerate() {
            let at = Arc::new((AtomicIsize::new(0), AtomicIsize::new(0)));
            let done = Arc::new(AtomicUsize::new(0));
            let works = {
                let (at, done) = (at.clone(), done.clone());
                move |goes_on: bool| {
                    let one = isize::from(!goes_on);
                    let now = at.0.fetch_add(one, Ordering::SeqCst) + one;
                    at.1.fetch_max(now, Ordering::SeqCst);
                    std::thread::sleep(Duration::from_micros(200));
                    at.0.fetch_sub(one, Ordering::SeqCst);
                    done.fetch_add(1, Ordering::SeqCst);
                }
            };
            let (test, run) = in_a_run(700 + round as u64, Some(n), |test, run| {
                let (me, has_begun) = (std::thread::current().id(), AtomicBool::new(false));
                // (whoever handed it in gets to it once, and then again only out of his wait for the others)
                let goes_on =
                    || std::thread::current().id() == me && has_begun.swap(true, Ordering::SeqCst);
                each_with(40, goes_on, |goes_on, i| {
                    works(*goes_on);
                    let works = works.clone();
                    if i % 2 == 0 {
                        drop(later(Kind::default(), move || works(false)));
                    }
                });
                (test.clone(), run.clone())
            });
            let from = Instant::now();
            while most() > 0
                && (test.counted.load(Ordering::SeqCst) > 0
                    || done.load(Ordering::SeqCst) < 60
                    || run.room.load(Ordering::SeqCst) != n as isize)
            {
                assert!(
                    from.elapsed() < Duration::from_secs(30),
                    "{n}: {done:?}, {counted:?}, {room:?}",
                    counted = test.counted,
                    room = run.room
                );
                std::thread::sleep(Duration::from_millis(1));
            }
            assert!(at.1.load(Ordering::SeqCst) <= n as isize, "{n}: {at:?}");
        }
    }

    /// spec 010 FR116: who goes on after a wait asks for no place in his run, though another one has his by now. So there's one more at its work, whom nobody comes to help before as
    /// many are through.
    #[test]
    fn who_goes_on_after_a_wait_waits_for_no_place() {
        let says = |to: &Arc<AtomicBool>| {
            let to = to.clone();
            move || to.store(true, Ordering::SeqCst)
        };
        let until = |is_so: &AtomicBool| {
            let from = Instant::now();
            while !is_so.load(Ordering::SeqCst) {
                assert!(from.elapsed() < Duration::from_secs(20), "it never comes");
                std::thread::yield_now();
            }
        };
        let [is_begun, may_end, next_has_begun] = [(); 3].map(|()| Arc::<AtomicBool>::default());
        let run = in_a_run(1400, Some(1), |_, run| {
            let (begins, ends) = (says(&is_begun), may_end.clone());
            let first = later(Kind::default(), move || {
                begins();
                until(&ends);
            });
            rests(|| until(&is_begun));
            assert_eq!(run.room.load(Ordering::SeqCst), -1);
            drop(later(Kind::default(), says(&next_has_begun)));
            may_end.store(true, Ordering::SeqCst);
            let from = Instant::now();
            while run.room.load(Ordering::SeqCst) < 0 {
                assert!(from.elapsed() < Duration::from_secs(20), "it never ends");
                std::thread::yield_now();
            }
            assert!(first.is_over() && !next_has_begun.load(Ordering::SeqCst));
            // (the one place that there is is this thread's)
            std::thread::sleep(Duration::from_millis(1));
            assert!(!next_has_begun.load(Ordering::SeqCst));
            rests(|| until(&next_has_begun));
            run.clone()
        });
        let from = Instant::now();
        while run.room.load(Ordering::SeqCst) != 1 {
            assert!(from.elapsed() < Duration::from_secs(20), "{:?}", run.room);
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    /// spec 010 FR116: once a run is lost nobody begins anything of it, and whoever waits for some of it in another run is told: for what nobody had begun, and for
    /// what was promised, also after that. What nobody needs any more isn't done.
    #[test]
    fn what_a_lost_run_leaves_is_told() {
        for round in 0..100 {
            let begun = Arc::new(AtomicUsize::new(0));
            let (late, promise, says) = in_a_run(900 + round, None, |_, run| {
                let begins = begun.clone();
                // (it can't begin before the other is over, which is never)
                let (says, promise) = promised::<u32>();
                let late = after(&[&promise], Kind::default(), move || {
                    begins.fetch_add(1, Ordering::SeqCst);
                });
                run.is_lost();
                let (_, too_late) = promised::<u32>();
                assert_eq!(too_late.try_get(), None);
                (late, promise, says)
            });
            assert_eq!(promise.try_get(), None);
            assert_eq!(late.try_get(), None);
            assert_eq!(begun.load(Ordering::SeqCst), 0, "{round}");
            says.is(1);
        }
        for _ in 0..200 {
            let did = Arc::new(AtomicUsize::new(0));
            let to = did.clone();
            let one = later(Kind::default(), move || to.fetch_add(1, Ordering::SeqCst));
            one.gives_up();
            let then = did.load(Ordering::SeqCst);
            std::thread::yield_now();
            assert_eq!(did.load(Ordering::SeqCst), then);
        }
        let bad = later(Kind::default(), || panic!("nobody hears of it"));
        std::thread::sleep(Duration::from_millis(2));
        bad.gives_up();
    }

    /// spec 010 FR116: a thread with little stack hands in pieces that need much, also where the process has one thread, and in the middle of a piece of such a one.
    #[test]
    fn deep_pieces_are_done_whoever_hands_them_in() {
        let small = crate::thread::Builder::new().stack_size(1 << 20);
        let run = || {
            let got = each_of(
                Kind::deep(256 << 20),
                5,
                || (),
                |(), i| each_of(Kind::deep(64 << 20), 3, || (), |(), k| i * k).len(),
            );
            assert_eq!(got, [3; 5]);
            assert_eq!(later(Kind::deep(1 << 30), || 5).get(), 5);
        };
        small.spawn(run).unwrap().join().unwrap();
    }

    /// spec 010 FR116: something urgent that can't begin yet keeps nobody from the rest: whoever is at something less urgent stays there, though that's the most urgent of all.
    #[test]
    fn what_cannot_begin_disturbs_nobody() {
        alone("what_cannot_begin_disturbs_nobody", || {
            if most() < 3 {
                return;
            }
            in_a_run(1100, Some(1), |_, _| {
                // (this run's one thread is here, so nobody may begin it)
                let stuck = later(Kind::ranked(1000), || 3);
                assert_eq!(HIGHEST.0.load(Ordering::SeqCst), 0);
                crate::sync::scope(|s| {
                    s.spawn(|| later(Kind::ranked(1), || each(300_000, |i| i).len()).get());
                });
                assert!(!stuck.is_over());
                assert_eq!(stuck.get(), 3);
            });
        });
    }

    /// spec 010 FR116: a run that's over holds no place, whatever its threads still do in it: as many others work as if they weren't there. (Where a run is left for a process of
    /// its own, it's the same for those that are in it then, and it goes on: `gives_its_places`.)
    #[test]
    fn a_run_that_is_over_holds_no_place() {
        alone("a_run_that_is_over_holds_no_place", || {
            if most() < 3 {
                return;
            }
            for is_lost in [true, false] {
                for round in 0..30 {
                    let (stays, inside) = (AtomicBool::new(true), AtomicIsize::new(0));
                    in_a_run(1300 + round, None, |_, run| {
                        crate::sync::scope(|s| {
                            s.spawn(|| {
                                // (however this ends, those inside come out)
                                let _comes_out = AtTheEnd(|| stays.store(false, Ordering::SeqCst));
                                // (both are inside, and sleep: nobody else can come in, as nothing is left there)
                                let from = Instant::now();
                                while inside.load(Ordering::SeqCst) < 2 {
                                    assert!(from.elapsed() < Duration::from_secs(20));
                                    std::thread::sleep(Duration::from_micros(50));
                                }
                                match is_lost {
                                    true => run.is_lost(),
                                    false => run.gives_its_places(),
                                }
                                // as many as there are places wait for each other
                                let all = most() + 1;
                                let there = AtomicIsize::new(0);
                                let from = Instant::now();
                                each(all as usize, |_| {
                                    there.fetch_add(1, Ordering::SeqCst);
                                    while there.load(Ordering::SeqCst) < all {
                                        let took = from.elapsed();
                                        assert!(
                                            took < Duration::from_secs(20),
                                            "{there:?} of {all}"
                                        );
                                        std::thread::sleep(Duration::from_micros(50));
                                    }
                                });
                            });
                            let sleeps = |_| {
                                inside.fetch_add(1, Ordering::SeqCst);
                                while stays.load(Ordering::SeqCst) {
                                    std::thread::sleep(Duration::from_micros(50));
                                }
                            };
                            let ended = catch_unwind(AssertUnwindSafe(|| each(2, sleeps)));
                            // (where all had been begun, a lost run's come to their end as well; one that only gives its places away does all of its work)
                            assert!(is_lost || ended.is_ok());
                        });
                    });
                }
            }
        });
    }

    /// spec 010 FR116: the same for a thread that has handed in nothing so far, and only works beside others or rests there.
    #[test]
    fn a_run_that_is_over_holds_no_place_of_one_who_handed_in_nothing() {
        for rests_there in [true, false] {
            let run = Run::new(|| None);
            let its = run.clone();
            let (tell, told) = std::sync::mpsc::channel();
            let (go, goes) = std::sync::mpsc::channel::<()>();
            let on = crate::thread::spawn(move || {
                let before = in_run(Some(its));
                let stays = || {
                    tell.send(desk_here().map(|d| d as *const Desk as usize))
                        .unwrap();
                    goes.recv().unwrap();
                };
                match rests_there {
                    true => rests(stays),
                    false => occupies(stays),
                }
                in_run(before);
            });
            let desk = told.recv().unwrap().expect("a desk");
            let desk = DESKS
                .iter()
                .find(|d| std::ptr::from_ref(*d).addr() == desk)
                .unwrap();
            let place = || Place::of(desk.place.load(Ordering::SeqCst));
            assert_eq!(
                (place().count, place().is_gone),
                (if rests_there { -1 } else { 1 }, false)
            );
            run.is_lost();
            assert_eq!((place().count, place().is_gone), (0, true));
            go.send(()).unwrap();
            on.join().unwrap();
        }
    }

    /// spec 010 FR116: whoever gives a place back looks for another one, also where that's by going from one run to another: into one that's over, where he has none, or out of one
    /// while he rests, whose place another one may have again.
    #[test]
    fn a_place_that_goes_with_a_run_is_given_to_another() {
        fn one(rests_there: bool) {
            // (one that's still up from the last time may have found a place right before that's given back)
            while AT_WORK.load(Ordering::SeqCst) > 0 {
                std::thread::sleep(Duration::from_millis(1));
            }
            crate::concurrency::set_budget(if rests_there { 1 } else { 2 });
            let run = Run::new(|| None);
            let its = run.clone();
            let (tell, told) = std::sync::mpsc::channel();
            let (go, goes) = std::sync::mpsc::channel::<()>();
            let on = crate::thread::spawn(move || {
                let is_told = || {
                    tell.send(()).unwrap();
                    goes.recv().unwrap();
                };
                let before = in_run(Some(its));
                match rests_there {
                    true => rests(|| {
                        is_told();
                        let there = in_run(None);
                        is_told();
                        in_run(there);
                    }),
                    false => occupies(|| {
                        // (as a session's thread does while it reads what's the process's)
                        let there = in_run(None);
                        is_told();
                        in_run(there);
                        // (it works on, however long)
                        is_told();
                    }),
                }
                in_run(before);
            });
            told.recv().unwrap();
            run.is_lost();
            // (all places are taken)
            let x = later(Kind::default(), || ());
            std::thread::sleep(Duration::from_millis(100));
            assert!(!x.is_over());
            go.send(()).unwrap();
            told.recv().unwrap();
            let from = Instant::now();
            while !x.is_over() {
                let count = places().count;
                assert!(
                    from.elapsed() < Duration::from_secs(5),
                    "nobody came: {count} at work"
                );
                std::thread::sleep(Duration::from_millis(1));
            }
            go.send(()).unwrap();
            on.join().unwrap();
        }
        alone("a_place_that_goes_with_a_run_is_given_to_another", || {
            let ways = [false, true].map(|w| catch_unwind(|| one(w)).is_ok());
            assert_eq!(
                ways,
                [true, true],
                "into one that's over, out of one while he rests"
            );
        });
    }

    /// spec 010 FR116, spec 044 FR47: what a thread hands in as it's about to be gone, and its thread-locals go one after the other, is done as well, by another one: of no run, as which one it was
    /// in is gone by then. (Red first: "cannot access a Thread Local Storage value during or after destruction", which ends the process.)
    #[test]
    fn what_a_thread_hands_in_as_it_ends_is_done() {
        static DONE: Mutex<Vec<std::thread::ThreadId>> = Mutex::new(Vec::new());
        struct HandsIn;
        impl Drop for HandsIn {
            fn drop(&mut self) {
                drop(later(Kind::ranked(u64::MAX).apart(), || {
                    lock(&DONE).push(std::thread::current().id())
                }));
            }
        }
        thread_local! { static ITS: RefCell<Option<HandsIn>> = const { RefCell::new(None) }; }
        let mut its = Vec::new();
        // (one that's gone before what the desks keep of the thread, and one that goes after that)
        for is_first in [true, false] {
            let on = crate::thread::spawn(move || {
                if is_first {
                    ITS.set(Some(HandsIn));
                }
                let run = Run::new(|| None);
                drop(in_run(Some(run)));
                assert_eq!(each(3, |i| i), [0, 1, 2]);
                if !is_first {
                    ITS.set(Some(HandsIn));
                }
                std::thread::current().id()
            });
            its.push(on.join().unwrap());
        }
        rests(|| {
            let since = Instant::now();
            while lock(&DONE).len() < 2 {
                assert!(since.elapsed() < Duration::from_secs(20), "nobody did it");
                std::thread::sleep(Duration::from_millis(1));
            }
        });
        assert!(lock(&DONE).iter().all(|by| !its.contains(by)));
    }

    /// spec 010 FR116: a thread lets go of what it keeps of a run before it takes a piece of another one. From then on whoever made that waits for it, and he may hold what's needed for that:
    /// here a lock.
    #[test]
    fn what_a_thread_keeps_goes_before_anybody_waits_for_it() {
        thread_local! { static KEEPS: Cell<usize> = const { Cell::new(0) }; }
        static HELD: Mutex<()> = Mutex::new(());
        /// Lets go of what's another one's than `of`.
        fn leaves(of: usize) {
            if ![0, of].contains(&KEEPS.get()) {
                drop(lock(&HELD));
                KEEPS.set(0);
            }
        }
        struct Its(usize);
        impl Runs for Its {
            fn within(&self, f: &mut dyn FnMut()) {
                leaves(self.0);
                f();
                KEEPS.set(self.0);
            }
            fn is_begun(&self) -> bool {
                true
            }
            fn is_done(&self) {}
            fn is_refused(&self) {}
        }
        alone(
            "what_a_thread_keeps_goes_before_anybody_waits_for_it",
            || {
                crate::concurrency::set_budget(8);
                as_one_leaves(|| leaves(0));
                let run = |of: usize| Run::new(move || Some(Arc::new(Its(of)) as Arc<dyn Runs>));
                let item = |i: usize| (0..200).fold(i, |x, i| std::hint::black_box(x ^ i));
                for (rounds, is_slow) in [(300, true), (3000, false)] {
                    IS_SLOW.store(is_slow, Ordering::SeqCst);
                    let (tell, told) = std::sync::mpsc::channel();
                    for of in [1, 2] {
                        let tell = tell.clone();
                        crate::thread::spawn(move || {
                            let _ = in_run(Some(run(of)));
                            for _ in 0..rounds {
                                let _held = (of == 1).then(|| lock(&HELD));
                                each(64, item);
                            }
                            tell.send(of).unwrap();
                        });
                    }
                    for _ in 0..2 {
                        let over = told.recv_timeout(Duration::from_secs(60));
                        assert!(over.is_ok(), "they wait for each other");
                    }
                }
            },
        );
    }

    /// spec 010 FR116: the same for runs that were given a number of threads, whose places come back at any time, just as somebody looks there. (By the assertion in `sits`.)
    #[test]
    fn a_place_that_comes_back_is_no_way_round_that() {
        alone("a_place_that_comes_back_is_no_way_round_that", || {
            crate::concurrency::set_budget(16);
            std::panic::set_hook(Box::new(|p| {
                eprintln!("{p}");
                std::process::exit(1);
            }));
            crate::sync::scope(|s| {
                for _ in 0..6 {
                    s.spawn(|| {
                        let run = Run::new(|| None);
                        run.keep_to(3);
                        let _ = in_run(Some(run));
                        for _ in 0..4000 {
                            each(8, |i| {
                                (0..50).fold(i, |x, i| std::hint::black_box(x ^ i));
                            });
                        }
                    });
                }
            });
        });
    }

    /// Whether each thread of the desks waits, between taking a piece and laying it onto its desk, until its maker sleeps.
    static IS_SLOW: AtomicBool = AtomicBool::new(false);

    pub(super) fn has_cut(piece: &Piece) {
        let sleeps = || !lock(&piece.job.ends).waiting.is_empty();
        while IS_SLOW.load(Ordering::SeqCst) && !piece.job.is_over() && !sleeps() {
            std::thread::yield_now();
        }
    }

    /// spec 010 FR116: as many items as there are places are begun by as many threads, each time: nobody stays asleep while something is left. (Each waits until all have begun.)
    #[test]
    fn nobody_sleeps_while_something_is_left() {
        alone("nobody_sleeps_while_something_is_left", || {
            let all = most() + 1;
            for round in 0..300 {
                let (begun, from) = (AtomicIsize::new(0), Instant::now());
                each(all as usize, |_| {
                    begun.fetch_add(1, Ordering::SeqCst);
                    while begun.load(Ordering::SeqCst) < all {
                        assert!(
                            from.elapsed() < Duration::from_secs(60),
                            "round {round}: {begun:?} of {all}"
                        );
                        std::thread::yield_now();
                    }
                });
            }
        });
    }

    /// spec 010 FR116: a thread that sleeps ends for a process that the system refuses: as many as it takes, and none otherwise; it's gone for the system by then, and what's
    /// handed in after that is done by others.
    #[test]
    fn who_sleeps_ends_for_another() {
        alone("who_sleeps_ends_for_another", || {
            crate::concurrency::set_budget(6);
            let threads = || match cfg!(target_os = "linux") {
                true => std::fs::read_dir("/proc/self/task").map_or(0, Iterator::count),
                false => 0,
            };
            let all_sleep = || {
                let is_so = || {
                    let all = lock(&SLEEPERS);
                    all.iter()
                        .filter(|s| s.is_asleep.load(Ordering::SeqCst))
                        .count()
                        == 5
                };
                let from = Instant::now();
                while !is_so() {
                    assert!(from.elapsed() < Duration::from_secs(20), "they sleep");
                    std::thread::sleep(Duration::from_micros(50));
                }
            };
            let all_work = || {
                let begun = AtomicIsize::new(0);
                each(6, |_| {
                    begun.fetch_add(1, Ordering::SeqCst);
                    while begun.load(Ordering::SeqCst) < 6 {
                        std::thread::yield_now();
                    }
                });
            };
            for round in 0..200 {
                all_work();
                all_sleep();
                let before = threads();
                // a system that refuses it `round % 5` times, and one that counts right after each
                let mut asked = 0;
                let given = crate::thread::with_room(|| {
                    assert!(before == 0 || threads() == before - asked, "round {round}");
                    asked += 1;
                    match asked > round % 5 {
                        true => Ok(7),
                        false => Err(std::io::ErrorKind::WouldBlock.into()),
                    }
                });
                assert_eq!((given.unwrap(), asked), (7, round % 5 + 1));
            }
            // one that refuses it for good, and one for something else
            all_work();
            all_sleep();
            let refused: std::io::Result<()> =
                crate::thread::with_room(|| Err(std::io::ErrorKind::OutOfMemory.into()));
            assert_eq!(refused.unwrap_err().kind(), std::io::ErrorKind::OutOfMemory);
            assert_eq!(lock(&SLEEPERS).len(), 0);
            all_work();
            all_sleep();
            let other: std::io::Result<()> =
                crate::thread::with_room(|| Err(std::io::ErrorKind::NotFound.into()));
            assert_eq!(other.unwrap_err().kind(), std::io::ErrorKind::NotFound);
            assert_eq!(lock(&SLEEPERS).len(), 5);
        });
    }

    /// spec 010 FR116: a thread that sleeps does what a thread was to do that the system refuses, with the stack that was asked for that one and as new, and ends after it; the desks go on
    /// with others. One with less stack doesn't. And whoever holds a lock has none end for him.
    #[test]
    fn who_sleeps_does_what_a_refused_thread_was_to_do() {
        alone("who_sleeps_does_what_a_refused_thread_was_to_do", || {
            crate::concurrency::set_budget(4);
            let asleep = || lock(&SLEEPERS).iter().filter(|s| is_asleep(s)).count();
            let sleep = |n: usize| {
                let from = Instant::now();
                while asleep() != n {
                    assert!(from.elapsed() < Duration::from_secs(20), "they sleep");
                    std::thread::sleep(Duration::from_micros(50));
                }
            };
            let all_work = || {
                let begun = AtomicIsize::new(0);
                each(4, |_| {
                    begun.fetch_add(1, Ordering::SeqCst);
                    while begun.load(Ordering::SeqCst) < 4 {
                        std::thread::yield_now();
                    }
                });
            };
            const STACK: usize = 64 << 20;
            for _ in 0..200 {
                all_work();
                sleep(3);
                assert!(goes_over(1 << 40, || panic!("nobody has that much")).is_none());
                assert_eq!(stack_of_one(), Some(WHOLE));
                let (tell, told) = std::sync::mpsc::channel();
                let its = goes_over(STACK, move || {
                    let was = (this_one().is_some(), WORKS.get(), COUNTED.get());
                    let left = crate::stack::left();
                    // (as whoever starts one of Lean's does)
                    let _signals = crate::stack::started_with(STACK);
                    let left = [left, crate::stack::left()];
                    rests(|| std::thread::sleep(Duration::from_micros(10)));
                    let got: usize = each(8, |i| i).iter().sum();
                    tell.send((was, left, got)).unwrap();
                });
                its.expect("one sleeps").join().unwrap();
                let (was, left, got) = told.recv().unwrap();
                assert_eq!((was, got), ((false, true, 0), 28));
                let is_so = |left: &usize| left.abs_diff(STACK) < 1 << 20;
                assert!(left.iter().all(is_so), "{left:?} of {STACK}");
            }
            all_work();
            sleep(3);
            let held = Mutex::new(());
            {
                let _held = lock(&held);
                assert!(!one_ends());
            }
            let _in_a_piece = crate::sync::holding();
            assert!(one_ends());
            assert_eq!(asleep(), 2);
            assert_eq!(places().count, 0);
        });
    }

    /// Whoever is on the list of those that sleep and hasn't looked once more yet waits here, once [`HOLDS`] says so, and says that he does.
    pub(super) fn before_the_last_look() {
        if HOLDS
            .compare_exchange(1, 2, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
        {
            while HOLDS.load(Ordering::SeqCst) == 2 {
                std::thread::yield_now();
            }
        }
    }

    /// 1: the next one is held. 2: one is. 0: nobody, or he goes on.
    static HOLDS: AtomicUsize = AtomicUsize::new(0);

    /// spec 010 FR116: whoever is about to sleep and still looks once more isn't ended for another one: while he's said to be on his way nobody is woken for what's put down, and it's left
    /// to that look.
    #[test]
    fn who_still_looks_once_more_does_not_end() {
        alone("who_still_looks_once_more_does_not_end", || {
            crate::concurrency::set_budget(4);
            static DONE: AtomicUsize = AtomicUsize::new(0);
            let until = |is_so: &dyn Fn() -> bool, what: &str| {
                let from = Instant::now();
                while !is_so() {
                    assert!(from.elapsed() < Duration::from_secs(20), "{what}");
                    std::thread::sleep(Duration::from_micros(50));
                }
            };
            let mut held = 0;
            for _ in 0..2000 {
                // (one comes for a piece that nobody needs any more by then, mostly)
                HOLDS.store(1, Ordering::SeqCst);
                later(Kind::default(), || ()).gives_up();
                until(
                    &|| HOLDS.load(Ordering::SeqCst) == 2,
                    "one is about to sleep",
                );
                if places().coming == 0 {
                    HOLDS.store(0, Ordering::SeqCst);
                    continue;
                }
                held += 1;
                drop(later(Kind::default(), || {
                    _ = DONE.fetch_add(1, Ordering::SeqCst)
                }));
                let ends = crate::thread::spawn(|| while one_ends() {});
                std::thread::sleep(Duration::from_millis(1));
                HOLDS.store(0, Ordering::SeqCst);
                until(&|| DONE.load(Ordering::SeqCst) == held, "it's done");
                ends.join().unwrap();
                if held == 50 {
                    return;
                }
            }
            panic!("only {held} were held");
        });
    }

    /// spec 010 FR116: a thread that did something of a run lets go of what it kept of that once it's told, whether it sleeps or works, and is there for other work after that.
    #[test]
    fn who_is_told_lets_go() {
        alone("who_is_told_lets_go", || {
            if most() == 0 {
                return;
            }
            static LET_GO: AtomicUsize = AtomicUsize::new(0);
            as_one_lets_go(|| _ = LET_GO.fetch_add(1, Ordering::SeqCst));
            for sleeps in [true, false] {
                let (says, told) = promised::<Told>();
                let (stays, waits) = (
                    Arc::new(AtomicBool::new(!sleeps)),
                    Arc::new(AtomicBool::new(false)),
                );
                let (stay, wait) = (stays.clone(), waits.clone());
                drop(later(Kind::default(), move || {
                    says.is(this_one().expect("one of the desks'"));
                    while stay.load(Ordering::SeqCst) {
                        wait.store(true, Ordering::SeqCst);
                        std::thread::yield_now();
                    }
                }));
                let one = rests(|| told.get());
                while sleeps && lock(&SLEEPERS).iter().all(|s| !Arc::ptr_eq(s, &one.0)) {
                    std::thread::yield_now();
                }
                while !sleeps && !waits.load(Ordering::SeqCst) {
                    std::thread::yield_now();
                }
                let before = LET_GO.load(Ordering::SeqCst);
                one.lets_go();
                stays.store(false, Ordering::SeqCst);
                let from = Instant::now();
                while LET_GO.load(Ordering::SeqCst) == before {
                    assert!(
                        from.elapsed() < Duration::from_secs(20),
                        "it sleeps: {sleeps}"
                    );
                    std::thread::yield_now();
                }
            }
            assert_eq!(each(1000, |i| i).len(), 1000);
        });
    }

    /// spec 010 FR116: the places add up whatever becomes of a run: who rests in it, works beside others or comes out of it is counted for what he does then, and nobody's
    /// place is given twice or taken from the others.
    #[test]
    fn the_places_add_up() {
        let mine = || desk_here().map(|d| Place::of(d.place.load(Ordering::SeqCst)));
        let on = crate::thread::Builder::new();
        let run = move || {
            // (it has a desk from here on)
            each(2, |i| i);
            let run = Run::new(|| None);
            let before = in_run(Some(run.clone()));
            assert!(before.run.is_none());
            occupies(|| {
                assert_eq!(mine().unwrap().count, 1);
                run.gives_its_places();
                assert!(mine().is_some_and(|p| p.count == 0 && p.is_gone));
                rests(|| assert_eq!(mine().unwrap().count, 0));
                in_run(None);
                assert!(mine().is_some_and(|p| p.count == 1 && !p.is_gone));
                in_run(Some(run.clone()));
            });
            rests(|| {
                assert_eq!(mine().unwrap().count, -1);
                run.gives_its_places();
                // (what it had lent to another is over with that run)
                assert!(mine().is_some_and(|p| p.count == 0 && p.is_gone));
            });
            assert_eq!(mine().unwrap().count, 0);
            in_run(before);
            assert!(mine().is_some_and(|p| p.count == 0 && !p.is_gone));
        };
        if most() > 0 {
            on.spawn(run).unwrap().join().unwrap();
        }
    }

    /// spec 010 FR116: a run of one thread goes on while that one waits, whatever it waits in and wherever it is: in another run, in a rest inside of a rest, on a thread that
    /// never works; and a run with few threads and tiny pieces never stands still.
    #[test]
    fn a_small_run_goes_on_while_its_thread_waits() {
        let is_done = |f: fn()| {
            let (tell, told) = std::sync::mpsc::channel();
            let on = crate::thread::Builder::new().spawn(move || (f(), tell.send(())));
            told.recv_timeout(Duration::from_secs(20)).expect("it ends");
            on.unwrap().join().unwrap().1.unwrap();
        };
        fn of_one() -> Arc<Run> {
            let run = Run::new(|| None);
            run.keep_to(1);
            run
        }
        fn waits_for_a_piece_of_its_own() {
            let said = Arc::new(AtomicBool::new(false));
            let says = said.clone();
            drop(later(Kind::default(), move || {
                says.store(true, Ordering::SeqCst)
            }));
            rests(|| {
                while !said.load(Ordering::SeqCst) {
                    std::thread::sleep(Duration::from_micros(50));
                }
            });
        }
        is_done(|| {
            in_run(Some(of_one()));
            waits_for_a_piece_of_its_own();
            // (in the middle of another run)
            let outer = later(Kind::default(), || 7);
            let before = in_run(Some(Run::new(|| None)));
            assert_eq!(outer.try_get(), Some(7));
            in_run(before);
            waits_for_a_piece_of_its_own();
        });
        is_done(|| {
            rests(|| {
                in_run(Some(of_one()));
                waits_for_a_piece_of_its_own();
                in_run(None);
            });
        });
        is_done(|| {
            let works = || {
                in_run(Some(of_one()));
                waits_for_a_piece_of_its_own();
            };
            let on = outside("a test's", "it's what the test is about", works);
            rests(|| on.unwrap().join().unwrap());
        });
        // (a thread of Lean's own for a task of that run, whose first thread waits for that task: which isn't a rest)
        is_done(|| {
            let run = of_one();
            in_run(Some(run.clone()));
            let task = crate::thread::spawn(|| {
                let before = in_run(In::beside(Some(run)));
                waits_for_a_piece_of_its_own();
                in_run(before);
            });
            task.join().unwrap();
        });
        is_done(|| {
            let run = Run::new(|| None);
            run.keep_to(3);
            in_run(Some(run));
            for _ in 0..20_000 {
                each(3, std::hint::black_box);
            }
        });
    }

    /// spec 010 FR116: what a run has room for adds up: after any work it has as much as it was given.
    #[test]
    fn the_room_of_a_run_adds_up() {
        for n in [1, 2, 5] {
            let run = Run::new(|| None);
            run.keep_to(n);
            in_run(Some(run.clone()));
            for _ in 0..50 {
                each(20, |i| both(|| i, || rests(|| i)));
                let beside = run.clone();
                let on = crate::thread::spawn(|| {
                    let before = in_run(In::beside(Some(beside)));
                    each(5, |i| rests(|| i));
                    in_run(before);
                });
                rests(|| in_run(in_run(Some(Run::new(|| None)))));
                rests(|| on.join().unwrap());
                let all: Vec<_> = (0..10).map(|i| later(Kind::default(), move || i)).collect();
                all.into_iter().for_each(|x| _ = x.get());
            }
            in_run(None);
            let from = Instant::now();
            while run.room.load(Ordering::SeqCst) != n as isize {
                assert!(
                    from.elapsed() < Duration::from_secs(20),
                    "{:?} of {n}",
                    run.room
                );
                std::thread::sleep(Duration::from_millis(1));
            }
        }
    }

    /// spec 010 FR116: things that come after one another are over with their run, however many there are.
    #[test]
    fn a_chain_in_a_lost_run_is_over() {
        in_a_run(1500, None, |_, run| {
            let (says, first) = promised::<()>();
            let mut last = after(&[&first], Kind::default(), || ());
            for _ in 0..100_000 {
                last = after(&[&last], Kind::default(), || ());
            }
            run.is_lost();
            assert!(last.is_over());
            drop(says);
        });
    }

    /// spec 010 FR116: who waits for what a lost thread was at is told, though others look at its desk just then.
    #[test]
    fn what_a_lost_thread_was_at_is_found_while_others_look() {
        alone(
            "what_a_lost_thread_was_at_is_found_while_others_look",
            || {
                let ends = AtomicBool::new(false);
                let mut not_found = 0;
                crate::sync::scope(|s| {
                    for _ in 0..4 {
                        s.spawn(|| {
                            while !ends.load(Ordering::Relaxed) {
                                // (what whoever looks for work does)
                                for desk in &DESKS[..USED.load(Ordering::Acquire)] {
                                    if desk.is_lost.load(Ordering::Relaxed) {
                                        lock(&desk.pieces).first(0, |_| true);
                                    }
                                }
                            }
                        });
                    }
                    for _ in 0..50 {
                        let (tell, told) = std::sync::mpsc::channel();
                        // (it stays here for good, as a lost one does: its desk is another's from then on)
                        crate::thread::spawn(move || {
                            let job = Arc::new(Job::new(Does::Promised, Kind::default(), 1));
                            std::mem::forget(Lies::there(&Piece::new(&job, 0, 1)));
                            let has_a_desk = desk_here().is_some();
                            is_lost();
                            tell.send((job, has_a_desk)).unwrap();
                            loop {
                                std::thread::park();
                            }
                        });
                        let (job, has_a_desk) = told.recv().unwrap();
                        looks_again();
                        // (another test's `looks_again` may be the one that sees to it, and be at that still)
                        let from = Instant::now();
                        while has_a_desk
                            && !job.is_over()
                            && from.elapsed() < Duration::from_millis(500)
                        {
                            std::thread::yield_now();
                        }
                        not_found += usize::from(has_a_desk && !job.is_over());
                    }
                    ends.store(true, Ordering::Relaxed);
                });
                assert_eq!(not_found, 0);
            },
        );
    }

    /// `f` on a thread that has no desk, as where there are more threads than desks.
    fn without_a_desk<R: Send>(f: impl FnOnce() -> R + Send) -> R {
        crate::sync::scope(|s| {
            let on = s.spawn(|| {
                // (it gives back the one that it has)
                let had = MINE.with(|m| m.0.take()).map(|at| &DESKS[at]);
                AT.set(0);
                had.inspect(|d| d.is_somebodys.store(false, Ordering::Release));
                assert!(mine().is_none());
                f()
            });
            on.join().unwrap_or_else(|e| resume_unwind(e))
        })
    }

    /// Something urgent all the time, which calls whoever helps away from what he's at, while `f` runs.
    fn while_others_are_called_away(f: impl FnOnce()) {
        let ends = AtomicBool::new(false);
        crate::sync::scope(|s| {
            s.spawn(|| {
                while !ends.load(Ordering::Relaxed) {
                    let nap = Duration::from_micros(100);
                    drop(later(Kind::ranked(1000), move || std::thread::sleep(nap)));
                    std::thread::sleep(nap);
                }
            });
            f();
            ends.store(true, Ordering::Relaxed);
        });
    }

    /// `rounds` times 30 steps, each after another one, that only others can do.
    fn steps_for_others(rounds: usize) {
        for _ in 0..rounds {
            let done = AtomicUsize::new(0);
            let needs = |i: usize| (i > 0).then(|| (i - 1) / 2);
            let f = |_: &mut (), _: usize| {
                done.fetch_add(1, Ordering::Relaxed);
                std::thread::sleep(Duration::from_micros(20));
            };
            steps(Kind::deep(64 << 20).with_rank(1), 30, needs, || (), f);
            assert_eq!(done.into_inner(), 30);
        }
    }

    /// spec 010 FR116: a list of steps whose maker has no desk isn't lost where whoever had it is called away.
    #[test]
    fn steps_of_one_without_a_desk_are_done() {
        let (tell, told) = std::sync::mpsc::channel();
        let run = move || {
            without_a_desk(|| while_others_are_called_away(|| steps_for_others(300)));
            tell.send(()).unwrap();
        };
        crate::thread::spawn(run);
        told.recv_timeout(Duration::from_secs(60)).expect("it ends");
    }

    /// spec 010 FR116: what lies in the queue doesn't grow by each list of steps that its maker had to leave to others.
    #[test]
    fn no_list_stays_in_the_queue() {
        alone("no_list_stays_in_the_queue", || {
            let small = crate::thread::Builder::new().stack_size(1 << 20);
            small
                .spawn(|| steps_for_others(200))
                .unwrap()
                .join()
                .unwrap();
            let lists = || {
                let is_list = |p: &&Arc<Piece>| p.is_the_list;
                in_queue(|all| {
                    all.0
                        .values()
                        .flat_map(|its| its.values())
                        .filter(is_list)
                        .count()
                })
            };
            assert_eq!(lists(), 0);
        });
    }
}
