//! One try of several, which may never end: a tactic that a prover asks for, a command of a REPL's batch (spec 010 FR118).
//!
//! What a program does can't be stopped where it doesn't ask whether it should. So whoever waits for a try with a time limit tells it to stop, and gives it up if it doesn't
//! ([`side_by_side`]). It goes on then without anybody, and must hold up nobody: a session that has given up more of them than it has threads answers as before.
//!
//! So a try is a piece of the desks' and no task of Lean's, whose workers would be the others' for good; and it's a part of its run by itself ([`desks::Run::part`]), whose places are free once
//! it's given up. Beside that it's no session: what the process or its session keeps (extensions' states, options, all tables) it has as everybody there has it. (Tasks that a try's program
//! makes are its session's, as if there was no try: one of these that never ends holds a worker, as in Lean's runtime.)

use slean_base::desks::{self, Kind, Later, Says};
use slean_base::sync::{Arc, Mutex, MutexGuard};
use std::any::Any;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::time::{Duration, Instant};

/// `f` begins as soon as a thread is free, with as much stack as Lean's threads have. (On its own: it runs a program's code, which whoever waits couldn't stop where he is himself.)
fn begins(kind: Kind, f: impl FnOnce() + Send + 'static) -> Later<()> {
    let kind = kind.with_stack(crate::init::a_runs_stack()).on_its_own();
    desks::later(kind, move || crate::init::on_a_runs_stack(f))
}

/// Lets go of `it`, which a program has made: what goes with it may run that program's code (what waits for a cancel token does, once that is dropped), so it's never done by whoever has it,
/// nor by somebody who waits for all of the run.
pub fn lets_go<T: Send + 'static>(it: T) {
    let goes = move || desks::is_away_for(|| drop(it));
    drop(begins(Kind::default(), goes));
}

/// What stops a try is told to it here, before all that waits. (By a thread that waits for nothing: it runs what the program has registered for that.)
struct Tells {
    its: Later<()>,
    stop: Arc<Mutex<Option<Stop>>>,
}

impl Tells {
    fn new(stop: Stop, waits: std::thread::Thread) -> Tells {
        let stop = Arc::new(Mutex::new(Some(stop)));
        let its = stop.clone();
        let says = move || desks::is_away_for(|| Tells::says(&its));
        let its = begins(Kind::ranked(u64::MAX), says);
        its.tells_if_refused(waits);
        Tells { its, stop }
    }

    fn says(stop: &Mutex<Option<Stop>>) {
        let stop = stop.lock().unwrap_or_else(|e| e.into_inner()).take();
        if let Some(stop) = stop {
            stop();
        }
    }
}

/// How long a try that was told to stop has for that, before it's given up. (Whoever asked for it waits that much longer than its limit, so it's short. Most stop within milliseconds.)
const STOPS_WITHIN: Duration = Duration::from_secs(1);

/// What stops a try, as far as its program asks whether it should stop.
pub type Stop = Box<dyn FnOnce() + Send>;

/// Why a try is told to stop, or never made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// It has run for as long as it may.
    Late,
    /// Nobody needs any of them any more.
    CalledOff,
    /// So many were given up that no more are to be made ([`Tries::is_given_up`]).
    Enough,
    /// The system gives no thread for it.
    NoThread,
}

/// What became of a try.
#[derive(Debug, PartialEq, Eq)]
pub enum Came<T> {
    /// It came to its end; and why it had been told to stop by then, if it had.
    Ended(T, Option<Why>),
    /// It was told to stop, and goes on without anybody. How long it had run by then.
    GoesOn(Why, Duration),
    /// Nobody had begun it, and nobody will.
    Never(Why),
}

/// Some tries, by their numbers from 0.
pub trait Tries: Send + Sync + 'static {
    type Out: Send + 'static;

    /// Makes the try `i`, which says by `stops` what stops it, if anything does.
    fn run(&self, i: usize, stops: &dyn Fn(Stop)) -> Self::Out;

    /// The try `i` was told to stop and goes on: it's given up. Whether those that nobody has begun are to be made all the same. (Asked with a lock held, as [`Tries::has_ended_after_all`].)
    fn is_given_up(&self, _i: usize) -> bool {
        true
    }

    /// One that was given up has come to its end after all.
    fn has_ended_after_all(&self, _i: usize) {}
}

/// One that's handed in, and neither over nor given up.
struct Open {
    /// The part of the run that its thread is in while its program runs: all that this hands in is given up with it.
    part: Arc<desks::Run>,
    /// How many had come to their end when it was handed in ([`Of::ended`]).
    ended: usize,
    /// (there as soon as it's handed in)
    its: Option<Arc<Later<()>>>,
    /// Since when it runs, if it does.
    since: Option<Instant>,
    stop: Option<Stop>,
    /// Since when it's told to stop, and why.
    told: Option<(Instant, Why)>,
}

impl Open {
    fn is_refused(&self) -> bool {
        self.its.as_ref().is_some_and(|its| its.is_refused())
    }

    /// Whether nobody had begun it, and nobody will now.
    fn is_taken_back(&self) -> bool {
        self.since.is_none() && self.its.as_ref().is_some_and(|its| its.takes_back())
    }
}

struct Board<W: Tries> {
    tries: W,
    limits: Vec<Option<Duration>>,
    at_most: usize,
    /// Who waits for all of them.
    waits: std::thread::Thread,
    all_over: Says<()>,
    of: Mutex<Of<W::Out>>,
}

struct Of<T> {
    /// The next one that's handed in: all before it were.
    next: usize,
    open: BTreeMap<usize, Open>,
    came: Vec<Option<Came<T>>>,
    /// How many are in none of the two yet, or open.
    left: usize,
    /// How many have come to their end, those that were given up among them: each of their threads takes what's handed in next.
    ended: usize,
    /// The next one was refused a thread while others are at work, and is handed in again once one of these is through, or given up.
    is_put_off: bool,
    /// Why those that nobody has begun never will be, once that is so.
    no_more: Option<Why>,
    /// When the one who waits looks again by himself, if he does.
    looks_at: Option<Instant>,
    /// Those that are told now to stop, or were.
    tells: Vec<Tells>,
    panic: Option<Box<dyn Any + Send>>,
}

impl<T> Of<T> {
    /// `i` has come to this. (What it leaves goes without the lock.)
    #[must_use]
    fn comes_to(&mut self, i: usize, came: Came<T>) -> Option<Open> {
        debug_assert!(self.came[i].is_none(), "once");
        self.came[i] = Some(came);
        self.left -= 1;
        self.open.remove(&i)
    }

    /// Whoever waits has to look then, if he doesn't before: whether that's news.
    fn is_to_look(&mut self, at: Option<Instant>) -> bool {
        let is_sooner = at.is_some_and(|at| self.looks_at.is_none_or(|looks_at| at < looks_at));
        if is_sooner {
            self.looks_at = at;
        }
        is_sooner
    }
}

/// Each of `tries` once, with a limit of time for each, none for one that may take any time; at most so many side by side as `at_most` says, and else as many as the desks have places for. What became
/// of each: this returns once all are over, or given up. A limit counts from when the try is begun. `is_called_off` says whether nobody needs them any more, asked at first and whenever the
/// calling thread was unparked, as whoever calls them off has to do.
pub fn side_by_side<W: Tries>(
    tries: W,
    limits: Vec<Option<Duration>>,
    at_most: Option<usize>,
    is_called_off: &dyn Fn() -> bool,
) -> Vec<Came<W::Out>> {
    let n = limits.len();
    if n == 0 {
        return Vec::new();
    }
    let (all_over, over) = desks::promised();
    let board = Arc::new(Board {
        tries,
        limits,
        at_most: at_most.unwrap_or(n),
        waits: std::thread::current(),
        all_over,
        of: Mutex::new(Of {
            next: 0,
            open: BTreeMap::new(),
            came: std::iter::repeat_with(|| None).take(n).collect(),
            left: n,
            ended: 0,
            is_put_off: false,
            no_more: None,
            looks_at: None,
            tells: Vec::new(),
            panic: None,
        }),
    });
    loop {
        let was_called_off = is_called_off();
        board.looks(was_called_off);
        board.hands_in();
        if over.is_over() {
            break;
        }
        over.wakes_me();
        desks::rests(|| {
            // All that this thread is woken for is asked once more, just before it sleeps and behind all else that it may sleep in, which would take a wake-up that was for this.
            if is_called_off() != was_called_off || over.is_over() {
                return;
            }
            let looks_at = {
                let of = board.of();
                let is_one_untold = of.tells.iter().any(|it| it.its.is_refused());
                if is_one_untold || of.open.values().any(Open::is_refused) {
                    return;
                }
                of.looks_at
            };
            match looks_at {
                Some(at) => std::thread::park_timeout(at.saturating_duration_since(Instant::now())),
                None => std::thread::park(),
            }
        });
    }
    // (ends with its run, if that was lost)
    over.get();
    let (came, panic) = {
        let mut of = board.of();
        (std::mem::take(&mut of.came), of.panic.take())
    };
    if let Some(panic) = panic {
        resume_unwind(panic);
    }
    let all = came.into_iter().map(|came| came.expect("none is left"));
    all.collect()
}

impl<W: Tries> Board<W> {
    fn of(&self) -> MutexGuard<'_, Of<W::Out>> {
        self.of.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Hands in the next one, if one may be there now. Only one lies there that nobody has begun, and as that begins the next one is handed in ([`Board::makes`]): so as many are made at once
    /// as there are places for, whatever number that is, and a long batch doesn't lie in the desks' queue as a whole.
    fn hands_in(self: &Arc<Self>) {
        let has_one = |of: &Of<W::Out>| {
            let is_one_unbegun = of.open.values().any(|it| it.since.is_none());
            let may_be = of.next < self.limits.len() && of.open.len() < self.at_most;
            may_be && !is_one_unbegun && !of.is_put_off
        };
        while has_one(&self.of()) {
            // (a part of what whoever waits is in, also where the last try hands in the next one)
            let part = desks::Run::part();
            let i = {
                let mut of = self.of();
                if !has_one(&of) {
                    return;
                }
                let i = of.next;
                of.next += 1;
                let open = Open {
                    part,
                    ended: of.ended,
                    its: None,
                    since: None,
                    stop: None,
                    told: None,
                };
                of.open.insert(i, open);
                i
            };
            let me = self.clone();
            let its = Arc::new(begins(Kind::default(), move || me.makes(i)));
            if let Some(open) = self.of().open.get_mut(&i) {
                open.its = Some(its.clone());
            }
            // (he's told if the system gives no thread for it, whoever has handed it in)
            its.tells_if_refused(self.waits.clone());
        }
    }

    /// The try `i`, on the thread that has begun it.
    fn makes(self: Arc<Self>, i: usize) {
        let (is_news, part) = {
            let mut of = self.of();
            let now = Instant::now();
            let Some(open) = of.open.get_mut(&i) else {
                // (given up before this thread was there: it never goes on)
                drop(of);
                self.tries.has_ended_after_all(i);
                return desks::is_away_for(|| drop(self));
            };
            open.since = Some(now);
            let part = open.part.clone();
            let ends = self.limits[i].and_then(|limit| now.checked_add(limit));
            (of.is_to_look(ends), part)
        };
        if is_news {
            self.waits.unpark();
        }
        self.hands_in();
        let stops = |stop: Stop| {
            let mut stop = Some(stop);
            // (what it said before stops nothing any more, and goes without the lock)
            let _was = {
                let mut of = self.of();
                let open = of.open.get_mut(&i).filter(|open| open.told.is_none());
                open.map(|open| std::mem::replace(&mut open.stop, stop.take()))
            };
            // (told to stop by now, or given up: at once)
            if let Some(stop) = stop {
                stop();
            }
        };
        let before = desks::in_run(Some(part));
        let ended = catch_unwind(AssertUnwindSafe(|| self.tries.run(i, &stops)));
        // (Out of its part this thread has its place again, before anybody can see that the try is over: it takes the next one, and where there's no other thread nobody is told that none comes.)
        drop(desks::in_run(before));
        let (left, gone, late) = {
            let mut of = self.of();
            of.ended += 1;
            of.is_put_off = false;
            let told = of.open.get(&i).map(|open| open.told.map(|(_, why)| why));
            match (told, ended) {
                (None, late) => {
                    self.tries.has_ended_after_all(i);
                    (None, None, Some(late))
                }
                (Some(told), Ok(out)) => {
                    let gone = of.comes_to(i, Came::Ended(out, told));
                    (Some(of.left), gone, None)
                }
                (Some(_), Err(panic)) => {
                    // (said where they were handed in, once all are over)
                    of.panic.get_or_insert(panic);
                    let gone = of.comes_to(i, Came::Never(Why::Enough));
                    (Some(of.left), gone, None)
                }
            }
        };
        match left {
            Some(0) => _ = self.all_over.is(()),
            _ => self.hands_in(),
        }
        // (what's left of it goes last, and may run its code; so may the tries themselves, where nobody else has them any more)
        desks::is_away_for(|| drop((gone, late, self)));
    }

    /// What there's to do by the clock, or since they were called off, by the one who waits; and when he has to look again ([`Of::looks_at`]).
    fn looks(&self, is_called_off: bool) {
        let (mut stops, mut given_up, mut gone) = (Vec::new(), Vec::new(), Vec::new());
        // (where the system gives no thread for it: one that nobody tells would go on)
        let untold = {
            let mut of = self.of();
            let (untold, tells): (Vec<_>, Vec<_>) = std::mem::take(&mut of.tells)
                .into_iter()
                .filter(|it| !it.its.is_over() || it.its.is_refused())
                .partition(|it| it.its.is_refused());
            of.tells = tells;
            untold
        };
        untold.iter().for_each(|it| Tells::says(&it.stop));
        let is_over = {
            let mut of = self.of();
            let (of, now) = (&mut *of, Instant::now());
            of.looks_at = None;
            if is_called_off {
                of.no_more.get_or_insert(Why::CalledOff);
            }
            let open: Vec<usize> = of.open.keys().copied().collect();
            for &i in &open {
                if of.open[&i].is_refused() {
                    // (A thread that's at another one counts for nobody while it waits for something, or once its time is over; and it comes back.)
                    let has_one_ended = of.open[&i].ended != of.ended;
                    let is_one_at_it = of.open.values().any(|it| it.since.is_some());
                    if let Some(why) = of.no_more {
                        gone.extend(of.comes_to(i, Came::Never(why)));
                    } else if has_one_ended || is_one_at_it {
                        // (as if nobody had handed it in: it's the last one that was)
                        of.next = i;
                        of.is_put_off = !has_one_ended;
                        gone.extend(of.open.remove(&i));
                    } else {
                        gone.extend(of.comes_to(i, Came::Never(Why::NoThread)));
                    }
                    continue;
                }
                let it = of.open.get_mut(&i).expect("one of those");
                let Some((since, why)) = it.told else {
                    let ends = it.since.zip(self.limits[i]);
                    let ends = ends.and_then(|(since, limit)| since.checked_add(limit));
                    if is_called_off || ends.is_some_and(|ends| ends <= now) {
                        let why = match is_called_off {
                            true => Why::CalledOff,
                            false => Why::Late,
                        };
                        if it.is_taken_back() {
                            gone.extend(of.comes_to(i, Came::Never(why)));
                            continue;
                        }
                        it.told = Some((now, why));
                        stops.push((it.stop.take(), it.part.clone()));
                        of.is_to_look(now.checked_add(STOPS_WITHIN));
                    } else {
                        of.is_to_look(ends);
                    }
                    continue;
                };
                let ends = since.checked_add(STOPS_WITHIN);
                if ends.is_some_and(|ends| ends > now) {
                    of.is_to_look(ends);
                    continue;
                }
                if it.is_taken_back() {
                    gone.extend(of.comes_to(i, Came::Never(why)));
                    continue;
                }
                let ran = it.since.map_or(Duration::ZERO, |s| now.duration_since(s));
                if !self.tries.is_given_up(i) {
                    of.no_more.get_or_insert(Why::Enough);
                }
                of.is_put_off = false;
                given_up.extend(of.comes_to(i, Came::GoesOn(why, ran)));
            }
            if let Some(why) = of.no_more {
                // (those that nobody has begun)
                for i in open {
                    if of.open.get(&i).is_some_and(Open::is_taken_back) {
                        gone.extend(of.comes_to(i, Came::Never(why)));
                    }
                }
                for i in of.next..self.limits.len() {
                    gone.extend(of.comes_to(i, Came::Never(why)));
                }
                of.next = self.limits.len();
            }
            of.left == 0
        };
        for (stop, part) in stops {
            // (first it lies there, and then the late one's places go: with one thread the next try would have it, and nobody told this one)
            let tells = stop.map(|stop| Tells::new(stop, self.waits.clone()));
            self.of().tells.extend(tells);
            part.is_given_up();
        }
        given_up.iter().for_each(|it| it.part.is_given_up());
        if is_over {
            self.all_over.is(());
        }
    }
}
