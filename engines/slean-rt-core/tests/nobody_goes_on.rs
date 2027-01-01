//! spec 010 FR128: a thread asks for a task, and is told as soon as nobody goes on who could give it a value: tasks that have a place and sleep until another one wakes them (for a lock, a notification, the
//! first of some tasks) count as little as those that wait for a task, and one that's told to go on counts at once. Its own process: the task manager is global.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::mutex::*;
use slean_rt_core::reporting::Reporting;
use slean_rt_core::session::Session;
use slean_rt_core::task::{
    asks_in_vain, blocking, does_anybody_go_on, ends_if_nobody_goes_on, has_an_answer,
    lean_init_task_manager_using, lean_io_get_task_state_core, lean_io_promise_new,
    lean_io_promise_resolve, lean_io_wait_any, lean_task_map_core, lean_task_spawn_core,
};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::time::{Duration, Instant};

type O = *mut lean_object;

/// A priority above the highest: the task has a thread of its own.
const DEDICATED: u32 = 9;

/// A task that runs `f` on `n`.
fn spawn(f: fn(usize), n: usize, prio: u32) -> O {
    extern "C" fn call(f: O, n: O, _unit: O) -> O {
        // SAFETY: the function's address and the number, put there below.
        unsafe {
            let its = core::mem::transmute::<usize, fn(usize)>(lean_unbox_usize(f));
            its(lean_unbox(n));
            lean_box(1)
        }
    }
    // SAFETY: a fresh closure of arity 3 with its first two arguments, moved into the task.
    unsafe {
        let c = lean_alloc_closure(call as *mut c_void, 3, 2);
        lean_closure_set(c, 0, lean_box_usize(f as usize));
        lean_closure_set(c, 1, lean_box(n));
        lean_task_spawn_core(c, prio, false)
    }
}

/// An object that all threads have, for as long as the process.
struct Kept(AtomicUsize);

impl Kept {
    const fn new() -> Kept {
        Kept(AtomicUsize::new(0))
    }
    fn is(&self, o: O) {
        // SAFETY: a new object, this thread's.
        unsafe { lean_mark_mt(o) };
        self.0.store(o as usize, SeqCst);
    }
    fn get(&self) -> O {
        self.0.load(SeqCst) as O
    }
}

static MUTEX: Kept = Kept::new();
static TOLD: Kept = Kept::new();
/// The promise that's asked for, and those that others wait for.
static ASKED: Kept = Kept::new();
static OTHERS: [Kept; 3] = [const { Kept::new() }; 3];

/// A new promise.
fn promised(at: &Kept) {
    // SAFETY: it stays for as long as the process.
    at.is(unsafe { lean_io_promise_new() });
}

/// The promise has its value, unless it has one.
fn gives(at: &Kept) {
    // SAFETY: a live promise, borrowed, and an owned value.
    unsafe { lean_dec(lean_io_promise_resolve(lean_box(7), at.get())) };
}

/// The promise's task (owned).
fn task_of(at: &Kept) -> O {
    // SAFETY: a live promise, borrowed.
    unsafe { lean_io_promise_result_opt(at.get()) }
}

fn sleeps(ms: usize) {
    std::thread::sleep(Duration::from_millis(ms as u64));
}

/// How a task comes to rest.
#[derive(Clone, Copy, Debug)]
enum Rests {
    /// It waits for a promise,
    InATask,
    /// for the first of two,
    InTheFirstOfSome,
    /// for a mutex that another one has,
    InAMutex,
    /// for a notification,
    ForANotification,
    /// or, while it waits for something outside, for a promise.
    WhileItWaitsOutside,
}
const ALL: [Rests; 5] = [
    Rests::InATask,
    Rests::InTheFirstOfSome,
    Rests::InAMutex,
    Rests::ForANotification,
    Rests::WhileItWaitsOutside,
];

/// It rests so until somebody wakes it, and gives the promise that's asked for its value 20 ms after that.
fn rests(how: usize) {
    // SAFETY: live objects, borrowed; a list of two owned tasks.
    unsafe {
        match ALL[how] {
            Rests::InATask => lean_dec(lean_task_get_own(task_of(&OTHERS[0]))),
            Rests::InTheFirstOfSome => {
                let mut list = lean_box(0);
                for other in &OTHERS[1..] {
                    let l = lean_alloc_ctor(1, 2, 0);
                    lean_ctor_set(l, 0, task_of(other));
                    lean_ctor_set(l, 1, list);
                    list = l;
                }
                lean_dec(lean_io_wait_any(list));
                lean_dec(list);
            }
            Rests::InAMutex => {
                lean_io_basemutex_lock(MUTEX.get());
                lean_io_basemutex_unlock(MUTEX.get());
            }
            Rests::ForANotification => {
                lean_io_basemutex_lock(MUTEX.get());
                lean_io_condvar_wait(TOLD.get(), MUTEX.get());
                lean_io_basemutex_unlock(MUTEX.get());
            }
            Rests::WhileItWaitsOutside => {
                blocking(|| lean_dec(lean_task_get_own(task_of(&OTHERS[0]))))
            }
        }
    }
    sleeps(20);
    gives(&ASKED);
}

/// It wakes that one 30 ms later.
fn wakes(how: usize) {
    sleeps(30);
    // SAFETY: live objects, borrowed.
    unsafe {
        match ALL[how] {
            Rests::InATask | Rests::WhileItWaitsOutside => gives(&OTHERS[0]),
            // (the other one never ends)
            Rests::InTheFirstOfSome => gives(&OTHERS[1]),
            Rests::InAMutex => _ = lean_io_basemutex_unlock(MUTEX.get()),
            Rests::ForANotification => _ = lean_io_condvar_notify_one(TOLD.get()),
        }
    }
}

/// Whether the promise that's asked for has ended, once it has or nobody goes on; and that this comes by itself.
fn asks(reporting: &Reporting) -> bool {
    let task = task_of(&ASKED);
    // SAFETY: a live task, borrowed.
    let is_there = unsafe { reporting.has_more_while_somebody_goes_on(task) };
    assert_ne!(is_there, Some(false), "the end didn't come");
    // SAFETY: as above, and owned.
    let again = unsafe {
        let again = ends_if_nobody_goes_on(task);
        lean_dec(task);
        again
    };
    assert_eq!(is_there.is_some(), again);
    again
}

/// A task that rests is nobody who goes on: whoever asks is told that nobody does, by the last one that comes to rest. With another one that wakes it later, he waits until the value is there. And
/// one that only sleeps goes on.
#[test]
fn who_asks_is_told_once_nobody_goes_on() {
    lean_init_task_manager_using(4);
    // SAFETY: new objects, kept for as long as the process.
    unsafe {
        MUTEX.is(lean_io_basemutex_new());
        TOLD.is(lean_io_condvar_new());
    }
    let reporting = Reporting::begins();
    let kinds = [
        [0, 0],
        [DEDICATED, 0],
        [0, DEDICATED],
        [DEDICATED, DEDICATED],
    ];
    for ((how, what), [its, others]) in ALL
        .into_iter()
        .enumerate()
        .flat_map(|all| kinds.map(|kinds| (all, kinds)))
    {
        for is_woken in [false, true, true, false] {
            promised(&ASKED);
            OTHERS.iter().for_each(promised);
            if matches!(what, Rests::InAMutex) {
                // SAFETY: a live mutex, borrowed, that nobody has now.
                unsafe { lean_io_basemutex_lock(MUTEX.get()) };
            }
            let begun = Instant::now();
            let its = spawn(rests, how, its);
            let other = is_woken.then(|| spawn(wakes, how, others));
            let has_ended = asks(&reporting);
            let took = begun.elapsed();
            assert_eq!(has_ended, is_woken, "{what:?}");
            assert_eq!(
                took >= Duration::from_millis(45),
                is_woken,
                "{what:?}: {took:?}"
            );
            // (one that nobody wakes: this thread does)
            if !is_woken {
                wakes(how);
            }
            // SAFETY: owned tasks.
            unsafe {
                lean_dec(lean_task_get_own(its));
                other
                    .into_iter()
                    .for_each(|t| lean_dec(lean_task_get_own(t)));
            }
            assert!(asks(&reporting), "{what:?}");
        }
    }
    one_after_the_other(&reporting);
    who_asks_in_vain_is_at_rest(&reporting);
    it_waits_for_the_next_rest(&reporting);
    a_session_ends();
    many_come_to_rest_at_once(&reporting);
}

/// What a task that looks for it waits for; and that it has seen it.
static IS_THERE: AtomicBool = AtomicBool::new(false);
static HAS_SEEN: AtomicBool = AtomicBool::new(false);

/// It looks again and again until that's there, and says at each turn that it asks in vain. It sleeps in between, where `how` is odd. Then it has an answer, or has run a task by itself, at the end of a promise that it
/// keeps; and 20 ms later it gives the promise that's asked for its value.
fn looks_for_it(how: usize) {
    while !IS_THERE.load(SeqCst) {
        asks_in_vain();
        sleeps(how % 2);
    }
    match how / 2 {
        0 => has_an_answer(),
        _ => gives(&OTHERS[1]),
    }
    HAS_SEEN.store(true, SeqCst);
    sleeps(20);
    gives(&ASKED);
}

/// A task that says that it asks in vain is at rest for whoever asks, though it sleeps or computes. It counts again once it has an answer, or has run another one by itself; and its end leaves nothing of that behind: one
/// that comes after it is waited for.
fn who_asks_in_vain_is_at_rest(reporting: &Reporting) {
    extern "C" fn nothing(_: O) -> O {
        lean_box(0)
    }
    // (it puts there what the other one looks for, and goes on until that has seen it)
    let sets = |_| {
        sleeps(30);
        IS_THERE.store(true, SeqCst);
        while !HAS_SEEN.load(SeqCst) {
            sleeps(1);
        }
    };
    for (how, prio) in (0..4).flat_map(|how| [(how, 0), (how, DEDICATED)]) {
        for goes_on in [false, true] {
            IS_THERE.store(false, SeqCst);
            HAS_SEEN.store(false, SeqCst);
            promised(&ASKED);
            OTHERS.iter().for_each(promised);
            // SAFETY: a fresh closure of arity 1 and an owned task, both moved into a new one, which runs where that one ends.
            let beside = unsafe {
                let c = lean_alloc_closure(nothing as *mut c_void, 1, 0);
                lean_task_map_core(c, task_of(&OTHERS[1]), 0, true, false)
            };
            let begun = Instant::now();
            let its = spawn(looks_for_it, how, prio);
            let other = goes_on.then(|| spawn(sets, 0, 0));
            assert_eq!(asks(reporting), goes_on, "{how} {prio}");
            if goes_on {
                let took = begun.elapsed();
                assert!(took >= Duration::from_millis(45), "{how} {prio}: {took:?}");
            } else {
                assert!(!does_anybody_go_on());
                sets(0);
                assert!(asks(reporting), "{how} {prio}: it counts again");
            }
            // (what the one beside it waits for, where that hasn't come yet)
            gives(&OTHERS[1]);
            // SAFETY: owned tasks.
            unsafe {
                [Some(its), other, Some(beside)]
                    .into_iter()
                    .flatten()
                    .for_each(|t| lean_dec(lean_task_get_own(t)));
            }
            promised(&ASKED);
            let gives_it = |_| {
                sleeps(10);
                gives(&ASKED);
            };
            let next = spawn(gives_it, 0, prio);
            assert!(does_anybody_go_on());
            assert!(asks(reporting), "{how} {prio}: what comes after it counts");
            // SAFETY: an owned task.
            unsafe { lean_dec(lean_task_get_own(next)) };
        }
    }
}

/// Who has been told that nobody goes on, and can't do anything about it, waits until one more has come to rest. He hears of each time that none goes on after that, also of one that came while he was at something
/// else; and none of a time twice.
fn it_waits_for_the_next_rest(reporting: &Reporting) {
    /// Eight times it asks in vain, and has an answer as this thread puts one there.
    fn goes_on_again_and_again(_: usize) {
        for turn in 0..8 {
            asks_in_vain();
            while TURN.load(SeqCst) <= turn {
                sleeps(1);
            }
            has_an_answer();
            sleeps(turn % 3);
        }
        gives(&ASKED);
    }
    for round in 0..40 {
        TURN.store(0, SeqCst);
        promised(&ASKED);
        let task = task_of(&ASKED);
        // SAFETY: a live task, borrowed.
        let now = || unsafe { reporting.has_more_while_somebody_goes_on(task) };
        // SAFETY: as above.
        let next = || unsafe { reporting.has_more_at_the_next_rest(task) };
        let its = spawn(
            goes_on_again_and_again,
            0,
            if round % 2 == 0 { 0 } else { DEDICATED },
        );
        assert_eq!(now(), None);
        assert_eq!(now(), None, "nothing is otherwise");
        for turn in 1..8 {
            let puts = slean_base::thread::spawn(move || {
                sleeps(turn % 2 * 3);
                TURN.store(turn, SeqCst);
            });
            if turn % 3 == 0 {
                // (it may have come to rest by then)
                sleeps(5);
            }
            let begun = Instant::now();
            assert_eq!(next(), None, "{round} {turn}");
            assert!(
                TURN.load(SeqCst) == turn,
                "{round} {turn}: it was told of the same time"
            );
            assert!(begun.elapsed() < Duration::from_secs(5));
            puts.join().unwrap();
        }
        TURN.store(8, SeqCst);
        assert_eq!(next(), Some(true), "it has its value");
        // SAFETY: owned tasks.
        unsafe {
            lean_dec(task);
            lean_dec(lean_task_get_own(its));
        }
    }
}

/// How many answers there are for the task of this round.
static TURN: AtomicUsize = AtomicUsize::new(0);

/// Once its session has ended nobody goes on for anybody: whoever asks there is told, though a task of it still runs.
fn a_session_ends() {
    static STOPS: AtomicBool = AtomicBool::new(false);
    let runs_on = |_| {
        while !STOPS.load(SeqCst) {
            sleeps(1);
        }
    };
    promised(&ASKED);
    let session = Session::new();
    let its = session
        .run(|| spawn(runs_on, 0, 0) as usize)
        .expect("a task");
    let bound = session.clone();
    let asks = slean_base::thread::spawn(move || {
        let _bound = slean_rt_core::session::bind(bound);
        // SAFETY: an owned task, which stays for as long as the process.
        unsafe { ends_if_nobody_goes_on(task_of(&ASKED)) }
    });
    sleeps(50);
    assert!(!asks.is_finished(), "one goes on");
    session.end();
    assert!(!asks.join().unwrap());
    STOPS.store(true, SeqCst);
    // SAFETY: an owned task.
    unsafe { lean_dec(lean_task_get_own(its as O)) };
}

/// Each of these tasks is set free by the end of the one before it, and has a thread of its own or none; and whoever asks is told once the last one is through, never before. (As one ends, the next one
/// has no thread yet.)
fn one_after_the_other(reporting: &Reporting) {
    extern "C" fn next(_: O) -> O {
        lean_box(DONE.fetch_add(1, SeqCst) + 1)
    }
    for round in 0..200 {
        DONE.store(0, SeqCst);
        promised(&ASKED);
        let mut last = spawn(|_| (), 0, DEDICATED);
        for i in 0..8 {
            let prio = if (i + round) % 3 == 0 { 0 } else { DEDICATED };
            // SAFETY: a fresh closure of arity 1, and the task before it, both moved into the new one.
            last = unsafe {
                let c = lean_alloc_closure(next as *mut c_void, 1, 0);
                lean_task_map_core(c, last, prio, false, false)
            };
        }
        assert!(!asks(reporting), "nobody gives it a value");
        assert_eq!(DONE.load(SeqCst), 8, "it came too early");
        // SAFETY: an owned task.
        assert_eq!(lean_unbox(unsafe { lean_task_get_own(last) }), 8);
        gives(&ASKED);
    }
}

/// How many of the tasks are done in this round.
static DONE: AtomicUsize = AtomicUsize::new(0);

/// It takes the mutex for a moment, and waits for a promise that the last one of its round keeps, or for nobody's.
fn meets(n: usize) {
    // SAFETY: live objects, borrowed; an owned task.
    unsafe {
        lean_io_basemutex_lock(MUTEX.get());
        std::hint::black_box(n);
        lean_io_basemutex_unlock(MUTEX.get());
        let is_last = DONE.fetch_add(1, SeqCst) + 1 == 8;
        if is_last && n.is_multiple_of(2) {
            gives(&OTHERS[0]);
        } else if !is_last {
            lean_dec(lean_task_get_own(task_of(&OTHERS[0])));
        }
    }
}

/// The tasks of this round, whose states another thread asks for all the time: for one that's queued it takes the queue's lock, and changes nothing there.
static ROUND: [Kept; 8] = [const { Kept::new() }; 8];
static LOOKS_ON: AtomicBool = AtomicBool::new(true);

fn looks_on() {
    let mut seen = 0;
    while LOOKS_ON.load(SeqCst) {
        for task in &ROUND {
            let task = task.0.swap(0, SeqCst) as O;
            if !task.is_null() {
                // SAFETY: an owned task.
                unsafe {
                    for _ in 0..20 {
                        seen += usize::from(lean_io_get_task_state_core(task));
                    }
                    lean_dec(task);
                }
            }
        }
    }
    std::hint::black_box(seen);
}

/// Eight tasks at a time come to rest in one moment, in 20,000 rounds: whoever asks is told once none goes on, never before, and always.
fn many_come_to_rest_at_once(reporting: &Reporting) {
    let other = slean_base::thread::spawn(looks_on);
    for round in 0..20_000 {
        DONE.store(0, SeqCst);
        promised(&ASKED);
        promised(&OTHERS[0]);
        let tasks: Vec<O> = (0..8).map(|i| spawn(meets, i + round % 3, 0)).collect();
        for (at, &t) in ROUND.iter().zip(&tasks) {
            // SAFETY: a live task, which the other thread gets a reference of; and what it hasn't taken, this one's.
            unsafe {
                lean_mark_mt(t);
                lean_inc(t);
                let last = at.0.swap(t as usize, SeqCst) as O;
                if !last.is_null() {
                    lean_dec(last);
                }
            }
        }
        assert!(!asks(reporting), "nobody gives it a value");
        assert_eq!(DONE.load(SeqCst), 8, "it came too early");
        gives(&OTHERS[0]);
        // SAFETY: owned tasks.
        unsafe {
            tasks
                .into_iter()
                .for_each(|t| lean_dec(lean_task_get_own(t)))
        };
    }
    LOOKS_ON.store(false, SeqCst);
    other.join().unwrap();
}
