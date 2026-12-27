//! spec 010 FR96: a queued task wakes a worker only if none looks at the queue next anyway, and none is left lying. Its own process:
//! the task manager is global, and each test has all four seats.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard, Once, PoisonError};
use std::time::{Duration, Instant};

type Object = *mut lean_object;
type Task = *mut lean_object;

const SEATS: usize = 4;

/// One test at a time, once the runtime and its task manager have started.
fn alone() -> MutexGuard<'static, ()> {
    static ONCE: Once = Once::new();
    static ALONE: Mutex<()> = Mutex::new(());
    // SAFETY: the runtime's initialization and the task manager's start, once per process.
    ONCE.call_once(|| unsafe {
        slean_rt_core::init::lean_initialize_runtime_module();
        slean_rt_core::task::lean_init_task_manager_using(SEATS as u32);
    });
    ALONE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Waits until `f` says so, ten seconds at most: whether it did.
fn until(f: impl Fn() -> bool) -> bool {
    let since = Instant::now();
    while !f() {
        if since.elapsed() > Duration::from_secs(10) {
            return false;
        }
        std::thread::sleep(Duration::from_micros(200));
    }
    true
}

/// The task `f x` for `t`'s value `x`, right after `t` on the same thread if `sync` says so.
fn map(f: extern "C" fn(Object) -> Object, t: Task, sync: bool) -> Task {
    // SAFETY: a fresh closure of arity 1, and an owned task.
    unsafe {
        let c = lean_alloc_closure(f as *mut c_void, 1, 0);
        lean_task_map_core(c, t, 0, sync, false)
    }
}

/// The task `f` of its own.
fn spawn(f: extern "C" fn(Object) -> Object) -> Task {
    // SAFETY: a fresh closure of arity 1.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

/// A promise, and the task that has `some` of its value.
fn promise() -> (Object, Task) {
    // SAFETY: a fresh promise, lent for its task.
    unsafe {
        let p = lean_io_promise_new();
        lean_mark_mt(p);
        (p, lean_io_promise_result_opt(p))
    }
}

/// Resolves the promise `p`, which is the caller's.
fn resolve(p: Object) {
    // SAFETY: an owned promise, resolved once and released.
    unsafe {
        lean_dec(lean_io_promise_resolve(lean_box(0), p));
        lean_dec(p);
    }
}

/// The number that the task `t` has in the end.
fn number(t: Task) -> usize {
    // SAFETY: an owned task whose value is a number.
    unsafe { lean_unbox(lean_task_get_own(t)) }
}

/// spec 010 FR96: a worker that ends its task hands on two others: one that is to be queued, which it keeps, and a `sync` one, which it
/// runs before it looks at the queue. That one waits for what the first one does: it was queued before, and another worker takes it.
#[test]
fn what_an_end_sets_free_is_queued_before_its_worker_does_something_else() {
    static RAN: AtomicBool = AtomicBool::new(false);
    static GOES_ON: AtomicBool = AtomicBool::new(false);
    extern "C" fn first(_: Object) -> Object {
        lean_box(usize::from(until(|| GOES_ON.load(Ordering::Acquire))))
    }
    extern "C" fn waits(_: Object) -> Object {
        lean_box(usize::from(until(|| RAN.load(Ordering::Acquire))))
    }
    extern "C" fn runs(_: Object) -> Object {
        RAN.store(true, Ordering::Release);
        lean_box(1)
    }
    let _alone = alone();
    let (p, t) = promise();
    let first = map(first, t, false);
    // SAFETY: the task is used twice.
    unsafe { lean_inc(first) };
    // (what was added last is handed on first)
    let waits = map(waits, first, true);
    let runs = map(runs, first, false);
    resolve(p);
    GOES_ON.store(true, Ordering::Release);
    assert_eq!((number(runs), number(waits)), (1, 1));
}

/// spec 010 FR96: a task ends that as many others waited for as there are seats, and each of those waits until all of them run: the
/// worker that ended it takes one and wakes another worker, which takes the next and does the same.
#[test]
fn a_worker_that_leaves_something_in_the_queue_wakes_the_next() {
    static RUN: AtomicUsize = AtomicUsize::new(0);
    extern "C" fn ends(_: Object) -> Object {
        lean_box(0)
    }
    extern "C" fn meets(_: Object) -> Object {
        RUN.fetch_add(1, Ordering::AcqRel);
        lean_box(usize::from(until(|| RUN.load(Ordering::Acquire) == SEATS)))
    }
    extern "C" fn waits(_: Object) -> Object {
        THERE.fetch_add(1, Ordering::AcqRel);
        lean_box(usize::from(until(|| {
            THERE.load(Ordering::Acquire) == SEATS
        })))
    }
    static THERE: AtomicUsize = AtomicUsize::new(0);
    let _alone = alone();
    // (as many workers as there are seats have been made by then: an end that sets several tasks free makes one at most, spec 010 FR110)
    let there: Vec<Task> = (0..SEATS).map(|_| spawn(waits)).collect();
    let there: Vec<usize> = there.into_iter().map(number).collect();
    assert_eq!(there, [1; SEATS]);
    let (p, t) = promise();
    let first = map(ends, t, false);
    // SAFETY: the task is used once for each seat.
    unsafe { lean_inc_n(first, SEATS - 1) };
    let all: Vec<Task> = (0..SEATS).map(|_| map(meets, first, false)).collect();
    resolve(p);
    let met: Vec<usize> = all.into_iter().map(number).collect();
    assert_eq!(met, [1; SEATS]);
}

/// How many times the threads of this process have waited.
fn waits() -> u64 {
    let of = |status: String| {
        let line = status
            .lines()
            .find_map(|l| l.strip_prefix("voluntary_ctxt_switches:"));
        line.map_or(0, |n| n.trim().parse::<u64>().unwrap())
    };
    let threads = std::fs::read_dir("/proc/self/task").unwrap();
    let statuses =
        threads.filter_map(|t| std::fs::read_to_string(t.unwrap().path().join("status")).ok());
    statuses.map(of).sum()
}

/// spec 010 FR96: two thousand tasks of which each waits for the one before it: whoever ends one takes the next itself, so nobody is woken
/// for them. (Before, each woke a worker, which found nothing to do as often as not.)
#[test]
fn a_chain_of_tasks_wakes_nobody() {
    const LINKS: usize = 2000;
    extern "C" fn next(x: Object) -> Object {
        lean_box(if lean_is_scalar(x) {
            lean_unbox(x) + 1
        } else {
            1
        })
    }
    let _alone = alone();
    let (p, t) = promise();
    let last = (0..LINKS).fold(t, |t, _| map(next, t, false));
    let before = waits();
    resolve(p);
    assert_eq!(number(last), LINKS);
    let waited = waits() - before;
    assert!(
        waited < LINKS as u64 / 10,
        "{waited} waits for {LINKS} tasks"
    );
}
