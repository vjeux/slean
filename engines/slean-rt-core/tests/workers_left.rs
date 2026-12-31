//! spec 014 FR107, spec 010 FR116: how many of the task manager's workers have no task that computes, and how many tasks of a run do, or wait for a worker. Its own process: the task
//! manager is global, made here with 3 workers.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_base::desks::nobodys;
use slean_rt_core::lean::*;
use slean_rt_core::session::Session;
use slean_rt_core::task::{
    ends_if_nobody_goes_on, lean_init_task_manager_using, lean_io_promise_new,
    lean_io_promise_resolve, lean_task_spawn_core, workers_left,
};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Body = extern "C" fn(*mut lean_object) -> *mut lean_object;

/// The tasks that compute may end.
static ENDS: AtomicBool = AtomicBool::new(false);
/// A promise that the test keeps later on.
static PROMISE: AtomicUsize = AtomicUsize::new(0);

extern "C" fn computes(_unit: *mut lean_object) -> *mut lean_object {
    while !ENDS.load(Ordering::SeqCst) {
        std::thread::yield_now();
    }
    lean_box(1)
}

/// It waits for the promise, and computes after that.
extern "C" fn waits(unit: *mut lean_object) -> *mut lean_object {
    // SAFETY: the promise's task, which the test keeps alive.
    unsafe {
        lean_task_get(lean_io_promise_result_opt(
            PROMISE.load(Ordering::SeqCst) as *mut lean_object
        ))
    };
    computes(unit)
}

fn spawn(f: Body) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

/// (What a thread hands in the task manager counts once it gets to it.)
#[track_caller]
fn comes_to<T: PartialEq + std::fmt::Debug>(what: impl Fn() -> T, is: T) {
    let from = Instant::now();
    while what() != is {
        let now = what();
        let late = from.elapsed() > Duration::from_secs(20);
        assert!(!late, "{now:?} and not {is:?}");
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// There are `n` workers left, and `at_work` tasks of nobody's compute or are queued.
#[track_caller]
fn left_comes_to(n: usize, at_work: usize) {
    comes_to(|| (workers_left(), nobodys().tasks()), (Some(n), at_work));
}

/// A task that computes has a worker, one that waits for another task leaves it until it goes on, one in the queue has none, and never are there fewer than none. Those that compute or
/// are queued are at work in their run, a session's in its own.
#[test]
fn a_worker_is_left_where_no_task_computes() {
    assert_eq!(workers_left(), None, "there's no task manager yet");
    lean_init_task_manager_using(3);
    assert_eq!(workers_left(), Some(3));
    // SAFETY: a new promise, kept for as long as the process.
    let promise = unsafe { lean_io_promise_new() };
    PROMISE.store(promise as usize, Ordering::SeqCst);
    let mut tasks = vec![spawn(computes)];
    left_comes_to(2, 1);
    tasks.push(spawn(waits));
    tasks.push(spawn(computes));
    left_comes_to(1, 2);
    // (what there's no worker for stays in the queue)
    tasks.extend([spawn(computes), spawn(computes)]);
    left_comes_to(0, 4);
    let session = Session::new();
    tasks.push(session.run(|| spawn(computes)).expect("a task"));
    // (it's queued)
    comes_to(|| (session.as_a_run().tasks(), nobodys().tasks()), (1, 4));
    std::thread::sleep(Duration::from_millis(50));
    // SAFETY: an owned value for the promise, which stays.
    unsafe { lean_io_promise_resolve(lean_box(0), promise) };
    std::thread::sleep(Duration::from_millis(50));
    assert_eq!(
        workers_left(),
        Some(0),
        "one more than there are workers computes"
    );
    left_comes_to(0, 5);
    ENDS.store(true, Ordering::SeqCst);
    for t in tasks {
        // SAFETY: a task spawned above, its value a scalar.
        assert_eq!(lean_unbox(unsafe { lean_task_get_own(t) }), 1);
    }
    left_comes_to(3, 0);
    comes_to(|| session.as_a_run().tasks(), 0);
    nobody_waits_for_what_nobody_ends();
}

/// The value that the promise is given.
const GIVEN: usize = 5;

/// It ends the promise after a while.
extern "C" fn ends_it(_unit: *mut lean_object) -> *mut lean_object {
    std::thread::sleep(Duration::from_millis(100));
    // SAFETY: the promise, which the test keeps alive, and an owned value for it.
    unsafe {
        let promise = PROMISE.load(Ordering::SeqCst) as *mut lean_object;
        lean_io_promise_resolve(lean_box(GIVEN), promise)
    }
}

/// It waits for the promise if nobody goes on without that, and says whether that has ended.
extern "C" fn waits_unless(_unit: *mut lean_object) -> *mut lean_object {
    let promise = PROMISE.load(Ordering::SeqCst) as *mut lean_object;
    // SAFETY: the promise's task, which the test keeps alive.
    let has_ended = unsafe { ends_if_nobody_goes_on(lean_io_promise_result_opt(promise)) };
    lean_box(usize::from(has_ended))
}

/// spec 010 FR126, spec 043 FR42: a promise that something at work ends is waited for, one that nothing does isn't: by a task and by a thread of its own, and one that has its value is there at once.
fn nobody_waits_for_what_nobody_ends() {
    let ends = |with_one_at_work: bool, by_a_task: bool| {
        // SAFETY: a new promise, kept for as long as the process, and tasks spawned here.
        unsafe {
            PROMISE.store(lean_io_promise_new() as usize, Ordering::SeqCst);
            let task = with_one_at_work.then(|| spawn(ends_it));
            let has_ended = match by_a_task {
                true => lean_unbox(lean_task_get_own(spawn(waits_unless))),
                false => lean_unbox(waits_unless(lean_box(0))),
            };
            if let Some(task) = task {
                lean_dec(lean_task_get_own(task));
            }
            let again = lean_unbox(waits_unless(lean_box(0)));
            assert_eq!(again, usize::from(with_one_at_work));
            has_ended
        }
    };
    let all = [(true, true), (true, false), (false, true), (false, false)];
    assert_eq!(all.map(|(one, task)| ends(one, task)), [1, 1, 0, 0]);
}
