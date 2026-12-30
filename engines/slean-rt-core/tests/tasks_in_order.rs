//! spec 010 FR107: whoever sees a task's end finds all that it set free queued before anything of his own: Lean's manager stores the value and
//! queues them with its lock held once, and its worker takes its next task before it gives that lock back. So a task that keeps its worker
//! while it waits in a loop for another one that was ready before it always gets there. Most rounds here would never end otherwise.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::lean_task_spawn_core;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Object = *mut lean_object;

/// A task of its own, or one that waits for another.
#[derive(Clone, Copy)]
struct Task(Object);
// SAFETY: a task belongs to whichever thread has it.
unsafe impl Send for Task {}

const SYNC: u32 = u32::MAX;
const DEDICATED: u32 = 9;
const HIGHEST: u32 = 8;

type Body = Box<dyn FnOnce() -> usize + Send>;

/// A closure that calls `body` once with whatever it's given.
fn closure(body: impl FnOnce() -> usize + Send + 'static) -> Object {
    extern "C" fn call(body: Object, _: Object) -> Object {
        // SAFETY: the box made below, taken by the one call.
        lean_box(unsafe {
            Box::from_raw(lean_unbox_usize(body) as *mut Body)
        }())
    }
    // SAFETY: a fresh closure of arity 2 with its first argument, a number.
    unsafe {
        let c = lean_alloc_closure(call as *mut c_void, 2, 1);
        let body: Body = Box::new(body);
        lean_closure_set(c, 0, lean_box_usize(Box::into_raw(Box::new(body)) as usize));
        c
    }
}

fn spawn(prio: u32, body: impl FnOnce() -> usize + Send + 'static) -> Task {
    // SAFETY: a fresh closure, moved into the task.
    Task(unsafe { lean_task_spawn_core(closure(body), prio, false) })
}

/// The task of `body` once `t` has ended, which stays the caller's.
fn map(t: Task, prio: u32, body: impl FnOnce() -> usize + Send + 'static) -> Task {
    // SAFETY: a live task, used once more; a fresh closure, moved into the new one.
    unsafe {
        lean_inc(t.0);
        let prio = if prio == SYNC {
            (0, true)
        } else {
            (prio, false)
        };
        Task(lean_task_map_core(
            closure(body),
            t.0,
            prio.0,
            prio.1,
            false,
        ))
    }
}

/// What the task gives in the end; it's released.
fn value(t: Task) -> usize {
    // SAFETY: an owned task whose value is a number.
    unsafe { lean_unbox(lean_task_get_own(t.0)) }
}

const WAITING: u8 = 0;
const ENDED: u8 = 2;

fn state(t: Task) -> u8 {
    // SAFETY: a live task.
    unsafe { slean_rt_core::task::lean_io_get_task_state_core(t.0) }
}

fn has_ended(t: Task) -> bool {
    state(t) == ENDED
}

/// Waits in a loop until `flag` is set, for a time that no round needs: whether it was.
fn spins(flag: &AtomicBool) -> usize {
    let since = Instant::now();
    while !flag.load(Ordering::Acquire) {
        if since.elapsed() > Duration::from_secs(20) {
            return 0;
        }
        std::hint::spin_loop();
    }
    1
}

/// What ends, and how it's seen.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Ends {
    Task,
    Sync,
    Dedicated,
    Bind,
    Promise,
}
#[derive(Clone, Copy, Debug)]
enum Sees {
    Asks,
    Waits,
}

/// All workers but one are taken for good. Something ends, which sets `a` free; whoever sees that end queues `b`, which waits in a loop for `a`.
fn one_that_was_free_before(workers: usize, ends: Ends, sees: Sees, prio: u32) -> bool {
    let flag = || Arc::new(AtomicBool::new(false));
    let (ran, gate, over) = (flag(), flag(), flag());
    let busy: Vec<Task> = (1..workers)
        .map(|_| {
            let over = over.clone();
            spawn(0, move || {
                while !over.load(Ordering::Acquire) {
                    std::hint::spin_loop();
                }
                0
            })
        })
        .collect();
    let g = {
        let gate = gate.clone();
        spawn(0, move || spins(&gate))
    };
    let promise = {
        // SAFETY: a fresh promise, shared.
        unsafe {
            let p = lean_io_promise_new();
            lean_mark_mt(p);
            p
        }
    };
    let t = match ends {
        Ends::Task => map(g, 0, || 1),
        Ends::Sync => map(g, SYNC, || 1),
        Ends::Dedicated => map(g, DEDICATED, || 1),
        // SAFETY: owned references, moved into the call.
        Ends::Bind => unsafe {
            extern "C" fn next(_: Object) -> Object {
                spawn(0, || 1).0
            }
            lean_inc(g.0);
            let next = lean_alloc_closure(next as *mut c_void, 1, 0);
            Task(lean_task_bind_core(g.0, next, 0, false, false))
        },
        // SAFETY: a live promise, lent for its task.
        Ends::Promise => Task(unsafe { lean_io_promise_result_opt(promise) }),
    };
    let a = {
        let ran = ran.clone();
        map(t, 0, move || {
            ran.store(true, Ordering::Release);
            1
        })
    };
    // SAFETY (each): the task is used by another thread, or here, while this one has it.
    unsafe { lean_inc(t.0) };
    let ran_yet = ran.clone();
    let seen = move || {
        let t = t;
        match sees {
            Sees::Asks => {
                while !has_ended(t) {
                    std::hint::spin_loop();
                }
                unsafe { lean_dec(t.0) };
            }
            Sees::Waits => unsafe { lean_dec(lean_task_get_own(t.0)) },
        }
        value(spawn(prio, move || spins(&ran_yet))) == 1
    };
    gate.store(true, Ordering::Release);
    let is_right = if ends == Ends::Promise {
        let sees_it = std::thread::spawn(seen);
        // SAFETY: a live promise, resolved once.
        unsafe { lean_dec(lean_io_promise_resolve(lean_box(0), promise)) };
        sees_it.join().unwrap()
    } else {
        seen()
    };
    over.store(true, Ordering::Release);
    // SAFETY: owned references, released.
    unsafe {
        lean_dec(t.0);
        lean_dec(promise);
    }
    value(g);
    value(a);
    for t in busy {
        value(t);
    }
    is_right
}

/// `a`, on the only worker that's free, starts `t` and `b`, waits for `t` and then in a loop for `b`: `t`'s worker has `b` by then.
fn one_that_the_worker_takes_next(workers: usize) -> bool {
    let over = Arc::new(AtomicBool::new(false));
    let busy: Vec<Task> = (1..workers)
        .map(|_| {
            let over = over.clone();
            spawn(0, move || {
                while !over.load(Ordering::Acquire) {
                    std::hint::spin_loop();
                }
                0
            })
        })
        .collect();
    let a = spawn(0, || {
        let ran = Arc::new(AtomicBool::new(false));
        let t = spawn(0, || 1);
        let sets = ran.clone();
        let b = spawn(0, move || {
            sets.store(true, Ordering::Release);
            1
        });
        value(t);
        let right = spins(&ran);
        value(b);
        right
    });
    let is_right = value(a) == 1;
    over.store(true, Ordering::Release);
    for t in busy {
        value(t);
    }
    is_right
}

/// `t` sets two `sync` tasks free. Whoever waited for `t` goes on when the first of them has ended, and the second one waits for that in a loop.
fn one_that_waits_goes_on_beside_a_sync_task() -> bool {
    let flag = || Arc::new(AtomicBool::new(false));
    let (went_on, gate) = (flag(), flag());
    let t = {
        let gate = gate.clone();
        spawn(0, move || spins(&gate))
    };
    let waits = went_on.clone();
    let x = map(t, SYNC, move || spins(&waits));
    // (what was added last runs first)
    let s = map(t, SYNC, || 1);
    // SAFETY: the other thread has a reference of its own.
    unsafe { lean_inc(t.0) };
    let waiter = std::thread::spawn(move || {
        value(t);
        went_on.store(true, Ordering::Release);
    });
    // (it surely waits by then)
    std::thread::sleep(Duration::from_millis(2));
    gate.store(true, Ordering::Release);
    let is_right = value(x) == 1;
    waiter.join().unwrap();
    value(s);
    value(t);
    is_right
}

/// The `sync` task `s` begins in the same step in which the end of `t`, before it, can be seen: whoever finds `s` begun finds `t` ended, and the
/// other way round. `asks_s`: which of the two he asks for first.
fn a_sync_task_begins_with_the_end_before_it(asks_s: bool) -> bool {
    let flag = || Arc::new(AtomicBool::new(false));
    let (gate, over) = (flag(), flag());
    let t = {
        let gate = gate.clone();
        spawn(0, move || spins(&gate))
    };
    let s = {
        let over = over.clone();
        map(t, SYNC, move || spins(&over))
    };
    gate.store(true, Ordering::Release);
    let is_right = if asks_s {
        while state(s) == WAITING {}
        has_ended(t)
    } else {
        while !has_ended(t) {}
        state(s) != WAITING
    };
    over.store(true, Ordering::Release);
    value(s);
    value(t);
    is_right
}

/// Chains of tasks, one more than there are workers, so that what's queued begins soon: each link queues `b` and then `c`, asks for the state of
/// `c` and then of `b` until `c` has begun, and queues the next link. Tasks begin in the order in which they were queued, the more urgent ones
/// first: whoever finds `c` begun never finds `b` waiting, which is as urgent or more. (Every other link lets go of the two before they have
/// begun: they never run, and that goes into the numbers that such an answer is worked out from.)
fn who_was_queued_first_begins_first(workers: usize) -> bool {
    static WRONG: AtomicBool = AtomicBool::new(false);
    static LEFT: AtomicUsize = AtomicUsize::new(0);
    fn link(n: usize) -> usize {
        let (b, c) = (
            spawn(if n % 4 < 2 { 0 } else { HIGHEST }, || 1),
            spawn(0, || 1),
        );
        for _ in 0..if n % 2 == 0 { 200 } else { 2 } {
            if state(c) == WAITING {
                continue;
            }
            if state(b) == WAITING {
                WRONG.store(true, Ordering::SeqCst);
            }
            break;
        }
        for t in [b, c] {
            // SAFETY: the task's only reference.
            unsafe { lean_dec(t.0) };
        }
        if n > 0 {
            goes_on(n - 1);
        } else {
            LEFT.fetch_sub(1, Ordering::SeqCst);
        }
        0
    }
    fn goes_on(n: usize) {
        // SAFETY: a new task that keeps itself: its only reference is given to that.
        unsafe { lean_dec(lean_task_spawn_core(closure(move || link(n)), 0, true)) };
    }
    LEFT.store(workers + 1, Ordering::SeqCst);
    (0..=workers).for_each(|_| goes_on(400 / (workers + 1)));
    while LEFT.load(Ordering::SeqCst) > 0 {
        std::thread::sleep(Duration::from_micros(50));
    }
    !WRONG.load(Ordering::SeqCst)
}

/// Every worker's task waits for a promise, and then in a loop for `last`. The others that run in their places end at one moment, `last` mapped on one of
/// them, and the promise is resolved right after. Lean's worker goes from that one straight to `last`. A thread that left it to another one would leave it
/// for good: those that waited have their places again.
fn one_that_comes_as_others_end(workers: usize) -> bool {
    let ran = Arc::new(AtomicBool::new(false));
    let there = Arc::new(AtomicUsize::new(0));
    // SAFETY: a fresh promise, shared, and lent for its task.
    let (promise, resolved) = unsafe {
        let p = lean_io_promise_new();
        lean_mark_mt(p);
        (p, Task(lean_io_promise_result_opt(p)))
    };
    let wait: Vec<Task> = (0..workers)
        .map(|_| {
            // SAFETY: the task has a reference of its own.
            unsafe { lean_inc(resolved.0) };
            let ran = ran.clone();
            spawn(0, move || {
                let resolved = resolved;
                // SAFETY: that one.
                unsafe { lean_dec(lean_task_get_own(resolved.0)) };
                spins(&ran)
            })
        })
        .collect();
    let end: Vec<Task> = (0..workers)
        .map(|_| {
            let there = there.clone();
            spawn(0, move || {
                there.fetch_add(1, Ordering::SeqCst);
                while there.load(Ordering::SeqCst) <= workers {
                    std::hint::spin_loop();
                }
                1
            })
        })
        .collect();
    let sets = ran.clone();
    let last = map(end[0], 0, move || {
        sets.store(true, Ordering::Release);
        1
    });
    // (now they may end)
    there.fetch_add(1, Ordering::SeqCst);
    // SAFETY: `end[0]` is this thread's, and a live promise is resolved once; then its references go.
    unsafe {
        lean_task_get(end[0].0);
        lean_dec(lean_io_promise_resolve(lean_box(0), promise));
        lean_dec(resolved.0);
        lean_dec(promise);
    }
    let is_right = wait.into_iter().fold(true, |all, t| all & (value(t) == 1));
    end.into_iter().for_each(|t| {
        value(t);
    });
    value(last);
    is_right
}

/// A thread that is no worker queues one task after the other, each at a moment when the workers have just run out of work and are about to
/// sleep, `pause` after the last one's end: none is left lying.
fn one_queued_as_the_workers_go_to_sleep(pause: Duration) -> bool {
    let since = Instant::now();
    while since.elapsed() < pause {
        std::hint::spin_loop();
    }
    let t = spawn(0, || 1);
    let since = Instant::now();
    while !has_ended(t) {
        if since.elapsed() > Duration::from_secs(20) {
            return false;
        }
        std::hint::spin_loop();
    }
    value(t) == 1
}

/// The number of workers comes from outside: the task manager is the process's, so each number has a process of its own.
const WORKERS: &str = "SLEAN_TEST_TASKS_IN_ORDER";

fn rounds(workers: usize) {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    // fits: a small number
    slean_rt_core::task::lean_init_task_manager_using(workers as u32);
    const ROUNDS: usize = 200;
    let mut wrong = Vec::new();
    let mut asks = |what: String, round: &dyn Fn() -> bool| {
        if let Some(i) = (0..ROUNDS).find(|_| !round()) {
            wrong.push(format!("{what}: round {i}"));
        }
    };
    for ends in [
        Ends::Task,
        Ends::Sync,
        Ends::Dedicated,
        Ends::Bind,
        Ends::Promise,
    ] {
        for sees in [Sees::Asks, Sees::Waits] {
            for prio in [0, HIGHEST] {
                // (only a worker takes its next task before others can queue one: beside another thread's end, a higher priority may win, as
                // in Lean)
                if prio == HIGHEST && matches!(ends, Ends::Dedicated | Ends::Promise) {
                    continue;
                }
                asks(format!("{ends:?}, {sees:?}, priority {prio}"), &|| {
                    one_that_was_free_before(workers, ends, sees, prio)
                });
            }
        }
    }
    asks("the worker's next".into(), &|| {
        one_that_the_worker_takes_next(workers)
    });
    asks(
        "beside a sync task".into(),
        &one_that_waits_goes_on_beside_a_sync_task,
    );
    for asks_s in [true, false] {
        asks(format!("a sync task's state, it first: {asks_s}"), &|| {
            (0..50).all(|_| a_sync_task_begins_with_the_end_before_it(asks_s))
        });
    }
    asks("the later one had begun first".into(), &|| {
        who_was_queued_first_begins_first(workers)
    });
    asks("mapped on one of those that end".into(), &|| {
        (0..20).all(|_| one_that_comes_as_others_end(workers))
    });
    let mut n = 0;
    let n = std::cell::RefCell::new(&mut n);
    asks("as the workers go to sleep".into(), &|| {
        (0..100).all(|_| {
            **n.borrow_mut() += 1;
            one_queued_as_the_workers_go_to_sleep(Duration::from_nanos(**n.borrow() * 37 % 60_000))
        })
    });
    assert!(wrong.is_empty(), "with {workers} workers: {wrong:#?}");
}

/// spec 010 FR107: a task that waits in a loop for one that was free before it gets there: whatever ended (a task, a `sync` one, one with a
/// thread of its own, a `bind`, a promise), however its end was seen, and with 1, 2, 3 and 16 workers of which all but one are taken for good.
/// And tasks are seen to begin in the order in which they were queued.
#[test]
fn whoever_sees_an_end_comes_behind_what_it_set_free() {
    if let Some(workers) = std::env::var(WORKERS).ok().and_then(|n| n.parse().ok()) {
        return rounds(workers);
    }
    let children = [1, 2, 3, 16].map(|workers: usize| {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        child.args([
            "--exact",
            "whoever_sees_an_end_comes_behind_what_it_set_free",
            "--nocapture",
        ]);
        child.env(WORKERS, workers.to_string());
        child.stdout(std::process::Stdio::piped());
        child.stderr(std::process::Stdio::piped());
        (workers, child.spawn().unwrap())
    });
    for (workers, child) in children {
        let ran = child.wait_with_output().unwrap();
        let said = String::from_utf8_lossy(&ran.stderr).into_owned();
        assert!(
            ran.status.success(),
            "{workers} workers: {}\n{said}",
            ran.status
        );
    }
}
