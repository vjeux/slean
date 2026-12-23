//! spec 010 FR77: how many tasks have a worker at once, whose they are deciding it: a program's
//! and Lake's own have the manager's workers, and a module's have the workers its `lean` has in
//! stock Lean. Its own process: the task manager is global, made here with 2 workers.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::object::lean_dbg_sleep;
use slean_rt_core::session::Session;
use slean_rt_core::task::{
    blocking, keep_or_init_task_manager, lean_init_task_manager_using, lean_task_spawn_core,
};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

const WORKERS: usize = 2;

/// The tasks that have a worker now, and the most at once.
static NOW: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);
/// Set when the tasks that go on until then may end.
static RELEASE: AtomicBool = AtomicBool::new(false);
/// Set by a task of another session, and by the one a `Task.get` in `blocking` waits for.
static OTHER: AtomicBool = AtomicBool::new(false);
static NESTED: AtomicBool = AtomicBool::new(false);

type Body = extern "C" fn(*mut lean_object) -> *mut lean_object;

fn starts() {
    MOST.fetch_max(NOW.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
}

extern "C" fn sleeps(_unit: *mut lean_object) -> *mut lean_object {
    extern "C" fn nothing(_unit: *mut lean_object) -> *mut lean_object {
        lean_box(0)
    }
    starts();
    while !RELEASE.load(Ordering::SeqCst) {
        // SAFETY: a fresh closure of arity 1.
        unsafe { lean_dbg_sleep(5, lean_alloc_closure(nothing as *mut c_void, 1, 0)) };
    }
    NOW.fetch_sub(1, Ordering::SeqCst);
    lean_box(1)
}

/// (a sleep that the runtime doesn't see, as a target's program that nothing ends is to Lake's
/// own task)
extern "C" fn goes_on(_unit: *mut lean_object) -> *mut lean_object {
    starts();
    while !RELEASE.load(Ordering::SeqCst) {
        std::thread::sleep(Duration::from_millis(5));
    }
    NOW.fetch_sub(1, Ordering::SeqCst);
    lean_box(1)
}

extern "C" fn other(_unit: *mut lean_object) -> *mut lean_object {
    OTHER.store(true, Ordering::SeqCst);
    lean_box(1)
}

extern "C" fn nested(_unit: *mut lean_object) -> *mut lean_object {
    NESTED.store(true, Ordering::SeqCst);
    lean_box(1)
}

/// A task of its own session queued, then waited for inside `blocking`.
extern "C" fn gets_in_blocking(_unit: *mut lean_object) -> *mut lean_object {
    let t = spawn(nested) as usize;
    blocking(|| get(t as *mut lean_object));
    lean_box(1)
}

fn spawn(f: Body) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

fn get(t: *mut lean_object) -> usize {
    // SAFETY: a task spawned above, its value a scalar.
    lean_unbox(unsafe { lean_task_get_own(t) })
}

/// Waits until `f` holds.
#[track_caller]
fn until(what: &str, f: impl Fn() -> bool) {
    let end = Instant::now() + Duration::from_secs(20);
    while !f() {
        assert!(Instant::now() < end, "not in 20 s: {what}");
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// `n` tasks of `session` (none: the process's own), let go once `most` of them have a worker:
/// the most that ever had one at once.
fn most_of(session: Option<&Arc<Session>>, n: usize, most: usize, f: Body) -> usize {
    NOW.store(0, Ordering::SeqCst);
    MOST.store(0, Ordering::SeqCst);
    RELEASE.store(false, Ordering::SeqCst);
    let spawn_them = || (0..n).map(|_| spawn(f) as usize).collect::<Vec<_>>();
    let tasks = match session {
        Some(s) => s.run(spawn_them).unwrap(),
        None => spawn_them(),
    };
    until("the tasks that may run do", || {
        NOW.load(Ordering::SeqCst) == most
    });
    // (and no more of them starts)
    std::thread::sleep(Duration::from_millis(150));
    assert_eq!(MOST.load(Ordering::SeqCst), most);
    RELEASE.store(true, Ordering::SeqCst);
    for t in tasks {
        assert_eq!(get(t as *mut lean_object), 1);
    }
    MOST.load(Ordering::SeqCst)
}

/// A module's session, whose shell asks for `n` workers (`-j`).
fn module(n: usize) -> (Arc<Session>, usize) {
    let s = Session::new();
    s.run(|| keep_or_init_task_manager(n as u32, true)).unwrap();
    (s, n)
}

/// spec 010 FR77: a program's tasks have its 2 workers, asleep or not, as in stock Lean, and
/// Lake's own jobs still have those 2 after a module ran in the process (40 jobs that each wait
/// for a program were 40 programs at once, where stock Lean has 2). A module's tasks asleep have
/// the workers its `lean` has: what `-j` says, neither the manager's 2 nor the machine's, and
/// those of a module that has its workers hold up no other session's task queued behind them.
/// Where Lake's own tasks hold every seat and none ends, a module's task runs beside them in the
/// end. A `Task.get` inside `blocking` counts against neither, as one outside it does.
#[test]
fn a_module_has_no_more_tasks_at_once_than_in_stock_lean() {
    lean_init_task_manager_using(WORKERS as u32);
    assert_eq!(most_of(None, 40, WORKERS, sleeps), WORKERS);
    let (many, n) = module(6);
    assert_eq!(most_of(Some(&many), 500, n, sleeps), n);
    let lake = Session::new();
    assert_eq!(most_of(Some(&lake), 40, WORKERS, sleeps), WORKERS);
    let (few, n) = module(2);
    assert_eq!(most_of(Some(&few), 40, n, sleeps), n);

    // A module that has its workers, with more of its tasks queued, and another module's task
    // behind those.
    let (full, n) = module(1);
    NOW.store(0, Ordering::SeqCst);
    RELEASE.store(false, Ordering::SeqCst);
    let tasks = full
        .run(|| {
            (0..n + 5)
                .map(|_| spawn(sleeps) as usize)
                .collect::<Vec<_>>()
        })
        .unwrap();
    until("the module has its workers", || {
        NOW.load(Ordering::SeqCst) == n
    });
    let (behind, _) = module(2);
    let t = behind.run(|| spawn(other) as usize).unwrap();
    until("another module's task runs", || {
        OTHER.load(Ordering::SeqCst)
    });
    assert_eq!(get(t as *mut lean_object), 1);
    RELEASE.store(true, Ordering::SeqCst);
    for t in tasks {
        assert_eq!(get(t as *mut lean_object), 1);
    }

    // Lake's own tasks on every seat, none of them ending, and a module's task queued.
    OTHER.store(false, Ordering::SeqCst);
    NOW.store(0, Ordering::SeqCst);
    RELEASE.store(false, Ordering::SeqCst);
    let tasks = lake
        .run(|| {
            (0..WORKERS)
                .map(|_| spawn(goes_on) as usize)
                .collect::<Vec<_>>()
        })
        .unwrap();
    until("Lake's tasks run", || NOW.load(Ordering::SeqCst) == WORKERS);
    let start = Instant::now();
    let t = behind.run(|| spawn(other) as usize).unwrap();
    until("a module's task runs beside Lake's", || {
        OTHER.load(Ordering::SeqCst)
    });
    assert!(
        start.elapsed() >= Duration::from_millis(900),
        "{:?}",
        start.elapsed()
    );
    assert_eq!(get(t as *mut lean_object), 1);
    RELEASE.store(true, Ordering::SeqCst);
    for t in tasks {
        assert_eq!(get(t as *mut lean_object), 1);
    }

    // (its session's only worker is the task that waits in `blocking`)
    let t = full.run(|| spawn(gets_in_blocking) as usize).unwrap();
    assert_eq!(get(t as *mut lean_object), 1);
    assert!(NESTED.load(Ordering::SeqCst));

    // `-j` naming the processors this process may use is still `-j`, not the machine's; and
    // `-j0` has no manager of its own, so a task runs where it is made.
    let cpus = std::thread::available_parallelism().map_or(1, usize::from);
    let (named, n) = module(cpus);
    assert_eq!(most_of(Some(&named), cpus + 5, n, sleeps), n);
    OTHER.store(false, Ordering::SeqCst);
    let (none, _) = module(0);
    let t = none.run(|| spawn(other) as usize).unwrap();
    assert!(
        OTHER.load(Ordering::SeqCst),
        "a `-j0` task didn't run at once"
    );
    assert_eq!(get(t as *mut lean_object), 1);
}
