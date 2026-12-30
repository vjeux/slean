//! spec 044 FR39: a session ends as a `lean` process does at its `exit`: nobody waits for its tasks, what
//! they still do changes nothing outside, those that only wait never run, and the session gives back
//! what it holds. The task manager is global: started here with one standard worker, the tests take
//! turns.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use core::sync::atomic::{AtomicI32, AtomicUsize, Ordering};
use slean_rt_core::io::{lean_io_create_dir, lean_io_prim_handle_mk, lean_io_remove_file};
use slean_rt_core::lean::*;
use slean_rt_core::session::{self, Session, SessionLocal};
use slean_rt_core::task::{
    lean_init_task_manager_using, lean_io_promise_new, lean_io_promise_resolve, lean_task_map_core,
    lean_task_spawn_core,
};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Arc, Mutex, MutexGuard, Once};
use std::time::{Duration, Instant};

mod frame_stubs;

/// The time a test gives what should happen at once.
const SOON: Duration = Duration::from_secs(20);

/// One test at a time, the manager started.
fn turn() -> MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    static UP: Once = Once::new();
    let turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
    UP.call_once(|| {
        // SAFETY: once per process: the runtime's handle class and default streams.
        unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
        lean_init_task_manager_using(1);
    });
    turn
}

type Body = Box<dyn Fn() + Send + Sync>;

/// Runs the body and releases what the closure holds and got.
extern "C" fn call(
    body: *mut lean_object,
    held: *mut lean_object,
    arg: *mut lean_object,
) -> *mut lean_object {
    // SAFETY: `body` is the address of a leaked `Body` ([`closure`]); the other two are owned.
    unsafe {
        (*(lean_unbox(body) as *const Body))();
        lean_dec(held);
        lean_dec(arg);
    }
    lean_box(0)
}

/// A Lean function running `body`, which holds a reference to `held` until it runs or is freed.
fn closure(held: *mut lean_object, body: impl Fn() + Send + Sync + 'static) -> *mut lean_object {
    let body: *mut Body = Box::into_raw(Box::new(Box::new(body)));
    // SAFETY: a fresh closure of arity 3 with two fixed arguments: a scalar, and a new reference to the
    // live object `held`.
    unsafe {
        lean_inc(held);
        let c = lean_alloc_closure(call as *mut c_void, 3, 2);
        lean_closure_set(c, 0, lean_box(body as usize));
        lean_closure_set(c, 1, held);
        c
    }
}

/// A multi-threaded object of its own, whose references a test counts.
fn object() -> *mut lean_object {
    // SAFETY: a fresh constructor.
    unsafe {
        let o = lean_alloc_ctor(1, 0, 8);
        lean_ctor_set_usize(o, 0, 0);
        lean_mark_mt(o);
        o
    }
}

/// The reference count of the multi-threaded object `o`, read atomically.
fn refs(o: *mut lean_object) -> i32 {
    // SAFETY: a live object's header word, read as the atomic it is for a multi-threaded object.
    -unsafe { (*(o as *const AtomicI32)).load(Ordering::SeqCst) }
}

/// A promise nobody resolved, and a new reference to its task.
fn promise() -> (*mut lean_object, *mut lean_object) {
    // SAFETY: a fresh promise, whose task lives as long as it.
    unsafe {
        let p = lean_io_promise_new();
        lean_mark_mt(p);
        let t = (*lean_to_promise(p)).m_result as *mut lean_object;
        lean_inc(t);
        (p, t)
    }
}

/// `body` as a task on the value of `on`, whose reference it takes; `io`: as `IO.mapTask` makes it, alive
/// until it ran.
fn map(
    on: *mut lean_object,
    held: *mut lean_object,
    io: bool,
    body: impl Fn() + Send + Sync + 'static,
) -> *mut lean_object {
    // SAFETY: the owned function and task move into the new task.
    unsafe { lean_task_map_core(closure(held, body), on, 0, false, io) }
}

/// `body` as a task of its own, which nobody holds.
fn spawn(prio: u32, held: *mut lean_object, body: impl Fn() + Send + Sync + 'static) {
    // SAFETY: the owned function moves into the task (alive until it ran), whose reference is dropped.
    unsafe { lean_dec(lean_task_spawn_core(closure(held, body), prio, true)) }
}

/// A counter and what adds one to it.
fn counter() -> (Arc<AtomicUsize>, impl Fn() + Send + Sync + Clone + 'static) {
    let n = Arc::new(AtomicUsize::new(0));
    let m = n.clone();
    (n, move || {
        m.fetch_add(1, Ordering::SeqCst);
    })
}

/// A gate: what waits for it, and the sender that opens it for one.
fn gate() -> (Sender<()>, impl Fn() + Send + Sync + 'static) {
    let (tx, rx): (Sender<()>, Receiver<()>) = channel();
    let rx = Mutex::new(rx);
    (tx, move || {
        let _ = rx.lock().unwrap_or_else(|e| e.into_inner()).recv();
    })
}

/// Waits until `f` holds. (There's one thread for everything, which another one is meanwhile: spec 010 FR116.)
#[track_caller]
fn until(what: &str, f: impl Fn() -> bool) {
    let end = Instant::now() + SOON;
    let is_soon = slean_base::desks::rests(|| {
        while !f() && Instant::now() < end {
            std::thread::sleep(Duration::from_millis(1));
        }
        f()
    });
    assert!(is_soon, "not in {SOON:?}: {what}");
}

/// Ends `s` and lets go of it: no one waits.
#[track_caller]
fn end(s: Arc<Session>) {
    let start = Instant::now();
    s.end();
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "the end waited for a task: {:?}",
        start.elapsed()
    );
}

/// A new task that adds one to `ran` after 200 ms.
fn late(count: &(impl Fn() + Send + Sync + Clone + 'static)) -> *mut lean_object {
    let count = count.clone();
    let body = move || {
        std::thread::sleep(Duration::from_millis(200));
        count();
    };
    // SAFETY: the owned function moves into the task, on a thread of its own.
    unsafe { lean_task_spawn_core(closure(lean_box(0), body), 9, false) }
}

/// spec 044 FR5: a session waits for the tasks that the value of an `[init]` declaration holds, wherever they are
/// in it, as stock Lean's `mark_persistent` does: `lake build` lost what such a task printed. A value a
/// session only holds isn't waited for (the positive control).
#[test]
fn a_session_waits_for_the_tasks_of_an_init_value() {
    let _turn = turn();
    let (ran, count) = counter();
    // SAFETY: fresh objects, each reference moved into the next one.
    let value = || unsafe {
        let mapped = lean_task_map_core(closure(lean_box(0), || ()), late(&count), 0, false, false);
        let array = lean_alloc_array(1, 1);
        lean_array_set_core(array, 0, late(&count));
        let holds = lean_alloc_closure(call as *mut c_void, 3, 1);
        lean_closure_set(holds, 0, late(&count));
        let shared = lean_st_mk_ref(late(&count));
        lean_mark_mt(shared);
        let thunk = lean_mk_thunk(closure(lean_box(0), || ()));
        let on = closure(lean_box(0), || ());
        // (a thunk of a function that holds a task)
        lean_closure_set(on, 1, late(&count));
        lean_dec(thunk);
        let fields = [
            late(&count),
            mapped,
            array,
            holds,
            lean_st_mk_ref(late(&count)),
            shared,
            lean_mk_thunk(on),
        ];
        let o = lean_alloc_ctor(0, fields.len() as u32, 0);
        for (i, f) in fields.into_iter().enumerate() {
            lean_ctor_set(o, i as u32, f);
        }
        o as usize
    };
    let s = Session::new();
    s.run(|| {
        // SAFETY: owned values.
        unsafe { session::hold(value()) };
        assert_eq!(
            ran.load(Ordering::SeqCst),
            0,
            "a held value isn't waited for"
        );
        until("the held value's tasks", || ran.load(Ordering::SeqCst) == 7);
        // SAFETY: as above.
        unsafe { session::hold_init(value()) };
        assert_eq!(
            ran.load(Ordering::SeqCst),
            14,
            "a task of the value still runs"
        );
    })
    .unwrap();
    end(s);
}

/// spec 044 FR39: Lean forgets a file's snapshots at its end, with the promises they hold: the session
/// holds them until it ends, and tasks waiting for them (`IO.CancelToken`'s, in stock Lean's
/// `runFrontend`) kept it from ending: each module that left one took 600 s more. They never run, and the
/// session, its forgotten values, their closures and the tasks are freed.
#[test]
fn a_task_that_waits_for_a_forgotten_promise_never_runs() {
    let _turn = turn();
    let o = object();
    let (ran, count) = counter();
    let s = Session::new();
    s.run(|| {
        let (p, t) = promise();
        let first = map(t, o, false, count.clone());
        // SAFETY: a new reference to the task just made.
        unsafe { lean_inc(first) };
        // on the task that waits; and one nobody holds, as `IO.mapTask` leaves
        let second = map(first, o, false, count.clone());
        // SAFETY: as above.
        unsafe { lean_inc(second) };
        let third = map(second, o, true, count.clone());
        // SAFETY: owned references, each released or handed over once.
        unsafe {
            lean_dec(third);
            session::hold(p as usize);
            session::hold(first as usize);
            session::hold(second as usize);
        }
    })
    .unwrap();
    assert_eq!(refs(o), 4);
    let (_, freed, tasks) = session::census();
    assert_eq!(tasks, 3);
    end(s);
    until("the tasks' functions are freed", || refs(o) == 1);
    assert_eq!(ran.load(Ordering::SeqCst), 0, "a task that waited ran");
    assert_eq!(session::census().1, freed + 1, "the session is freed");
    assert_eq!(session::census().2, 0, "no task carries it");
}

/// spec 044 FR39: two tasks, each holding the promise the other waits for, which nothing else holds: they
/// never run either, and are freed.
#[test]
fn tasks_that_wait_for_each_other_s_promise_are_freed() {
    let _turn = turn();
    let o = object();
    let (ran, count) = counter();
    let s = Session::new();
    s.run(|| {
        let ((p, tp), (q, tq)) = (promise(), promise());
        let (a, b) = (count.clone(), count.clone());
        for (on, holds, body) in [(tp, q, a), (tq, p, b)] {
            // SAFETY: a pair holding the promise and a reference to `o`, both owned by it; the task's reference
            // dropped: the task holds itself until it ran.
            unsafe {
                lean_inc(o);
                let pair = lean_alloc_ctor(0, 2, 0);
                lean_ctor_set(pair, 0, holds);
                lean_ctor_set(pair, 1, o);
                lean_mark_mt(pair);
                let t = map(on, pair, true, body);
                lean_dec(pair);
                lean_dec(t);
            }
        }
    })
    .unwrap();
    assert_eq!(refs(o), 3);
    let freed = session::census().1;
    end(s);
    until("the tasks and their promises are freed", || refs(o) == 1);
    assert_eq!(ran.load(Ordering::SeqCst), 0, "a task that waited ran");
    assert_eq!(session::census().1, freed + 1, "the session is freed");
}

/// spec 044 FR39: a task still running at the end goes on, no one waiting for it, on the only standard
/// worker: another one runs the other sessions' tasks meanwhile, and none more once it ended. Its
/// effects are refused, and the session is freed with it.
#[test]
fn a_task_still_running_goes_on_without_effects_and_holds_up_nobody() {
    let _turn = turn();
    let o = object();
    let dir = std::env::temp_dir().join(format!("slean-session-end-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(dir.join("kept"), "x").unwrap();
    let (open, wait) = gate();
    let (started, start) = counter();
    let refused = Arc::new(Mutex::new(Vec::new()));
    let s = Session::new();
    s.run(|| {
        let (dir, refused) = (dir.clone(), refused.clone());
        spawn(0, o, move || {
            let effects = || {
                let path = |f: &str| slean_rt_core::lean::mk_string(&dir.join(f).to_string_lossy());
                // SAFETY: borrowed strings, owned results.
                let ok = |r: *mut lean_object| unsafe {
                    let ok = lean_io_result_is_ok(r);
                    lean_dec(r);
                    ok
                };
                // SAFETY: as above.
                unsafe {
                    [
                        ok(lean_io_prim_handle_mk(path("new"), 1)),
                        ok(lean_io_prim_handle_mk(path("kept"), 4)),
                        ok(lean_io_create_dir(path("sub"))),
                        ok(lean_io_remove_file(path("kept"))),
                        ok(lean_io_prim_handle_mk(path("kept"), 0)),
                    ]
                }
            };
            start();
            wait();
            refused.lock().unwrap().extend(effects());
        });
    })
    .unwrap();
    until("the task starts", || started.load(Ordering::SeqCst) == 1);
    let freed = session::census().1;
    end(s);
    assert_eq!(session::census().1, freed, "its task holds the session");
    // The process's own task runs beside it.
    let (ran, count) = counter();
    spawn(0, o, count);
    until("another task runs", || ran.load(Ordering::SeqCst) == 1);
    open.send(()).unwrap();
    until("the session is freed", || session::census().1 == freed + 1);
    // Files it would write, create or remove: refused; reading one: allowed.
    assert_eq!(*refused.lock().unwrap(), [false, false, false, false, true]);
    let left: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    assert_eq!(left, ["kept"]);
    std::fs::remove_dir_all(&dir).unwrap();
    // One worker again: of two tasks, the second starts once the first ended.
    let (open, wait) = gate();
    let (started, start) = counter();
    let wait = Arc::new(wait);
    for _ in 0..2 {
        let (start, wait) = (start.clone(), wait.clone());
        spawn(0, o, move || {
            start();
            wait();
        });
    }
    until("the first starts", || started.load(Ordering::SeqCst) == 1);
    std::thread::sleep(Duration::from_millis(200));
    assert_eq!(started.load(Ordering::SeqCst), 1, "two workers run");
    open.send(()).unwrap();
    until("the second starts", || started.load(Ordering::SeqCst) == 2);
    open.send(()).unwrap();
    until("the tasks are freed", || refs(o) == 1);
}

/// spec 044 FR9, FR39: what goes on after its session's end is told so when it asks, and not before that. (A module may leave tasks that add theorems for ever: `lake`
/// took more memory each second for as long as the build went on, until a Mac's system killed it.)
#[test]
fn what_goes_on_after_the_end_is_told_so() {
    let _turn = turn();
    let o = object();
    let (asked, ask) = counter();
    let s = Session::new();
    s.run(|| {
        for prio in [0, 9] {
            let ask = ask.clone();
            spawn(prio, o, move || {
                while slean_rt_core::task::lean_io_check_canceled() == 0 {
                    ask();
                    std::thread::sleep(Duration::from_millis(1));
                }
            });
        }
    })
    .unwrap();
    until("both ask again and again", || {
        asked.load(Ordering::SeqCst) > 100
    });
    let freed = session::census().1;
    end(s);
    until("both stop, and the session is freed", || {
        session::census().1 == freed + 1
    });
    until("the tasks are freed", || refs(o) == 1);
}

/// spec 044 FR39: tasks still queued at the end, and those a task makes or lets run after it, run on
/// threads of their own, never on the standard worker, which stays the others'.
#[test]
fn queued_tasks_run_beside_the_others() {
    let _turn = turn();
    let o = object();
    let (open, wait) = gate();
    let (open_queued, wait_queued) = gate();
    let wait_queued = Arc::new(wait_queued);
    let (started, start) = counter();
    let (ran, count) = counter();
    let s = Session::new();
    s.run(|| {
        // It takes the only worker; then it makes a task, and resolves a promise another waits for.
        let (p, t) = promise();
        let waits = map(t, o, true, count.clone());
        let p = p as usize;
        let count_made = count.clone();
        spawn(0, o, move || {
            start();
            wait();
            let made = count_made.clone();
            spawn(0, lean_box(0), made);
            // SAFETY: the promise, whose one reference this task has.
            unsafe {
                lean_dec(lean_io_promise_resolve(lean_box(0), p as *mut lean_object));
                lean_dec(p as *mut lean_object);
            }
        });
        // SAFETY: the task's reference: it holds itself until it ran.
        unsafe { lean_dec(waits) };
    })
    .unwrap();
    until("the first task starts", || {
        started.load(Ordering::SeqCst) == 1
    });
    s.run(|| {
        for _ in 0..3 {
            let (count, wait) = (count.clone(), wait_queued.clone());
            spawn(0, o, move || {
                count();
                wait();
            });
        }
    })
    .unwrap();
    std::thread::sleep(Duration::from_millis(100));
    assert_eq!(ran.load(Ordering::SeqCst), 0, "the worker is taken");
    let freed = session::census().1;
    end(s);
    until("the queued tasks run", || ran.load(Ordering::SeqCst) == 3);
    let (others, other) = counter();
    spawn(0, o, other);
    until("another task runs", || others.load(Ordering::SeqCst) == 1);
    open.send(()).unwrap();
    until("the made and the let run", || {
        ran.load(Ordering::SeqCst) == 5
    });
    assert_eq!(session::census().1, freed, "its tasks hold the session");
    for _ in 0..3 {
        open_queued.send(()).unwrap();
    }
    until("the session is freed", || session::census().1 == freed + 1);
    until("the tasks are freed", || refs(o) == 1);
}

/// spec 044 FR39: Lake's own session (a program whose `main` returned) waits for its tasks that are queued
/// or run, and not for one that waits for a promise.
#[test]
fn waiting_for_a_session_s_tasks_leaves_out_those_that_wait() {
    let _turn = turn();
    let o = object();
    let (ran, count) = counter();
    let s = Session::new();
    s.run(|| {
        let (p, t) = promise();
        // SAFETY: owned references: the promise kept by the session, the task by itself.
        unsafe {
            session::hold(p as usize);
            lean_dec(map(t, o, true, || unreachable!("nobody resolves it")));
        }
        for prio in [0, 0, 9] {
            let count = count.clone();
            spawn(prio, o, move || {
                std::thread::sleep(Duration::from_millis(100));
                count();
            });
        }
    })
    .unwrap();
    assert!(!s.wait_idle(Some(Duration::from_millis(10))));
    assert!(s.wait_idle(None));
    assert_eq!(ran.load(Ordering::SeqCst), 3, "the tasks that run end");
    end(s);
    until("the tasks are freed", || refs(o) == 1);
}

/// spec 044 FR47: the thread that ends a session doesn't free what the session held, nor what its tasks did that never ran:
/// a module's answer waits for that thread, which freed the module's whole environment first.
#[test]
fn what_a_session_held_is_freed_by_another_thread() {
    let _turn = turn();
    /// The threads that freed one of them.
    static BY: Mutex<Vec<std::thread::ThreadId>> = Mutex::new(Vec::new());
    unsafe extern "C-unwind" fn finalize(_: *mut c_void) {
        std::thread::sleep(Duration::from_secs(1));
        BY.lock().unwrap().push(std::thread::current().id());
    }
    unsafe extern "C-unwind" fn nothing(_: *mut c_void, _: *mut lean_object) {}
    let class = lean_register_external_class(Some(finalize), Some(nothing));
    // SAFETY: a fresh external object without data.
    let slow = || unsafe { lean_alloc_external(class, core::ptr::null_mut()) };
    let (p, never) = promise();
    let s = Session::new();
    s.run(|| {
        let held = slow();
        // SAFETY: the object's one reference is the session's from here on; the closure has one of its own to the other.
        unsafe {
            lean_mark_mt(held);
            session::hold(held as usize);
            let waits = slow();
            lean_dec(map(never, waits, true, || {
                unreachable!("its promise is never kept")
            }));
            lean_dec(waits);
        }
    })
    .unwrap();
    let start = Instant::now();
    end(s);
    assert!(
        start.elapsed() < Duration::from_millis(900),
        "it freed them"
    );
    let by = || BY.lock().unwrap().clone();
    until("both were freed", || by().len() == 2);
    assert!(!by().contains(&std::thread::current().id()));
    // SAFETY: the promise, this test's.
    unsafe { lean_dec(p) };
}

/// spec 044 FR47: what a session leaves isn't freed where its last task ends, under the task manager's
/// lock: there a promise that a local of the session kept took that lock again, and every task of the
/// process waited for good.
#[test]
fn a_session_freed_by_its_last_task_frees_no_promise_there() {
    let _turn = turn();
    /// Keeps a promise, by its address.
    #[derive(Default)]
    struct Keeps(AtomicUsize);
    impl Drop for Keeps {
        fn drop(&mut self) {
            // SAFETY: the reference it keeps, released once.
            unsafe { lean_dec(*self.0.get_mut() as *mut lean_object) };
        }
    }
    static LOCAL: SessionLocal<Keeps> = SessionLocal::new();
    let (p, task) = promise();
    let (open, wait) = gate();
    let s = Session::new();
    s.run(|| {
        LOCAL.get().0.store(p as usize, Ordering::SeqCst);
        spawn(0, lean_box(0), wait);
    })
    .unwrap();
    // the task has the last reference to the session
    drop(s);
    assert_eq!(refs(task), 2);
    open.send(()).unwrap();
    until("the promise was freed", || refs(task) == 1);
    let (ran, count) = counter();
    spawn(0, lean_box(0), count);
    until("another task ran", || ran.load(Ordering::SeqCst) == 1);
    // SAFETY: the reference `promise` gave.
    unsafe { lean_dec(task) };
}
