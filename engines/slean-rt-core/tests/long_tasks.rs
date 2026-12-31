//! spec 010 FR33, FR77: on a task manager that modules run on, a task that goes on for ever holds up no other,
//! however few workers there are. Its own process: the task manager is global, made here with one
//! worker.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::mutex::{lean_io_basemutex_lock, lean_io_basemutex_new};
use slean_rt_core::object::{lean_dbg_sleep, lean_mark_persistent};
use slean_rt_core::session::Session;
use slean_rt_core::task::{
    keep_or_init_task_manager, lean_init_task_manager_using, lean_task_spawn_core,
};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Body = extern "C" fn(*mut lean_object) -> *mut lean_object;

/// Set by the last task: the others go on until then.
static LAST_RAN: AtomicBool = AtomicBool::new(false);
/// The short tasks that run now, and the most at once.
static NOW: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);

extern "C" fn computes_until_the_last(_unit: *mut lean_object) -> *mut lean_object {
    while !LAST_RAN.load(Ordering::SeqCst) {
        std::hint::spin_loop();
    }
    lean_box(1)
}

extern "C" fn sleeps_until_the_last(_unit: *mut lean_object) -> *mut lean_object {
    extern "C" fn nothing(_unit: *mut lean_object) -> *mut lean_object {
        lean_box(0)
    }
    while !LAST_RAN.load(Ordering::SeqCst) {
        // SAFETY: a fresh closure of arity 1.
        unsafe { lean_dbg_sleep(20, lean_alloc_closure(nothing as *mut c_void, 1, 0)) };
    }
    lean_box(1)
}

/// (naps longer than all the short tasks take)
extern "C" fn sleeps_for_ever(_unit: *mut lean_object) -> *mut lean_object {
    extern "C" fn nothing(_unit: *mut lean_object) -> *mut lean_object {
        lean_box(0)
    }
    loop {
        // SAFETY: a fresh closure of arity 1.
        unsafe { lean_dbg_sleep(2000, lean_alloc_closure(nothing as *mut c_void, 1, 0)) };
    }
}

extern "C" fn computes_for_ever(_unit: *mut lean_object) -> *mut lean_object {
    loop {
        std::hint::spin_loop();
    }
}

/// A mutex that is taken for good.
static TAKEN: AtomicUsize = AtomicUsize::new(0);

extern "C" fn waits_for_ever(_unit: *mut lean_object) -> *mut lean_object {
    // SAFETY: a mutex that is never freed.
    unsafe { lean_io_basemutex_lock(TAKEN.load(Ordering::SeqCst) as *mut lean_object) };
    unreachable!("nobody gives it back")
}

extern "C" fn last(_unit: *mut lean_object) -> *mut lean_object {
    LAST_RAN.store(true, Ordering::SeqCst);
    lean_box(1)
}

extern "C" fn short(_unit: *mut lean_object) -> *mut lean_object {
    MOST.fetch_max(NOW.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
    std::thread::sleep(Duration::from_millis(2));
    NOW.fetch_sub(1, Ordering::SeqCst);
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

/// How long it takes until a task queued after `these` has run; then `these` have ended too.
fn last_after(these: &[Body]) -> Duration {
    LAST_RAN.store(false, Ordering::SeqCst);
    let start = Instant::now();
    let tasks: Vec<_> = these.iter().map(|&f| spawn(f)).collect();
    assert_eq!(get(spawn(last)), 1);
    let took = start.elapsed();
    assert!(tasks.into_iter().all(|t| get(t) == 1));
    took
}

/// How long a hundred short tasks take, of which `most` run at once.
fn a_hundred(most: usize) -> Duration {
    MOST.store(0, Ordering::SeqCst);
    let start = Instant::now();
    let shorts: Vec<_> = (0..100).map(|_| spawn(short)).collect();
    assert_eq!(shorts.into_iter().map(get).sum::<usize>(), 100);
    assert_eq!(MOST.load(Ordering::SeqCst), most);
    start.elapsed()
}

/// spec 010 FR33: Lake's manager keeps its one worker when a module's shell starts, whatever number that shell
/// would take: short tasks run one after the other.
/// spec 010 FR77: a task that sleeps until one queued after it has run lets it run at once, and so does
/// one that waits for a mutex which nobody gives back. One that computes holds it up, but not for
/// good: when none was taken for the time given, one more runs; and one that computes for ever
/// holds up the first of a hundred, not each of them. (Each of these held up what was queued for
/// ever: a `lake build` with `LEAN_NUM_THREADS=1`, or on one processor, did not end.) Nor does one that
/// sleeps on after its module has ended.
#[test]
fn what_never_ends_holds_up_no_other() {
    lean_init_task_manager_using(1);
    keep_or_init_task_manager(64, true);
    // (a sleep takes longer than asked, on macOS most)
    let alone = a_hundred(1);
    // (well below a second)
    let at_once = Duration::from_millis(900);
    let took = last_after(&[sleeps_until_the_last; 3].map(|f| f as Body));
    assert!(took < at_once, "{took:?}");
    // SAFETY: a new mutex, taken here for good.
    unsafe {
        let mutex = lean_io_basemutex_new();
        lean_mark_persistent(mutex);
        lean_io_basemutex_lock(mutex);
        TAKEN.store(mutex as usize, Ordering::SeqCst);
    }
    spawn(waits_for_ever);
    let took = last_after(&[]);
    assert!(took < at_once, "{took:?}");
    // of a module that has ended
    let module = Session::new();
    assert!(module.run(|| _ = spawn(sleeps_for_ever)).is_ok());
    module.end();
    let took = a_hundred(1);
    assert!(took < alone + at_once, "{took:?}, and {alone:?} alone");
    let took = last_after(&[
        computes_until_the_last,
        sleeps_until_the_last,
        computes_until_the_last,
    ]);
    assert!(took >= Duration::from_secs(2), "{took:?}");
    assert!(took < Duration::from_secs(30), "{took:?}");
    spawn(computes_for_ever);
    let took = a_hundred(1);
    assert!(took >= Duration::from_secs(1), "{took:?}");
    assert!(took < Duration::from_secs(30), "{took:?}");
}
