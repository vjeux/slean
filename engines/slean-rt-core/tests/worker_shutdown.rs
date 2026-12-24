//! spec 010 FR77: the end of a process whose tasks may not all run at once. Its own process: the task manager is
//! global, and ends here.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{
    keep_or_init_task_manager, lean_finalize_task_manager, lean_task_spawn_core,
};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

static STARTED: AtomicUsize = AtomicUsize::new(0);
static ENDED: AtomicUsize = AtomicUsize::new(0);

fn spawn(f: extern "C" fn(*mut lean_object) -> *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

extern "C" fn short(_unit: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

/// It waits for another task, which a second worker runs, and goes on for as long as that one looks after its heap.
extern "C" fn waits(_unit: *mut lean_object) -> *mut lean_object {
    // SAFETY: the task just made, whose value is a scalar.
    unsafe { lean_task_get_own(spawn(short)) };
    STARTED.fetch_add(1, Ordering::SeqCst);
    std::thread::sleep(Duration::from_millis(3500));
    lean_box(0)
}

extern "C" fn queued(_unit: *mut lean_object) -> *mut lean_object {
    std::thread::sleep(Duration::from_millis(20));
    ENDED.fetch_add(1, Ordering::SeqCst);
    lean_box(0)
}

/// spec 010 FR77: a `lean` with one worker (`-j1`) ends while one of its tasks runs and two are queued: it runs them, and
/// is over. A worker that was there besides, since that task had waited for another one, found that it could take none, and
/// waited for the rest of time: nobody told it that nothing was queued any more.
#[test]
fn the_process_ends_once_its_queue_is_empty() {
    // SAFETY: no other thread of this process reads its environment yet.
    unsafe { std::env::set_var("SLEAN_TUNE", "purge-delay-ms=100") };
    keep_or_init_task_manager(1, true);
    let first = spawn(waits);
    while STARTED.load(Ordering::SeqCst) == 0 {
        std::thread::yield_now();
    }
    let others = [spawn(queued), spawn(queued)];
    // (time for the second worker to look at them, and to give its heap's memory back)
    std::thread::sleep(Duration::from_millis(2500));
    let (tx, rx) = std::sync::mpsc::channel();
    let start = Instant::now();
    std::thread::spawn(move || {
        lean_finalize_task_manager();
        tx.send(()).unwrap();
    });
    rx.recv_timeout(Duration::from_secs(20))
        .expect("the process didn't end");
    assert_eq!(ENDED.load(Ordering::SeqCst), 2);
    assert!(start.elapsed() >= Duration::from_millis(500));
    for t in others.into_iter().chain([first]) {
        // SAFETY: a task made above, which has its value.
        unsafe { lean_dec(t) };
    }
}
