//! spec 044 FR53: the end of a build waits for the modules that run, and not for a thread that frees what one of them left. Its own
//! process, whose modules' threads end here. As in lake_workers.rs, the module is included on its own.

#[allow(dead_code)]
#[path = "../src/build/lake_workers.rs"]
mod lake_workers;
#[cfg(unix)]
#[allow(dead_code)]
#[path = "../src/build/signals.rs"]
mod signals;

use lake_workers::{enqueue_lean_job, set_in_process_runner, shutdown};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

static RAN: AtomicUsize = AtomicUsize::new(0);
static FREES: AtomicUsize = AtomicUsize::new(0);
static FREED: AtomicBool = AtomicBool::new(false);

/// Frees what a module left, which takes some seconds the first time.
fn frees() -> bool {
    if FREES.fetch_add(1, Ordering::SeqCst) == 0 {
        std::thread::sleep(Duration::from_secs(4));
        FREED.store(true, Ordering::SeqCst);
    }
    false
}

fn module() {
    std::thread::sleep(Duration::from_millis(500));
    RAN.fetch_add(1, Ordering::SeqCst);
}

/// spec 044 FR53: one module has ended and its thread frees what it left, and another one runs: the build's end waits for that one.
/// What code that goes on beside one that exits queues then still runs where a thread comes back for it, and the end doesn't wait
/// for it where none is left.
#[test]
fn the_end_of_a_build_waits_for_its_modules_alone() {
    set_in_process_runner(|_, _, _, _| None, frees);
    enqueue_lean_job(0, module);
    while FREES.load(Ordering::SeqCst) == 0 {
        std::thread::yield_now();
    }
    enqueue_lean_job(0, module);
    slean_rt::ending::work_is_done();
    shutdown();
    assert_eq!(RAN.load(Ordering::SeqCst), 2);
    assert!(!FREED.load(Ordering::SeqCst), "it waited for the memory");

    enqueue_lean_job(0, module);
    shutdown();
    assert_eq!(RAN.load(Ordering::SeqCst), 3);

    // (time for the last thread to leave)
    std::thread::sleep(Duration::from_millis(500));
    enqueue_lean_job(0, module);
    let (tell, told) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        shutdown();
        tell.send(()).unwrap();
    });
    told.recv_timeout(Duration::from_secs(20))
        .expect("the end waits for a module that nobody runs");
    assert_eq!(RAN.load(Ordering::SeqCst), 3);
}
