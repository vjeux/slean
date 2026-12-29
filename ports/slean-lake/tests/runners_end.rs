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

/// spec 044 FR53, spec 010 FR116: a build's end that isn't the process's waits for all, and a place that's given back while the end looks what else it could do wakes it, a hundred
/// times. (A process of its own: `frees` is another one's here.)
#[test]
fn the_end_of_a_build_sees_the_last_place() {
    const ALONE: &str = "SLEAN_TEST_ALONE";
    if std::env::var_os(ALONE).is_none() {
        let mut c = std::process::Command::new(std::env::current_exe().unwrap());
        c.args(["--exact", "the_end_of_a_build_sees_the_last_place"]);
        let out = c.env(ALONE, "1").output().unwrap();
        assert!(out.status.success(), "{out:?}");
        return;
    }
    static BEGINS: AtomicBool = AtomicBool::new(false);
    static AT: AtomicUsize = AtomicUsize::new(0);
    /// A module's memory takes until the end has begun, and a little more or less.
    fn as_the_end_begins() -> bool {
        AT.fetch_add(1, Ordering::SeqCst);
        while !BEGINS.load(Ordering::SeqCst) {
            std::hint::spin_loop();
        }
        for _ in 0..AT.load(Ordering::SeqCst) * 40 {
            std::hint::spin_loop();
        }
        false
    }
    set_in_process_runner(|_, _, _, _| None, as_the_end_begins);
    let (tell, told) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for n in 1..=100 {
            enqueue_lean_job(0, || ());
            while AT.load(Ordering::SeqCst) < n {
                std::thread::yield_now();
            }
            BEGINS.store(true, Ordering::SeqCst);
            shutdown();
            BEGINS.store(false, Ordering::SeqCst);
        }
        tell.send(()).unwrap();
    });
    told.recv_timeout(Duration::from_secs(20))
        .expect("the end sleeps beside a build that's over");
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
