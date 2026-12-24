//! spec 010 FR93: how many mappings a thread takes. Its own process: the process's are counted.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::alloc::{MMAP_THRESHOLD_KIB, tune_system_heap};
use slean_rt_core::init::spawn_lean_thread;
use std::sync::{Arc, Barrier};

fn mappings() -> usize {
    std::fs::read("/proc/self/maps")
        .unwrap()
        .split(|&b| b == b'\n')
        .count()
}

/// spec 010 FR93: a thread that runs Lean code takes two mappings, its stack and the guard below it, with the C library's
/// heap as slean sets it (two arenas). (Red first: four, with the signal stack that Rust's standard library gives each
/// thread, and its guard.)
#[test]
fn a_thread_takes_two_mappings() {
    const THREADS: usize = 200;
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    tune_system_heap(MMAP_THRESHOLD_KIB);
    let started = Arc::new(Barrier::new(THREADS + 1));
    let ends = Arc::new(Barrier::new(THREADS + 1));
    let before = mappings();
    let threads: Vec<_> = (0..THREADS)
        .map(|_| {
            let (started, ends) = (started.clone(), ends.clone());
            let run = move || {
                started.wait();
                ends.wait();
            };
            spawn_lean_thread(None, run).unwrap()
        })
        .collect();
    started.wait();
    let more = mappings() - before;
    ends.wait();
    threads.into_iter().for_each(|t| t.join().unwrap());
    // (and a few for the memory that all of them have)
    assert!(
        more < 2 * THREADS + 60,
        "{more} mappings for {THREADS} threads"
    );
}
