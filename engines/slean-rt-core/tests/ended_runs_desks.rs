//! spec 010 FR116, spec 044 FR58: a run's end reaches the threads of the desks that did something of it. A binary of its own: it reads how much memory the process has. Not in a
//! `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(feature = "abi", target_os = "linux", not(feature = "memcheck")))]
use slean_base::desks::{Kind, later, rests};
use slean_init as _;
use slean_rt as _;
use slean_rt_core::lean::*;
use slean_rt_core::session::{self, Session};
use std::time::{Duration, Instant};

/// The process's memory of its own, in MiB.
fn resident() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").expect("statm");
    let pages = s.split_whitespace().nth(1);
    let pages = pages.and_then(|n| n.parse::<usize>().ok());
    pages.expect("the resident pages") >> 8
}

fn soon(what: &str, is: impl Fn() -> bool) {
    let since = Instant::now();
    while !is() {
        assert!(
            since.elapsed() < Duration::from_secs(20),
            "{what}: {} MiB",
            resident()
        );
        std::thread::sleep(Duration::from_millis(1));
    }
}

/// 64 MiB of a list's cells.
fn list() -> usize {
    // SAFETY: fresh objects, each given to the next.
    unsafe {
        let mut l = lean_box(0);
        for i in 0..64 * 1024 * 1024 / 24 {
            let cell = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(cell, 0, lean_box(i));
            lean_ctor_set(cell, 1, l);
            l = cell;
        }
        l as usize
    }
}

/// What a thread of the desks made for a run lies in its heap, and another thread frees it once the run is over: the memory goes back, though that thread sleeps and nothing
/// wakes it for work again. And what it made and freed itself goes back before it sleeps.
#[test]
fn what_a_run_s_pieces_made_goes_back() {
    // SAFETY: once, as a program starts.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    session::enable();
    session::freeze();
    let before = resident();

    let run = Session::new();
    run.shares_process(true);
    let is_done = run.run(|| {
        // SAFETY: the list's one reference, which the run takes.
        let made = later(Kind::default(), || unsafe { session::hold(list()) });
        // (not by this thread)
        rests(|| soon("a thread of the desks makes the list", || made.is_over()));
    });
    is_done.unwrap();
    std::thread::sleep(Duration::from_millis(300));
    let held = resident() - before;
    assert!(held > 60, "{held} MiB");
    run.end();
    drop(run);
    soon("the memory of the run goes back", || {
        resident() < before + held / 4
    });

    // SAFETY: the list's one reference.
    let made = later(Kind::default(), || unsafe {
        lean_dec(list() as *mut lean_object)
    });
    rests(|| soon("a thread of the desks makes another", || made.is_over()));
    soon("what the thread freed itself goes back", || {
        resident() < before + held / 4
    });
}
