//! spec 044 FR58: what a run left is freed when the last worker that remembers some of it has let go, and goes back to the system from whoever's
//! heap it lies in. A binary of its own, as ended_runs.rs is.
#![cfg(all(feature = "abi", target_os = "linux", not(feature = "memcheck")))]
use slean_init as _;
use slean_rt as _;
use slean_rt_core::lean::*;
use slean_rt_core::session::{self, Session};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::time::{Duration, Instant};

thread_local! {
    /// The list, on the worker that remembers it.
    static KEPT: Cell<usize> = const { Cell::new(0) };
    /// Whether this worker made it.
    static MADE: Cell<bool> = const { Cell::new(false) };
}
static LIST: AtomicUsize = AtomicUsize::new(0);
/// How many of the two tasks run.
static BOTH: AtomicUsize = AtomicUsize::new(0);
/// Whether the worker that made the list has been told of the run's end, and whether the other one has let go of it.
static MAKER_TOLD: AtomicBool = AtomicBool::new(false);
static FREED: AtomicBool = AtomicBool::new(false);

/// (Whoever waits rests, and another one has the thread that there is: spec 010 FR116.)
fn soon(what: &str, is: impl Fn() -> bool) {
    let since = Instant::now();
    slean_base::desks::rests(|| {
        while !is() {
            assert!(since.elapsed() < Duration::from_secs(20), "{what}");
            std::thread::sleep(Duration::from_millis(1));
        }
    });
}

/// 64 MiB of a list's cells.
unsafe extern "C-unwind" fn makes(_: *mut lean_object) -> *mut lean_object {
    // SAFETY: fresh objects, each given to the next. The other task takes the list's one reference.
    unsafe {
        MADE.set(true);
        let mut l = lean_box(0);
        for i in 0..64 * 1024 * 1024 / 24 {
            let cell = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(cell, 0, lean_box(i));
            lean_ctor_set(cell, 1, l);
            l = cell;
        }
        lean_mark_mt(l);
        LIST.store(l as usize, SeqCst);
        BOTH.fetch_add(1, SeqCst);
        soon("both run", || BOTH.load(SeqCst) == 2);
        lean_box(0)
    }
}

unsafe extern "C-unwind" fn keeps(_: *mut lean_object) -> *mut lean_object {
    BOTH.fetch_add(1, SeqCst);
    soon("both run", || {
        BOTH.load(SeqCst) == 2 && LIST.load(SeqCst) != 0
    });
    KEPT.set(LIST.load(SeqCst));
    lean_box(0)
}

/// The process's memory of its own, in MiB.
fn resident() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").expect("statm");
    let pages = s
        .split_whitespace()
        .nth(1)
        .and_then(|n| n.parse::<usize>().ok());
    pages.expect("the resident pages") >> 8
}

/// spec 044 FR58: of two workers one made what the other one remembers. The first lets go as the run ends, and gives its memory back; the second
/// lets go only after that, which frees the list into the first one's heap: it's told once more. (It wasn't, and the list's 64 MiB stayed there for as long as that worker slept.)
#[test]
fn what_a_run_left_goes_back_once_the_last_one_has_let_go() {
    // SAFETY: before any thread reads the environment, and once, as a program starts.
    unsafe {
        std::env::set_var("SLEAN_TUNE", "purge-delay-ms=200");
        slean_rt_core::init::lean_initialize_runtime_module();
    }
    session::enable();
    session::freeze();
    session::on_session_switch(vec![|| {
        let list = KEPT.replace(0);
        if list != 0 {
            soon("the maker is told", || MAKER_TOLD.load(SeqCst));
            // (time enough for it to look, and to give back what is free by then)
            std::thread::sleep(Duration::from_millis(300));
            // SAFETY: the one reference, which this thread took.
            unsafe { lean_dec(list as *mut lean_object) };
            FREED.store(true, SeqCst);
        } else if MADE.get() {
            MAKER_TOLD.store(true, SeqCst);
        }
    }]);
    slean_rt_core::task::lean_init_task_manager_using(2);
    let before = resident();
    let run = Session::new();
    run.shares_process(true);
    let ran = run.run(|| {
        // SAFETY: a closure of one argument, and a task of it.
        let task = |f: unsafe extern "C-unwind" fn(*mut lean_object) -> *mut lean_object| unsafe {
            let c = lean_alloc_closure(f as *mut std::ffi::c_void, 1, 0);
            slean_rt_core::task::lean_task_spawn_core(c, 0, false)
        };
        for t in [task(makes), task(keeps)] {
            // SAFETY: this one's reference of the task goes to its value, which is let go of.
            unsafe { lean_dec(lean_task_get_own(t)) };
        }
    });
    ran.unwrap();
    // (both sleep, and have given back what was free before the end)
    std::thread::sleep(Duration::from_millis(1500));
    let held = resident() - before;
    assert!(held > 60, "{held} MiB");
    run.end();
    drop(run);
    soon("the other worker lets go", || FREED.load(SeqCst));
    soon("the memory goes back", || resident() < before + held / 4);
}
