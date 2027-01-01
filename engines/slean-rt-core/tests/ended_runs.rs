//! spec 044 FR58: a run's end reaches the workers that ran something of it. A binary of its own: the hooks are the process's, and it reads how
//! much memory that has. Not in a `memcheck` build, whose quarantine keeps freed blocks off their pages.
#![cfg(all(feature = "abi", target_os = "linux", not(feature = "memcheck")))]
use slean_init as _;
use slean_rt as _;
use slean_rt_core::lean::*;
use slean_rt_core::session::{self, Session};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::time::{Duration, Instant};

/// How often a worker let go of what it remembers of a run.
static LET_GO: AtomicUsize = AtomicUsize::new(0);
/// The worker's next idle hook waits until `GO`, and says that it does.
static HOLD: AtomicBool = AtomicBool::new(false);
static HELD: AtomicBool = AtomicBool::new(false);
static GO: AtomicBool = AtomicBool::new(false);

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

/// (What a run left is freed by one of slean's threads, which lets go of what it has ready the same way.)
fn is_the_worker() -> bool {
    std::thread::current().name() == Some("lean-worker")
}

fn idle() {
    if is_the_worker() && HOLD.swap(false, SeqCst) {
        HELD.store(true, SeqCst);
        soon("the run ends", || GO.load(SeqCst));
        // (what's free is old by now, so that nothing else has the worker look again)
        std::thread::sleep(Duration::from_millis(500));
    }
}

/// Whether the first cell of each page stays, which no run has then.
static ONE_STAYS: AtomicBool = AtomicBool::new(false);

/// 64 MiB of a list's cells. (No array of them: the C library keeps a large block that it has seen before.)
unsafe extern "C-unwind" fn list(_: *mut lean_object) -> *mut lean_object {
    // SAFETY: fresh objects, each given to the next, or to nobody.
    unsafe {
        let (mut l, mut page) = (lean_box(0), 0);
        for i in 0..64 * 1024 * 1024 / 24 {
            let cell = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(cell, 0, lean_box(i));
            lean_ctor_set(cell, 1, lean_box(0));
            if std::mem::replace(&mut page, cell as usize >> 16) != page && ONE_STAYS.load(SeqCst) {
                continue;
            }
            lean_ctor_set(cell, 1, l);
            l = cell;
        }
        l
    }
}

/// A run whose one task makes the list on the only worker, and which holds it.
fn a_run() -> std::sync::Arc<Session> {
    let run = Session::new();
    run.shares_process(true);
    let made = run.run(|| {
        // SAFETY: a closure of one argument, a task of it, and its value, whose reference the run takes.
        unsafe {
            let c = lean_alloc_closure(list as *mut std::ffi::c_void, 1, 0);
            let t = slean_rt_core::task::lean_task_spawn_core(c, 0, false);
            let v = lean_task_get_own(t);
            session::hold(v as usize);
        }
    });
    made.unwrap();
    run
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

/// spec 044 FR58: a worker that sleeps as a run ends lets go of what it remembers of that, and gives back what another thread then frees into its
/// heap: it kept both until it ran something again. So does one that was awake at that moment, before it sleeps.
#[test]
fn a_runs_end_reaches_the_workers_that_sleep() {
    // SAFETY: before any thread reads the environment, and once, as a program starts.
    unsafe {
        std::env::set_var("SLEAN_TUNE", "purge-delay-ms=200");
        slean_rt_core::init::lean_initialize_runtime_module();
    }
    session::enable();
    session::freeze();
    // (this thread, which begins one run after the other, does it as well)
    session::on_session_switch(vec![|| {
        if is_the_worker() {
            LET_GO.fetch_add(1, SeqCst);
        }
    }]);
    slean_rt_core::task::on_worker_idle(idle);
    slean_rt_core::task::lean_init_task_manager_using(1);
    let before = resident();

    let run = a_run();
    std::thread::sleep(Duration::from_millis(1500));
    assert_eq!(LET_GO.load(SeqCst), 0, "the run hasn't ended");
    let held = resident() - before;
    assert!(held > 60, "{held} MiB");
    run.end();
    soon("the worker that sleeps lets go", || {
        LET_GO.load(SeqCst) == 1
    });
    soon("the memory of the first run goes back", || {
        resident() < before + held / 4
    });
    drop(run);

    HOLD.store(true, SeqCst);
    let run = a_run();
    soon("the worker gives its memory back", || HELD.load(SeqCst));
    run.end();
    drop(run);
    assert_eq!(LET_GO.load(SeqCst), 1);
    GO.store(true, SeqCst);
    soon("the worker that was awake lets go", || {
        LET_GO.load(SeqCst) == 2
    });
    soon("the memory of the second run goes back", || {
        resident() < before + held / 4
    });

    // spec 010 FR129: on each page a cell stays that another one has. The worker, which sleeps, may be back in a moment: so it leaves the pages when it's told, and gives back what's free of
    // them later, by itself
    ONE_STAYS.store(true, SeqCst);
    let run = a_run();
    std::thread::sleep(Duration::from_millis(1500));
    assert!(resident() - before > 60, "{} MiB", resident() - before);
    run.end();
    drop(run);
    soon("what's free of the third run's pages goes back", || {
        resident() < before + held / 4
    });
}
