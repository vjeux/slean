//! spec 010 FR91: threads that the system refuses. Its own process: it lowers the process's limit.
#![cfg(all(feature = "abi", target_os = "linux"))]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Object = *mut lean_object;

static GO: AtomicBool = AtomicBool::new(false);
/// How many tasks compute now, and how many did at once.
static NOW: AtomicUsize = AtomicUsize::new(0);
static MOST: AtomicUsize = AtomicUsize::new(0);

/// Computes until it may end.
extern "C" fn waits(_unit: Object) -> Object {
    MOST.fetch_max(NOW.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
    while !GO.load(Ordering::SeqCst) {
        std::thread::sleep(Duration::from_millis(1));
    }
    NOW.fetch_sub(1, Ordering::SeqCst);
    lean_box(7)
}
extern "C" fn quick(_unit: Object) -> Object {
    lean_box(8)
}

fn spawn_with(prio: u32, f: extern "C" fn(Object) -> Object) -> Object {
    // SAFETY: a fresh closure of arity 1, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), prio, false) }
}
fn spawn(f: extern "C" fn(Object) -> Object) -> Object {
    spawn_with(0, f)
}
fn get(t: Object) -> usize {
    // SAFETY: an owned task whose value is a number.
    lean_unbox(unsafe { lean_task_get_own(t) })
}
fn until(done: impl Fn() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(start.elapsed() < Duration::from_secs(20), "never");
        std::thread::sleep(Duration::from_millis(1));
    }
}
/// The process may have `more` bytes of address space than it has now, or as many as it likes.
fn limit(more: Option<u64>) {
    let status = std::fs::read_to_string("/proc/self/statm").unwrap();
    let pages: u64 = status.split(' ').next().unwrap().parse().unwrap();
    // SAFETY: sets this process's soft limit.
    unsafe {
        let mut l: libc::rlimit = std::mem::zeroed();
        assert_eq!(libc::getrlimit(libc::RLIMIT_AS, &mut l), 0);
        l.rlim_cur = more.map_or(l.rlim_max, |m| pages * 4096 + m);
        assert_eq!(libc::setrlimit(libc::RLIMIT_AS, &l), 0);
    }
}

/// spec 010 FR91: two of four workers compute when the system refuses every further thread. What is queued then waits for
/// those two, a task that should have a thread of its own as well, nothing ends for it, and once there are threads again,
/// four tasks compute at once. (Red first: the thread that queued a task ended with "failed to create thread", and one
/// worker fewer ran for each.)
#[test]
fn a_thread_that_the_system_refuses_costs_nothing() {
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(4);
    let two = [spawn(waits), spawn(waits)];
    until(|| NOW.load(Ordering::SeqCst) == 2);
    limit(Some(4 << 20));
    let refused = std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(|| {})
        .is_err();
    assert!(refused, "the limit is too high");
    let start = Instant::now();
    let queued: Vec<Object> = (0..20)
        .map(|i| spawn_with(if i % 5 == 0 { 9 } else { 0 }, quick))
        .collect();
    assert!(
        start.elapsed() < Duration::from_millis(500),
        "{:?}",
        start.elapsed()
    );
    std::thread::sleep(Duration::from_millis(100));
    GO.store(true, Ordering::SeqCst);
    assert_eq!(two.map(get), [7, 7]);
    assert!(queued.into_iter().all(|t| get(t) == 8));
    limit(None);
    GO.store(false, Ordering::SeqCst);
    MOST.store(0, Ordering::SeqCst);
    // (one after the other: a task queued while a worker wakes up is that one's, and starts no other)
    let mut four = Vec::new();
    for n in 1..=4 {
        four.push(spawn(waits));
        until(|| NOW.load(Ordering::SeqCst) == n);
    }
    four.extend([spawn(waits), spawn(waits)]);
    std::thread::sleep(Duration::from_millis(100));
    GO.store(true, Ordering::SeqCst);
    assert!(four.into_iter().all(|t| get(t) == 7));
    assert_eq!(MOST.load(Ordering::SeqCst), 4);
}

/// spec 010 FR91: where nobody computes and no thread is to be had, the process ends, and says why, as stock Lean's does; it
/// doesn't stand still.
#[test]
fn with_no_thread_at_all_the_process_ends() {
    let test = "with_no_thread_at_all_the_process_ends";
    if std::env::var_os("SLEAN_TEST_ALONE").is_none() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture"])
            .env("SLEAN_TEST_ALONE", "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&child.stderr).into_owned();
        assert_eq!(
            std::os::unix::process::ExitStatusExt::signal(&child.status),
            Some(libc::SIGABRT),
            "{said}"
        );
        // (what stock Lean v4.36.0 writes for `lake build` under `ulimit -v 12000000`)
        let line = "libc++abi: terminating due to uncaught exception of type lean::exception: failed to create thread: Resource temporarily unavailable\n";
        assert!(said.contains(line), "{said}");
        assert!(!said.contains("panicked"), "{said}");
        return;
    }
    // SAFETY: once, before any Lean code runs in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(4);
    limit(Some(4 << 20));
    get(spawn(quick));
    unreachable!("it computed on no thread");
}
