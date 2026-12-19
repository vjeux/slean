//! Tasks and thread finalizers (slean-rt-core's task.rs and init.rs): a dedicated task (a priority
//! above `Task.Priority.max`) runs on a thread of its own, whose end runs the finalizers its code
//! registered (Lean's `register_thread_finalizer`), newest first, as `lean_finalize_thread` does on
//! any other thread.

use core::ffi::c_void;
use slean_rt_core::lean::*;
use std::sync::Mutex;
use std::time::{Duration, Instant};

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

// As in slean's binaries (slean-cli): Rust's allocations come from the runtime's heaps too, so
// that the threads' own exit code allocates and frees there.
#[global_allocator]
static GLOBAL: slean_rt_core::alloc::RustAlloc = slean_rt_core::alloc::RustAlloc;

fn task_manager() {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(|| lean_init_task_manager());
}

/// The finalizer arguments recorded by [`record`], by test (each test uses its own range).
static RUNS: Mutex<Vec<usize>> = Mutex::new(Vec::new());

extern "C" fn record(p: *mut c_void) {
    RUNS.lock().unwrap().push(p as usize);
}

fn runs_in(range: std::ops::Range<usize>) -> Vec<usize> {
    let runs = RUNS.lock().unwrap();
    runs.iter().copied().filter(|r| range.contains(r)).collect()
}

/// Waits up to 10 s for the recorded runs in `range` to number `n`.
fn wait_for_runs(range: std::ops::Range<usize>, n: usize) -> Vec<usize> {
    let start = Instant::now();
    loop {
        let runs = runs_in(range.clone());
        if runs.len() >= n || start.elapsed() > Duration::from_secs(10) {
            return runs;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

unsafe extern "C-unwind" fn register_two(_unit: *mut lean_object) -> *mut lean_object {
    slean_rt_core::init::register_thread_finalizer(record, 101 as *mut c_void);
    slean_rt_core::init::register_thread_finalizer(record, 102 as *mut c_void);
    lean_box(7)
}

unsafe extern "C-unwind" fn seven(_unit: *mut lean_object) -> *mut lean_object {
    lean_box(7)
}

/// Spawns a task of priority `prio` running `f`, waits for it and releases it.
fn run_task(f: unsafe extern "C-unwind" fn(*mut lean_object) -> *mut lean_object, prio: u32) {
    // SAFETY: a fresh closure of arity 1 with no fixed arguments; the task is owned here and
    // released after its value is read.
    unsafe {
        let c = lean_alloc_closure(f as *mut c_void, 1, 0);
        let t = lean_task_spawn_core(c, prio, false);
        assert_eq!(lean_unbox(lean_task_get(t)), 7);
        lean_dec(t);
    }
}

/// spec 010 FR1: the finalizers a dedicated task registers run when its thread ends, the newest
/// first (`thread_main` and `run_thread_finalizers` in Lean's thread.cpp), and only once.
#[test]
fn a_dedicated_tasks_thread_runs_its_finalizers_at_its_end() {
    task_manager();
    run_task(register_two, 9);
    assert_eq!(wait_for_runs(101..103, 2), [102, 101]);
    run_task(seven, 9);
    std::thread::sleep(Duration::from_millis(50));
    assert_eq!(runs_in(101..103), [102, 101], "run once");
}

/// spec 010 FR1: `lean_finalize_thread` runs the finalizers registered on its thread, the newest
/// first, including one a finalizer registers, and forgets them.
#[test]
fn lean_finalize_thread_runs_the_threads_finalizers() {
    extern "C" fn record_and_register(p: *mut c_void) {
        record(p);
        slean_rt_core::init::register_thread_finalizer(record, 203 as *mut c_void);
    }
    std::thread::spawn(|| {
        slean_rt_core::init::register_thread_finalizer(record, 201 as *mut c_void);
        slean_rt_core::init::register_thread_finalizer(record_and_register, 202 as *mut c_void);
        lean_finalize_thread();
        lean_finalize_thread();
    })
    .join()
    .unwrap();
    assert_eq!(runs_in(201..204), [202, 203, 201]);
}

/// spec 044 OQ2: a thread `spawn_lean_thread` made runs its finalizers when its function returns, the
/// newest first, as `thread_main` in Lean's thread.cpp does: a session's threads end with it, and
/// otherwise left what they kept for themselves over its objects (identity memos, slean-ir's
/// cached interpreter), and with them the session's environment.
#[test]
fn a_lean_threads_finalizers_run_when_it_ends() {
    slean_rt_core::init::spawn_lean_thread(None, || {
        slean_rt_core::init::register_thread_finalizer(record, 401 as *mut c_void);
        slean_rt_core::init::register_thread_finalizer(record, 402 as *mut c_void);
    })
    .expect("the thread")
    .join()
    .unwrap();
    assert_eq!(runs_in(401..403), [402, 401]);
}

unsafe extern "C-unwind" fn slow_eight(_unit: *mut lean_object) -> *mut lean_object {
    std::thread::sleep(Duration::from_millis(100));
    lean_box(8)
}

/// Spawns a pool task running `f` (priority 0); the caller owns the task.
fn spawn(f: unsafe extern "C-unwind" fn(*mut lean_object) -> *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 with no fixed arguments.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

/// spec 010 FR1: `Task.get` on one task returns its value while a thousand other tasks finish
/// meanwhile (each waiter is woken by its own task's end), and `IO.waitAny` returns a finished
/// task of its list.
#[test]
fn waiting_for_one_task_among_many() {
    task_manager();
    let slow = spawn(slow_eight);
    let quick: Vec<_> = (0..1000).map(|_| spawn(seven)).collect();
    // SAFETY: the tasks are owned here, read while alive and released once.
    unsafe {
        assert_eq!(lean_unbox(lean_task_get(slow)), 8);
        for &t in &quick {
            assert_eq!(lean_unbox(lean_task_get(t)), 7);
        }
        // `[slow2, done]`: `IO.waitAny` returns `done` (finished) without waiting for `slow2`.
        let slow2 = spawn(slow_eight);
        let done = quick[0];
        lean_inc(done);
        lean_inc(slow2);
        let nil = lean_box(0);
        let tail = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(tail, 0, done);
        lean_ctor_set(tail, 1, nil);
        let list = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(list, 0, slow2);
        lean_ctor_set(list, 1, tail);
        assert_eq!(lean_io_wait_any_core(list), done);
        // `[slow3]`: waits for it.
        let slow3 = spawn(slow_eight);
        lean_inc(slow3);
        let single = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(single, 0, slow3);
        lean_ctor_set(single, 1, lean_box(0));
        let got = lean_io_wait_any_core(single);
        assert_eq!(got, slow3);
        assert_eq!(lean_unbox(lean_task_get(got)), 8);
        lean_dec(single);
        lean_dec(slow3);
        lean_dec(list);
        lean_dec(slow2);
        lean_dec(slow);
        for t in quick {
            lean_dec(t);
        }
    }
}

unsafe extern "C-unwind" fn fresh_object(_unit: *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh constructor with one scalar field.
    unsafe {
        let o = lean_alloc_ctor(0, 0, 8);
        lean_ctor_set_usize(o, 0, 7);
        o
    }
}

/// spec 010 FR1: tasks whose last reference goes while workers resolve them, from eight threads at
/// once (a finished task is freed without the manager's lock, which its resolution's ordering
/// allows: the value is stored last), and tasks read then dropped: every task and value is freed
/// once, none read after it is freed.
#[test]
fn tasks_dropped_while_they_finish() {
    task_manager();
    let threads: Vec<_> = (0..8)
        .map(|i| {
            std::thread::spawn(move || {
                for j in 0..2000 {
                    let t = spawn(fresh_object);
                    // SAFETY: `t` is owned here; read (when finished) before it is released.
                    unsafe {
                        if (i + j) % 3 == 0 {
                            assert_eq!(lean_ctor_get_usize(lean_task_get(t), 0), 7);
                        } else if (i + j) % 3 == 1 {
                            std::hint::spin_loop();
                        }
                        lean_dec(t);
                    }
                }
            })
        })
        .collect();
    for t in threads {
        t.join().unwrap();
    }
}

unsafe extern "C-unwind" fn succ(n: *mut lean_object) -> *mut lean_object {
    lean_box(lean_unbox(n) + 1)
}

/// spec 010 FR1: a `sync` map of a pending task runs inline when the task finishes, inside its
/// resolution, and reads the task's value: the value is stored before the dependents run.
#[test]
fn sync_maps_read_the_finished_value() {
    task_manager();
    for _ in 0..20 {
        let t = spawn(slow_eight);
        // SAFETY: `t` and each map are owned here; the maps consume `t`'s references.
        unsafe {
            lean_inc(t);
            let f = lean_alloc_closure(succ as *mut c_void, 1, 0);
            let m = lean_task_map_core(f, t, 0, true, false);
            let f2 = lean_alloc_closure(succ as *mut c_void, 1, 0);
            lean_inc(m);
            let m2 = lean_task_map_core(f2, m, 0, true, false);
            assert_eq!(lean_unbox(lean_task_get(m2)), 10);
            assert_eq!(lean_unbox(lean_task_get(m)), 9);
            assert_eq!(lean_unbox(lean_task_get(t)), 8);
            lean_dec(m2);
            lean_dec(m);
            lean_dec(t);
        }
    }
}

/// glibc's `struct mallinfo2`.
#[cfg(target_os = "linux")]
#[repr(C)]
struct Mallinfo2 {
    arena: usize,
    ordblks: usize,
    smblks: usize,
    hblks: usize,
    hblkhd: usize,
    usmblks: usize,
    fsmblks: usize,
    uordblks: usize,
    fordblks: usize,
    keepcost: usize,
}

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn mallinfo2() -> Mallinfo2;
}

/// The C library's allocated bytes (the runtime's heaps are its blocks; objects come from them).
#[cfg(target_os = "linux")]
fn malloc_in_use() -> usize {
    // SAFETY: glibc's mallinfo2 reads its own statistics.
    let m = unsafe { mallinfo2() };
    m.uordblks + m.hblkhd
}

/// The process's resident memory in bytes (`/proc/self/statm`).
#[cfg(target_os = "linux")]
fn rss() -> usize {
    let s = std::fs::read_to_string("/proc/self/statm").unwrap_or_default();
    s.split_whitespace()
        .nth(1)
        .and_then(|p| p.parse::<usize>().ok())
        .unwrap_or(0)
        * 4096
}

/// spec 010 FR13: finished dedicated tasks leave nothing behind. Each runs on a thread of its own,
/// whose heap is abandoned for a later thread to adopt and whose finalizers run as it ends. A leak
/// per dedicated thread (the runtime's ~2.4 KB per trivial task, or slean-ir's ~36 KB interpreter
/// cache per working thread before `lean_finalize_thread` dropped them) shows as steady growth.
/// After a warm-up, 2,000 more tasks must not grow resident memory by 4 MiB, or the C library's
/// heap by 2 MiB.
/// Linux only: it reads glibc's mallinfo2 and `/proc`, which macOS has neither of.
#[cfg(target_os = "linux")]
#[test]
fn dedicated_task_memory() {
    task_manager();
    for _ in 0..200 {
        run_task(seven, 9);
    }
    std::thread::sleep(Duration::from_millis(100));
    let (malloc0, rss0) = (malloc_in_use(), rss());
    for _ in 0..2000 {
        run_task(seven, 9);
    }
    std::thread::sleep(Duration::from_millis(100));
    let (malloc1, rss1) = (malloc_in_use(), rss());
    let grown = rss1.saturating_sub(rss0);
    let malloc_grown = malloc1.saturating_sub(malloc0);
    assert!(
        grown < 4 << 20 && malloc_grown < 2 << 20,
        "2,000 dedicated tasks grew resident memory by {grown} bytes and the C library's heap by \
         {malloc_grown} bytes"
    );
}

/// The idle hook's calls (by `idle_hooks_run_when_workers_go_idle`).
static IDLE_CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

fn count_idle() {
    IDLE_CALLS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
}

/// spec 010 FR24: a function registered with `on_worker_idle` (twice here: a registered function is
/// not added again) runs on each `collect_all` and on a task manager worker that goes idle.
#[test]
fn idle_hooks_run_when_workers_go_idle() {
    use std::sync::atomic::Ordering::SeqCst;
    task_manager();
    slean_rt_core::task::on_worker_idle(count_idle);
    slean_rt_core::task::on_worker_idle(count_idle);
    let before = IDLE_CALLS.load(SeqCst);
    slean_rt_core::task::collect_all();
    assert!(IDLE_CALLS.load(SeqCst) > before);
    // a worker that ran a task goes idle and runs the hook
    let before = IDLE_CALLS.load(SeqCst);
    run_task(seven, 0);
    let start = Instant::now();
    while IDLE_CALLS.load(SeqCst) == before {
        assert!(
            start.elapsed() < Duration::from_secs(20),
            "no worker ran the idle hook"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
}
