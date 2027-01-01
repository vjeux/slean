//! spec 043 FR39: what slean does only to see what comes of it says no panic, in the tasks that it makes either, and every other panic is heard, whatever thread it's on.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::lean::*;
use slean_rt_core::panics::unheard;
use slean_rt_core::task::{lean_init_task_manager_using, lean_task_get, lean_task_spawn_core};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const NAME: &str = "a_panic_is_heard_but_for_what_is_only_tried";

/// How far the child's threads have come.
static AT: AtomicUsize = AtomicUsize::new(0);

fn waits_for(n: usize) {
    while AT.load(Ordering::SeqCst) < n {
        std::thread::yield_now();
    }
}

/// `panic! s`.
fn says(s: &std::ffi::CStr) {
    // SAFETY: a fresh owned message and a boxed default value, as `panic!` passes them.
    unsafe {
        let m = slean_rt_core::string::lean_mk_string(s.as_ptr());
        slean_rt_core::object::lean_panic_fn(lean_box(0), m);
    }
}

/// A task that runs `f`.
fn spawn(f: extern "C-unwind" fn(*mut lean_object) -> *mut lean_object) -> *mut lean_object {
    // SAFETY: a closure of one argument, none of which is fixed; the task is the caller's.
    unsafe {
        let c = lean_alloc_closure(f as *mut core::ffi::c_void, 1, 0);
        lean_task_spawn_core(c, 0, false)
    }
}

extern "C-unwind" fn made_outside(_: *mut lean_object) -> *mut lean_object {
    waits_for(1);
    says(c"heard: a task made outside");
    AT.fetch_add(1, Ordering::SeqCst);
    lean_box(0)
}

extern "C-unwind" fn made_inside(_: *mut lean_object) -> *mut lean_object {
    says(c"not heard: a task made inside");
    // (and what it makes itself)
    let inner = spawn(made_by_that_one);
    // SAFETY: this thread's own task, which it waits for.
    unsafe {
        lean_task_get(inner);
        lean_dec(inner);
    }
    lean_box(0)
}

extern "C-unwind" fn made_by_that_one(_: *mut lean_object) -> *mut lean_object {
    says(c"not heard: a task of a task made inside");
    lean_box(0)
}

fn child(mode: &str, abort: &str) -> Output {
    let mut c = Command::new(std::env::current_exe().unwrap());
    c.args(["--exact", NAME, "--nocapture"])
        .env("SLEAN_UNHEARD_CHILD", mode)
        .env("LEAN_BACKTRACE", "0")
        .env_remove("LEAN_ABORT_ON_PANIC");
    if !abort.is_empty() {
        c.env("LEAN_ABORT_ON_PANIC", abort);
    }
    c.output().unwrap()
}

fn said(out: &Output) -> Vec<String> {
    let all = String::from_utf8_lossy(&out.stderr).into_owned();
    let mut all: Vec<String> = (all.lines().filter(|l| l.contains("heard: ")))
        .map(str::to_string)
        .collect();
    all.sort();
    all
}

/// While a thread tries something, whose panics nobody hears, in the tasks that it makes and in theirs either, one of another thread is heard, one of a task that was made before, and one behind it. And
/// where a panic is to end the process, one that nobody hears doesn't; the same one outside does.
#[test]
fn a_panic_is_heard_but_for_what_is_only_tried() {
    let mode = std::env::var("SLEAN_UNHEARD_CHILD").unwrap_or_default();
    let tries = || {
        unheard(|| {
            says(c"not heard: the thread's own");
            let task = spawn(made_inside);
            // SAFETY: this thread's own task, which it waits for.
            unsafe {
                lean_task_get(task);
                lean_dec(task);
            }
        });
    };
    match &mode[..] {
        "" => {}
        "alone" => {
            lean_init_task_manager_using(2);
            tries();
            return;
        }
        "outside" => {
            tries_nothing_and_says();
            return;
        }
        _ => {
            lean_init_task_manager_using(4);
            let outside = spawn(made_outside);
            let other = std::thread::spawn(|| {
                waits_for(1);
                says(c"heard: another thread");
                AT.fetch_add(1, Ordering::SeqCst);
            });
            unheard(|| {
                tries();
                says(c"not heard: behind what was tried in it");
                // (both others say theirs while this one is in here)
                AT.store(1, Ordering::SeqCst);
                waits_for(3);
            });
            other.join().unwrap();
            // SAFETY: as above.
            unsafe {
                lean_task_get(outside);
                lean_dec(outside);
            }
            says(c"heard: the same thread behind it");
            return;
        }
    }
    let all = child("all", "");
    assert!(all.status.success(), "{all:?}");
    let heard = [
        "heard: a task made outside",
        "heard: another thread",
        "heard: the same thread behind it",
    ];
    assert_eq!(said(&all), heard);
    let alone = child("alone", "1");
    assert!(alone.status.success(), "{alone:?}");
    assert!(said(&alone).is_empty(), "{alone:?}");
    // (the control: the process ends on one that's heard)
    let outside = child("outside", "1");
    assert!(!outside.status.success(), "{outside:?}");
    assert_eq!(said(&outside), ["heard: nothing was tried"]);
}

fn tries_nothing_and_says() {
    lean_init_task_manager_using(2);
    says(c"heard: nothing was tried");
}
