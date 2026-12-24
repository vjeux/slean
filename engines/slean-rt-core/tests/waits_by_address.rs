//! spec 010 FR85: a thread that waits for a task goes on when that task is done, not when an earlier one at the same address is.
//! Its own process: the task manager is global. (Without memcheck, which gives no freed block out again.)
#![cfg(all(feature = "abi", not(feature = "memcheck")))]
use slean_init as _;
use slean_rt as _;

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{lean_init_task_manager_using, lean_task_map_core, lean_task_spawn_core};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

type Body = extern "C" fn(*mut lean_object) -> *mut lean_object;

fn closure(f: Body) -> *mut lean_object {
    // SAFETY: a fresh closure without arguments.
    unsafe { lean_alloc_closure(f as *mut c_void, 1, 0) }
}
fn until(flag: &AtomicBool) {
    let s = Instant::now();
    while !flag.load(Ordering::SeqCst) {
        assert!(s.elapsed() < Duration::from_secs(20), "a flag nobody sets");
        std::hint::spin_loop();
    }
}

static MAPPED: AtomicBool = AtomicBool::new(false);
static FREED: AtomicBool = AtomicBool::new(false);
static WAITS: AtomicBool = AtomicBool::new(false);
static DEPENDENT_OVER: AtomicUsize = AtomicUsize::new(0);

extern "C" fn first(_u: *mut lean_object) -> *mut lean_object {
    until(&MAPPED);
    lean_box(1)
}
/// The first task's `sync` dependent: the first one is gone as it begins, and it goes on until somebody waits for the second.
extern "C" fn dependent(_one: *mut lean_object) -> *mut lean_object {
    FREED.store(true, Ordering::SeqCst);
    until(&WAITS);
    std::thread::sleep(Duration::from_millis(200));
    DEPENDENT_OVER.store(1, Ordering::SeqCst);
    lean_box(2)
}
extern "C" fn second(_u: *mut lean_object) -> *mut lean_object {
    std::thread::sleep(Duration::from_millis(1500));
    lean_box(3)
}

#[test]
fn a_wait_ends_with_its_own_task() {
    // SAFETY: before any other thread runs.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(4);
    // SAFETY: fresh closures and tasks, each moved or released once; the blocks are freed as they were allocated.
    unsafe {
        let one = lean_task_spawn_core(closure(first), 0, false);
        let address = one as usize;
        let two = lean_task_map_core(closure(dependent), one, 0, true, false);
        MAPPED.store(true, Ordering::SeqCst);
        until(&FREED);
        // the block of the first task, back in this thread's hands
        let size = core::mem::size_of::<lean_task_object>() as u32;
        let mut others = Vec::new();
        let again = loop {
            let o = lean_alloc_small_object(size);
            if o as usize == address {
                break o;
            }
            others.push(o);
            assert!(others.len() < 1 << 20, "the block doesn't come back");
        };
        let f = closure(second);
        lean_free_small_object(again);
        let three = lean_task_spawn_core(f, 0, false);
        println!(
            "the same address: {}, after {} blocks",
            three as usize == address,
            others.len()
        );
        assert_eq!(three as usize, address);
        WAITS.store(true, Ordering::SeqCst);
        let v = lean_task_get(three);
        println!(
            "value {v:?}, the dependent over: {}",
            DEPENDENT_OVER.load(Ordering::SeqCst)
        );
        assert_eq!(v as usize, lean_box(3) as usize, "the second task's value");
        assert_eq!(lean_unbox(lean_task_get_own(two)), 2);
    }
}
