//! spec 031 FR88, spec 043 FR5: the values compiled code takes out of tasks are told to the hook. Its
//! own process: the hook is set once.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{lean_init_task_manager_using, task_value};
use slean_rt_core::task_reads::{by_ports, set_hook};
use std::sync::Mutex;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

/// The scalars told, in order.
static TOLD: Mutex<Vec<usize>> = Mutex::new(Vec::new());

fn told() -> Vec<usize> {
    std::mem::take(&mut TOLD.lock().unwrap())
}

fn hook(v: *mut lean_object) {
    TOLD.lock().unwrap().push(lean_unbox(v));
}

/// `x + 1`, after a while when `x` is even (so that a map of its task waits for it).
unsafe extern "C-unwind" fn succ(x: *mut lean_object) -> *mut lean_object {
    let x = lean_unbox(x);
    if x % 2 == 0 {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    lean_box(x + 1)
}

/// The finished task of `x + 1`.
unsafe extern "C-unwind" fn succ_task(x: *mut lean_object) -> *mut lean_object {
    // SAFETY: a scalar moved into a fresh task.
    unsafe { lean_task_pure(lean_box(lean_unbox(x) + 1)) }
}

/// [`succ`] and [`succ_task`] as `BaseIO` actions.
unsafe extern "C-unwind" fn io_succ(x: *mut lean_object, _w: *mut lean_object) -> *mut lean_object {
    lean_box(lean_unbox(x) + 1)
}
unsafe extern "C-unwind" fn io_succ_task(
    x: *mut lean_object,
    w: *mut lean_object,
) -> *mut lean_object {
    // SAFETY: as `succ_task`.
    let _ = w;
    unsafe { lean_task_pure(lean_box(lean_unbox(x) + 1)) }
}

/// A closure of `arity` arguments over `f`.
fn closure(f: *mut c_void, arity: u32) -> *mut lean_object {
    // SAFETY: `f` is code of that arity (the callers').
    unsafe { lean_alloc_closure(f, arity, 0) }
}

/// A task whose value `n` is there (`done`), or still being computed.
fn task(n: usize, done: bool) -> *mut lean_object {
    // SAFETY: fresh objects moved into the tasks.
    unsafe {
        if done {
            lean_task_pure(lean_box(n))
        } else {
            let t = by_ports(|| {
                let from = lean_task_pure(lean_box(n - 1));
                lean_task_map_core(closure(succ as *mut c_void, 1), from, 0, false, false)
            });
            lean_mark_mt(t);
            t
        }
    }
}

/// `t`'s value, told to no one.
fn value(t: *mut lean_object) -> usize {
    // SAFETY: a live task, released after its value is read.
    unsafe {
        let v = lean_unbox(task_value(t));
        lean_dec(t);
        v
    }
}

#[test]
fn values_compiled_code_takes_out_of_tasks_are_told() {
    lean_init_task_manager_using(2);
    set_hook(hook);
    for done in [true, false] {
        // SAFETY: each task is moved into, or released after, the one call that takes it.
        unsafe {
            // `Task.get`, `IO.wait`, `IO.waitAny`
            let t = task(41, done);
            assert_eq!(lean_unbox(lean_task_get(t)), 41);
            assert_eq!(told(), [41]);
            assert_eq!(value(t), 41);
            assert_eq!(told(), []);
            assert_eq!(lean_unbox(lean_task_get_own(task(43, done))), 43);
            assert_eq!(told(), [43]);
            assert_eq!(
                lean_unbox(slean_rt_core::task::lean_io_wait(task(45, done))),
                45
            );
            assert_eq!(told(), [45]);
            let list = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(list, 0, task(47, done));
            lean_ctor_set(list, 1, lean_box(0));
            assert_eq!(
                lean_unbox(slean_rt_core::task::lean_io_wait_any(list)),
                47
            );
            assert_eq!(told(), [47]);
            lean_dec(list);
            for sync in [false, true] {
                // `Task.map`, `Task.bind`, `BaseIO.mapTask`, `BaseIO.bindTask`: what their closures
                // are given, not what those return
                let map = || {
                    let f = closure(succ as *mut c_void, 1);
                    value(lean_task_map_core(f, task(51, done), 0, sync, false))
                };
                let bind = || {
                    let f = closure(succ_task as *mut c_void, 1);
                    value(lean_task_bind_core(task(53, done), f, 0, sync, false))
                };
                let io_map = || {
                    let f = closure(io_succ as *mut c_void, 2);
                    let t = task(55, done);
                    value(slean_rt_core::task::lean_io_map_task(
                        f,
                        t,
                        lean_box(0),
                        sync as u8,
                    ))
                };
                let io_bind = || {
                    let f = closure(io_succ_task as *mut c_void, 2);
                    let t = task(57, done);
                    value(slean_rt_core::task::lean_io_bind_task(
                        t,
                        f,
                        lean_box(0),
                        sync as u8,
                    ))
                };
                assert_eq!([map(), bind(), io_map(), io_bind()], [52, 54, 56, 58]);
                assert_eq!(told(), [51, 53, 55, 57], "done {done}, sync {sync}");
                // a port's, over an environment's own tasks
                assert_eq!(by_ports(map), 52);
                assert_eq!(by_ports(bind), 54);
                assert_eq!(by_ports(io_map), 56);
                assert_eq!(by_ports(io_bind), 58);
                assert_eq!(told(), []);
            }
        }
    }
}
