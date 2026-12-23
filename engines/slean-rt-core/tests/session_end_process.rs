//! spec 044 FR39: the process's end waits for no task of a session that ended, however long it runs. Its own
//! process: the task manager is global, and ends here.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::session::Session;
use slean_rt_core::task::{
    lean_finalize_task_manager, lean_init_task_manager_using, lean_task_spawn_core,
};
use std::sync::atomic::{AtomicUsize, Ordering};

mod frame_stubs;

static STARTED: AtomicUsize = AtomicUsize::new(0);

extern "C" fn never_ends(_unit: *mut lean_object) -> *mut lean_object {
    STARTED.fetch_add(1, Ordering::SeqCst);
    loop {
        std::thread::sleep(std::time::Duration::from_secs(1));
    }
}

/// spec 044 FR39: a module left two tasks that never end, one on the only standard worker and one on a
/// thread of its own: `lake build` ends, as after a stock `lean` that left them.
#[test]
fn the_process_ends_while_a_session_s_tasks_run() {
    lean_init_task_manager_using(1);
    let s = Session::new();
    s.run(|| {
        for prio in [0, 9] {
            // SAFETY: a fresh closure of arity 1, moved into a task that holds itself.
            unsafe {
                lean_dec(lean_task_spawn_core(
                    lean_alloc_closure(never_ends as *mut c_void, 1, 0),
                    prio,
                    true,
                ))
            };
        }
    })
    .unwrap();
    while STARTED.load(Ordering::SeqCst) < 2 {
        std::thread::yield_now();
    }
    s.end();
    drop(s);
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        lean_finalize_task_manager();
        tx.send(()).unwrap();
    });
    rx.recv_timeout(std::time::Duration::from_secs(20))
        .expect("the process's end waited for the session's tasks");
}
