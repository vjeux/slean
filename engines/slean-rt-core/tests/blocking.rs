//! spec 010 FR47: a pool task waiting outside the task manager in `task::blocking` lets another
//! standard worker run the queued tasks. Its own process: the task manager is global, started here
//! with one worker.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{blocking, lean_init_task_manager_using, lean_task_spawn_core};
use std::sync::Mutex;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::Duration;

/// A waiter's channel: the receiver its task takes, the sender the signalling task uses.
struct Chan {
    rx: Mutex<Option<Receiver<()>>>,
    tx: Mutex<Option<Sender<()>>>,
}

static PLAIN: Chan = Chan {
    rx: Mutex::new(None),
    tx: Mutex::new(None),
};
static BLOCKING: Chan = Chan {
    rx: Mutex::new(None),
    tx: Mutex::new(None),
};

impl Chan {
    fn open(&self) {
        let (tx, rx) = channel();
        *self.tx.lock().unwrap() = Some(tx);
        *self.rx.lock().unwrap() = Some(rx);
    }

    /// Waits at most `d` for the signal, in `blocking` or not: whether it came.
    fn wait(&self, d: Duration, in_blocking: bool) -> lean_obj_res {
        let rx = self.rx.lock().unwrap().take().unwrap();
        let got = if in_blocking {
            blocking(|| rx.recv_timeout(d).is_ok())
        } else {
            rx.recv_timeout(d).is_ok()
        };
        lean_box(got as usize)
    }

    fn signal(&self) -> lean_obj_res {
        let _ = self.tx.lock().unwrap().as_ref().unwrap().send(());
        lean_box(1)
    }
}

extern "C" fn wait_plain(_unit: *mut lean_object) -> *mut lean_object {
    PLAIN.wait(Duration::from_millis(300), false)
}

extern "C" fn signal_plain(_unit: *mut lean_object) -> *mut lean_object {
    PLAIN.signal()
}

extern "C" fn wait_blocking(_unit: *mut lean_object) -> *mut lean_object {
    BLOCKING.wait(Duration::from_secs(10), true)
}

extern "C" fn signal_blocking(_unit: *mut lean_object) -> *mut lean_object {
    BLOCKING.signal()
}

fn spawn(f: extern "C" fn(*mut lean_object) -> *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh closure of arity 1 over `f`, moved into the task.
    unsafe { lean_task_spawn_core(lean_alloc_closure(f as *mut c_void, 1, 0), 0, false) }
}

fn get(t: *mut lean_object) -> usize {
    // SAFETY: a task spawned above, its value a scalar.
    lean_unbox(unsafe { lean_task_get_own(t) })
}

/// spec 010 FR47: with one standard worker, a task waiting for a signal that a task queued after
/// it sends never gets it (the queued task waits for the worker); waiting in `blocking`, it gets
/// it, the queued task running on a worker lent meanwhile.
#[test]
fn a_task_waiting_in_blocking_lends_its_worker_to_the_queue() {
    lean_init_task_manager_using(1);
    PLAIN.open();
    BLOCKING.open();
    // The positive control: the signalling task runs only once the waiter gave up.
    let waiter = spawn(wait_plain);
    let signaller = spawn(signal_plain);
    assert_eq!(
        get(waiter),
        0,
        "the queued task ran while the only worker waited"
    );
    assert_eq!(get(signaller), 1);
    let waiter = spawn(wait_blocking);
    let signaller = spawn(signal_blocking);
    assert_eq!(
        get(waiter),
        1,
        "the queued task did not run while the worker waited"
    );
    assert_eq!(get(signaller), 1);
}
