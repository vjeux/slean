//! spec 010 FR54: a `Task.bind` whose task loses its last owner while its function runs releases the
//! continuation it left for an unfinished nested task. Its own process: the task manager is global,
//! started here with two workers.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use core::sync::atomic::{AtomicI32, AtomicUsize, Ordering};
use slean_rt_core::lean::*;
use slean_rt_core::task::{
    lean_init_task_manager_using, lean_io_promise_new, lean_task_bind_core, lean_task_pure,
};

/// The bind task, whose only reference the bind's function drops.
static BIND_TASK: AtomicUsize = AtomicUsize::new(0);
/// The unfinished task the bind's function returns (a promise's, never resolved).
static NESTED: AtomicUsize = AtomicUsize::new(0);
/// Whether the bind's function ran (and returned).
static RAN: AtomicUsize = AtomicUsize::new(0);

/// The bind's function: the bind task's last owner goes (its task deactivated while it runs), and
/// an unfinished nested task comes back, a reference to it given to the bind.
extern "C" fn drop_self_then_wait(v: *mut lean_object) -> *mut lean_object {
    // SAFETY: the owned value released; the bind task's one reference (the test's, handed over)
    // released; a new reference to the nested task returned.
    unsafe {
        lean_dec(v);
        // (the test stores the task after `lean_task_bind_core` returns, which may be later)
        let mut bind = BIND_TASK.load(Ordering::SeqCst);
        while bind == 0 {
            std::thread::yield_now();
            bind = BIND_TASK.load(Ordering::SeqCst);
        }
        lean_dec_ref(bind as *mut lean_object);
        let nested = NESTED.load(Ordering::SeqCst) as *mut lean_object;
        lean_inc(nested);
        RAN.store(1, Ordering::SeqCst);
        nested
    }
}

/// The reference count of the multi-threaded object `o`, read atomically.
fn mt_refs(o: *mut lean_object) -> i32 {
    // SAFETY: a live object's header word, read as the atomic it is for a multi-threaded object.
    -unsafe { (*(o as *const AtomicI32)).load(Ordering::SeqCst) }
}

/// spec 010 FR54: the continuation `task_bind_fn1` leaves (a closure holding the nested task) is
/// released when the bind task was deactivated while its function ran: the nested task's reference
/// count comes back to what the promise and this test hold. Written into the task's imp without
/// the manager's lock, the continuation went unseen by that deactivation and leaked with the task.
#[test]
fn a_bind_deactivated_while_running_releases_its_continuation() {
    // SAFETY: the task manager started once in this process; the bind's tasks and closure are
    // owned as the entries' Lean signatures say; the promise and its task stay alive (the test
    // holds them) until the end.
    unsafe {
        lean_init_task_manager_using(2);
        let promise = lean_io_promise_new();
        let nested = (*lean_to_promise(promise)).m_result as *mut lean_object;
        lean_mark_mt(promise);
        lean_inc(nested);
        let before = mt_refs(nested);
        NESTED.store(nested as usize, Ordering::SeqCst);
        let f = lean_alloc_closure(drop_self_then_wait as *mut c_void, 1, 0);
        let x = lean_task_pure(lean_box(1));
        // the bind's one reference handed to its function (it runs once `x`, finished, is seen)
        let bind = lean_task_bind_core(x, f, 0, false, false);
        BIND_TASK.store(bind as usize, Ordering::SeqCst);
        // the bind runs on a worker: wait for its function, then for its continuation's release
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
        while RAN.load(Ordering::SeqCst) == 0 && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        assert_eq!(RAN.load(Ordering::SeqCst), 1, "the bind's function ran");
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
        while mt_refs(nested) != before && std::time::Instant::now() < deadline {
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        assert_eq!(
            mt_refs(nested),
            before,
            "the continuation holding the nested task leaked"
        );
        lean_dec(nested);
        lean_dec(promise);
    }
}
