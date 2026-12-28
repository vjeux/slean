//! spec 003 FR17: a promise that dies while its thread holds up every free of a region (`slean_base::regions::reading`, `letting_go`) ends behind
//! that: its end runs the program's code. (Red first: such a file stood still for good, and with it every module of the build that freed something.)
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_base::regions::{Kept, count_freed, is_read, reading};
use slean_rt_core::lean::*;
use slean_rt_core::task::{lean_init_task_manager_using, lean_io_promise_new, lean_task_map_core};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Arc, Mutex};
use std::time::Duration;

mod frame_stubs;

type Body = Box<dyn Fn() + Send + Sync>;

extern "C" fn call(body: *mut lean_object, arg: *mut lean_object) -> *mut lean_object {
    // SAFETY: a leaked `Body`'s address ([`promise_with`]); an owned argument.
    unsafe {
        (*(lean_unbox(body) as *const Body))();
        lean_dec(arg);
    }
    lean_box(0)
}

/// The one reference to a promise, or to something else.
struct Promise(*mut lean_object);
// SAFETY: it's marked multi-threaded.
unsafe impl Send for Promise {}

impl Drop for Promise {
    fn drop(&mut self) {
        // SAFETY: the reference that it stands for.
        unsafe { lean_dec(self.0) };
    }
}

/// A promise that nobody resolves, and a `sync` task that runs `body` when it's gone.
fn promise_with(body: impl Fn() + Send + Sync + 'static) -> Promise {
    let body: *mut Body = Box::into_raw(Box::new(Box::new(body)));
    // SAFETY: a fresh closure of arity 2 with one fixed argument, a scalar; a fresh promise, whose task gets a reference for the new one.
    unsafe {
        let c = lean_alloc_closure(call as *mut c_void, 2, 1);
        lean_closure_set(c, 0, lean_box(body as usize));
        let p = lean_io_promise_new();
        lean_mark_mt(p);
        let t = (*lean_to_promise(p)).m_result as *mut lean_object;
        lean_inc(t);
        lean_dec(lean_task_map_core(c, t, 0, true, true));
        Promise(p)
    }
}

/// A `sync` task's body that has another thread free a region, and waits until it has.
fn waits_for_a_free(said: &Arc<Mutex<Vec<u32>>>, n: u32) -> impl Fn() + Send + Sync + 'static {
    let said = said.clone();
    move || {
        assert!(!is_read(), "the program's code runs while every free waits");
        let (freed, is_freed): (_, Receiver<()>) = channel();
        std::thread::spawn(move || {
            count_freed();
            freed.send(()).unwrap();
        });
        let waited = is_freed.recv_timeout(Duration::from_secs(20));
        assert!(waited.is_ok(), "the free waits for whoever waits for it");
        said.lock().unwrap().push(n);
    }
}

/// Each time the tasks have run once what let go of their promises is through, in the order in which these died.
#[test]
fn a_promise_that_dies_while_every_free_waits_ends_behind_that() {
    // SAFETY: once in this process.
    unsafe { slean_rt_core::init::lean_initialize_runtime_module() };
    lean_init_task_manager_using(2);
    let said = Arc::new(Mutex::new(Vec::new()));
    let promise = |n| promise_with(waits_for_a_free(&said, n));
    let have_run = || std::mem::take(&mut *said.lock().unwrap());

    // let go of as any value is
    drop(promise(1));
    assert_eq!(have_run(), [1]);
    // what was kept of an environment, by a thread
    drop(Kept::new([promise(1), promise(2), promise(3)]));
    assert_eq!(have_run(), [1, 2, 3]);
    // in the middle of what holds up every free, and of more of the same in there
    let (first, second) = (Kept::new(promise(1)), promise(2));
    reading(|| {
        drop(first);
        reading(|| drop(second));
        assert_eq!(have_run(), []);
    });
    assert_eq!(have_run(), [1, 2]);
    // a timer, whose end waits for the loop while its `sync` task runs there
    let of_a_timer = {
        // SAFETY: a new timer that never fires here, and the promise it has, both owned.
        let (timer, p) = unsafe {
            let value = |r| {
                let v = lean_io_result_get_value(r);
                lean_inc(v);
                lean_dec(r);
                v
            };
            let timer = value(slean_rt_core::uv::timer::lean_uv_timer_mk(3_600_000, 0));
            lean_mark_mt(timer);
            (
                timer,
                value(slean_rt_core::uv::timer::lean_uv_timer_next(timer)),
            )
        };
        drop(Promise(p));
        Promise(timer)
    };
    reading(|| {
        drop(of_a_timer);
        assert!(is_read());
    });
    // one that was resolved sets nothing free
    let resolved = promise(1);
    // SAFETY: a live promise, a scalar.
    unsafe {
        lean_dec(slean_rt_core::task::lean_io_promise_resolve(
            lean_box(0),
            resolved.0,
        ))
    };
    assert_eq!(have_run(), [1]);
    drop(Kept::new(resolved));
    assert_eq!(have_run(), []);
}
