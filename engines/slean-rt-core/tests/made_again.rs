//! spec 043 FR39: where slean makes the calls of an old command again, whoever keeps the module's commands hears of it before one of them says something or reaches outside Lean, in the tasks that they make, too; and of nothing that anybody else does.
//! Its own process: whom it tells is set once.
#![cfg(feature = "abi")]

// the `IO.Error` constructors the runtime calls (slean-init's ports of `Init`'s)
use slean_init as _;
// slean-rt-std's C entries those ports call
use slean_rt as _;

use slean_rt_core::lean::*;
use slean_rt_core::observe::{Again, is_made_again, makes_again, own, set_again_hook};
use slean_rt_core::task::{lean_init_task_manager_using, lean_task_get, lean_task_spawn_core};
use std::sync::atomic::{AtomicUsize, Ordering};

static TOLD: AtomicUsize = AtomicUsize::new(0);
/// How far the threads have come.
static AT: AtomicUsize = AtomicUsize::new(0);

fn waits_for(n: usize) {
    while AT.load(Ordering::SeqCst) < n {
        std::thread::yield_now();
    }
}

/// How often `f` tells.
fn tells(f: impl FnOnce()) -> usize {
    let before = TOLD.load(Ordering::SeqCst);
    f();
    TOLD.load(Ordering::SeqCst) - before
}

/// `panic! "said"`.
fn panics() {
    // SAFETY: a fresh owned message and a boxed default value, as `panic!` passes them.
    unsafe {
        let m = slean_rt_core::string::lean_mk_string(c"said".as_ptr());
        slean_rt_core::object::lean_panic_fn(lean_box(0), m);
    }
}

fn asks_for_the_time() {
    // SAFETY: an owned number.
    unsafe { lean_dec(slean_rt_core::io::lean_io_mono_ms_now()) }
}

/// Waits for a task that runs `f`.
fn in_a_task(f: extern "C-unwind" fn(*mut lean_object) -> *mut lean_object) {
    // SAFETY: a closure of one argument, none of which is fixed; the task is this thread's own.
    unsafe {
        let task = lean_task_spawn_core(
            lean_alloc_closure(f as *mut core::ffi::c_void, 1, 0),
            0,
            false,
        );
        lean_task_get(task);
        lean_dec(task);
    }
}

extern "C-unwind" fn a_panic(_: *mut lean_object) -> *mut lean_object {
    panics();
    lean_box(0)
}

extern "C-unwind" fn a_task_s_task(_: *mut lean_object) -> *mut lean_object {
    in_a_task(a_panic);
    lean_box(0)
}

extern "C-unwind" fn made_before(_: *mut lean_object) -> *mut lean_object {
    waits_for(1);
    assert_eq!(is_made_again(), Again::No);
    panics();
    AT.fetch_add(1, Ordering::SeqCst);
    lean_box(0)
}

#[test]
fn what_an_old_command_says_again_is_told_of_first() {
    lean_init_task_manager_using(4);
    set_again_hook(|| _ = TOLD.fetch_add(1, Ordering::SeqCst));
    for how in [Again::GivenBack, Again::Compared] {
        let again = |f: &dyn Fn()| tells(|| makes_again(how, f));
        assert_eq!(again(&panics), 1, "a panic");
        assert_eq!(again(&asks_for_the_time), 1, "the time");
        assert_eq!(again(&|| in_a_task(a_panic)), 1, "a task's");
        assert_eq!(again(&|| in_a_task(a_task_s_task)), 1, "its task's");
        // (slean's own code knows what it asks the system for)
        assert_eq!(again(&|| own(asks_for_the_time)), 0);
        assert_eq!(again(&|| ()), 0);
    }
    assert_eq!(
        tells(panics) + tells(|| in_a_task(a_panic)),
        0,
        "anybody else's"
    );
    // what's compared stays that where it gives something back
    makes_again(Again::Compared, || {
        makes_again(Again::GivenBack, || {
            assert_eq!(is_made_again(), Again::Compared)
        });
    });
    // while one thread is at it, a task that was made before says something, and so does another thread
    let others = tells(|| {
        // SAFETY: as in `in_a_task`.
        let task = unsafe {
            lean_task_spawn_core(
                lean_alloc_closure(made_before as *mut core::ffi::c_void, 1, 0),
                0,
                false,
            )
        };
        let other = std::thread::spawn(|| {
            waits_for(1);
            panics();
            AT.fetch_add(1, Ordering::SeqCst);
        });
        makes_again(Again::Compared, || {
            AT.store(1, Ordering::SeqCst);
            waits_for(3);
        });
        other.join().unwrap();
        // SAFETY: as above.
        unsafe {
            lean_task_get(task);
            lean_dec(task);
        }
    });
    assert_eq!(others, 0);
    assert_eq!(is_made_again(), Again::No);
}
