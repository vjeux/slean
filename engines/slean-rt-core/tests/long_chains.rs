//! spec 010 FR102: an object that alone keeps the next one of a chain, and that one the next, is freed on a small stack, however long
//! the chain is and whatever it's made of. Its own process: the task manager is global, and a chain that is freed with a call for
//! each link ends the process.
#![cfg(feature = "abi")]

use core::ffi::c_void;
use slean_rt_core::lean::*;
use slean_rt_core::task::{
    lean_init_task_manager_using, lean_io_promise_new, lean_io_promise_resolve, lean_task_map_core,
    lean_task_pure,
};

/// (GitHub #59: a module of 16,000 theorems left a chain of as many tasks to a thread with a stack of 2 MiB.)
const LINKS: usize = 200_000;

type Link = fn(*mut lean_object) -> *mut lean_object;

struct Object(*mut lean_object);
// SAFETY: one thread after the other has the object.
unsafe impl Send for Object {}

/// The chain of [`LINKS`] objects that `link` makes, each owning the one before, is freed on a thread with a stack of 64 KiB.
fn is_freed(what: &str, first: *mut lean_object, link: Link) {
    println!("{what}");
    let last = (0..LINKS).fold(first, |o, _| link(o));
    let last = Object(last);
    let free = move || {
        let last = last;
        // SAFETY: the last one's only reference.
        unsafe { lean_dec(last.0) }
    };
    let thread = std::thread::Builder::new().stack_size(64 << 10);
    thread.spawn(free).expect("a thread").join().expect("freed");
}

unsafe extern "C" fn never(_: *mut lean_object, _: *mut lean_object) -> *mut lean_object {
    unreachable!("nobody applies it")
}

/// A closure that keeps `o` and takes one argument more.
fn closure(o: *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh closure, whose one fixed argument is the owned `o`.
    unsafe {
        let c = lean_alloc_closure(never as *mut c_void, 2, 1);
        lean_closure_set(c, 0, o);
        c
    }
}

fn finished_task(o: *mut lean_object) -> *mut lean_object {
    // SAFETY: the owned `o` becomes the task's value.
    unsafe { lean_task_pure(o) }
}

/// A finished task as those of a file's commands are: shared by threads, its value an object that holds the next one.
fn shared_task(o: *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh constructor object that owns `o`; its graph is marked while this thread alone has it.
    unsafe {
        let v = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(v, 0, o);
        let t = lean_task_pure(v);
        lean_mark_mt(t);
        t
    }
}

/// A task that waits for the task `o`.
fn waiting_task(o: *mut lean_object) -> *mut lean_object {
    // SAFETY: an owned closure and an owned task.
    unsafe { lean_task_map_core(closure(lean_box(0)), o, 0, false, false) }
}

/// A promise, kept with `o`.
fn promise(o: *mut lean_object) -> *mut lean_object {
    // SAFETY: a fresh promise, lent for the call that gives it the owned `o` as its value.
    unsafe {
        let p = lean_io_promise_new();
        lean_dec(lean_io_promise_resolve(o, p));
        p
    }
}

fn chains_of_all_but_tasks() -> [(&'static str, Link); 6] {
    // SAFETY: each makes a fresh object that owns `o`.
    unsafe {
        [
            ("constructor objects", |o| {
                let c = lean_alloc_ctor(0, 1, 0);
                lean_ctor_set(c, 0, o);
                c
            }),
            ("arrays", |o| lean_array_push(lean_mk_empty_array(), o)),
            ("closures", closure),
            ("thunks with a value", |o| lean_thunk_pure(o)),
            ("thunks without one", |o| lean_mk_thunk(closure(o))),
            ("reference cells", |o| {
                slean_rt_core::object::lean_st_mk_ref(o)
            }),
        ]
    }
}

/// spec 010 FR102: tasks that have run, that wait and that nobody runs, promises, and objects of all other kinds that hold objects. With a
/// call for each link, the first chain of tasks overflowed the stack.
#[test]
fn a_chain_of_any_length_is_freed_on_a_small_stack() {
    let start = lean_box(0);
    is_freed("finished tasks, without a manager", start, finished_task);
    for (what, link) in chains_of_all_but_tasks() {
        is_freed(what, start, link);
    }
    lean_init_task_manager_using(2);
    is_freed("finished tasks", start, finished_task);
    is_freed("finished tasks that threads share", start, shared_task);
    is_freed("promises", start, promise);
    // SAFETY: a promise that nobody keeps, and a reference to its task for the first of those that wait; the promise's own
    // reference goes at the end.
    unsafe {
        let p = lean_io_promise_new();
        let result = (*lean_to_promise(p)).m_result as *mut lean_object;
        lean_mark_mt(p);
        lean_inc(result);
        is_freed("tasks that wait", result, waiting_task);
        lean_dec(p);
    }
}
