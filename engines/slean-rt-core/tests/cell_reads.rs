//! spec 043 FR19: compiled code's reads and writes of a reference cell that several threads share, or that
//! is persistent, are told to the hooks, and a cell that a task gives back as whoever's work the task is.
//! Its own process: the hooks are set once.
#![cfg(feature = "abi")]

use slean_rt_core::cell_reads::{Hooks, set_hooks};
use slean_rt_core::lean::*;
use slean_rt_core::object::{cell_get, cell_put, cell_take};
use slean_rt_core::task::lean_init_task_manager_using;
use slean_rt_core::task_context::{TaskContextHooks, set_task_context_hooks};
use slean_rt_core::task_reads::by_ports;
use std::cell::Cell;
use std::sync::Mutex;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

thread_local! {
    /// Whose work this thread does (0: nobody's), which follows tasks.
    static CONTEXT: Cell<usize> = const { Cell::new(0) };
}

/// A new cell, as a task's answer.
unsafe extern "C-unwind" fn new_cell(_: *mut lean_object) -> *mut lean_object {
    // SAFETY: a scalar in a fresh cell.
    unsafe { lean_st_mk_ref(lean_box(0)) }
}

/// What was told, in order: `r`, `w` or `s` (read, written, shared; `S`: shared in a context) and the cell.
static TOLD: Mutex<Vec<(char, usize)>> = Mutex::new(Vec::new());

fn tell(what: char, cell: usize) {
    TOLD.lock().unwrap().push((what, cell));
}

fn told() -> Vec<(char, usize)> {
    std::mem::take(&mut TOLD.lock().unwrap())
}

/// Every access compiled code makes of the cell `r`, which holds a scalar: a read, a write (up to v4.34
/// `ST.Prim.Ref.set` is a function of its own), a swap, and the take and put of `modify`.
fn compiled(r: *mut lean_object) {
    // SAFETY: a live cell, whose value is a scalar throughout.
    unsafe {
        let v = lean_st_ref_get(r);
        lean_st_ref_put(r, v);
        lean_st_ref_set(r, v);
        lean_st_ref_swap(r, v);
        lean_st_ref_put(r, lean_st_ref_take(r));
    }
}

/// The same accesses as slean's own code makes them.
fn quiet(r: *mut lean_object) {
    // SAFETY: as in `compiled`.
    unsafe {
        let v = cell_get(r);
        cell_put(r, v);
        cell_put(r, cell_take(r));
    }
}

#[test]
fn shared_cells_are_told_of() {
    set_hooks(Hooks {
        read: |c| tell('r', c),
        written: |c, registry| {
            assert!(!registry, "no builtin initializer made it");
            tell('w', c);
        },
        shared: |c| tell(if CONTEXT.get() == 0 { 's' } else { 'S' }, c),
    });
    // SAFETY: fresh cells, each marked as its line says and kept for the process's life.
    let [own, shared, persistent] = [0, 1, 2].map(|n| unsafe { lean_st_mk_ref(lean_box(n)) });
    let id = |r: *mut lean_object| r as usize;

    // One thread's own.
    compiled(own);
    quiet(own);
    assert_eq!(told(), []);

    // Shared between threads: from the moment it is marked, also inside another object.
    // SAFETY: a fresh constructor object over the cell, marked with it.
    unsafe {
        let o = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(o, 0, shared);
        lean_mark_mt(o);
        lean_mark_mt(o);
    }
    assert_eq!(told(), [('s', id(shared))]);
    compiled(shared);
    let all = |c| [('r', c), ('w', c), ('w', c), ('w', c), ('w', c)];
    assert_eq!(told(), all(id(shared)));
    quiet(shared);
    by_ports(|| compiled(shared));
    assert_eq!(told(), []);

    // Persistent, as an initializer's: slean's own writes are told too.
    // SAFETY: a fresh cell.
    unsafe { lean_mark_persistent(persistent) };
    assert_eq!(told(), []);
    compiled(persistent);
    assert_eq!(told(), all(id(persistent)));
    quiet(persistent);
    assert_eq!(told(), [('w', id(persistent)), ('w', id(persistent))]);
    by_ports(|| {
        compiled(persistent);
        quiet(persistent);
    });
    assert_eq!(told(), []);

    // A task's answer becomes shared in the task's context.
    set_task_context_hooks(TaskContextHooks {
        capture: || CONTEXT.get(),
        enter: |c| CONTEXT.set(c),
        exit: |_| CONTEXT.set(0),
        release: |_| (),
    });
    lean_init_task_manager_using(1);
    for (context, what) in [(7, 'S'), (0, 's')] {
        CONTEXT.set(context);
        // SAFETY: a closure over `new_cell`, of its arity, moved into a task that is waited for.
        let cell = unsafe {
            let act = lean_alloc_closure(new_cell as *mut core::ffi::c_void, 1, 0);
            lean_task_get(lean_task_spawn_core(act, 0, false))
        };
        assert_eq!(told(), [(what, id(cell))]);
    }
}
