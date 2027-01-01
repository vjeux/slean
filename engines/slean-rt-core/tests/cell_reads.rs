//! spec 043 FR19: compiled code's reads and writes of a reference cell that several threads share, or that
//! is persistent, are told to the hooks, and a cell that a task gives back as whoever's work the task is. So
//! is what it asks of and does to a promise, a task or a lock. Its own process: the hooks are set once.
#![cfg(feature = "abi")]

use slean_rt_core::cell_reads::{Hooks, a_builtin_made, set_hooks};
use slean_rt_core::lean::*;
use slean_rt_core::mutex::*;
use slean_rt_core::object::{cell_exchange, cell_get, cell_put, cell_take};
use slean_rt_core::task_context::{TaskContextHooks, set_task_context_hooks};
use slean_rt_core::task_reads::by_ports;
use std::cell::Cell;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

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

/// Runs until it's canceled.
unsafe extern "C-unwind" fn until_canceled(_: *mut lean_object) -> *mut lean_object {
    while !lean_io_check_canceled_core() {
        std::thread::yield_now();
    }
    lean_box(0)
}

/// The one of a builtin initializer's that's no registry.
static CACHE: AtomicUsize = AtomicUsize::new(0);

/// What was told, in order, and of what: `r`, `b`, `w` or `s` (read, about to be written, written, shared; `R`, `W`: a registry; `S`: shared in a context); `a`, `c`, `t` or
/// `f` (asked for its state, changed, taken, freed; the letter in capitals: of a task made in a context).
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
        read: |c, registry| tell(if registry { 'R' } else { 'r' }, c),
        token: |c| tell('q', c),
        writes: |c| tell('b', c),
        written: |c, registry| tell(if registry { 'W' } else { 'w' }, c),
        is_a_cache: |c| c == CACHE.load(Relaxed),
        shared: |c| tell(if CONTEXT.get() == 0 { 's' } else { 'S' }, c),
        asked: |o| tell(if o.context == 0 { 'a' } else { 'A' }, o.address),
        changed: |o| tell(if o.context == 0 { 'c' } else { 'C' }, o.address),
        lock: |o, taken| tell(if taken { 't' } else { 'f' }, o.address),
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
    let all = |c| ['r', 'b', 'w', 'b', 'w', 'b', 'w', 'b', 'w'].map(|what| (what, c));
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
    assert_eq!(
        told(),
        ['b', 'w', 'b', 'w'].map(|what| (what, id(persistent)))
    );
    by_ports(|| {
        compiled(persistent);
        quiet(persistent);
    });
    assert_eq!(told(), []);

    // Looked at and written in one step: nobody reads it or writes it meanwhile, and only a write is told of.
    for cell in [own, shared, persistent] {
        let is_told = if cell == own { 0 } else { 2 };
        let holds = |n| {
            // SAFETY: a live cell that holds a scalar.
            assert_eq!(unsafe { cell_get(cell) }, lean_box(n));
        };
        // SAFETY: a live cell, and a scalar for it.
        unsafe {
            cell_put(cell, lean_box(5));
            told();
            cell_exchange(cell, false, |was| (was == lean_box(6)).then(|| lean_box(7)));
            holds(5);
            assert_eq!(told(), []);
            cell_exchange(cell, true, |was| (was == lean_box(5)).then(|| lean_box(7)));
        }
        holds(7);
        assert_eq!(told(), [('b', id(cell)), ('w', id(cell))][..is_told]);
    }
    for cell in [shared, persistent].map(id) {
        let at = move || cell as *mut lean_object;
        std::thread::scope(|s| {
            // SAFETY: a live cell, shared between threads, and scalars for it.
            unsafe {
                cell_exchange(at(), false, |was| {
                    let looks = s.spawn(move || {
                        let mut is_asked = false;
                        cell_exchange(at(), true, |_| {
                            is_asked = true;
                            None
                        });
                        is_asked
                    });
                    assert!(!looks.join().unwrap(), "another one is at it");
                    s.spawn(move || {
                        cell_exchange(at(), false, |was| Some(lean_box(lean_unbox(was) + 1)))
                    });
                    Some(lean_box(lean_unbox(was) + 10))
                });
            }
        });
        // SAFETY: as above.
        assert_eq!(unsafe { cell_get(at()) }, lean_box(18));
        assert_eq!(told().iter().filter(|(what, _)| *what == 'b').count(), 2);
    }

    // A builtin initializer's, in a process without sessions: a registry, by itself or in what it made (a `Std.Mutex`), and one that's none. No scalar and nothing else is a cell.
    // SAFETY: fresh cells and a fresh object over one, marked and kept for the process's life.
    let [registry, held, cache] = [0, 1, 2].map(|n| unsafe { lean_st_mk_ref(lean_box(n)) });
    CACHE.store(id(cache), Relaxed);
    unsafe {
        let o = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(o, 0, lean_box(0));
        lean_ctor_set(o, 1, held);
        for value in [
            registry,
            o,
            cache,
            lean_box(5),
            lean_mk_string(c"a text".as_ptr()),
        ] {
            lean_mark_persistent(value);
            a_builtin_made(value);
        }
    }
    for (cell, [read, writes]) in [
        (registry, ['R', 'W']),
        (held, ['R', 'W']),
        (cache, ['r', 'w']),
    ] {
        compiled(cell);
        let all = [read, 'b', writes, 'b', writes, 'b', writes, 'b', writes];
        assert_eq!(told(), all.map(|what| (what, id(cell))));
        quiet(cell);
        let all = ['b', writes, 'b', writes];
        assert_eq!(told(), all.map(|what| (what, id(cell))));
    }

    // A task's answer becomes shared in the task's context.
    set_task_context_hooks(TaskContextHooks {
        capture: |_| CONTEXT.get(),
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

    // A promise, known by its task: it's asked for its state while it has none for good, and changes once.
    // SAFETY: a fresh promise and its task, kept for the process's life; the values are scalars.
    unsafe {
        let p = lean_io_promise_new();
        let t = lean_io_promise_result_opt(p);
        assert_eq!(told(), [('s', id(t))]);
        lean_io_get_task_state(t);
        lean_dec(lean_io_promise_resolve(lean_box(1), p));
        assert_eq!(told(), [('a', id(t)), ('c', id(t))]);
        lean_io_get_task_state(t);
        lean_dec(lean_io_promise_resolve(lean_box(2), p));
        assert_eq!(told(), []);
        // slean's own code tells nobody
        let p = lean_io_promise_new();
        told();
        resolve_promise(lean_box(1), p);
        assert_eq!(told(), []);
    }

    // A task that another one's work cancels: whose it is, while it runs.
    // SAFETY: a closure over `until_canceled`, of its arity, moved into a task that is kept.
    unsafe {
        CONTEXT.set(7);
        let act = lean_alloc_closure(until_canceled as *mut core::ffi::c_void, 1, 0);
        let t = lean_task_spawn_core(act, 0, true);
        CONTEXT.set(0);
        let state = lean_io_get_task_state(t);
        assert_ne!(state, 2, "it runs until it's canceled");
        lean_dec(lean_io_cancel(t));
        assert_eq!(told(), [('A', id(t)), ('C', id(t))]);
        lean_task_get(t);
        lean_dec(lean_io_cancel(t));
        assert_eq!(told(), [], "it has ended");
        // `IO.waitAny` asks for the state of each
        let p = lean_io_promise_new();
        let q = lean_io_promise_result_opt(p);
        told();
        let list = |head, tail| {
            let l = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(l, 0, head);
            lean_ctor_set(l, 1, tail);
            l
        };
        let tasks = list(q, list(t, lean_box(0)));
        lean_io_wait_any(tasks);
        assert_eq!(told(), [('a', id(q))]);
    }

    // Locks and a condition variable.
    // SAFETY: fresh objects of the runtime's, each lock taken and freed by this thread.
    unsafe {
        let (base, own, both) = (
            lean_io_basemutex_new(),
            lean_io_baserecmutex_new(),
            lean_io_basesharedmutex_new(),
        );
        assert_eq!(told(), [base, own, both].map(|m| ('s', id(m))));
        lean_io_basemutex_lock(base);
        assert_eq!(lean_io_basemutex_try_lock(base), 0);
        lean_io_basemutex_unlock(base);
        assert_eq!(lean_io_basemutex_try_lock(base), 1);
        assert_eq!(told(), ['t', 'a', 'f', 'a', 't'].map(|w| (w, id(base))));
        lean_io_baserecmutex_lock(own);
        assert_eq!(lean_io_baserecmutex_try_lock(own), 1);
        lean_io_baserecmutex_unlock(own);
        assert_eq!(told(), ['t', 'a', 't', 'f'].map(|w| (w, id(own))));
        lean_io_basesharedmutex_read(both);
        assert_eq!(lean_io_basesharedmutex_try_write(both), 0);
        lean_io_basesharedmutex_unlock_read(both);
        lean_io_basesharedmutex_write(both);
        assert_eq!(lean_io_basesharedmutex_try_read(both), 0);
        lean_io_basesharedmutex_unlock_write(both);
        let all = ['t', 'a', 'f', 't', 'a', 'f'].map(|w| (w, id(both)));
        assert_eq!(told(), all);
        let c = lean_io_condvar_new();
        lean_io_condvar_notify_one(c);
        lean_io_condvar_notify_all(c);
        assert_eq!(told(), ['s', 'c', 'c'].map(|w| (w, id(c))));
    }
}
