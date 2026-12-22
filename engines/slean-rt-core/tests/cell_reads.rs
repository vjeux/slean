//! spec 043 FR19: compiled code's reads and writes of a reference cell that several threads share, or that
//! is persistent, are told to the hooks. Its own process: the hooks are set once.
#![cfg(feature = "abi")]

use slean_rt_core::cell_reads::{Hooks, set_hooks};
use slean_rt_core::lean::*;
use slean_rt_core::object::{cell_get, cell_put, cell_take};
use slean_rt_core::task_reads::by_ports;
use std::sync::Mutex;

// Lean's `Init` is not linked into the tests, and the runtime's panic path needs this symbol.
#[unsafe(no_mangle)]
extern "C" fn lean_io_eprintln(_s: *mut lean_object) -> *mut lean_object {
    lean_box(0)
}

/// What was told, in order: `r`, `w` or `s` (read, written, shared) and the cell.
static TOLD: Mutex<Vec<(char, usize)>> = Mutex::new(Vec::new());

fn tell(what: char, cell: usize) {
    TOLD.lock().unwrap().push((what, cell));
}

fn told() -> Vec<(char, usize)> {
    std::mem::take(&mut TOLD.lock().unwrap())
}

/// Every access compiled code makes of the cell `r`, which holds a scalar: a read, a write, a swap,
/// and the take and put of `modify`.
fn compiled(r: *mut lean_object) {
    // SAFETY: a live cell, whose value is a scalar throughout.
    unsafe {
        let v = lean_st_ref_get(r);
        lean_st_ref_put(r, v);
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
        shared: |c| tell('s', c),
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
    let all = |c| [('r', c), ('w', c), ('w', c), ('w', c)];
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
}
