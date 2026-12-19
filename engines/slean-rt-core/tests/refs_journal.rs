//! The reference-cell journal (spec 027 FR27): this binary links slean-rt-core alone and writes its
//! cells through the runtime's own `ST.Ref` primitives.
#![cfg(feature = "abi")]

use slean_rt_core::lean::*;
use slean_rt_core::object::{
    lean_st_mk_ref, lean_st_ref_get, lean_st_ref_put, lean_st_ref_swap, lean_st_ref_take,
};
use slean_rt_core::refs::{
    Leaky, journal_begin, journal_begin_unwatched, on_rollback, spawns_unwatched,
};
use std::cell::Cell;
use std::rc::Rc;

/// The boxed value in cell `r`.
unsafe fn read(r: *mut lean_object) -> usize {
    unsafe {
        let v = lean_st_ref_get(r);
        let n = lean_unbox(v);
        lean_dec(v);
        n
    }
}

/// `r := n` (`ST.Ref.set`).
unsafe fn set(r: *mut lean_object, n: usize) {
    unsafe { lean_dec(lean_st_ref_put(r, lean_box(n))) };
}

/// `r.modify (· + 1)` (the take and put Lean compiles it to).
unsafe fn bump(r: *mut lean_object) {
    unsafe {
        let v = lean_st_ref_take(r);
        let n = lean_unbox(v);
        lean_dec(v);
        lean_dec(lean_st_ref_put(r, lean_box(n + 1)));
    }
}

/// spec 027 FR27: a rollback puts back each cell's value from when the journal opened, whatever
/// writes came after (`set`, `modify`'s take and put, `swap`), and the Rust state an undo action
/// names; a commit keeps the writes.
#[test]
fn a_rollback_puts_back_what_the_journal_saw_written() {
    // SAFETY: cells made and released here, written through the runtime's primitives.
    unsafe {
        let a = lean_st_mk_ref(lean_box(1));
        let b = lean_st_mk_ref(lean_box(10));
        let rust = Rc::new(Cell::new(7));
        let j = journal_begin();
        set(a, 2);
        bump(a);
        lean_dec(lean_st_ref_swap(b, lean_box(11)));
        let r = rust.clone();
        on_rollback(move || r.set(7));
        rust.set(8);
        assert_eq!((read(a), read(b)), (3, 11));
        assert!(j.rollback().is_ok());
        assert_eq!((read(a), read(b), rust.get()), (1, 10, 7));
        let j = journal_begin();
        set(a, 5);
        j.commit();
        assert_eq!(read(a), 5);
        // Outside a journal, a write is not recorded and an undo action is dropped.
        let r = rust.clone();
        on_rollback(move || r.set(0));
        set(a, 6);
        let j = journal_begin();
        assert!(j.rollback().is_ok());
        assert_eq!((read(a), rust.get()), (6, 7));
        lean_dec(a);
        lean_dec(b);
    }
}

/// spec 027 FR27: a journal opened inside another and committed hands its records to the outer
/// one, whose rollback puts back the values from before both; one rolled back inside a committed
/// outer journal puts back only its own writes.
#[test]
fn nested_journals_hand_their_records_out() {
    // SAFETY: as above.
    unsafe {
        let a = lean_st_mk_ref(lean_box(1));
        let outer = journal_begin();
        set(a, 2);
        let inner = journal_begin();
        set(a, 3);
        inner.commit();
        let c = lean_st_mk_ref(lean_box(20));
        let inner = journal_begin();
        set(c, 21);
        assert!(inner.rollback().is_ok());
        assert_eq!(read(c), 20);
        assert!(outer.rollback().is_ok());
        assert_eq!(read(a), 1);
        let outer = journal_begin();
        let inner = journal_begin();
        set(a, 4);
        assert!(inner.rollback().is_ok());
        set(a, 5);
        drop(outer);
        assert_eq!(read(a), 5);
        lean_dec(a);
        lean_dec(c);
    }
}

/// A fresh constructor object (whose address names it), owned by the caller.
unsafe fn obj(tag: u32) -> *mut lean_object {
    unsafe { lean_alloc_ctor(tag, 0, 0) }
}

/// The object in cell `r`, by address.
unsafe fn addr(r: *mut lean_object) -> usize {
    unsafe {
        let v = lean_st_ref_get(r);
        lean_dec(v);
        v as usize
    }
}

/// spec 027 FR27: a shadow's redo. `rollback_redo` brings back the state from before the journal
/// opened, cells and undo actions; `apply` brings back exactly the state from before the rollback:
/// each cell's object the same object, the undo action's state the same.
#[test]
fn a_redo_puts_forward_exactly_what_the_rollback_took_back() {
    // SAFETY: cells and objects made and released here, written through the runtime's
    // primitives.
    unsafe {
        let a = lean_st_mk_ref(obj(1));
        let b = lean_st_mk_ref(obj(2));
        let (a0, b0) = (addr(a), addr(b));
        let rust = Rc::new(Cell::new(1));
        let j = journal_begin_unwatched();
        lean_dec(lean_st_ref_put(a, obj(3)));
        lean_dec(lean_st_ref_put(b, obj(4)));
        let (r, mut saved) = (rust.clone(), 1);
        on_rollback(move || {
            let now = r.get();
            r.set(saved);
            saved = now;
        });
        rust.set(2);
        let (a1, b1) = (addr(a), addr(b));
        let Ok(redo) = j.rollback_redo() else {
            panic!("a journal without spawns is not leaky");
        };
        assert_eq!((addr(a), addr(b), rust.get()), (a0, b0, 1));
        redo.apply();
        assert_eq!((addr(a), addr(b), rust.get()), (a1, b1, 2));
        // Under an enclosing journal, the records go to it, as a commit's: its rollback puts back
        // the values from before both.
        let outer = journal_begin();
        let inner = journal_begin_unwatched();
        lean_dec(lean_st_ref_put(a, obj(5)));
        let Ok(redo) = inner.rollback_redo() else {
            panic!("a journal without spawns is not leaky");
        };
        assert_eq!(addr(a), a1);
        drop(redo);
        assert_ne!(addr(a), a1);
        assert!(outer.rollback().is_ok());
        assert_eq!(addr(a), a1);
        // A leaky journal inside makes `rollback_redo` answer `Leaky`, taking nothing back.
        let j = journal_begin_unwatched();
        lean_dec(lean_st_ref_put(a, obj(6)));
        let a2 = addr(a);
        let inner = journal_begin();
        spawn();
        assert!(matches!(inner.rollback(), Err(Leaky)));
        assert!(matches!(j.rollback_redo(), Err(Leaky)));
        assert_eq!(addr(a), a2);
        lean_dec(a);
        lean_dec(b);
    }
}

/// A task spawned and released (its closure is `fun x => x`).
unsafe fn spawn() {
    unsafe {
        let f = lean_alloc_closure(identity as *mut core::ffi::c_void, 1, 0);
        lean_dec(slean_rt_core::task::lean_task_spawn_core(f, 0, false));
    }
}

/// spec 027 FR27: a task spawned while a journal that watches spawns is open makes it leaky: its
/// rollback puts back what it recorded and answers `Leaky`. A journal that does not watch stays
/// whole, unless a leaky journal inside it commits into it or rolls back; a task spawned in a
/// `spawns_unwatched` scope makes none leaky.
#[test]
fn a_spawn_makes_the_journal_leaky() {
    // SAFETY: as above.
    unsafe {
        let a = lean_st_mk_ref(lean_box(1));
        let j = journal_begin();
        set(a, 2);
        spawn();
        assert!(matches!(j.rollback(), Err(Leaky)));
        assert_eq!(read(a), 1);
        let outer = journal_begin_unwatched();
        set(a, 3);
        spawn();
        assert!(outer.rollback().is_ok());
        assert_eq!(read(a), 1);
        let outer = journal_begin_unwatched();
        let inner = journal_begin();
        spawn();
        inner.commit();
        assert!(matches!(outer.rollback(), Err(Leaky)));
        let outer = journal_begin_unwatched();
        let inner = journal_begin();
        spawn();
        assert!(matches!(inner.rollback(), Err(Leaky)));
        assert!(matches!(outer.rollback(), Err(Leaky)));
        // A task spawned in a `spawns_unwatched` scope makes no journal leaky.
        let j = journal_begin();
        spawns_unwatched(|| spawn());
        assert!(j.rollback().is_ok());
        lean_dec(a);
    }
}

/// spec 027 FR27: a closure that spawns its own task writing an `IO.Ref` (the user's task a
/// rollback cannot reach) leaves its journal leaky.
#[test]
fn a_task_writing_a_ref_leaves_the_journal_leaky() {
    // SAFETY: as above; the task's closure takes the cell as its fixed argument and the unit.
    unsafe {
        let r = lean_st_mk_ref(lean_box(1));
        let j = journal_begin();
        lean_inc(r);
        let f = lean_alloc_closure(write_42 as *mut core::ffi::c_void, 2, 1);
        lean_closure_set(f, 0, r);
        lean_dec(slean_rt_core::task::lean_task_spawn_core(f, 0, false));
        assert!(matches!(j.rollback(), Err(Leaky)));
        lean_dec(r);
    }
}

/// `fun r _ => r.set 42`, a task's closure writing its cell.
unsafe extern "C" fn write_42(r: *mut lean_object, _unit: *mut lean_object) -> *mut lean_object {
    // SAFETY: `r` is the closure's cell (its own reference, released here).
    unsafe {
        lean_dec(lean_st_ref_put(r, lean_box(42)));
        lean_dec(r);
    }
    lean_box(0)
}

/// `fun x => x`, the spawned task's closure.
unsafe extern "C" fn identity(x: *mut lean_object) -> *mut lean_object {
    x
}
