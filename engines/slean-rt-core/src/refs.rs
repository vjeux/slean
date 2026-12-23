//! spec 027 FR27: a journal of the `ST.Ref` cells a thread writes ([`journal_begin`]), so that a
//! native `simp` run that hands terms to Lean closures and then declines puts back every cell
//! those closures wrote (an `IO.Ref` a tactic captured, a `StateRefT`'s state, the monads' own
//! states) before the run is made again. A record is a cell and its value before the first
//! write a journal saw, with a reference of its own. While a thread journals nothing, a write
//! costs one thread-local read.
//!
//! Rust state a closure changes that is no reference cell (a port's `RefCell` in place of the
//! source's `IO.Ref`) registers how to put itself back ([`on_rollback`]).
//!
//! A cell shared between threads, or persistent (a registry, a cache an initializer made), is not
//! recorded: other threads write it meanwhile, and what this thread wrote there holds for any
//! rerun. Such cells are left as Lean leaves them: it never rolls back an `IO.Ref` write.
//!
//! The journal is the thread's: a write another thread makes is not recorded, so a task spawned
//! while a journal that watches spawns is open makes it leaky ([`note_spawn`]) and its rollback
//! says so ([`Leaky`]). A journal around code whose tasks only do what a rerun would do again
//! (the engine's own lookups) need not watch ([`journal_begin_unwatched`]); one committed into it
//! hands its leak over.

use crate::lean::*;
use core::cell::{Cell, RefCell};
use std::collections::HashSet;

thread_local! {
    /// Whether this thread journals its writes (some journal is open).
    static ON: Cell<bool> = const { Cell::new(false) };
    /// How many [`spawns_unwatched`] scopes this thread is in.
    static UNWATCHED: Cell<u32> = const { Cell::new(0) };
    /// The thread's records and open journals.
    static RECORDS: RefCell<Records> = const {
        RefCell::new(Records {
            log: Vec::new(),
            undo: Vec::new(),
            frames: Vec::new(),
        })
    };
}

/// `(cell, its value before the first write, its mark then)`: a reference to the cell and one to the
/// value (null when the value was out of the cell, taken), and whose form the value was in
/// ([`crate::states`]).
type Record = (*mut lean_object, *mut lean_object, u8);

/// What puts back Rust state a closure changed ([`on_rollback`]): it swaps the state with what it
/// saved, so that called twice it restores exactly what it had.
type Undo = Box<dyn FnMut()>;

/// The records of a thread's open journals.
struct Records {
    /// The records, oldest first.
    log: Vec<Record>,
    /// The undo actions, oldest first.
    undo: Vec<Undo>,
    /// The open journals, innermost last.
    frames: Vec<Frame>,
}

/// An open journal's records.
struct Frame {
    /// Where its records start in [`Records::log`].
    log: usize,
    /// Where its undo actions start in [`Records::undo`].
    undo: usize,
    /// The cells it has recorded.
    seen: HashSet<usize>,
    /// It counts the tasks spawned while it is open ([`journal_begin`]).
    watch: bool,
    /// A task was spawned while it was open and watching ([`note_spawn`]), or a journal committed
    /// into it was leaky.
    leaky: bool,
}

/// A rollback that could not put everything back: a task spawned while the journal was open may
/// have written cells on another thread.
#[derive(Debug)]
pub struct Leaky;

/// An open journal of this thread's writes ([`journal_begin`]); dropped, it commits.
pub struct Journal {
    /// Its place among the thread's open journals.
    frame: usize,
    /// The journal is the thread's own.
    _thread: core::marker::PhantomData<*const ()>,
}

/// Opens a journal of this thread's writes to reference cells, inside any open one; a task
/// spawned while it is open makes it leaky.
pub fn journal_begin() -> Journal {
    open(true)
}

/// [`journal_begin`], but a task spawned while it is open (and no journal inside it that watches)
/// does not make it leaky.
pub fn journal_begin_unwatched() -> Journal {
    open(false)
}

/// Opens a journal, watching spawns or not.
fn open(watch: bool) -> Journal {
    let frame = RECORDS.with(|r| {
        let mut r = r.borrow_mut();
        let frame = Frame {
            log: r.log.len(),
            undo: r.undo.len(),
            seen: HashSet::new(),
            watch,
            leaky: false,
        };
        r.frames.push(frame);
        r.frames.len() - 1
    });
    ON.with(|on| on.set(true));
    Journal {
        frame,
        _thread: core::marker::PhantomData,
    }
}

impl Journal {
    /// Puts back the value each cell written since the journal opened had then, newest record
    /// first, releasing the values written since, and runs the undo actions. (An enclosing
    /// journal needs no record of a cell put back: its value is the one before.) `Leaky` when a
    /// task was spawned meanwhile: what it wrote stays, and the enclosing journal is leaky too.
    pub fn rollback(self) -> Result<(), Leaky> {
        let (records, undo, leaky) = self.pop();
        for (cell, old, mark) in records.into_iter().rev() {
            // SAFETY: O1, O2: `cell` is a live thread-local ref cell (the record holds a
            // reference to it; a shared one is never recorded) and `old` the record's own
            // reference, which moves into the slot; the value there now, the slot's reference, is
            // released (null when out of the cell).
            unsafe {
                let now = (*lean_to_ref(cell)).m_value;
                (*lean_to_ref(cell)).m_value = old;
                crate::states::set_mark(cell, mark);
                if !now.is_null() {
                    lean_dec(now);
                }
                lean_dec(cell);
            }
        }
        for mut f in undo.into_iter().rev() {
            f();
        }
        core::mem::forget(self);
        if !leaky {
            return Ok(());
        }
        // What the task wrote stays under the enclosing journal too.
        RECORDS.with(|r| {
            if let Some(f) = r.borrow_mut().frames.last_mut() {
                f.leaky = true;
            }
        });
        Err(Leaky)
    }

    /// Keeps the writes: the records go, but for those of cells an enclosing journal has not
    /// recorded, which it takes over (their values then were the ones before its own first
    /// write).
    pub fn commit(self) {
        self.keep();
        core::mem::forget(self);
    }

    /// [`Journal::commit`]'s work.
    fn keep(&self) {
        let (records, undo, leaky) = self.pop();
        hand_out(records, undo, leaky);
    }

    /// Closes the journal, answering its records, its undo actions and whether it is leaky.
    fn pop(&self) -> (Vec<Record>, Vec<Undo>, bool) {
        RECORDS.with(|r| {
            let mut r = r.borrow_mut();
            assert_eq!(
                r.frames.len(),
                self.frame + 1,
                "a journal closes after the ones opened inside it"
            );
            let frame = r.frames.pop().expect("an open journal");
            if r.frames.is_empty() {
                ON.with(|on| on.set(false));
            }
            let records = r.log.drain(frame.log..).collect();
            (records, r.undo.drain(frame.undo..).collect(), frame.leaky)
        })
    }
}

impl Drop for Journal {
    fn drop(&mut self) {
        self.keep();
    }
}

/// This thread's journals and scopes, noted before an evaluation (`slean_base::scoped`): the journals opened
/// since keep their writes, as when they drop.
pub(crate) fn note() -> slean_base::scoped::PutBack {
    let (open, unwatched) = (RECORDS.with_borrow(|r| r.frames.len()), UNWATCHED.get());
    slean_base::scoped::PutBack::always(move || {
        while let Some(frame) = RECORDS.with_borrow(|r| r.frames.len().checked_sub(1))
            && frame >= open
        {
            drop(Journal {
                frame,
                _thread: core::marker::PhantomData,
            });
        }
        UNWATCHED.set(unwatched);
    })
}

/// A closed journal's records, undo actions and leak handed to the enclosing journal, but for the
/// records of cells it has recorded, which are released (their values then were the ones before
/// its own first write).
fn hand_out(records: Vec<Record>, undo: Vec<Undo>, leaky: bool) {
    let out = RECORDS.with(|r| {
        let mut r = r.borrow_mut();
        let Some(frame) = r.frames.last_mut() else {
            return records;
        };
        frame.leaky |= leaky;
        let mut kept = Vec::new();
        let mut out = Vec::new();
        for r in records {
            if frame.seen.insert(r.0 as usize) {
                kept.push(r);
            } else {
                out.push(r);
            }
        }
        r.log.extend(kept);
        // An enclosing journal's rollback still puts that state back.
        r.undo.extend(undo);
        out
    });
    release(out);
}

/// Releases records' references.
fn release(records: Vec<Record>) {
    for (cell, old, _) in records {
        // SAFETY: O2: the record's own references to the value (if any) and to the cell.
        unsafe {
            if !old.is_null() {
                lean_dec(old);
            }
            lean_dec(cell);
        }
    }
}

/// Registers `f` to run when the innermost open journal of this thread rolls back (or the
/// enclosing one, once it commits into it): it puts back Rust state the caller is about to change
/// that no reference cell holds, by swapping that state with what it saved. Without an open
/// journal, nothing.
pub fn on_rollback(f: impl FnMut() + 'static) {
    if ON.with(Cell::get) {
        RECORDS.with(|r| r.borrow_mut().undo.push(Box::new(f)));
    }
}

/// A task is being spawned (`Task.spawn`, `Task.map`, `Task.bind`): every open journal of this
/// thread that watches spawns becomes leaky, the task's writes being another thread's.
#[inline(always)]
pub(crate) fn note_spawn() {
    if ON.with(Cell::get) {
        spawned();
    }
}

/// `f`, the tasks it spawns making no journal leaky: for a task whose writes a rerun would make
/// again (a realization's promise, exactly one per key, whose value any rerun reads back).
pub fn spawns_unwatched<R>(f: impl FnOnce() -> R) -> R {
    /// Leaves the scope, also on unwinding.
    struct Scope;
    impl Drop for Scope {
        fn drop(&mut self) {
            UNWATCHED.with(|u| u.set(u.get() - 1));
        }
    }
    UNWATCHED.with(|u| u.set(u.get() + 1));
    let _scope = Scope;
    f()
}

/// [`note_spawn`]'s work.
#[cold]
#[inline(never)]
fn spawned() {
    if UNWATCHED.with(Cell::get) > 0 {
        return;
    }
    RECORDS.with(|r| {
        for f in r.borrow_mut().frames.iter_mut().filter(|f| f.watch) {
            f.leaky = true;
        }
    });
}

/// A write to the resolved cell `r` is about to happen (`lean_st_ref_take`, `_put`, `_swap`).
#[inline(always)]
pub(crate) fn note_write(r: *mut lean_object) {
    if ON.with(Cell::get) {
        record(r);
    }
}

/// Records `r` and its value, unless the innermost journal has.
#[cold]
#[inline(never)]
fn record(r: *mut lean_object) {
    RECORDS.with(|recs| {
        let mut recs = recs.borrow_mut();
        let Some(frame) = recs.frames.last_mut() else {
            return;
        };
        // A cell shared between threads (or persistent, made by an initializer: a registry, a
        // cache) is not this run's alone: other threads write it meanwhile, and what this thread
        // wrote there (a cache's entry) holds for any rerun. Putting it back would undo other
        // threads' writes.
        // SAFETY: O1: `r` is a live ref cell (the writer's contract).
        if unsafe { crate::object::ref_maybe_mt(r) } {
            return;
        }
        if !frame.seen.insert(r as usize) {
            return;
        }
        // SAFETY: O1, O3: `r` is a live thread-local ref cell (the writer's), counted for the
        // record, and its value (if any) counted for the record too.
        let (old, mark) = unsafe {
            lean_inc(r);
            let v = (*lean_to_ref(r)).m_value;
            if !v.is_null() {
                lean_inc(v);
            }
            (v, crate::states::mark_of(r))
        };
        recs.log.push((r, old, mark));
    });
}
