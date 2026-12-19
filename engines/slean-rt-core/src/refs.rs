//! spec 027 FR27: a journal of the `ST.Ref` cells a thread writes ([`journal_begin`]), so that a
//! native `simp` run that hands terms to Lean closures and then declines puts back every cell
//! those closures wrote (an `IO.Ref` a tactic captured, a `StateRefT`'s state, the monads' own
//! states) before Meta runs the call again. A record is a cell and its value before the first
//! write a journal saw, with a reference of its own. While a thread journals nothing, a write
//! costs one thread-local read.
//!
//! Rust state a closure changes that is no reference cell (a port's `RefCell` in place of the
//! source's `IO.Ref`) registers how to put itself back ([`on_rollback`]).
//!
//! The shadow of a native `simp` call (`SLEAN_DEBUG=simp-shadow`) takes back what Meta's run of
//! the call wrote before the engine runs it from the same state, and puts it forward after
//! ([`Journal::rollback_redo`], [`Redo::apply`]).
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

/// `(cell, its value before the first write)`: a reference to the cell and one to the value (null
/// when the value was out of the cell, taken).
type Record = (*mut lean_object, *mut lean_object);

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
        for (cell, old) in records.into_iter().rev() {
            // SAFETY: O1, O2: `cell` is a live thread-local ref cell (the record holds a
            // reference to it; a shared one is never recorded) and `old` the record's own
            // reference, which moves into the slot; the value there now, the slot's reference, is
            // released (null when out of the cell).
            unsafe {
                let now = (*lean_to_ref(cell)).m_value;
                (*lean_to_ref(cell)).m_value = old;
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

    /// [`Journal::rollback`], keeping what it takes back to put it forward again
    /// ([`Redo::apply`]): only the shadow of a native `simp` call calls it (spec 027 FR27), to
    /// run the engine from the state Meta's call started from, closures' state included, and put
    /// Meta's back after; a promotion's run never does. `Leaky` when a task was spawned while it
    /// was open (a journal inside it that watched spawns was leaky): then nothing is taken back
    /// and the journal commits.
    pub fn rollback_redo(self) -> Result<Redo, Leaky> {
        let leaky = RECORDS.with(|r| r.borrow().frames.last().is_some_and(|f| f.leaky));
        if leaky {
            self.commit();
            return Err(Leaky);
        }
        let (records, mut undo, _) = self.pop();
        let mut cells = Vec::with_capacity(records.len());
        for (cell, old) in records.into_iter().rev() {
            // SAFETY: O1, O2: `cell` is a live thread-local ref cell (the record holds a
            // reference to it); `old`, the record's reference, is counted once more for the slot
            // it moves into; the value there now keeps the slot's reference, for the redo.
            unsafe {
                if !old.is_null() {
                    lean_inc(old);
                }
                let now = (*lean_to_ref(cell)).m_value;
                (*lean_to_ref(cell)).m_value = old;
                cells.push(RedoCell {
                    cell,
                    old,
                    after: now,
                });
            }
        }
        for f in undo.iter_mut().rev() {
            f();
        }
        core::mem::forget(self);
        Ok(Redo {
            cells,
            undo,
            _thread: core::marker::PhantomData,
        })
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
        for (cell, old) in records {
            if frame.seen.insert(cell as usize) {
                kept.push((cell, old));
            } else {
                out.push((cell, old));
            }
        }
        r.log.extend(kept);
        // An enclosing journal's rollback still puts that state back.
        r.undo.extend(undo);
        out
    });
    release(out);
}

/// A cell [`Journal::rollback_redo`] took back: references to the cell, its value before the
/// journal's first write to it, and its value when the journal rolled back (each null when out of
/// the cell).
struct RedoCell {
    cell: *mut lean_object,
    old: *mut lean_object,
    after: *mut lean_object,
}

/// What [`Journal::rollback_redo`] took back, to put forward again ([`Redo::apply`]; dropped,
/// it applies).
pub struct Redo {
    cells: Vec<RedoCell>,
    /// The journal's undo actions, oldest first.
    undo: Vec<Undo>,
    /// The redo is the thread's own.
    _thread: core::marker::PhantomData<*const ()>,
}

impl Redo {
    /// Puts forward what [`Journal::rollback_redo`] took back: each cell's value when it rolled
    /// back, then the undo actions run again, oldest first (each swaps back what it saved); the
    /// journal's records and undo actions then go to the enclosing journal, as a commit's do.
    /// Only the shadow of a native `simp` call calls it.
    pub fn apply(self) {
        drop(self);
    }

    /// [`Redo::apply`]'s work.
    fn forward(&mut self) {
        let cells = std::mem::take(&mut self.cells);
        let mut records = Vec::with_capacity(cells.len());
        for c in cells {
            // SAFETY: O1, O2: `c.cell` is a live thread-local ref cell (the redo holds a
            // reference to it); `c.after`'s reference moves into the slot, whose value now is
            // released (null when out of the cell); `c.old` stays the record's.
            unsafe {
                let now = (*lean_to_ref(c.cell)).m_value;
                (*lean_to_ref(c.cell)).m_value = c.after;
                if !now.is_null() {
                    lean_dec(now);
                }
            }
            records.push((c.cell, c.old));
        }
        let mut undo = std::mem::take(&mut self.undo);
        for f in undo.iter_mut() {
            f();
        }
        records.reverse();
        hand_out(records, undo, false);
    }
}

impl Drop for Redo {
    fn drop(&mut self) {
        self.forward();
    }
}

/// Releases records' references.
fn release(records: Vec<Record>) {
    for (cell, old) in records {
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
/// that no reference cell holds, by swapping that state with what it saved, so that called twice
/// it restores exactly what it had (a shadow's redo calls it again, [`Redo::apply`]). Without an
/// open journal, nothing.
pub fn on_rollback(f: impl FnMut() + 'static) {
    if ON.with(Cell::get) {
        RECORDS.with(|r| r.borrow_mut().undo.push(Box::new(f)));
    }
}

/// Whether this thread's innermost open journal is leaky so far: a task was spawned while it
/// watched ([`note_spawn`]), or a leaky journal committed into it. Its rollback would not put
/// everything back.
pub fn leaky() -> bool {
    RECORDS.with(|r| r.borrow().frames.last().is_some_and(|f| f.leaky))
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
        let old = unsafe {
            lean_inc(r);
            let v = (*lean_to_ref(r)).m_value;
            if !v.is_null() {
                lean_inc(v);
            }
            v
        };
        recs.log.push((r, old));
    });
}
