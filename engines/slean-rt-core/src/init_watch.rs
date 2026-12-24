//! spec 011 FR32: a thread's writes to reference cells, watched while a module's initializers run
//! ([`watching_writes`]): whether they wrote a cell they did not create, which leaves state in the
//! process that an import without the module would see. While no thread watches, a write or a
//! creation costs one relaxed load.

pub use crate::init_did::Did;
use crate::lean::*;
use crate::session::SessionLocal;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use slean_base::sync::RwLock;
use std::collections::{HashMap, HashSet};

/// A write to the cell `r`, as the program knows it (a session has cells of its own for some): `ST.Ref.set`, `swap`,
/// `modify`'s take and put, through `lean_st_ref_take`, `_put`, `_set` and `_swap`. Or a change of another object with a
/// state, as a promise or a lock ([`crate::cell_reads::changed`]).
#[inline(always)]
pub(crate) fn note_write(r: *mut lean_object) {
    if WATCHING.load(Ordering::Relaxed) != 0 {
        watch_write(r);
    }
}

/// The cell `r`, or another object with a state, was just created.
#[inline(always)]
pub(crate) fn note_create(r: *mut lean_object) {
    if WATCHING.load(Ordering::Relaxed) != 0 {
        watch_create(r);
    }
}

/// spec 011 FR32: how many threads watch their writes now ([`watching_writes`]); while none does,
/// a write or a creation costs one more relaxed load.
static WATCHING: AtomicUsize = AtomicUsize::new(0);

/// spec 011 FR32: the cells whose writes no watch counts ([`exempt`]), by address: the registries
/// slean scopes per import closure.
static EXEMPT: RwLock<Option<HashSet<usize>>> = RwLock::new(None);

/// spec 015 FR101: the cells that initializers made ([`one_initializer`]), the bound session's or the process's.
static CELLS: SessionLocal<RwLock<Cells>> = SessionLocal::new();

/// See [`CELLS`]. An initializer is known by its number ([`Did::number`]).
#[derive(Default)]
struct Cells {
    /// Which one made the last cell at an address: a cell that one makes for a moment is freed, and the next can lie there.
    made: HashMap<usize, u64>,
    /// Those into whose cells another one wrote.
    written: HashSet<u64>,
}

impl Cells {
    /// `f` of these.
    fn read<R>(cells: &RwLock<Cells>, f: impl FnOnce(&Cells) -> R) -> R {
        f(&cells.read().unwrap_or_else(|e| e.into_inner()))
    }

    /// [`Cells::read`], to change them.
    fn write<R>(cells: &RwLock<Cells>, f: impl FnOnce(&mut Cells) -> R) -> R {
        f(&mut cells.write().unwrap_or_else(|e| e.into_inner()))
    }
}

/// A watch on a thread's writes ([`watching_writes`]).
#[derive(Default)]
struct Watch {
    /// The cells the thread created during the watch (not held).
    created: HashSet<usize>,
    /// Whether it wrote a cell it did not create, outside [`EXEMPT`].
    wrote: bool,
    /// What the initializer that runs now did ([`one_initializer`]).
    one: Did,
}

thread_local! {
    /// The calling thread's watch, while [`watching_writes`] runs.
    static WATCH: core::cell::RefCell<Option<Watch>> = const { core::cell::RefCell::new(None) };
}

#[cold]
fn watch_write(r: *mut lean_object) {
    let k = r as usize;
    WATCH.with(|w| {
        let mut w = w.borrow_mut();
        let Some(w) = w.as_mut() else { return };
        let exempt = EXEMPT.read().unwrap_or_else(|e| e.into_inner());
        if exempt.as_ref().is_some_and(|e| e.contains(&k)) {
            w.one.registered = true;
            return;
        }
        w.wrote |= !w.created.contains(&k);
        // (a session has the cells that were there before it, too)
        let by = |cells: &RwLock<Cells>| Cells::read(cells, |c| c.made.get(&k).copied());
        let by = CELLS.with(by).or_else(|| by(CELLS.of_process()));
        if by == Some(w.one.number) {
            return;
        }
        w.one.wrote = true;
        if let Some(by) = by {
            CELLS.with(|cells| Cells::write(cells, |c| c.written.insert(by)));
        }
    });
}

#[cold]
fn watch_create(r: *mut lean_object) {
    let k = r as usize;
    WATCH.with(|w| {
        if let Some(w) = w.borrow_mut().as_mut() {
            w.created.insert(k);
            let by = w.one.number;
            CELLS.with(|cells| Cells::write(cells, |c| c.made.insert(k, by)));
        }
    });
}

/// spec 011 FR32: runs `f` (a module's initializers) watching the calling thread's writes to
/// reference cells (`ST.Ref.set`, `swap`, `take`, `modify`'s take and put, from compiled, native or
/// interpreted code alike): `f`'s result, and whether it wrote a cell it did not create during the
/// watch that is not [`exempt`]. Such a write leaves state in the process that an import without the
/// module would see (a package's `IO.Ref` another module declared, Aesop's declared rule sets);
/// cells `f` created only its own constants reach. Writes from other threads are not seen.
pub fn watching_writes<R>(f: impl FnOnce() -> R) -> (R, bool) {
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            WATCHING.fetch_sub(1, Ordering::Relaxed);
        }
    }
    WATCHING.fetch_add(1, Ordering::Relaxed);
    let _watching = Restore;
    let _if_left = slean_base::scoped::if_left(|| drop(Restore));
    let watch = slean_base::scoped::replace(&WATCH, Some(Watch::default()));
    let r = f();
    let wrote = watch.finish().is_some_and(|w| w.wrote);
    (r, wrote)
}

/// spec 015 FR101: runs `f`, one of the initializers of the module that the thread watches
/// ([`watching_writes`]), apart from its others: what it writes of theirs is another's.
pub fn one_initializer<R>(f: impl FnOnce() -> R) -> R {
    static GIVEN: AtomicU64 = AtomicU64::new(0);
    WATCH.with(|w| {
        if let Some(w) = w.borrow_mut().as_mut() {
            w.one = Did {
                number: GIVEN.fetch_add(1, Ordering::Relaxed) + 1,
                ..Did::default()
            };
        }
    });
    f()
}

/// What the initializer that this thread runs did so far ([`one_initializer`]).
pub fn did() -> Did {
    WATCH.with(|w| w.borrow().as_ref().map_or_else(Did::default, |w| w.one))
}

/// Whether another initializer wrote into a cell that the one with the number `by` made.
pub fn written_by_others(by: u64) -> bool {
    let is = |cells: &RwLock<Cells>| Cells::read(cells, |c| c.written.contains(&by));
    CELLS.with(is) || is(CELLS.of_process())
}

/// spec 011 FR32: writes to the cell at address `cell` count in no watch ([`watching_writes`]): a
/// registry slean scopes per import closure, which an import without the writing module does not
/// see.
pub fn exempt(cell: usize) {
    EXEMPT
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .get_or_insert_with(HashSet::new)
        .insert(cell);
}
