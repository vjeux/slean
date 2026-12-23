//! spec 011 FR32: a thread's writes to reference cells, watched while a module's initializers run
//! ([`watching_writes`]): whether they wrote a cell they did not create, which leaves state in the
//! process that an import without the module would see. While no thread watches, a write or a
//! creation costs one relaxed load.

use crate::lean::*;
use core::sync::atomic::{AtomicUsize, Ordering};
use std::collections::HashSet;

/// A write to the cell `r` (`ST.Ref.set`, `swap`, `modify`'s take and put, through
/// `lean_st_ref_take`, `_put`, `_set` and `_swap`).
#[inline(always)]
pub(crate) fn note_write(r: *mut lean_object) {
    if WATCHING.load(Ordering::Relaxed) != 0 {
        watch_write(r);
    }
}

/// The cell `r` was just created.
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
static EXEMPT: slean_base::sync::RwLock<Option<HashSet<usize>>> =
    slean_base::sync::RwLock::new(None);

/// A watch on a thread's writes ([`watching_writes`]).
#[derive(Default)]
struct Watch {
    /// The cells the thread created during the watch (not held).
    created: HashSet<usize>,
    /// Whether it wrote a cell it did not create, outside [`EXEMPT`].
    wrote: bool,
}

thread_local! {
    /// The calling thread's watch, while [`watching_writes`] runs.
    static WATCH: core::cell::RefCell<Option<Watch>> = const { core::cell::RefCell::new(None) };
}

#[cold]
fn watch_write(r: *mut lean_object) {
    let k = r as usize;
    WATCH.with(|w| {
        if let Some(w) = w.borrow_mut().as_mut()
            && !w.wrote
            && !w.created.contains(&k)
            && !EXEMPT
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .as_ref()
                .is_some_and(|e| e.contains(&k))
        {
            w.wrote = true;
        }
    });
}

#[cold]
fn watch_create(r: *mut lean_object) {
    WATCH.with(|w| {
        if let Some(w) = w.borrow_mut().as_mut() {
            w.created.insert(r as usize);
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
    struct Restore(Option<Watch>);
    impl Drop for Restore {
        fn drop(&mut self) {
            WATCH.with(|w| *w.borrow_mut() = self.0.take());
            WATCHING.fetch_sub(1, Ordering::Relaxed);
        }
    }
    WATCHING.fetch_add(1, Ordering::Relaxed);
    let outer = WATCH.with(|w| w.borrow_mut().replace(Watch::default()));
    let restore = Restore(outer);
    let r = f();
    let wrote = WATCH.with(|w| w.borrow().as_ref().is_some_and(|w| w.wrote));
    drop(restore);
    (r, wrote)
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
