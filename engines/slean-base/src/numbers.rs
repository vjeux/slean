//! spec 043 FR38: whether the number of a fresh name shows.
//!
//! Lean's generator gives each fresh name of a file the next number (`_uniq.557`), so an edit moves the numbers of every command below it. What a
//! command makes depends on its own only where one *shows*: where two names' hashes are compared, or a map is gone through, whose order goes by them;
//! where a name's text is made, or its number read; and where the command leaves the name itself behind. Whoever does something of the kind says so
//! ([`shows`]), once he has seen that the name is one of the command's ([`from`]). Where nobody did, the command makes the same whatever numbers it
//! gets (proofs/FreshNumbers.lean).

use crate::sync::OnceLock;
use std::cell::Cell;

/// Who writes down that a number showed.
#[derive(Clone, Copy)]
pub struct Notes {
    /// The number that the fresh names of the command begin with that this thread works for, where it isn't noted yet that one shows.
    pub from: fn() -> Option<u64>,
    /// One shows.
    pub shows: fn(),
    /// A number shows that the file's own auxiliary declarations are counted with.
    pub auxiliary: fn(),
    /// So many objects were looked at to see whether one does.
    pub looked: fn(u64),
}

static NOTES: OnceLock<Notes> = OnceLock::new();

/// Sets who's told, once a process.
pub fn set(notes: Notes) {
    let _ = NOTES.set(notes);
}

/// The number that the fresh names begin with of the command that this thread works for. `None` where nobody has to look for one that shows: nobody
/// records, or it's noted already.
#[inline]
pub fn from() -> Option<u64> {
    NOTES.get().and_then(|notes| (notes.from)())
}

/// A number shows of a fresh name of the command's that this thread works for.
#[cold]
pub fn shows() {
    if let Some(notes) = NOTES.get() {
        (notes.shows)();
    }
}

/// A number shows that the file's own auxiliary declarations are counted with, by a generator of their own.
#[cold]
pub fn auxiliary_shows() {
    if let Some(notes) = NOTES.get() {
        (notes.auxiliary)();
    }
}

/// This many objects were looked at to see whether a number shows. A command for which there were too many counts as one of which one does: a program that goes
/// through a large map again and again isn't to wait for that.
pub fn looked(objects: usize) {
    if let Some(notes) = NOTES.get() {
        (notes.looked)(objects as u64);
    }
}

thread_local! {
    /// The function that somebody is about to call who asks by himself about what it says ([`asks_itself`]), or 0.
    static CALLED: Cell<usize> = const { Cell::new(0) };
}

/// This thread is about to call the function at `f`, in the form that a closure has, which would tell of the names in its arguments where what it says goes by
/// their hashes or their numbers: whoever applies a closure doesn't know that. This one does, and asks by itself, or shows nothing of it: it's a lookup in
/// a map, whose keys go by that.
#[inline]
pub fn asks_itself(f: usize) {
    if NOTES.get().is_some() {
        CALLED.set(f);
    }
}

/// Whether whoever has called the function that begins here, one of those that `is_it` says, asks by himself ([`asks_itself`]).
pub fn is_asked(is_it: impl FnOnce(usize) -> bool) -> bool {
    let called = CALLED.replace(0);
    called != 0 && is_it(called)
}
