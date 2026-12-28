//! spec 003 FR17: how many module regions the process freed.

use crate::sync::{OnceLock, RwLock, TryLockError};
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

static FREED: AtomicU64 = AtomicU64::new(0);

/// A lock whose word no other one's is beside.
#[repr(align(128))]
struct Apart(RwLock<()>);

/// Whoever is in the middle of [`reading`] or [`letting_go`] holds his thread's of these for reading ([`MINE`]), and a free takes each of them
/// once, one after the other. (One for all threads would do, too. But a thread lets go of something thousands of times in a file, and each
/// time took 6 µs with 88 of them that write the one word.)
static READING: [Apart; 256] = [const { Apart(RwLock::new(())) }; 256];

thread_local! {
    /// The calling thread holds that already.
    static READS: Cell<bool> = const { Cell::new(false) };
    /// The calling thread's lock: the next one's is another, as long as there are some.
    static MINE: &'static RwLock<()> = {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        &READING[NEXT.fetch_add(1, Ordering::Relaxed) % READING.len()].0
    };
}

/// What [`once_given_back`] was given.
static THEN: OnceLock<fn()> = OnceLock::new();

/// Whether the calling thread is in the middle of [`reading`] or [`letting_go`], for which every free waits. None of the program's code may
/// run there: it can wait for a thread that frees a region.
pub fn is_read() -> bool {
    READS.try_with(Cell::get) == Ok(true)
}

/// `then` runs from now on each time that a thread is through with [`reading`] or [`letting_go`], on that thread: what would have run the
/// program's code in there is done by it (slean-rt-core's promises that died there). Set once.
pub fn once_given_back(then: fn()) {
    let _ = THEN.set(then);
}

/// `f`, with the lock held, which it gives back; then what `f` has left for that ([`once_given_back`]).
fn holding<R>(lock: crate::sync::RwLockReadGuard<'_, ()>, f: impl FnOnce() -> R) -> R {
    let reads = crate::scoped::set(&READS, true);
    let r = f();
    drop(reads);
    drop(lock);
    if let Some(then) = THEN.get() {
        then();
    }
    r
}

/// How many times a region was freed in this process. What was kept of Lean's objects before it
/// moved may lie in a region whose file holds other bytes by now, or none: it is not read again.
pub fn generation() -> u64 {
    FREED.load(Ordering::Acquire)
}

/// Counts a region freed (slean-rt's `containers::regions::note_freed`), once what [`reading`] runs is done. (Not what this thread
/// itself is in the middle of, which would wait for itself.)
pub fn count_freed() {
    FREED.fetch_add(1, Ordering::AcqRel);
    if READS.get() {
        return;
    }
    // (who takes one of them after this has the count as it is now, and who had it before is through)
    for Apart(lock) in &READING {
        drop(lock.write().unwrap_or_else(|e| e.into_inner()));
    }
}

/// Runs `f`, which reads what was kept of an environment that the program may free meanwhile: a region freed since
/// [`generation`] was asked for in `f` has its bytes until `f` is done, as its free doesn't return before. (`f` runs none of
/// the program's code, which could free one itself. It may call this again: a second lock would wait for a free that waits for the first.)
pub fn reading<R>(f: impl FnOnce() -> R) -> R {
    if is_read() {
        return f();
    }
    holding(
        MINE.with(|m| m.read()).unwrap_or_else(|e| e.into_inner()),
        f,
    )
}

/// Runs `f`, which lets go of what was kept when [`generation`] was `since`, and says to it whether it may read that: not where a region
/// was freed since, nor where another thread is freeing one now. (Then it's forgotten.) A free that begins meanwhile returns once `f` is done,
/// which waits for nobody: a promise that dies in `f` is resolved behind it ([`once_given_back`]).
pub fn letting_go<R>(since: u64, f: impl FnOnce(bool) -> R) -> R {
    if is_read() {
        return f(generation() == since);
    }
    let reading = match MINE.with(|m| m.try_read()) {
        Ok(reading) => reading,
        Err(TryLockError::Poisoned(e)) => e.into_inner(),
        Err(TryLockError::WouldBlock) => return f(false),
    };
    holding(reading, || f(generation() == since))
}

/// Releases `old`, or forgets it where that can't be read any more ([`letting_go`]).
pub(crate) fn released<T>(old: T, may_read: bool) {
    match may_read {
        true => drop(old),
        false => std::mem::forget(old),
    }
}

/// Lets go of `old`, which was kept when [`generation`] was `since`: released, or forgotten where a region was freed since ([`letting_go`]).
/// What goes out of a [`Kept`] or a session cache while that stays goes this way.
pub fn let_go<T>(since: u64, old: T) {
    letting_go(since, |may_read| released(old, may_read));
}

/// A value holding Lean objects, kept past the call that made it: released as usual when dropped
/// or replaced, unless regions were freed since it was kept, in which case it is forgotten.
pub struct Kept<T> {
    generation: u64,
    value: Option<T>,
}

impl<T> Kept<T> {
    /// Nothing kept.
    pub const fn empty() -> Self {
        Kept {
            generation: 0,
            value: None,
        }
    }

    /// `value`, kept from now on.
    pub fn new(value: T) -> Self {
        Kept {
            generation: generation(),
            value: Some(value),
        }
    }

    /// What `make` gives, kept from before `make` ran: a region that another thread frees meanwhile counts.
    pub fn of(make: impl FnOnce() -> T) -> Self {
        let generation = generation();
        Kept {
            generation,
            value: Some(make()),
        }
    }

    /// Forgets the value if regions were freed since it was kept.
    fn forget_stale(&mut self) {
        if self.value.is_some() && self.generation != generation() {
            std::mem::forget(self.value.take());
        }
    }

    /// The value, unless none is kept or regions were freed since it was (it is forgotten then).
    pub fn get(&mut self) -> Option<&T> {
        self.forget_stale();
        self.value.as_ref()
    }

    /// The value, unless none is kept or regions were freed since it was (a stale value stays
    /// until replaced or dropped, which forget it).
    pub fn current(&self) -> Option<&T> {
        self.value
            .as_ref()
            .filter(|_| self.generation == generation())
    }

    /// The value, whether or not regions were freed since it was kept: for who goes on using it, as a program does that frees another
    /// environment than the one it runs in.
    pub fn held(&self) -> Option<&T> {
        self.value.as_ref()
    }

    /// [`Kept::held`], taken out: for the computation that left it for its own later step.
    pub fn into_held(mut self) -> Option<T> {
        self.value.take()
    }

    /// [`Kept::get`], mutably.
    pub fn get_mut(&mut self) -> Option<&mut T> {
        self.forget_stale();
        self.value.as_mut()
    }

    /// The value, `make`'s kept from now on when there is none or regions were freed since it was (it
    /// is forgotten then). Asked once: another thread may free one between two questions.
    #[inline]
    pub fn get_or_insert_with(&mut self, make: impl FnOnce() -> T) -> &mut T {
        self.forget_stale();
        if self.value.is_none() {
            // (as of before `make` ran: what it read may be freed meanwhile)
            self.generation = generation();
        }
        self.value.get_or_insert_with(make)
    }

    /// Keeps `value` instead, returning the previous one (still a [`Kept`]: dropping it releases
    /// or forgets it), so that the caller can drop it outside its borrows.
    pub fn replace(&mut self, value: T) -> Kept<T> {
        std::mem::replace(self, Kept::new(value))
    }
}

impl<T> Default for Kept<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> Drop for Kept<T> {
    fn drop(&mut self) {
        if let Some(value) = self.value.take() {
            let_go(self.generation, value);
        }
    }
}

/// (How many were freed is the process's, and other tests go by it: whoever frees one here is in a process of its own.)
#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR17: whoever reads what a program frees does so to the end before the free returns, and is told of it.
    #[test]
    fn a_free_waits_for_who_reads() {
        if !crate::goes_on_alone("regions::tests::a_free_waits_for_who_reads") {
            return;
        }
        crate::sync::scope(|s| {
            let free = reading(|| {
                let before = generation();
                let free = s.spawn(count_freed);
                while generation() == before {
                    std::thread::yield_now();
                }
                std::thread::sleep(std::time::Duration::from_millis(50));
                assert!(!free.is_finished(), "the region was freed under its reader");
                free
            });
            free.join().unwrap();
        });
    }

    /// A value that's let go of has the bytes that it reads until it's gone, though another thread frees them meanwhile; and one
    /// that runs a program's code, which frees something itself, doesn't wait for itself.
    #[test]
    fn a_free_waits_for_who_lets_go() {
        if !crate::goes_on_alone("regions::tests::a_free_waits_for_who_lets_go") {
            return;
        }
        use std::sync::mpsc::{Receiver, Sender, channel};
        struct Slow(Sender<()>, Receiver<bool>);
        impl Drop for Slow {
            fn drop(&mut self) {
                // (before it says so: the free may be counted at once)
                let before = generation();
                self.0.send(()).unwrap();
                while generation() == before {
                    std::thread::yield_now();
                }
                let waited = self.1.recv_timeout(std::time::Duration::from_millis(50));
                assert!(
                    waited.is_err(),
                    "the region was freed under who let go of it"
                );
            }
        }
        struct Frees;
        impl Drop for Frees {
            fn drop(&mut self) {
                count_freed();
            }
        }
        crate::sync::scope(|s| {
            let (began, begins) = channel();
            let (freed, is_freed) = channel();
            let held = Kept::new(Slow(began, is_freed));
            s.spawn(move || {
                begins.recv().unwrap();
                count_freed();
                let _ = freed.send(true);
            });
            drop(held);
        });
        drop(Kept::new(Frees));
        assert!(!READS.get());
    }

    /// Who reads may read more in the middle of it, while a free waits for him.
    #[test]
    fn a_reader_reads_again_while_a_free_waits() {
        if !crate::goes_on_alone("regions::tests::a_reader_reads_again_while_a_free_waits") {
            return;
        }
        crate::sync::scope(|s| {
            let free = reading(|| {
                let before = generation();
                let free = s.spawn(count_freed);
                while generation() == before {
                    std::thread::yield_now();
                }
                // (until it waits for the lock)
                std::thread::sleep(std::time::Duration::from_millis(50));
                assert_eq!(reading(|| 1), 1);
                assert!(!free.is_finished(), "the region was freed under its reader");
                free
            });
            free.join().unwrap();
        });
        assert!(!READS.get());
    }
}
