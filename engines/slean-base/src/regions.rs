//! spec 003 FR17: how many module regions the process freed.

use crate::sync::RwLock;
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering};

static FREED: AtomicU64 = AtomicU64::new(0);

/// Held for reading by [`reading`].
static READING: RwLock<()> = RwLock::new(());

thread_local! {
    /// The calling thread holds that already.
    static READS: Cell<bool> = const { Cell::new(false) };
}

/// How many times a region was freed in this process. What was kept of Lean's objects before it
/// moved may lie in a region whose file holds other bytes by now, or none: it is not read again.
pub fn generation() -> u64 {
    FREED.load(Ordering::Acquire)
}

/// Counts a region freed (slean-rt's `containers::regions::note_freed`), once what [`reading`] runs is done.
pub fn count_freed() {
    FREED.fetch_add(1, Ordering::AcqRel);
    drop(READING.write().unwrap_or_else(|e| e.into_inner()));
}

/// Runs `f`, which reads what was kept of an environment that the program may free meanwhile: a region freed since
/// [`generation`] was asked for in `f` has its bytes until `f` is done, as its free doesn't return before. (`f` runs none of
/// the program's code, which could free one itself. It may call this again: a second lock would wait for a free that waits for the first.)
pub fn reading<R>(f: impl FnOnce() -> R) -> R {
    if READS.try_with(Cell::get) == Ok(true) {
        return f();
    }
    let _reading = READING.read().unwrap_or_else(|e| e.into_inner());
    let _reads = crate::scoped::set(&READS, true);
    f()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR17: whoever reads what a program frees does so to the end before the free returns, and is told of it.
    #[test]
    fn a_free_waits_for_who_reads() {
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

    /// Who reads may read more in the middle of it, while a free waits for him.
    #[test]
    fn a_reader_reads_again_while_a_free_waits() {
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
