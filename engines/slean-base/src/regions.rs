//! spec 003 FR17: how many module regions the process freed.

use crate::sync::RwLock;
use std::sync::atomic::{AtomicU64, Ordering};

static FREED: AtomicU64 = AtomicU64::new(0);

/// Held for reading by [`reading`].
static READING: RwLock<()> = RwLock::new(());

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
/// the program's code, which could free one itself.)
pub fn reading<R>(f: impl FnOnce() -> R) -> R {
    let _reading = READING.read().unwrap_or_else(|e| e.into_inner());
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
}
