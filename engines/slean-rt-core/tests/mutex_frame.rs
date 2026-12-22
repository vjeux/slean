//! `Std.Mutex`, `Std.Condvar`, `Std.RecursiveMutex` and `Std.SharedMutex` over `#[abi(frame)]`
//! (spec 003 FR15, FR19): this binary links slean-rt-core alone and calls the C entries as compiled
//! Lean code does.
#![cfg(feature = "abi")]

use slean_base::sync::OnceLock;
use slean_rt_core::frame::{Borrowed, External, FromC, Owned, class_once};
use slean_rt_core::lean::*;
use slean_rt_core::mutex::*;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// A raw object pointer that may cross threads (the locks are thread-shared).
#[derive(Clone, Copy)]
struct P(*mut lean_object);
unsafe impl Send for P {}
unsafe impl Sync for P {}

/// spec 003 FR19: a mutex is held across calls: locked by one call, refused by `try_lock`, freed
/// by another call.
#[test]
fn a_mutex_is_held_across_calls() {
    // SAFETY: the entries' Lean signatures: a fresh mutex, borrowed by each call.
    unsafe {
        let m = lean_io_basemutex_new();
        lean_io_basemutex_lock(m);
        assert_eq!(lean_io_basemutex_try_lock(m), 0);
        lean_io_basemutex_unlock(m);
        assert_eq!(lean_io_basemutex_try_lock(m), 1);
        lean_io_basemutex_unlock(m);
        lean_dec(m);
    }
}

/// spec 003 FR19: `Condvar.wait` releases the mutex while it waits and holds it again when it
/// returns, after a notification made by a thread that took the mutex in between.
#[test]
fn a_condvar_wait_releases_the_mutex_until_notified() {
    // SAFETY: as above; the objects outlive both threads.
    unsafe {
        let (m, c) = (P(lean_io_basemutex_new()), P(lean_io_condvar_new()));
        lean_mark_mt(m.0);
        lean_mark_mt(c.0);
        static READY: AtomicBool = AtomicBool::new(false);
        static WAITING: AtomicBool = AtomicBool::new(false);
        let waiter = std::thread::spawn(move || {
            let (m, c) = (m, c);
            lean_io_basemutex_lock(m.0);
            WAITING.store(true, Ordering::SeqCst);
            while !READY.load(Ordering::SeqCst) {
                lean_io_condvar_wait(c.0, m.0);
            }
            // holds the mutex again
            assert_eq!(lean_io_basemutex_try_lock(m.0), 0);
            lean_io_basemutex_unlock(m.0);
        });
        while !WAITING.load(Ordering::SeqCst) {
            std::thread::yield_now();
        }
        // the waiter released the mutex while it waits
        lean_io_basemutex_lock(m.0);
        READY.store(true, Ordering::SeqCst);
        lean_io_condvar_notify_one(c.0);
        lean_io_basemutex_unlock(m.0);
        waiter.join().unwrap();
        lean_dec(m.0);
        lean_dec(c.0);
    }
}

/// spec 003 FR19: a recursive mutex is taken again by its owner, and by another thread only once
/// its owner unlocked it as many times.
#[test]
fn a_recursive_mutex_counts_its_owners_locks() {
    // SAFETY: as above.
    unsafe {
        let m = P(lean_io_baserecmutex_new());
        lean_mark_mt(m.0);
        lean_io_baserecmutex_lock(m.0);
        assert_eq!(lean_io_baserecmutex_try_lock(m.0), 1);
        let other = move || {
            let m = m;
            lean_io_baserecmutex_try_lock(m.0)
        };
        assert_eq!(std::thread::spawn(other).join().unwrap(), 0);
        lean_io_baserecmutex_unlock(m.0);
        assert_eq!(std::thread::spawn(other).join().unwrap(), 0);
        lean_io_baserecmutex_unlock(m.0);
        // free: another thread takes it (and leaves it locked; unlocked here, its owner gone)
        assert_eq!(std::thread::spawn(other).join().unwrap(), 1);
        lean_dec(m.0);
    }
}

/// spec 003 FR19: a shared mutex has many readers or one writer.
#[test]
fn a_shared_mutex_has_readers_or_a_writer() {
    // SAFETY: as above.
    unsafe {
        let m = lean_io_basesharedmutex_new();
        assert_eq!(lean_io_basesharedmutex_try_read(m), 1);
        assert_eq!(lean_io_basesharedmutex_try_read(m), 1);
        assert_eq!(lean_io_basesharedmutex_try_write(m), 0);
        lean_io_basesharedmutex_unlock_read(m);
        assert_eq!(lean_io_basesharedmutex_try_write(m), 0);
        lean_io_basesharedmutex_unlock_read(m);
        assert_eq!(lean_io_basesharedmutex_try_write(m), 1);
        assert_eq!(lean_io_basesharedmutex_try_read(m), 0);
        lean_io_basesharedmutex_unlock_write(m);
        lean_io_basesharedmutex_read(m);
        lean_io_basesharedmutex_unlock_read(m);
        lean_dec(m);
    }
}

/// A Rust value counting its drops.
struct Counted;
static DROPS: AtomicUsize = AtomicUsize::new(0);
impl Drop for Counted {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}
impl External for Counted {
    fn class() -> *mut lean_external_class {
        static C: OnceLock<usize> = OnceLock::new();
        class_once::<Self>(&C)
    }
}

/// spec 003 FR15: an external's typed read gives its value only for its own class, and its value
/// is dropped once, when the object is freed.
#[test]
fn an_external_is_read_by_its_class_and_dropped_once() {
    let o = Owned::external(Counted).into_raw();
    // SAFETY: a live object, borrowed for the reads.
    let b = unsafe { Borrowed::from_c(o) };
    assert!(b.external::<Counted>().is_some());
    use slean_rt_core::mutex::{BaseMutex, Made};
    assert!(b.external::<Made<BaseMutex>>().is_none());
    // SAFETY: a scalar, borrowed.
    assert!(
        unsafe { Borrowed::from_c(lean_box(3)) }
            .external::<Counted>()
            .is_none()
    );
    assert_eq!(DROPS.load(Ordering::SeqCst), 0);
    // SAFETY: the one reference.
    unsafe { lean_dec(o) };
    assert_eq!(DROPS.load(Ordering::SeqCst), 1);
}

/// spec 003 FR19: under contention each lock excludes the others: four threads each add 20,000 to a
/// counter read and written (not atomically incremented) while holding the lock, and no addition is
/// lost.
#[test]
fn contended_locks_exclude() {
    type Entries = (
        unsafe extern "C-unwind" fn() -> *mut lean_object,
        unsafe extern "C-unwind" fn(*mut lean_object) -> *mut lean_object,
        unsafe extern "C-unwind" fn(*mut lean_object) -> *mut lean_object,
    );
    let kinds: [Entries; 3] = [
        (
            lean_io_basemutex_new,
            lean_io_basemutex_lock,
            lean_io_basemutex_unlock,
        ),
        (
            lean_io_baserecmutex_new,
            lean_io_baserecmutex_lock,
            lean_io_baserecmutex_unlock,
        ),
        (
            lean_io_basesharedmutex_new,
            lean_io_basesharedmutex_write,
            lean_io_basesharedmutex_unlock_write,
        ),
    ];
    for (new, lock, unlock) in kinds {
        // SAFETY: a fresh lock, marked thread-shared, borrowed by every call; it outlives the
        // threads.
        unsafe {
            let m = P(new());
            lean_mark_mt(m.0);
            let counter = std::sync::Arc::new(AtomicUsize::new(0));
            let threads: Vec<_> = (0..4)
                .map(|_| {
                    let counter = counter.clone();
                    std::thread::spawn(move || {
                        let m = m;
                        for _ in 0..20_000 {
                            lock(m.0);
                            let v = counter.load(Ordering::Relaxed);
                            counter.store(v + 1, Ordering::Relaxed);
                            unlock(m.0);
                        }
                    })
                })
                .collect();
            for t in threads {
                t.join().unwrap();
            }
            assert_eq!(counter.load(Ordering::SeqCst), 80_000);
            lean_dec(m.0);
        }
    }
}
