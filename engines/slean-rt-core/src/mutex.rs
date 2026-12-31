//! `Std.Mutex`, `Std.RecursiveMutex`, `Std.SharedMutex` and `Std.Condvar` (`src/runtime/mutex.cpp`,
//! Lean 4, Apache 2.0): external objects holding Rust locks. Lean code locks in one call and
//! unlocks in another, so a lock is an atomic state word, not a guard held across calls. Taking a
//! free lock is one compare-and-swap and freeing one with nobody waiting a store and a load, as
//! glibc's pthread primitives the C++ runtime uses; a thread that must wait parks on a std
//! `Condvar` ([`Parking`]), and only an unlock that sees waiters wakes one. Every entry is safe Rust
//! over `crate::frame` (`#[abi(frame)]`, spec 003 FR19).

use crate::abi;
use crate::cell_reads;
use crate::frame::{Borrowed, External, Owned, class_once};
use crate::session::{self, SessionLocal};
use slean_base::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock};
use std::any::Any;
use std::collections::HashMap;
use std::sync::atomic::{
    AtomicBool, AtomicIsize, AtomicU64, AtomicUsize,
    Ordering::{Relaxed, SeqCst},
};

/// `m`'s state, a poisoned lock's included (no Lean code runs under it).
fn state<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Waits on `cv`, `g` released meanwhile.
fn wait<'a, T>(cv: &Condvar, g: MutexGuard<'a, T>) -> MutexGuard<'a, T> {
    cv.wait(g).unwrap_or_else(|e| e.into_inner())
}

/// Where the threads that cannot take a lock wait. A waiter counts itself and retries under `m`; an
/// unlocker that frees the lock and then sees a waiter takes `m` before it notifies, so a waiter
/// that counted itself and failed to take the lock is already waiting on `cv` (the count's and the
/// lock word's operations are sequentially consistent: an unlocker that sees no waiter freed the
/// lock before any waiter's retry, which then takes it).
#[derive(Default)]
struct Parking {
    waiters: AtomicUsize,
    m: Mutex<()>,
    cv: Condvar,
}

impl Parking {
    /// Waits until `take()` succeeds.
    fn wait_until(&self, mut take: impl FnMut() -> bool) {
        crate::task::waiting(|| {
            let mut g = state(&self.m);
            self.waiters.fetch_add(1, SeqCst);
            while !take() {
                g = wait(&self.cv, g);
            }
            self.waiters.fetch_sub(1, SeqCst);
        })
    }
    /// Wakes one waiter, if any (after the lock was freed).
    fn wake_one(&self) {
        if self.waiters.load(SeqCst) > 0 {
            let _g = state(&self.m);
            self.cv.notify_one();
        }
    }
    /// Wakes every waiter, if any (after the lock was freed).
    fn wake_all(&self) {
        if self.waiters.load(SeqCst) > 0 {
            let _g = state(&self.m);
            self.cv.notify_all();
        }
    }
}

/// What an external object of one of these types holds.
pub struct Made<L> {
    lock: L,
    /// Whether it was made before any session of this process was, by a `builtin_initialize`: every
    /// session's code reaches it.
    global: bool,
}

/// A new object holding an `L` that nobody has. A global one is never freed, so that no later one gets its
/// address ([`OWN`]).
fn made<L: Default>() -> Owned
where
    Made<L>: External,
{
    let global = session::tracking();
    if global {
        // (each session has a lock of its own for it)
        session::is_everyones(<Made<L> as External>::class());
    }
    let made = Owned::external(Made {
        lock: L::default(),
        global,
    });
    if global {
        made.mark_persistent();
    }
    cell_reads::made(made.borrow());
    made
}

/// spec 044 FR6: a session's own instances of the global locks it used, by the global one's address.
static OWN: SessionLocal<Mutex<HashMap<usize, Arc<dyn Any + Send + Sync>>>> = SessionLocal::new();

/// `f` on what the object `o` holds: on the bound session's own instance of a global one, made on first
/// use, so that no session waits for another.
fn with<L, R>(o: Borrowed<'_>, f: impl FnOnce(&L) -> R) -> R
where
    L: Default + Send + Sync + 'static,
    Made<L>: External,
{
    // (whoever waits for it may look)
    slean_base::goes::now();
    let made: &Made<L> = o.external().expect("an object of Std.Sync's");
    if !made.global || !session::bound() {
        return f(&made.lock);
    }
    let at = made as *const Made<L> as usize;
    let own = OWN.with(|own| {
        state(own)
            .entry(at)
            .or_insert_with(|| Arc::new(L::default()))
            .clone()
    });
    f(own.downcast_ref().expect("one type at an address"))
}

/// `Std.BaseMutex`: locked or not.
#[derive(Default)]
pub struct BaseMutex {
    locked: AtomicBool,
    parking: Parking,
}

impl BaseMutex {
    fn try_lock(&self) -> bool {
        self.locked
            .compare_exchange(false, true, SeqCst, Relaxed)
            .is_ok()
    }
    fn lock(&self) {
        if !self.try_lock() {
            self.parking.wait_until(|| self.try_lock());
        }
    }
    fn unlock(&self) {
        self.locked.store(false, SeqCst);
        self.parking.wake_one();
    }
}

impl External for Made<BaseMutex> {
    fn class() -> *mut crate::lean::lean_external_class {
        static C: OnceLock<usize> = OnceLock::new();
        class_once::<Self>(&C)
    }
}

/// `Std.Condvar`: a count of notifications and of waiters. A waiter returns once the count moved
/// past the one it saw (a `notify_one` can wake more than one waiter: a spurious wake-up, which
/// `Condvar.wait` allows); a notification with nobody waiting wakes nothing.
#[derive(Default)]
pub struct BaseCondvar {
    /// (notifications, waiters)
    counts: Mutex<(u64, usize)>,
    cv: Condvar,
}

impl BaseCondvar {
    /// Counts a notification: whether somebody waits for one.
    fn notified(&self) -> bool {
        let mut n = state(&self.counts);
        n.0 += 1;
        n.1 > 0
    }
}

impl External for Made<BaseCondvar> {
    fn class() -> *mut crate::lean::lean_external_class {
        static C: OnceLock<usize> = OnceLock::new();
        class_once::<Self>(&C)
    }
}

/// The calling thread's token (never 0), naming a recursive mutex's owner.
pub(crate) fn thread_token() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    thread_local! {
        static TOKEN: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
    }
    TOKEN.with(|t| {
        if t.get() == 0 {
            t.set(NEXT.fetch_add(1, Relaxed));
        }
        t.get()
    })
}

/// `Std.BaseRecursiveMutex`: its owner's token (0 when free) and how many times it locked it (read
/// and written by the owner alone).
#[derive(Default)]
pub struct BaseRecursiveMutex {
    owner: AtomicU64,
    depth: AtomicUsize,
    parking: Parking,
}

impl BaseRecursiveMutex {
    /// Takes the mutex for `me` unless another thread owns it.
    fn try_take(&self, me: u64) -> bool {
        if self.owner.load(SeqCst) == me {
            // the owner alone writes the depth: no read-modify-write
            self.depth.store(self.depth.load(Relaxed) + 1, Relaxed);
            return true;
        }
        let taken = self.owner.compare_exchange(0, me, SeqCst, Relaxed).is_ok();
        if taken {
            self.depth.store(1, Relaxed);
        }
        taken
    }
    fn lock(&self) {
        let me = thread_token();
        if !self.try_take(me) {
            self.parking.wait_until(|| self.try_take(me));
        }
    }
    /// Only its owner unlocks it (another thread's unlock does nothing).
    fn unlock(&self) {
        if self.owner.load(SeqCst) == thread_token() {
            let depth = self.depth.load(Relaxed) - 1;
            self.depth.store(depth, Relaxed);
            if depth == 0 {
                self.owner.store(0, SeqCst);
                self.parking.wake_one();
            }
        }
    }
}

impl External for Made<BaseRecursiveMutex> {
    fn class() -> *mut crate::lean::lean_external_class {
        static C: OnceLock<usize> = OnceLock::new();
        class_once::<Self>(&C)
    }
}

/// `Std.BaseSharedMutex`: `-1` for its writer, else its readers' count.
#[derive(Default)]
pub struct BaseSharedMutex {
    holders: AtomicIsize,
    parking: Parking,
}

impl BaseSharedMutex {
    fn try_write(&self) -> bool {
        self.holders
            .compare_exchange(0, -1, SeqCst, Relaxed)
            .is_ok()
    }
    fn try_read(&self) -> bool {
        let mut h = self.holders.load(SeqCst);
        while h >= 0 {
            match self.holders.compare_exchange(h, h + 1, SeqCst, Relaxed) {
                Ok(_) => return true,
                Err(now) => h = now,
            }
        }
        false
    }
    fn write(&self) {
        if !self.try_write() {
            self.parking.wait_until(|| self.try_write());
        }
    }
    fn unlock_write(&self) {
        self.holders.store(0, SeqCst);
        self.parking.wake_all();
    }
    fn read(&self) {
        if !self.try_read() {
            self.parking.wait_until(|| self.try_read());
        }
    }
    fn unlock_read(&self) {
        if self.holders.fetch_sub(1, SeqCst) == 1 {
            // the last reader: a writer may wait
            self.parking.wake_all();
        }
    }
}

impl External for Made<BaseSharedMutex> {
    fn class() -> *mut crate::lean::lean_external_class {
        static C: OnceLock<usize> = OnceLock::new();
        class_once::<Self>(&C)
    }
}

#[abi(frame)]
pub fn lean_io_basemutex_new() -> Owned {
    made::<BaseMutex>()
}

#[abi(frame)]
pub fn lean_io_basemutex_lock(m: Borrowed<'_>) {
    with(m, BaseMutex::lock);
    cell_reads::lock(m, true)
}

#[abi(frame)]
pub fn lean_io_basemutex_try_lock(m: Borrowed<'_>) -> bool {
    cell_reads::asked(m);
    let taken = with(m, BaseMutex::try_lock);
    if taken {
        cell_reads::lock(m, true);
    }
    taken
}

#[abi(frame)]
pub fn lean_io_basemutex_unlock(m: Borrowed<'_>) {
    with(m, BaseMutex::unlock);
    cell_reads::lock(m, false)
}

#[abi(frame)]
pub fn lean_io_condvar_new() -> Owned {
    made::<BaseCondvar>()
}

/// `Condvar.wait c m`: releases `m` (which the caller holds), waits for a notification and takes `m`
/// again. The count is read and the waiter counted before `m` is released, under the counts' lock a
/// notifier takes too, so a notification made once `m` is free is not missed.
#[abi(frame)]
pub fn lean_io_condvar_wait(c: Borrowed<'_>, m: Borrowed<'_>) {
    let wait = |c: &BaseCondvar, m: &BaseMutex| {
        crate::task::waiting(|| {
            let mut n = state(&c.counts);
            let seen = n.0;
            n.1 += 1;
            m.unlock();
            while n.0 == seen {
                n = wait(&c.cv, n);
            }
            n.1 -= 1;
        });
        m.lock();
    };
    with(c, |c| with(m, |m| wait(c, m)))
}

#[abi(frame)]
pub fn lean_io_condvar_notify_one(c: Borrowed<'_>) {
    with(c, |c: &BaseCondvar| {
        if c.notified() {
            c.cv.notify_one();
        }
    });
    cell_reads::changed(c)
}

#[abi(frame)]
pub fn lean_io_condvar_notify_all(c: Borrowed<'_>) {
    with(c, |c: &BaseCondvar| {
        if c.notified() {
            c.cv.notify_all();
        }
    });
    cell_reads::changed(c)
}

#[abi(frame)]
pub fn lean_io_baserecmutex_new() -> Owned {
    made::<BaseRecursiveMutex>()
}

#[abi(frame)]
pub fn lean_io_baserecmutex_lock(m: Borrowed<'_>) {
    with(m, BaseRecursiveMutex::lock);
    cell_reads::lock(m, true)
}

#[abi(frame)]
pub fn lean_io_baserecmutex_try_lock(m: Borrowed<'_>) -> bool {
    cell_reads::asked(m);
    let taken = with(m, |m: &BaseRecursiveMutex| m.try_take(thread_token()));
    if taken {
        cell_reads::lock(m, true);
    }
    taken
}

#[abi(frame)]
pub fn lean_io_baserecmutex_unlock(m: Borrowed<'_>) {
    with(m, BaseRecursiveMutex::unlock);
    cell_reads::lock(m, false)
}

#[abi(frame)]
pub fn lean_io_basesharedmutex_new() -> Owned {
    made::<BaseSharedMutex>()
}

#[abi(frame)]
pub fn lean_io_basesharedmutex_write(m: Borrowed<'_>) {
    with(m, BaseSharedMutex::write);
    cell_reads::lock(m, true)
}

#[abi(frame)]
pub fn lean_io_basesharedmutex_try_write(m: Borrowed<'_>) -> bool {
    cell_reads::asked(m);
    let taken = with(m, BaseSharedMutex::try_write);
    if taken {
        cell_reads::lock(m, true);
    }
    taken
}

#[abi(frame)]
pub fn lean_io_basesharedmutex_unlock_write(m: Borrowed<'_>) {
    with(m, BaseSharedMutex::unlock_write);
    cell_reads::lock(m, false)
}

#[abi(frame)]
pub fn lean_io_basesharedmutex_read(m: Borrowed<'_>) {
    with(m, BaseSharedMutex::read);
    cell_reads::lock(m, true)
}

#[abi(frame)]
pub fn lean_io_basesharedmutex_try_read(m: Borrowed<'_>) -> bool {
    cell_reads::asked(m);
    let taken = with(m, BaseSharedMutex::try_read);
    if taken {
        cell_reads::lock(m, true);
    }
    taken
}

#[abi(frame)]
pub fn lean_io_basesharedmutex_unlock_read(m: Borrowed<'_>) {
    with(m, BaseSharedMutex::unlock_read);
    cell_reads::lock(m, false)
}
