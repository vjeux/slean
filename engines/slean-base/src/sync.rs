//! spec 044 FR38: locks and one-time initializers that note who waits for them.
//!
//! A process that runs sessions keeps running after one of its threads stopped for good (a session
//! that overflowed its stack or ran out of memory, spec 044 FR10). What that thread holds it never
//! releases, so that no other thread sees what it left half done; a thread that needs it waits
//! forever. The process finds that out here: [`Mutex`], [`RwLock`], [`OnceLock`], [`LazyLock`] and
//! [`Once`] are std's, except that a thread which has to wait for one notes when it began
//! ([`waiting`]), and looks on at a lock for a while before it sleeps ([`looked_on`]), and that each
//! thread counts what it holds of them ([`held`]). Reading a value there is costs what std's does.
//! Code that waits for another thread's work in some other way notes it itself: with [`waiting`]
//! where a condition variable says a file is loaded, with [`Spinning`] in a spin loop. An idle
//! thread that waits for work does not. `cargo xtask concurrency-check` keeps std's own out of the
//! crates sessions run in.
//!
//! And [`scope`], std's `thread::scope`, notes which part of a thread's stack others may read: a
//! thread that stopped for good gives the memory of the rest back.

use crate::thread::Scope;
use std::cell::Cell;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// The rest of std's `sync`, so that a file has one path to import from.
pub use std::sync::{
    Arc, Barrier, LockResult, PoisonError, TryLockError, TryLockResult, WaitTimeoutResult, Weak,
    atomic, mpsc,
};

/// spec 010 FR108: how long a thread that finds a lock taken looks on, for it to get free, before it sleeps. A lock is held for some microseconds
/// nearly always. Whoever sleeps has to be woken and to get a processor: 3 µs on a machine with nothing to do, and on a full one 0.3 ms on average
/// and 5 ms once in a hundred times. That long the lock is free and nobody has it, and those who sleep there come one after the other.
const LOOKS_ON: Duration = Duration::from_micros(200);

/// The threads that look on now, at whichever lock. (One that's stopped for good there stays in it, and others are one fewer from then on: none, where
/// one may at most.)
static LOOKING: AtomicUsize = AtomicUsize::new(0);

/// How many may look on at once ([`most_lookers`]); none before that's known.
static MOST_LOOKING: AtomicUsize = AtomicUsize::new(NOT_KNOWN);
const NOT_KNOWN: usize = usize::MAX;

/// How many may look on at once where this process has `processors`: an eighth of them, and one of two to fifteen, so that those that work keep
/// theirs. None with a single one: whoever has the lock can't go on meanwhile.
fn most_lookers(processors: usize) -> usize {
    match processors {
        0 | 1 => 0,
        n => (n / 8).max(1),
    }
}

/// [`most_lookers`], asked once. (That reads files, so it may need a lock itself: whoever asks meanwhile, this thread too, doesn't look on.)
fn most_looking() -> usize {
    let most = MOST_LOOKING.load(Ordering::Relaxed);
    if most != NOT_KNOWN {
        return most;
    }
    // (one asks, and stores the answer once: a 0 that came after it would stay)
    let first = MOST_LOOKING.compare_exchange(NOT_KNOWN, 0, Ordering::Relaxed, Ordering::Relaxed);
    if first.is_ok() {
        let most = most_lookers(crate::concurrency::processors());
        MOST_LOOKING.store(most, Ordering::Relaxed);
    }
    MOST_LOOKING.load(Ordering::Relaxed)
}

/// What `look` finds while this thread looks on ([`LOOKS_ON`]), if it may. `None`: it has to sleep.
#[cold]
fn looks_on<T>(look: impl Fn() -> Option<T>) -> Option<T> {
    let most = most_looking();
    let mut got = None;
    if LOOKING.fetch_add(1, Ordering::Relaxed) < most {
        let since = Instant::now();
        while got.is_none() && since.elapsed() < LOOKS_ON {
            // (0.3 to 1.5 µs, by the processor: each look takes the memory that it's about away from who has it)
            (0..32).for_each(|_| std::hint::spin_loop());
            got = look();
        }
    }
    LOOKING.fetch_sub(1, Ordering::Relaxed);
    got
}

/// What `take` gets of a lock that was found taken, if that gets free while this thread looks on.
fn looked_on<G>(take: impl Fn() -> TryLockResult<G>) -> Option<LockResult<G>> {
    looks_on(|| match take() {
        Ok(g) => Some(Ok(g)),
        Err(TryLockError::Poisoned(e)) => Some(Err(e)),
        Err(TryLockError::WouldBlock) => None,
    })
}

/// spec 010 FR108: whether `is_so` holds, now or while the calling thread looks on for a while, as it does at a lock that's taken, before it
/// sleeps for something that another thread is about to do.
#[inline]
pub fn comes_soon(is_so: impl Fn() -> bool) -> bool {
    is_so() || looks_on(|| is_so().then_some(())).is_some()
}

/// A lock that `take` gets if it's free, and `sleep` when it's this thread's turn: who finds it taken looks on first ([`looked_on`]), and notes that
/// it waits before it sleeps.
#[inline]
fn got_by<G>(
    take: impl Fn() -> TryLockResult<G>,
    sleep: impl FnOnce() -> LockResult<G>,
) -> LockResult<G> {
    match take() {
        Ok(g) => Ok(g),
        Err(TryLockError::Poisoned(e)) => Err(e),
        Err(TryLockError::WouldBlock) => looked_on(take).unwrap_or_else(|| {
            let _waiting = waiting();
            #[cfg(test)]
            tests::SLEPT.set(true);
            sleep()
        }),
    }
}

/// How many threads can note a wait at once (past that, a wait goes unnoted).
const SLOTS: usize = 1 << 14;

/// The threads that wait, a slot each: 0, or 1 + the [`NOW`] at which the thread began to wait.
static WAITS: [AtomicU64; SLOTS] = [const { AtomicU64::new(0) }; SLOTS];
/// Which slots of [`WAITS`] a thread has.
static TAKEN: [AtomicBool; SLOTS] = [const { AtomicBool::new(false) }; SLOTS];
/// How many slots no thread has, at most: with none left, nobody looks for one (spec 010 FR85).
static FREE: AtomicUsize = AtomicUsize::new(SLOTS);
/// The seconds [`seconds_waited`] counted.
static NOW: AtomicU64 = AtomicU64::new(0);

/// A thread's slot, given back when the thread ends.
struct Slot(Cell<Option<usize>>);

impl Slot {
    /// The thread's slot, taken on its first wait.
    fn get(&self) -> Option<usize> {
        if self.0.get().is_none() && FREE.load(Ordering::Relaxed) != 0 {
            let slot = (0..SLOTS).find(|&i| {
                // (after the 0 that the thread before left there: that one would else come over what this one notes)
                !TAKEN[i].load(Ordering::Relaxed) && !TAKEN[i].swap(true, Ordering::Acquire)
            });
            if slot.is_some() {
                FREE.fetch_sub(1, Ordering::Relaxed);
            }
            self.0.set(slot);
        }
        self.0.get()
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        if let Some(i) = self.0.get() {
            WAITS[i].store(0, Ordering::Relaxed);
            FREE.fetch_add(1, Ordering::Relaxed);
            TAKEN[i].store(false, Ordering::Release);
        }
    }
}

thread_local! {
    static SLOT: Slot = const { Slot(Cell::new(None)) };
}

/// The calling thread waits for something another thread holds or is making, until this is dropped.
pub struct Waiting {
    slot: Option<usize>,
    before: u64,
}

/// Notes that the calling thread waits from now on for something another thread holds or is
/// making, until the result is dropped.
#[cold]
pub fn waiting() -> Waiting {
    // (a thread that waits while its thread-locals go away notes nothing)
    let slot = SLOT.try_with(Slot::get).ok().flatten();
    let before = slot.map_or(0, |i| {
        WAITS[i].swap(NOW.load(Ordering::Relaxed) + 1, Ordering::Relaxed)
    });
    Waiting { slot, before }
}

impl Drop for Waiting {
    fn drop(&mut self) {
        if let Some(i) = self.slot {
            WAITS[i].store(self.before, Ordering::Relaxed);
        }
    }
}

/// Waits on `cv` until `done`, which another thread makes true: noted as a wait for that thread.
pub fn wait_until<'a, T>(
    cv: &Condvar,
    held: MutexGuard<'a, T>,
    done: impl Fn(&T) -> bool,
) -> MutexGuard<'a, T> {
    let _waiting = waiting();
    cv.wait_while(held, |t| !done(t))
        .unwrap_or_else(PoisonError::into_inner)
}

/// `file` locked as std's `File::lock` does, or shared as `lock_shared` does: a wait for it is
/// noted, since a stopped thread keeps the locks of the files it has open.
pub fn lock_file(file: &std::fs::File, shared: bool) -> std::io::Result<()> {
    let free = if shared {
        file.try_lock_shared()
    } else {
        file.try_lock()
    };
    match free {
        Ok(()) => Ok(()),
        Err(std::fs::TryLockError::Error(e)) => Err(e),
        Err(std::fs::TryLockError::WouldBlock) => {
            let _waiting = waiting();
            if shared {
                file.lock_shared()
            } else {
                file.lock()
            }
        }
    }
}

thread_local! {
    /// How many [`Unseen`]s this thread has.
    static UNSEEN: Cell<u32> = const { Cell::new(0) };
}

/// The calling thread holds something that others wait for without noting it, until this is dropped.
pub struct Unseen(std::marker::PhantomData<*const ()>);

/// The calling thread is about to take a lock inside std (its backtraces', its standard error's) or
/// the system's, whose waits nobody sees, and holds it until the result is dropped: were the
/// thread stopped for good meanwhile, the whole process has to end ([`holds_unseen`]).
pub fn unseen() -> Unseen {
    let _ = UNSEEN.try_with(|n| n.set(n.get() + 1));
    Unseen(std::marker::PhantomData)
}

impl Drop for Unseen {
    fn drop(&mut self) {
        let _ = UNSEEN.try_with(|n| n.set(n.get() - 1));
    }
}

/// Whether the calling thread holds something [`unseen`]. For a signal handler too.
pub fn holds_unseen() -> bool {
    unseen_held() != 0
}

/// How many things the calling thread holds [`unseen`]: an evaluation that begins with one already
/// held (the event loop's thread holds one for its whole life, and a callback there can begin an
/// evaluation) may be left only where it took no other, which a count says and a bool doesn't.
pub fn unseen_held() -> u32 {
    UNSEEN.try_with(Cell::get).unwrap_or(0)
}

/// How many seconds the thread that has waited longest has waited, by the calls of this function,
/// which its one caller makes once a second: a wait begun before the first call counts from it.
pub fn seconds_waited() -> u64 {
    let now = NOW.fetch_add(1, Ordering::Relaxed) + 1;
    WAITS
        .iter()
        .map(|w| w.load(Ordering::Relaxed))
        .filter(|&since| since != 0)
        .map(|since| now + 1 - since)
        .max()
        .unwrap_or(0)
        .max(SPUN.swap(0, Ordering::Relaxed))
}

/// The longest a thread that spins now has spun, in seconds, as they said since it was last asked.
static SPUN: AtomicU64 = AtomicU64::new(0);

/// A spin loop's pauses, for a wait that is nearly always short: the first [`PAUSES`] keep the core,
/// the next ones yield it. One that lasts says so ([`seconds_waited`]), without a thread-local or an
/// allocation: the allocator spins, and so does a thread whose thread-locals are gone.
#[derive(Default)]
pub struct Spinning {
    pauses: u32,
    since: Option<Instant>,
}

/// The pauses of [`Spinning`] before a waiting thread yields its core.
const PAUSES: u32 = 64;

impl Spinning {
    pub const fn new() -> Spinning {
        Spinning {
            pauses: 0,
            since: None,
        }
    }

    /// One pause.
    #[inline]
    pub fn pause(&mut self) {
        self.pause_after(PAUSES);
    }

    /// One pause, the core kept for the first `keep`.
    #[inline]
    pub fn pause_after(&mut self, keep: u32) {
        self.pauses = self.pauses.wrapping_add(1);
        if self.pauses < keep {
            std::hint::spin_loop();
        } else {
            std::thread::yield_now();
            if self.pauses.is_multiple_of(1024) {
                self.note();
            }
        }
    }

    #[cold]
    fn note(&mut self) {
        let since = *self.since.get_or_insert_with(Instant::now);
        SPUN.fetch_max(since.elapsed().as_secs(), Ordering::Relaxed);
    }
}

thread_local! {
    /// How many locks of this module this thread holds, and one-time values it is making.
    static HELD: Cell<u32> = const { Cell::new(0) };
    /// Those of them that are neither ([`holding`]).
    static NO_LOCKS: Cell<u32> = const { Cell::new(0) };
}

/// spec 015 FR90: how many of the locks of this module the calling thread holds, with the one-time values it
/// is making and what else it must give back itself ([`holding`]): others would wait for it, or
/// find it half done, if the thread never came back to it.
pub fn held() -> u32 {
    HELD.try_with(Cell::get).unwrap_or(0)
}

/// The calling thread has something to give back until the returned guard drops ([`held`]), which nobody waits for as for a lock.
#[inline]
pub fn holding() -> Holding {
    let _ = NO_LOCKS.try_with(|n| n.set(n.get() + 1));
    Holding(Held::new())
}

/// See [`holding`].
#[must_use = "it is given back when this drops"]
pub struct Holding(#[allow(dead_code)] Held);

impl Drop for Holding {
    #[inline]
    fn drop(&mut self) {
        let _ = NO_LOCKS.try_with(|n| n.set(n.get() - 1));
    }
}

/// Whether the calling thread holds a lock, or is making a one-time value: then it may not wait for another thread's end, which runs what that one's
/// thread-locals let go of, and that may need any lock.
pub fn holds_a_lock() -> bool {
    held() > NO_LOCKS.try_with(Cell::get).unwrap_or(0) || holds_unseen()
}

/// One of [`held`], until dropped.
#[must_use = "it is given back when this drops"]
pub struct Held(std::marker::PhantomData<*const ()>);

impl Held {
    #[inline]
    fn new() -> Held {
        // (a thread whose thread-locals are gone runs no Lean code any more)
        let _ = HELD.try_with(|n| n.set(n.get() + 1));
        Held(std::marker::PhantomData)
    }
}

impl Drop for Held {
    #[inline]
    fn drop(&mut self) {
        let _ = HELD.try_with(|n| n.set(n.get() - 1));
    }
}

/// `r`, a lock's guard of std's, as this module's.
fn guarded<G, H>(r: LockResult<G>, new: impl Fn(G) -> H) -> LockResult<H> {
    match r {
        Ok(g) => Ok(new(g)),
        Err(e) => Err(PoisonError::new(new(e.into_inner()))),
    }
}

/// [`guarded`], of a lock that was asked for without waiting.
fn tried<G, H>(r: TryLockResult<G>, new: impl Fn(G) -> H) -> TryLockResult<H> {
    match r {
        Ok(g) => Ok(new(g)),
        Err(TryLockError::Poisoned(e)) => Err(TryLockError::Poisoned(PoisonError::new(new(
            e.into_inner()
        )))),
        Err(TryLockError::WouldBlock) => Err(TryLockError::WouldBlock),
    }
}

/// std's guard `$name`, counted ([`held`]).
macro_rules! guard {
    ($(#[$doc:meta])* $name:ident) => {
        $(#[$doc])*
        #[must_use = "the lock is given back when the guard drops"]
        pub struct $name<'a, T: ?Sized> {
            lock: std::sync::$name<'a, T>,
            _held: Held,
        }

        impl<'a, T: ?Sized> $name<'a, T> {
            #[inline]
            fn new(lock: std::sync::$name<'a, T>) -> Self {
                $name { lock, _held: Held::new() }
            }
        }

        impl<T: ?Sized> Deref for $name<'_, T> {
            type Target = T;
            #[inline]
            fn deref(&self) -> &T {
                &self.lock
            }
        }

        impl<T: ?Sized + std::fmt::Debug> std::fmt::Debug for $name<'_, T> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                self.lock.fmt(f)
            }
        }

        impl<T: ?Sized + std::fmt::Display> std::fmt::Display for $name<'_, T> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                self.lock.fmt(f)
            }
        }
    };
}

guard! {
    /// std's `MutexGuard`.
    MutexGuard
}
guard! {
    /// std's `RwLockReadGuard`.
    RwLockReadGuard
}
guard! {
    /// std's `RwLockWriteGuard`.
    RwLockWriteGuard
}

impl<T: ?Sized> DerefMut for MutexGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.lock
    }
}

impl<T: ?Sized> DerefMut for RwLockWriteGuard<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.lock
    }
}

/// std's `Condvar`, for [`MutexGuard`].
#[derive(Debug, Default)]
pub struct Condvar(std::sync::Condvar);

impl Condvar {
    pub const fn new() -> Condvar {
        Condvar(std::sync::Condvar::new())
    }

    pub fn notify_one(&self) {
        self.0.notify_one();
    }

    pub fn notify_all(&self) {
        self.0.notify_all();
    }

    pub fn wait<'a, T>(&self, g: MutexGuard<'a, T>) -> LockResult<MutexGuard<'a, T>> {
        guarded(self.0.wait(g.lock), MutexGuard::new)
    }

    pub fn wait_while<'a, T>(
        &self,
        g: MutexGuard<'a, T>,
        condition: impl FnMut(&mut T) -> bool,
    ) -> LockResult<MutexGuard<'a, T>> {
        guarded(self.0.wait_while(g.lock, condition), MutexGuard::new)
    }

    pub fn wait_timeout<'a, T>(
        &self,
        g: MutexGuard<'a, T>,
        at_most: Duration,
    ) -> LockResult<(MutexGuard<'a, T>, WaitTimeoutResult)> {
        let r = self.0.wait_timeout(g.lock, at_most);
        guarded(r, |(g, timed_out)| (MutexGuard::new(g), timed_out))
    }

    pub fn wait_timeout_while<'a, T>(
        &self,
        g: MutexGuard<'a, T>,
        at_most: Duration,
        condition: impl FnMut(&mut T) -> bool,
    ) -> LockResult<(MutexGuard<'a, T>, WaitTimeoutResult)> {
        let r = self.0.wait_timeout_while(g.lock, at_most, condition);
        guarded(r, |(g, timed_out)| (MutexGuard::new(g), timed_out))
    }
}

/// std's `Mutex`; a thread that has to wait for it notes so.
#[derive(Debug, Default)]
pub struct Mutex<T: ?Sized>(std::sync::Mutex<T>);

impl<T> Mutex<T> {
    pub const fn new(t: T) -> Mutex<T> {
        Mutex(std::sync::Mutex::new(t))
    }

    pub fn into_inner(self) -> LockResult<T> {
        self.0.into_inner()
    }
}

impl<T: ?Sized> Mutex<T> {
    #[inline]
    pub fn lock(&self) -> LockResult<MutexGuard<'_, T>> {
        let locked = got_by(|| self.0.try_lock(), || self.0.lock());
        guarded(locked, MutexGuard::new)
    }

    #[inline]
    pub fn try_lock(&self) -> TryLockResult<MutexGuard<'_, T>> {
        tried(self.0.try_lock(), MutexGuard::new)
    }
}

/// What `m` holds, also where somebody panicked with it: for what's whole at every step.
pub fn lock<T: ?Sized>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(PoisonError::into_inner)
}

/// What std's `Mutex` has besides (`get_mut`, `clear_poison`).
impl<T: ?Sized> Deref for Mutex<T> {
    type Target = std::sync::Mutex<T>;
    fn deref(&self) -> &std::sync::Mutex<T> {
        &self.0
    }
}

impl<T: ?Sized> DerefMut for Mutex<T> {
    fn deref_mut(&mut self) -> &mut std::sync::Mutex<T> {
        &mut self.0
    }
}

/// std's `RwLock`; a thread that has to wait for it notes so.
#[derive(Debug, Default)]
pub struct RwLock<T: ?Sized>(std::sync::RwLock<T>);

impl<T> RwLock<T> {
    pub const fn new(t: T) -> RwLock<T> {
        RwLock(std::sync::RwLock::new(t))
    }

    pub fn into_inner(self) -> LockResult<T> {
        self.0.into_inner()
    }
}

impl<T: ?Sized> RwLock<T> {
    #[inline]
    pub fn read(&self) -> LockResult<RwLockReadGuard<'_, T>> {
        let locked = got_by(|| self.0.try_read(), || self.0.read());
        guarded(locked, RwLockReadGuard::new)
    }

    #[inline]
    pub fn write(&self) -> LockResult<RwLockWriteGuard<'_, T>> {
        let locked = got_by(|| self.0.try_write(), || self.0.write());
        guarded(locked, RwLockWriteGuard::new)
    }

    #[inline]
    pub fn try_read(&self) -> TryLockResult<RwLockReadGuard<'_, T>> {
        tried(self.0.try_read(), RwLockReadGuard::new)
    }

    #[inline]
    pub fn try_write(&self) -> TryLockResult<RwLockWriteGuard<'_, T>> {
        tried(self.0.try_write(), RwLockWriteGuard::new)
    }
}

/// What std's `RwLock` has besides (`get_mut`, `clear_poison`).
impl<T: ?Sized> Deref for RwLock<T> {
    type Target = std::sync::RwLock<T>;
    fn deref(&self) -> &std::sync::RwLock<T> {
        &self.0
    }
}

impl<T: ?Sized> DerefMut for RwLock<T> {
    fn deref_mut(&mut self) -> &mut std::sync::RwLock<T> {
        &mut self.0
    }
}

/// std's `OnceLock`; a thread that waits for another's initialization notes so, until its own
/// runs, if it does.
#[derive(Debug)]
pub struct OnceLock<T>(std::sync::OnceLock<T>);

impl<T> OnceLock<T> {
    pub const fn new() -> OnceLock<T> {
        OnceLock(std::sync::OnceLock::new())
    }

    #[inline]
    pub fn get(&self) -> Option<&T> {
        self.0.get()
    }

    #[inline]
    pub fn get_or_init(&self, f: impl FnOnce() -> T) -> &T {
        match self.0.get() {
            Some(t) => t,
            None => {
                let waiting = waiting();
                self.0.get_or_init(|| {
                    drop(waiting);
                    let _held = Held::new();
                    f()
                })
            }
        }
    }

    pub fn into_inner(self) -> Option<T> {
        self.0.into_inner()
    }
}

impl<T> Default for OnceLock<T> {
    fn default() -> OnceLock<T> {
        OnceLock::new()
    }
}

impl<T: Clone> Clone for OnceLock<T> {
    fn clone(&self) -> OnceLock<T> {
        OnceLock(self.0.clone())
    }
}

impl<T> From<T> for OnceLock<T> {
    fn from(t: T) -> OnceLock<T> {
        OnceLock(std::sync::OnceLock::from(t))
    }
}

/// What std's `OnceLock` has besides (`set`, `get_mut`, `take`).
impl<T> Deref for OnceLock<T> {
    type Target = std::sync::OnceLock<T>;
    fn deref(&self) -> &std::sync::OnceLock<T> {
        &self.0
    }
}

impl<T> DerefMut for OnceLock<T> {
    fn deref_mut(&mut self) -> &mut std::sync::OnceLock<T> {
        &mut self.0
    }
}

/// std's `LazyLock` over [`OnceLock`].
pub struct LazyLock<T, F = fn() -> T> {
    value: OnceLock<T>,
    init: F,
}

impl<T, F: Fn() -> T> LazyLock<T, F> {
    pub const fn new(init: F) -> LazyLock<T, F> {
        LazyLock {
            value: OnceLock::new(),
            init,
        }
    }

    pub fn force(this: &LazyLock<T, F>) -> &T {
        this.value.get_or_init(&this.init)
    }
}

impl<T, F: Fn() -> T> Deref for LazyLock<T, F> {
    type Target = T;
    fn deref(&self) -> &T {
        LazyLock::force(self)
    }
}

/// std's `Once`; a thread that waits for another's call notes so, until its own runs, if it does.
#[derive(Debug)]
pub struct Once(std::sync::Once);

impl Once {
    #[allow(clippy::new_without_default)]
    pub const fn new() -> Once {
        Once(std::sync::Once::new())
    }

    #[inline]
    pub fn call_once(&self, f: impl FnOnce()) {
        if !self.0.is_completed() {
            let waiting = waiting();
            self.0.call_once(|| {
                drop(waiting);
                let _held = Held::new();
                f()
            });
        }
    }

    pub fn is_completed(&self) -> bool {
        self.0.is_completed()
    }
}

/// std's `thread::scope`. What the threads started in it borrow of the calling thread's stack was
/// there before it: at higher addresses than [`lent_above`] says while `f` runs. (Never inlined: a
/// function's frame is below its caller's, and the values of one frame lie in any order.)
#[inline(never)]
pub fn scope<'env, F, T>(f: F) -> T
where
    F: for<'scope> FnOnce(Scope<'scope, 'env>) -> T,
{
    std::thread::scope(|s| {
        let _lends = slean_os::lend::Lends::above(crate::stack::here());
        f(Scope::of(s))
    })
}

pub use slean_os::lend::lent_above;

#[cfg(test)]
mod tests {
    use super::*;

    thread_local! {
        /// Whether this thread ever slept for a lock.
        pub(super) static SLEPT: Cell<bool> = const { Cell::new(false) };
    }

    /// The number of threads that wait now.
    fn waits() -> usize {
        WAITS
            .iter()
            .filter(|w| w.load(Ordering::Relaxed) != 0)
            .count()
    }

    fn until(what: &str, f: impl Fn() -> bool) {
        let start = Instant::now();
        while !f() {
            assert!(start.elapsed() < Duration::from_secs(60), "{what}");
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    /// spec 010 FR108: a thread that finds a lock taken looks on before it sleeps, and one that gets it so notes no wait; as many as may look on at once
    /// do, and the next one sleeps at once. (A process of its own: how many look on is the process's.)
    #[test]
    fn who_finds_a_lock_taken_looks_on_before_it_sleeps() {
        let test = "sync::tests::who_finds_a_lock_taken_looks_on_before_it_sleeps";
        if !crate::goes_on_alone(test) {
            return;
        }
        assert_eq!(
            [0, 1, 2, 4, 15, 16, 176].map(most_lookers),
            [0, 0, 1, 1, 1, 2, 22]
        );
        let looking = || LOOKING.load(Ordering::Relaxed);
        MOST_LOOKING.store(1, Ordering::Relaxed);
        let m = Mutex::new(0);
        // (whether a thread that found the lock taken slept before it got it: it gets free once `there` is so, asked without a pause)
        let slept = |there: &dyn Fn() -> bool| {
            crate::sync::scope(|s| {
                let g = m.lock().unwrap();
                let t = s.spawn(|| {
                    *m.lock().unwrap() += 1;
                    SLEPT.get()
                });
                while !there() {
                    std::hint::spin_loop();
                }
                drop(g);
                t.join().unwrap()
            })
        };
        // It gets free while the thread looks on. (Not each time: whoever is to give it back may lose its processor. And a thread that looks on for 200 us is asked
        // for by one number, since [`waits`] goes over 16,384 of them, which takes longer than that in a debug build. One that slept before anybody saw it look on is
        // given the lock after 10 ms.)
        let free = || {
            let start = Instant::now();
            slept(&|| looking() == 1 || start.elapsed() > Duration::from_millis(10))
        };
        assert!((0..1000).any(|_| !free()), "it always slept");
        // One looks on already.
        LOOKING.store(1, Ordering::Relaxed);
        assert!(slept(&|| waits() == 1));
        assert_eq!((looking(), waits()), (1, 0));
        LOOKING.store(0, Ordering::Relaxed);
        // Nobody may: a single processor, or it isn't known yet.
        MOST_LOOKING.store(0, Ordering::Relaxed);
        assert!(slept(&|| waits() == 1));
        assert_eq!((looking(), waits()), (0, 0));
        // Many ask at once for the first time: the answer is there afterwards, whoever came late.
        let most = most_lookers(crate::concurrency::processors());
        for _ in 0..200 {
            MOST_LOOKING.store(NOT_KNOWN, Ordering::Relaxed);
            crate::sync::scope(|s| {
                (0..8).for_each(|_| {
                    s.spawn(|| assert!([0, most].contains(&most_looking())));
                });
            });
            assert_eq!(most_looking(), most);
        }
    }

    /// spec 044 FR38: a thread that waits for a lock another holds, for either side of a
    /// read-write lock, or for another's initialization is counted while it waits, and not before
    /// or after; the thread that initializes is not, however long it takes, and neither is one
    /// that takes a free lock. (One test, in a process of its own: the waits are the process's.)
    #[test]
    fn a_thread_that_waits_for_another_is_noted_while_it_waits() {
        let test = "sync::tests::a_thread_that_waits_for_another_is_noted_while_it_waits";
        if !crate::goes_on_alone(test) {
            return;
        }
        let (m, rw) = (Arc::new(Mutex::new(0)), Arc::new(RwLock::new(0)));
        let (once, call) = (Arc::new(OnceLock::<u32>::new()), Arc::new(Once::new()));
        assert_eq!(waits(), 0);
        let (g, r) = (m.lock().unwrap(), rw.write().unwrap());
        assert_eq!(waits(), 0, "a free lock");
        let t = [
            crate::thread::spawn({
                let m = m.clone();
                move || *m.lock().unwrap() += 1
            }),
            crate::thread::spawn({
                let rw = rw.clone();
                move || assert_eq!(*rw.read().unwrap(), 0)
            }),
            crate::thread::spawn({
                let rw = rw.clone();
                move || assert_eq!(*rw.write().unwrap(), 0)
            }),
        ];
        until("three waits", || waits() == 3);
        let a = seconds_waited();
        assert_eq!(seconds_waited(), a + 1, "a second a call");
        drop((g, r));
        for t in t {
            t.join().unwrap();
        }
        assert_eq!((waits(), *m.lock().unwrap()), (0, 1));
        assert_eq!(seconds_waited(), 0);
        assert_eq!(
            LOOKING.load(Ordering::Relaxed),
            0,
            "who sleeps looks on no more"
        );

        // an initialization under way: its thread is not counted, one that waits for it is
        let (go, started) = (
            Arc::new(AtomicBool::new(false)),
            Arc::new(AtomicU64::new(0)),
        );
        let init = {
            let (go, started) = (go.clone(), started.clone());
            move || {
                started.fetch_add(1, Ordering::Release);
                until("the word to go on", || go.load(Ordering::Acquire));
                7
            }
        };
        let threads: Vec<_> = (0..2)
            .map(|_| {
                let (once, call, init) = (once.clone(), call.clone(), init.clone());
                crate::thread::spawn(move || {
                    call.call_once(|| assert_eq!(init(), 7));
                    assert_eq!(*once.get_or_init(init), 7);
                })
            })
            .collect();
        until("one initializes, one waits", || {
            started.load(Ordering::Acquire) == 1 && waits() == 1
        });
        go.store(true, Ordering::Release);
        for t in threads {
            t.join().unwrap();
        }
        assert_eq!(waits(), 0);
        assert!(call.is_completed());
        static LAZY: LazyLock<Vec<u32>> = LazyLock::new(|| vec![1, 2]);
        assert_eq!(LAZY.len(), 2);

        // the slots of threads that ended are taken again
        let taken = || TAKEN.iter().filter(|t| t.load(Ordering::Relaxed)).count();
        assert!(taken() <= 1);
        assert_eq!(FREE.load(Ordering::Relaxed), SLOTS - taken());

        // with every slot taken, a wait goes unnoted, until there is one again
        let others: Vec<Slot> = (0..FREE.load(Ordering::Relaxed))
            .map(|_| Slot(Cell::new(None)))
            .collect();
        assert!(others.iter().all(|s| s.get().is_some()));
        assert_eq!((taken(), FREE.load(Ordering::Relaxed)), (SLOTS, 0));
        for (others, noted) in [(others, 0), (Vec::new(), 1)] {
            let g = m.lock().unwrap();
            let (asked, waited) = (AtomicBool::new(false), waits());
            std::thread::scope(|s| {
                let t = s.spawn(|| {
                    let _waiting = waiting();
                    asked.store(true, Ordering::Release);
                    *m.lock().unwrap() += 1;
                });
                until("it waits", || asked.load(Ordering::Acquire));
                assert_eq!(waits() - waited, noted);
                drop(g);
                t.join().unwrap();
            });
            drop(others);
        }
        assert_eq!(FREE.load(Ordering::Relaxed), SLOTS - taken());

        // a spin loop says how long it lasts, and no more once it is over
        let go = Arc::new(AtomicBool::new(false));
        let t = crate::thread::spawn({
            let go = go.clone();
            move || {
                let mut spinning = Spinning::new();
                while !go.load(Ordering::Acquire) {
                    spinning.pause();
                }
            }
        });
        until("a second of spinning", || seconds_waited() >= 1);
        go.store(true, Ordering::Release);
        t.join().unwrap();
        seconds_waited();
        assert_eq!(seconds_waited(), 0);
    }

    /// spec 044 FR10: a thread knows the innermost of the scopes it is in, below what it lends.
    #[test]
    fn a_scope_is_noted_below_what_it_lends() {
        assert_eq!(lent_above(), None);
        let lent = [1u8; 1000];
        let first = lent.as_ptr().addr();
        scope(|s| {
            let outer = lent_above().unwrap();
            assert!(outer < first);
            s.spawn(|| assert_eq!((lent_above(), lent[999]), (None, 1)));
            scope(|_| assert!(lent_above().unwrap() < outer));
            assert_eq!(lent_above(), Some(outer));
        });
        assert_eq!(lent_above(), None);
    }
}
