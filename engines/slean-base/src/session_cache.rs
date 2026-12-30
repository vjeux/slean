//! spec 003 FR22: the session cache, the one primitive for a thread-local that keeps Lean objects,
//! or values keyed by them (their addresses, indices into a session's state), past the call that
//! made them.
//!
//! A process running sessions (spec 044: `lean --lake-worker`, the language server's workers, the
//! REPL's server) runs several sessions' work on one thread over its life: a pool thread runs one
//! session's task, then another's. A plain `thread_local!` cache would hand the second session the
//! first one's objects, or find, under an address it keyed, an object the first session freed and
//! the allocator handed out again. A [`SessionCache`] is the bound session's: slean-rt's session
//! binding (`Session::run`, `bind` and a task's start, `task_enter`, and the end of each) calls
//! [`follow`] with the session the thread now runs, and every session cache the thread used starts
//! over from its initial value when that is another session than its values are of. A process that
//! runs no sessions never resets one.
//!
//! A program that frees a module's region has its thread's caches start over too ([`start_over`]):
//! their values may lie in it. Another thread's are forgotten, not dropped, once it has been freed
//! (spec 003 FR17: a release reads the object, and the region's file may be another by then). What
//! a computation under way leaves on its thread for its own later steps is no cache: it is declared
//! `state static`, and stays.
//!
//! Declared with [`session_cache!`](crate::session_cache) in place of `thread_local!`, and used
//! through [`Fresh::with_fresh`] alone, for which every free of a region waits: so what one use puts
//! out for something else, while the rest stays, is let go of as the whole would be. `cargo xtask
//! global-state` checks that no `thread_local!` keeps a session's values.

use crate::regions::released;
use std::cell::{Cell, RefCell};

thread_local! {
    /// The session whose work this thread's [`SessionCache`]s hold values of (0: the process's
    /// own), and how many times it changed (the caches' epoch).
    static CACHE_OWNER: Cell<(u64, u64)> = const { Cell::new((0, 0)) };
    /// The reset functions of the [`SessionCache`]s this thread used.
    static CACHE_CLEARERS: RefCell<Vec<fn()>> = const { RefCell::new(Vec::new()) };
}

/// The thread now runs session `id`'s work (0: the process's own): when that is another session
/// than its caches hold values of, every [`SessionCache`] it used starts over. Called by
/// slean-rt's session binding at each change.
pub fn follow(id: u64) {
    let (owner, epoch) = CACHE_OWNER.with(|o| o.get());
    if owner == id {
        return;
    }
    CACHE_OWNER.with(|o| o.set((id, epoch + 1)));
    start_over();
}

/// Every [`SessionCache`] this thread used starts over: it runs another session's work now, or
/// frees a region (slean-rt's `containers::regions::note_freed`).
pub fn start_over() {
    // A copy of the list: a value one reset drops may use another cache, which then registers.
    let clearers = CACHE_CLEARERS.with(|c| c.borrow().clone());
    // (each asks for its own values' sake once more, which costs nothing in here)
    crate::regions::letting_go(crate::regions::generation(), |_| {
        for clear in clearers {
            clear();
        }
    });
}

/// The epoch of this thread's caches ([`CACHE_OWNER`]).
fn epoch() -> u64 {
    CACHE_OWNER.with(|o| o.get().1)
}

/// A thread's cache of the bound session's values ([the module](self)).
pub struct SessionCache<S: CacheCell> {
    cell: S,
    /// The epoch the value is of.
    epoch: Cell<u64>,
    /// How many regions had been freed when the value was made ([`crate::regions::generation`]).
    regions: Cell<u64>,
    /// Whether this thread's reset list holds `clear`.
    registered: Cell<bool>,
    /// Whether a freed region leaves it as it is ([`SessionCache::state`]).
    state: bool,
    init: fn() -> S,
    clear: fn(),
}

/// The cells a [`SessionCache`] keeps its value in: `RefCell` and `Cell`.
pub trait CacheCell: 'static {
    /// Puts `fresh`'s value in place of the cell's, dropping the old one outside any borrow, or
    /// forgetting it; `false` when the cell is borrowed (it is then left as it is).
    fn reset(&self, fresh: Self, forget: bool) -> bool;

    /// Whether the value goes with its thread.
    const GOES: bool = true;
}

impl<T: 'static> CacheCell for RefCell<T> {
    fn reset(&self, fresh: Self, forget: bool) -> bool {
        let Ok(mut v) = self.try_borrow_mut() else {
            return false;
        };
        let old = std::mem::replace(&mut *v, fresh.into_inner());
        drop(v);
        released(old, !forget);
        true
    }
}

impl<T: 'static> CacheCell for Cell<T> {
    fn reset(&self, fresh: Self, forget: bool) -> bool {
        released(self.replace(fresh.into_inner()), !forget);
        true
    }
}

/// A `RefCell` its thread's end leaves alone (the Lean runtime may be finalized by then): a reset
/// still drops the value it replaces.
impl<T: 'static> CacheCell for std::mem::ManuallyDrop<RefCell<T>> {
    fn reset(&self, fresh: Self, forget: bool) -> bool {
        (**self).reset(std::mem::ManuallyDrop::into_inner(fresh), forget)
    }

    const GOES: bool = false;
}

/// spec 003 FR22: a session cache used as a `thread_local!` is, `NAME.with_fresh(|cell| …)`: the cell's value is the bound session's.
///
/// spec 003 FR17: a region freed meanwhile has its bytes until `f` is done ([`crate::regions::reading`]). So `f` may put anything out of the
/// cell, and lets go of that itself: what it takes along may be gone when it's dropped. It runs none of the program's code, and is short.
pub trait Fresh<S: CacheCell> {
    /// `f` with the cell, its value the bound session's.
    fn with_fresh<R>(&'static self, f: impl FnOnce(&S) -> R) -> R;
    /// [`Fresh::with_fresh`], `Err` while the thread's thread-locals are being destroyed.
    fn try_with_fresh<R>(
        &'static self,
        f: impl FnOnce(&S) -> R,
    ) -> Result<R, std::thread::AccessError>;
}

impl<S: CacheCell> Fresh<S> for std::thread::LocalKey<SessionCache<S>> {
    fn with_fresh<R>(&'static self, f: impl FnOnce(&S) -> R) -> R {
        self.with(|c| crate::regions::reading(|| f(c.fresh())))
    }

    fn try_with_fresh<R>(
        &'static self,
        f: impl FnOnce(&S) -> R,
    ) -> Result<R, std::thread::AccessError> {
        self.try_with(|c| crate::regions::reading(|| f(c.fresh())))
    }
}

impl<S: CacheCell> SessionCache<S> {
    /// A cache starting from `init()`, which `clear` resets on this thread
    /// ([`session_cache!`](crate::session_cache) makes both).
    pub fn new(init: fn() -> S, clear: fn()) -> SessionCache<S> {
        SessionCache {
            cell: init(),
            epoch: Cell::new(epoch()),
            regions: Cell::new(crate::regions::generation()),
            registered: Cell::new(false),
            state: false,
            init,
            clear,
        }
    }

    /// This cache, whose value is a running computation's: it holds what that computation holds
    /// itself, and a region the program frees meanwhile is another's.
    pub fn state(mut self) -> SessionCache<S> {
        self.state = true;
        self
    }

    /// The cell, its value the bound session's: reset first when the thread ran another session's
    /// work since the value was made, or a region was freed.
    fn fresh(&self) -> &S {
        if !self.registered.replace(true) {
            CACHE_CLEARERS.with(|c| crate::mem::with_room(&mut *c.borrow_mut()).push(self.clear));
        }
        if self.epoch.get() != epoch() || self.regions.get() != crate::regions::generation() {
            self.clear();
        }
        &self.cell
    }

    /// Resets the value now ([`start_over`]), unless it is borrowed: [`SessionCache::fresh`] then
    /// resets it.
    pub fn clear(&self) {
        if self.state && self.epoch.get() == epoch() {
            return;
        }
        let fresh = (self.init)();
        // (as of before the old value goes: a region freed meanwhile has the next use start over again)
        let regions = crate::regions::generation();
        crate::regions::letting_go(self.regions.get(), |may_read| {
            if self.cell.reset(fresh, !may_read) {
                self.epoch.set(epoch());
                self.regions.set(regions);
            }
        });
    }
}

impl<S: CacheCell> Drop for SessionCache<S> {
    /// The thread ends, and lets go of its value here, not as a field goes: a free that begins meanwhile returns once it's gone. (One made
    /// before a region was freed is forgotten.)
    fn drop(&mut self) {
        if S::GOES {
            crate::regions::letting_go(self.regions.get(), |may_read| {
                self.cell.reset((self.init)(), !may_read);
            });
        }
    }
}

/// spec 003 FR22: declares thread-local [`SessionCache`]s as `thread_local!` declares its statics,
/// `session_cache! { static NAME: RefCell<T> = RefCell::new(init); }` (or a `Cell`), used as
/// `NAME.with_fresh(|c| …)` ([`Fresh`]). `state static` declares a [`SessionCache::state`].
#[macro_export]
macro_rules! session_cache {
    () => {};
    ($(#[$attr:meta])* state static $name:ident : $ty:ty = $init:expr; $($rest:tt)*) => {
        $crate::session_cache! { @one [$(#[$attr])*] [] $name, $ty, $init, |c| c.state() }
        $crate::session_cache! { $($rest)* }
    };
    ($(#[$attr:meta])* $vis:vis static $name:ident : $ty:ty = $init:expr; $($rest:tt)*) => {
        $crate::session_cache! { @one [$(#[$attr])*] [$vis] $name, $ty, $init, |c| c }
        $crate::session_cache! { $($rest)* }
    };
    (@one [$($attr:tt)*] [$($vis:tt)*] $name:ident, $ty:ty, $init:expr, $made:expr) => {
        ::std::thread_local! {
            $($attr)* $($vis)* static $name: $crate::session_cache::SessionCache<$ty> = {
                fn init() -> $ty {
                    $init
                }
                fn clear() {
                    let _ = $name.try_with(|c| c.clear());
                }
                let made: fn($crate::session_cache::SessionCache<$ty>) -> _ = $made;
                made($crate::session_cache::SessionCache::new(init, clear))
            };
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    crate::session_cache! {
        static SEEN: RefCell<Vec<u64>> = RefCell::new(Vec::new());
        static LAST: Cell<u64> = Cell::new(7);
    }

    fn seen() -> Vec<u64> {
        SEEN.with_fresh(|c| c.borrow().clone())
    }

    fn see(n: u64) {
        SEEN.with_fresh(|c| c.borrow_mut().push(n));
    }

    crate::session_cache! {
        static KEPT_AT_EXIT: std::mem::ManuallyDrop<RefCell<Vec<u64>>> =
            std::mem::ManuallyDrop::new(RefCell::new(Vec::new()));
    }

    /// spec 003 FR22: a cache read through `with_fresh` / `try_with_fresh` is the bound session's,
    /// a `ManuallyDrop` one included (its reset drops the value it replaces; its thread's end
    /// leaves it alone).
    #[test]
    fn a_session_cache_read_with_fresh_starts_over_in_another_session() {
        follow(0);
        KEPT_AT_EXIT.with_fresh(|c| c.borrow_mut().push(3));
        SEEN.with_fresh(|c| c.borrow_mut().push(4));
        assert_eq!(
            KEPT_AT_EXIT.try_with_fresh(|c| c.borrow().clone()).unwrap(),
            [3]
        );
        follow(9);
        assert!(KEPT_AT_EXIT.with_fresh(|c| c.borrow().is_empty()));
        assert!(SEEN.with_fresh(|c| c.borrow().is_empty()));
        follow(0);
    }

    /// spec 003 FR22: a session cache keeps its values while its thread runs one session's work
    /// and starts over, at its initial value, when the thread runs another's.
    #[test]
    fn a_session_cache_starts_over_when_its_thread_changes_session() {
        follow(0);
        see(1);
        LAST.with_fresh(|c| c.set(1));
        follow(0);
        assert_eq!(seen(), [1]);
        follow(5);
        assert_eq!(seen(), Vec::<u64>::new());
        assert_eq!(LAST.with_fresh(|c| c.get()), 7);
        see(2);
        follow(5);
        assert_eq!(seen(), [2]);
        follow(0);
        assert_eq!(seen(), Vec::<u64>::new());
    }

    /// spec 003 FR17: a thread's session caches start over when a region is freed on it, their values
    /// dropped; another thread's values are forgotten, at their next use or at its end.
    #[test]
    fn a_freed_region_starts_session_caches_over() {
        // (the count of regions freed is the process's)
        let test = "session_cache::tests::a_freed_region_starts_session_caches_over";
        if !crate::goes_on_alone(test) {
            return;
        }
        use std::sync::Arc;
        thread_local! {
            static HELD: SessionCache<RefCell<Option<Arc<()>>>> =
                SessionCache::new(|| RefCell::new(None), || HELD.with(SessionCache::clear));
        }
        let hold = |v: &Arc<()>| HELD.with_fresh(|c| *c.borrow_mut() = Some(v.clone()));
        let held = || HELD.with_fresh(|c| c.borrow().is_some());
        let here = Arc::new(());
        let (used, ended) = (Arc::new(()), Arc::new(()));
        crate::sync::scope(|s| {
            hold(&here);
            let (freed, wait) = std::sync::mpsc::channel::<()>();
            let (freed_too, wait_too) = std::sync::mpsc::channel::<()>();
            let (ready, readied) = std::sync::mpsc::channel::<()>();
            let ready_too = ready.clone();
            let (used, ended) = (&used, &ended);
            s.spawn(move || {
                hold(used);
                ready.send(()).unwrap();
                wait.recv().unwrap();
                assert!(!held());
            });
            s.spawn(move || {
                hold(ended);
                ready_too.send(()).unwrap();
                wait_too.recv().unwrap();
            });
            readied.recv().unwrap();
            readied.recv().unwrap();
            assert!(held());
            start_over();
            crate::regions::count_freed();
            freed.send(()).unwrap();
            freed_too.send(()).unwrap();
        });
        assert!(!held());
        assert_eq!(Arc::strong_count(&here), 1, "dropped");
        assert_eq!(Arc::strong_count(&used), 2, "forgotten at its next use");
        assert_eq!(
            Arc::strong_count(&ended),
            2,
            "forgotten at its thread's end"
        );
    }

    /// spec 003 FR17: a free that begins while a thread ends returns once that one has let go of what its caches hold. (Red first: a cache's value
    /// went after the cache had looked, and the free was over in the middle of it.)
    #[test]
    fn a_free_waits_for_a_thread_that_ends() {
        let test = "session_cache::tests::a_free_waits_for_a_thread_that_ends";
        if !crate::goes_on_alone(test) {
            return;
        }
        use std::sync::mpsc::{Receiver, Sender, channel};
        /// Says that it goes, and is gone when a free has begun and had the time to end.
        struct Slow(Sender<()>, Receiver<()>);
        impl Drop for Slow {
            fn drop(&mut self) {
                let before = crate::regions::generation();
                self.0.send(()).unwrap();
                while crate::regions::generation() == before {
                    std::thread::yield_now();
                }
                let over = self.1.recv_timeout(std::time::Duration::from_millis(50));
                assert!(over.is_err(), "the free was over before the value was gone");
            }
        }
        crate::session_cache! {
            static HELD: RefCell<Option<Slow>> = RefCell::new(None);
        }
        let (goes, going) = channel();
        let (over, is_over) = channel();
        let thread = crate::thread::spawn(move || {
            HELD.with_fresh(|c| *c.borrow_mut() = Some(Slow(goes, is_over)));
        });
        going.recv().unwrap();
        crate::regions::count_freed();
        let _ = over.send(());
        thread.join().unwrap();
    }

    /// spec 003 FR17: what a use of a cache puts out for something else goes while every free waits, as the whole cache would. (Red first: it was
    /// dropped as any value.)
    #[test]
    fn what_is_put_out_of_a_cache_goes_while_a_free_waits() {
        struct Held;
        impl Drop for Held {
            fn drop(&mut self) {
                assert!(crate::regions::is_read(), "a free wouldn't wait for this");
            }
        }
        crate::session_cache! {
            static LAST: RefCell<Vec<Held>> = RefCell::new(Vec::new());
        }
        let push = || LAST.with_fresh(|c| c.borrow_mut().push(Held));
        push();
        push();
        LAST.with_fresh(|c| drop(c.borrow_mut().pop()));
        LAST.with_fresh(|c| *c.borrow_mut() = vec![Held]);
        LAST.with(SessionCache::clear);
        push();
        // (and what's left as the thread ends)
        assert!(!crate::regions::is_read());
    }

    /// spec 003 FR17: what a computation leaves on its thread for its later steps stays when a region
    /// is freed, on its thread or another, until its thread runs another session's work.
    #[test]
    fn a_computations_state_stays_when_a_region_is_freed() {
        let test = "session_cache::tests::a_computations_state_stays_when_a_region_is_freed";
        if !crate::goes_on_alone(test) {
            return;
        }
        crate::session_cache! {
            state static STEPS: RefCell<Vec<u64>> = RefCell::new(Vec::new());
        }
        let steps = || STEPS.with_fresh(|c| c.borrow().clone());
        follow(0);
        STEPS.with_fresh(|c| c.borrow_mut().push(1));
        start_over();
        crate::regions::count_freed();
        assert_eq!(steps(), [1]);
        STEPS.with_fresh(|c| c.borrow_mut().push(2));
        assert_eq!(steps(), [1, 2]);
        follow(8);
        assert_eq!(steps(), Vec::<u64>::new());
        follow(0);
    }

    /// spec 003 FR22: a change of session while the cache is borrowed leaves it as it is; its next
    /// use resets it.
    #[test]
    fn a_borrowed_session_cache_resets_at_its_next_use() {
        follow(0);
        see(1);
        SEEN.with(|c| {
            let held = c.fresh().borrow();
            follow(9);
            assert_eq!(*held, [1]);
        });
        assert_eq!(seen(), Vec::<u64>::new());
        follow(0);
    }
}
