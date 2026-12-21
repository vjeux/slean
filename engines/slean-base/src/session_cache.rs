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
//! Declared with [`session_cache!`](crate::session_cache) in place of `thread_local!`, and read
//! through [`SessionCache::fresh`]. `cargo xtask global-state --thread-locals` checks that no
//! `thread_local!` keeps a session's values.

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
    // A copy of the list: a value one reset drops may use another cache, which then registers.
    let clearers = CACHE_CLEARERS.with(|c| c.borrow().clone());
    for clear in clearers {
        clear();
    }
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
    /// Whether this thread's reset list holds `clear`.
    registered: Cell<bool>,
    init: fn() -> S,
    clear: fn(),
}

/// The cells a [`SessionCache`] keeps its value in: `RefCell` and `Cell`.
pub trait CacheCell: 'static {
    /// Puts `fresh`'s value in place of the cell's, dropping the old one outside any borrow;
    /// `false` when the cell is borrowed (it is then left as it is).
    fn reset(&self, fresh: Self) -> bool;
}

impl<T: 'static> CacheCell for RefCell<T> {
    fn reset(&self, fresh: Self) -> bool {
        let Ok(mut v) = self.try_borrow_mut() else {
            return false;
        };
        let old = std::mem::replace(&mut *v, fresh.into_inner());
        drop(v);
        drop(old);
        true
    }
}

impl<T: 'static> CacheCell for Cell<T> {
    fn reset(&self, fresh: Self) -> bool {
        drop(self.replace(fresh.into_inner()));
        true
    }
}

/// A `RefCell` its thread's end leaves alone (the Lean runtime may be finalized by then): a reset
/// still drops the value it replaces.
impl<T: 'static> CacheCell for std::mem::ManuallyDrop<RefCell<T>> {
    fn reset(&self, fresh: Self) -> bool {
        (**self).reset(std::mem::ManuallyDrop::into_inner(fresh))
    }
}

/// spec 003 FR22: a session cache read as a `thread_local!` is: `NAME.with_fresh(|cell| …)` is
/// `NAME.with(|c| f(c.fresh()))`, the cell's value the bound session's.
pub trait Fresh<S: CacheCell> {
    /// `f` with the cell, its value the bound session's ([`SessionCache::fresh`]).
    fn with_fresh<R>(&'static self, f: impl FnOnce(&S) -> R) -> R;
    /// [`Fresh::with_fresh`], `Err` while the thread's thread-locals are being destroyed.
    fn try_with_fresh<R>(
        &'static self,
        f: impl FnOnce(&S) -> R,
    ) -> Result<R, std::thread::AccessError>;
}

impl<S: CacheCell> Fresh<S> for std::thread::LocalKey<SessionCache<S>> {
    fn with_fresh<R>(&'static self, f: impl FnOnce(&S) -> R) -> R {
        self.with(|c| f(c.fresh()))
    }

    fn try_with_fresh<R>(
        &'static self,
        f: impl FnOnce(&S) -> R,
    ) -> Result<R, std::thread::AccessError> {
        self.try_with(|c| f(c.fresh()))
    }
}

impl<S: CacheCell> SessionCache<S> {
    /// A cache starting from `init()`, which `clear` resets on this thread
    /// ([`session_cache!`](crate::session_cache) makes both).
    pub fn new(init: fn() -> S, clear: fn()) -> SessionCache<S> {
        SessionCache {
            cell: init(),
            epoch: Cell::new(epoch()),
            registered: Cell::new(false),
            init,
            clear,
        }
    }

    /// The cell, its value the bound session's: reset first when the thread ran another session's
    /// work since the value was made.
    pub fn fresh(&self) -> &S {
        if !self.registered.replace(true) {
            CACHE_CLEARERS.with(|c| c.borrow_mut().push(self.clear));
        }
        let now = epoch();
        if self.epoch.get() != now && self.cell.reset((self.init)()) {
            self.epoch.set(now);
        }
        &self.cell
    }

    /// Resets the value now ([`follow`]), unless it is borrowed: [`SessionCache::fresh`] then
    /// resets it.
    pub fn clear(&self) {
        if self.cell.reset((self.init)()) {
            self.epoch.set(epoch());
        }
    }
}

/// spec 003 FR22: declares thread-local [`SessionCache`]s as `thread_local!` declares its statics,
/// `session_cache! { static NAME: RefCell<T> = RefCell::new(init); }` (or a `Cell`), read as
/// `NAME.with(|c| { let c = c.fresh(); … })`.
#[macro_export]
macro_rules! session_cache {
    () => {};
    ($(#[$attr:meta])* $vis:vis static $name:ident : $ty:ty = $init:expr; $($rest:tt)*) => {
        ::std::thread_local! {
            $(#[$attr])* $vis static $name: $crate::session_cache::SessionCache<$ty> = {
                fn init() -> $ty {
                    $init
                }
                fn clear() {
                    let _ = $name.try_with(|c| c.clear());
                }
                $crate::session_cache::SessionCache::new(init, clear)
            };
        }
        $crate::session_cache! { $($rest)* }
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
        SEEN.with(|c| c.fresh().borrow().clone())
    }

    fn see(n: u64) {
        SEEN.with(|c| c.fresh().borrow_mut().push(n));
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
        use super::Fresh as _;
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
        LAST.with(|c| c.fresh().set(1));
        follow(0);
        assert_eq!(seen(), [1]);
        follow(5);
        assert_eq!(seen(), Vec::<u64>::new());
        assert_eq!(LAST.with(|c| c.fresh().get()), 7);
        see(2);
        follow(5);
        assert_eq!(seen(), [2]);
        follow(0);
        assert_eq!(seen(), Vec::<u64>::new());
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
