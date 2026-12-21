//! spec 044 FR3: a thread-local changed for the extent of a call, put back when the call returns
//! or unwinds. A worker thread runs one session's work, then another's: a flag, count or log that
//! an unwinding call (a panic, in an unwinding build: tests, gates) left as the call set it made
//! every later call on the thread, another session's included, run as if inside that call. Each
//! guard here puts its thread-local back in its `Drop`, which runs on both paths.

use std::cell::{Cell, RefCell};
use std::thread::LocalKey;

/// The thread-local `Cell` `key` set to a value until the guard drops ([`set`]), then back to what
/// it held.
#[must_use = "the cell is put back when the guard drops"]
pub struct Set<T: Copy + 'static> {
    key: &'static LocalKey<Cell<T>>,
    prev: T,
}

/// `key` set to `value` until the returned guard drops.
pub fn set<T: Copy + 'static>(key: &'static LocalKey<Cell<T>>, value: T) -> Set<T> {
    let prev = key.with(|c| c.replace(value));
    Set { key, prev }
}

impl<T: Copy + 'static> Drop for Set<T> {
    fn drop(&mut self) {
        self.key.with(|c| c.set(self.prev));
    }
}

/// The thread-local count `key` raised by one until the guard drops ([`raise`]).
#[must_use = "the count is lowered when the guard drops"]
pub struct Raised {
    key: &'static LocalKey<Cell<u32>>,
}

/// `key` raised by one until the returned guard drops.
pub fn raise(key: &'static LocalKey<Cell<u32>>) -> Raised {
    key.with(|c| c.set(c.get() + 1));
    Raised { key }
}

impl Drop for Raised {
    fn drop(&mut self) {
        self.key.with(|c| c.set(c.get() - 1));
    }
}

/// The thread-local `RefCell` `key` holding a value until [`Replaced::finish`] or the guard drops
/// ([`replace`]), then what it held before.
#[must_use = "the cell is put back when the guard is finished or drops"]
pub struct Replaced<T: 'static> {
    key: &'static LocalKey<RefCell<T>>,
    prev: Option<T>,
}

/// `key` holding `value` until the returned guard is finished or drops.
pub fn replace<T: 'static>(key: &'static LocalKey<RefCell<T>>, value: T) -> Replaced<T> {
    let prev = key.with(|c| c.replace(value));
    Replaced {
        key,
        prev: Some(prev),
    }
}

impl<T: 'static> Replaced<T> {
    /// What the cell holds now, the value it held before put back.
    pub fn finish(mut self) -> T {
        let prev = self.prev.take().expect("a guard is finished once");
        self.key.with(|c| c.replace(prev))
    }
}

impl<T: 'static> Drop for Replaced<T> {
    fn drop(&mut self) {
        if let Some(prev) = self.prev.take() {
            self.key.with(|c| *c.borrow_mut() = prev);
        }
    }
}

/// An entry pushed on the thread-local stack `key` until [`Pushed::pop`] or the guard drops
/// ([`push`]).
#[must_use = "the entry is popped when the guard is popped or drops"]
pub struct Pushed<T: 'static> {
    key: &'static LocalKey<RefCell<Vec<T>>>,
    live: bool,
}

/// `entry` pushed on `key` until the returned guard is popped or drops.
pub fn push<T: 'static>(key: &'static LocalKey<RefCell<Vec<T>>>, entry: T) -> Pushed<T> {
    key.with(|s| s.borrow_mut().push(entry));
    Pushed { key, live: true }
}

impl<T: 'static> Pushed<T> {
    /// The entry, as the stack's top holds it now, popped.
    pub fn pop(mut self) -> Option<T> {
        self.live = false;
        self.key.with(|s| s.borrow_mut().pop())
    }
}

impl<T: 'static> Drop for Pushed<T> {
    fn drop(&mut self) {
        if self.live {
            self.key.with(|s| s.borrow_mut().pop());
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cell::{Cell, RefCell};

    thread_local! {
        static FLAG: Cell<bool> = const { Cell::new(false) };
        static COUNT: Cell<u32> = const { Cell::new(0) };
        static LOG: RefCell<Option<Vec<u32>>> = const { RefCell::new(None) };
        static STACK: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
    }

    /// spec 044 FR3: each guard puts its thread-local back when the call returns, nested calls
    /// included, and when the call unwinds: the thread's next call (another session's work) finds
    /// it as it was before (positive control: the same changes made by hand, without a guard, stay
    /// set after the unwind).
    #[test]
    fn a_thread_local_changed_for_a_call_is_put_back_when_the_call_unwinds() {
        // returns, nested
        {
            let _a = super::set(&FLAG, true);
            let _c = super::raise(&COUNT);
            {
                let _d = super::raise(&COUNT);
                assert_eq!(COUNT.with(Cell::get), 2);
            }
            let outer = super::replace(&LOG, Some(vec![1]));
            let inner = super::replace(&LOG, Some(vec![2]));
            LOG.with(|l| l.borrow_mut().as_mut().unwrap().push(3));
            assert_eq!(inner.finish(), Some(vec![2, 3]));
            assert_eq!(outer.finish(), Some(vec![1]));
            let f = super::push(&STACK, 7);
            assert_eq!(f.pop(), Some(7));
            assert!(FLAG.with(Cell::get));
        }
        assert!(!FLAG.with(Cell::get));
        assert_eq!(COUNT.with(Cell::get), 0);
        assert_eq!(LOG.with(|l| l.borrow().clone()), None);
        assert!(STACK.with(|s| s.borrow().is_empty()));
        // unwinds
        let r = std::panic::catch_unwind(|| {
            let _a = super::set(&FLAG, true);
            let _c = super::raise(&COUNT);
            let _l = super::replace(&LOG, Some(vec![9]));
            let _s = super::push(&STACK, 9);
            panic!("a closure unwinds");
        });
        assert!(r.is_err());
        assert!(!FLAG.with(Cell::get), "the flag is put back");
        assert_eq!(COUNT.with(Cell::get), 0, "the count is lowered");
        assert_eq!(
            LOG.with(|l| l.borrow().clone()),
            None,
            "the log is put back"
        );
        assert!(STACK.with(|s| s.borrow().is_empty()), "the entry is popped");
        // positive control: by hand, the unwind leaves them set
        let r = std::panic::catch_unwind(|| {
            FLAG.with(|c| c.set(true));
            COUNT.with(|c| c.set(c.get() + 1));
            panic!("a closure unwinds");
        });
        assert!(r.is_err());
        assert!(FLAG.with(Cell::get) && COUNT.with(Cell::get) == 1);
        FLAG.with(|c| c.set(false));
        COUNT.with(|c| c.set(0));
    }
}
