//! spec 044 FR3: a thread-local changed for the extent of a call, put back when the call returns
//! or unwinds. A worker thread runs one session's work, then another's: a flag, count or log that
//! an unwinding call (a panic, in an unwinding build: tests, gates) left as the call set it made
//! every later call on the thread, another session's included, run as if inside that call. Each
//! guard here puts its thread-local back in its `Drop`, which runs on both paths.

//!
//! A release does not unwind. There an evaluation that Lean catches errors of runs on a stack of its own (spec
//! 015 FR90), and an error that meets compiled code on its way out leaves that stack for good: no guard on
//! it drops. What calls change for their extent is put back all the same: a thread-local is noted
//! before each evaluation ([`noted!`]), and what is no thread-local of one of the two kinds says itself
//! what is to be done ([`if_left`]).

use std::cell::{Cell, RefCell};
use std::rc::Rc;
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
    /// Until it is put back.
    prev: Rc<RefCell<Option<T>>>,
    _if_left: IfLeft,
}

/// `key` holding `value` until the returned guard is finished or drops.
pub fn replace<T: 'static>(key: &'static LocalKey<RefCell<T>>, value: T) -> Replaced<T> {
    let prev = Rc::new(RefCell::new(Some(key.with(|c| c.replace(value)))));
    let kept = prev.clone();
    let put_back = move || {
        if let Some(prev) = kept.take() {
            key.with(|c| c.replace(prev));
        }
    };
    Replaced {
        key,
        prev,
        _if_left: if_left(put_back),
    }
}

impl<T: 'static> Replaced<T> {
    /// What the cell holds now, the value it held before put back.
    pub fn finish(self) -> T {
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
    key.with(|s| crate::mem::with_room(&mut *s.borrow_mut()).push(entry));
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

/// Puts back what was noted before an evaluation, once the evaluation has been left for good. Checking
/// whether it can be done changes nothing: an evaluation that can't be left goes on -- in a build that
/// unwinds, as a panic through frames that expect their own state -- so nothing may be put back before
/// everything that can refuse has agreed.
pub struct PutBack(Box<dyn FnOnce() -> Option<Box<dyn FnOnce()>>>);

impl PutBack {
    /// One that can always be done.
    pub fn always(put_back: impl FnOnce() + 'static) -> PutBack {
        PutBack(Box::new(move || Some(Box::new(put_back))))
    }

    /// One that `check` refuses, by returning none, without changing anything; what it returns puts the
    /// state back.
    pub fn checked(check: impl FnOnce() -> Option<Box<dyn FnOnce()>> + 'static) -> PutBack {
        PutBack(Box::new(check))
    }

    /// A refusal where `ok` doesn't hold when it's checked, changing nothing where it does.
    pub fn only_if(ok: impl FnOnce() -> bool + 'static) -> PutBack {
        PutBack::checked(move || ok().then(|| Box::new(|| {}) as Box<dyn FnOnce()>))
    }

    /// All of `all`: every one is checked before any of them puts anything back.
    pub fn all(all: impl IntoIterator<Item = PutBack>) -> PutBack {
        let all: Vec<PutBack> = all.into_iter().collect();
        PutBack(Box::new(move || {
            let mut applies = Vec::with_capacity(all.len());
            for p in all {
                applies.push(p.0()?);
            }
            Some(Box::new(move || applies.into_iter().for_each(|f| f())))
        }))
    }

    /// `then` after this one, where this one can be done.
    pub fn then(self, then: impl FnOnce() + 'static) -> PutBack {
        PutBack::all([self, PutBack::always(then)])
    }

    /// Puts it back, where it can be: `false`, with nothing changed, where it can't.
    pub fn put_back(self) -> bool {
        match self.0() {
            Some(apply) => {
                apply();
                true
            }
            None => false,
        }
    }
}

/// What each crate notes before an evaluation ([`noted!`]).
static NOTERS: [crate::sync::OnceLock<fn() -> PutBack>; MAX_NOTERS] =
    [const { crate::sync::OnceLock::new() }; MAX_NOTERS];

const MAX_NOTERS: usize = 16;

/// Has `note` called before every evaluation from now on. Called while a process starts, by one thread.
pub fn note_with(note: fn() -> PutBack) {
    for slot in &NOTERS {
        match slot.get() {
            Some(&n) if std::ptr::fn_addr_eq(n, note) => return,
            Some(_) => {}
            None => {
                let _ = slot.set(note);
                return;
            }
        }
    }
    panic!("more than {MAX_NOTERS} crates note their thread-locals");
}

/// The state of the calling thread that calls change for their extent, as an evaluation finds it.
pub struct Noted {
    put_back: Vec<PutBack>,
    if_left: usize,
}

/// Notes it.
pub fn note() -> Noted {
    let mut put_back: Vec<PutBack> = vec![
        crate::panic::note(),
        crate::fsgate::note(),
        crate::goes::note(),
        crate::mem::note(),
    ];
    put_back.push(crate::printed::note_actions());
    put_back.extend(NOTERS.iter().map_while(|n| n.get()).map(|n| n()));
    Noted {
        put_back,
        if_left: IF_LEFT.with(|l| l.borrow().len()),
    }
}

impl Noted {
    /// Puts it back, with `also` (the runtime's own): the evaluation is about to be left for good.
    /// `false`, with nothing changed, where that can't be done.
    pub fn put_back(self, also: PutBack) -> bool {
        let mut all = self.put_back;
        all.push(also);
        let Some(apply) = PutBack::all(all).0() else {
            return false;
        };
        // (innermost first, as returning would)
        while let Some((_, undo)) = IF_LEFT.with(|l| {
            let mut l = l.borrow_mut();
            (l.len() > self.if_left).then(|| l.pop()).flatten()
        }) {
            undo();
        }
        apply();
        true
    }
}

type Undo = (u64, Box<dyn FnOnce()>);

thread_local! {
    /// What is to be done if the running calls are left for good, innermost last ([`if_left`]), each with
    /// its guard's number.
    static IF_LEFT: RefCell<Vec<Undo>> = const { RefCell::new(Vec::new()) };
}

/// See [`if_left`]: its number on this thread.
#[must_use = "what is to be done is forgotten when the guard drops"]
pub struct IfLeft(u64, std::marker::PhantomData<*const ()>);

/// `undo` runs if the running evaluation is left for good before the returned guard drops: for what a call
/// changes for its extent and other threads see, or where a guard holds the value to put back.
pub fn if_left(undo: impl FnOnce() + 'static) -> IfLeft {
    let n = IF_LEFT.with(|l| {
        let mut l = l.borrow_mut();
        let n = l.last().map_or(0, |(n, _)| n + 1);
        crate::mem::with_room(&mut *l).push((n, Box::new(undo)));
        n
    });
    IfLeft(n, std::marker::PhantomData)
}

impl Drop for IfLeft {
    fn drop(&mut self) {
        // (the last one, but for a guard that outlives one made after it)
        let gone = IF_LEFT.with(|l| {
            let mut l = l.borrow_mut();
            let at = l.iter().rposition(|(n, _)| *n == self.0)?;
            Some(l.remove(at))
        });
        drop(gone);
    }
}

/// [`noted!`]'s for a thread-local number, flag or pointer.
pub fn cell<T: Copy + 'static>(key: &'static LocalKey<Cell<T>>) -> PutBack {
    let value = key.get();
    PutBack::always(move || key.set(value))
}

/// [`noted!`]'s for a thread-local stack of the calls in progress: what was pushed since goes.
pub fn stack<T: 'static>(key: &'static LocalKey<RefCell<Vec<T>>>) -> PutBack {
    let len = key.with(|s| s.borrow().len());
    PutBack::checked(move || {
        key.with(|s| s.try_borrow_mut().ok().map(|_| ()))?;
        Some(Box::new(move || {
            let gone = key.with(|s| {
                let mut s = s.borrow_mut();
                let from = len.min(s.len());
                s.split_off(from)
            });
            // (dropped once the stack is free again: an entry's drop can come back to it)
            drop(gone);
        }))
    })
}

/// [`noted!`]'s for a thread-local that holds a value while a call runs, which none runs inside of: made
/// empty again if it was empty.
pub fn none<T: 'static>(key: &'static LocalKey<RefCell<Option<T>>>) -> PutBack {
    let empty = key.with(|c| c.borrow().is_none());
    PutBack::checked(move || {
        key.with(|c| c.try_borrow_mut().ok().map(|_| ()))?;
        Some(Box::new(move || {
            let gone = key.with(|c| if empty { c.borrow_mut().take() } else { None });
            drop(gone);
        }))
    })
}

/// [`none`], of a cell: made empty again if it was empty.
pub fn empty<T: 'static>(key: &'static LocalKey<Cell<Option<T>>>) -> PutBack {
    let value = key.take();
    let empty = value.is_none();
    // (straight back: noting changes nothing, and a cell can't be looked at otherwise)
    key.set(value);
    PutBack::always(move || {
        if empty {
            drop(key.take());
        }
    })
}

/// [`noted!`]'s for a thread-local value that is cheap to copy.
pub fn copied<T: Clone + 'static>(key: &'static LocalKey<RefCell<T>>) -> PutBack {
    let value = key.with(|c| c.borrow().clone());
    PutBack::checked(move || {
        key.with(|c| c.try_borrow_mut().ok().map(|_| ()))?;
        Some(Box::new(move || {
            let gone = key.with(|c| std::mem::replace(&mut *c.borrow_mut(), value));
            drop(gone);
        }))
    })
}

/// `fn $name() -> PutBack`, which notes the thread-locals listed, each as a [`cell`], a [`stack`],
/// [`none`] or [`copied`]: `noted! { pub fn note { depth: cell(DEPTH), frames: stack(FRAMES) } }`.
#[macro_export]
macro_rules! noted {
    ($(#[$doc:meta])* $vis:vis fn $name:ident { $($what:ident: $kind:ident($key:path)),+ $(,)? }) => {
        $(#[$doc])*
        $vis fn $name() -> $crate::scoped::PutBack {
            $(let $what = $crate::scoped::$kind(&$key);)+
            $crate::scoped::PutBack::all([$($what),+])
        }
    };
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
