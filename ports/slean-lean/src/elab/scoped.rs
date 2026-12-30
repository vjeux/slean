//! Synchronous Rust continuations as Lean closures that capture no Lean value (spec 003 FR13).
//!
//! A Lean closure built over a Rust closure can cross threads (a task, a snapshot, `Shared`), and
//! `lean_mark_mt` cannot see the Lean values the Rust closure holds. Most of the closures the
//! ported elaborators build are only run by the callee they are passed to, on this thread and
//! before it returns: a `find?`/`replace` predicate, a `transform` step, a telescope's or
//! `withDeclName`'s continuation. [`scoped_fn`] and [`scoped_monadic_fn`] keep the Rust closure in a
//! thread-local slot for the life of the returned [`ScopeGuard`]; the Lean closure itself captures
//! only the slot's index, generation and thread. Running it on another thread or after its guard
//! dropped panics instead of touching freed state (aborting the process: a closure Lean calls cannot
//! unwind through the C ABI). A closure that must outlive its scope (one a
//! callee stores) captures its Lean values with `Closure::from_fn_with` instead.

use lean_obj::Obj;
use lean_obj::closure::{Closure, MonadFamily};
use std::any::Any;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

struct Slot {
    generation: u64,
    f: Option<Rc<dyn Any>>,
}

thread_local! {
    static SLOTS: RefCell<Vec<Slot>> = const { RefCell::new(Vec::new()) };
    static THREAD_TAG: Cell<u64> = const { Cell::new(0) };
}

slean_base::noted! {
    /// Noted before an evaluation (`slean_base::scoped`).
    pub(crate) fn note { slots: stack(SLOTS) }
}

static NEXT_TAG: AtomicU64 = AtomicU64::new(1);
static NEXT_GENERATION: AtomicU64 = AtomicU64::new(1);

/// This thread's tag (allocated on first use).
fn thread_tag() -> u64 {
    THREAD_TAG.with(|t| {
        if t.get() == 0 {
            t.set(NEXT_TAG.fetch_add(1, Ordering::Relaxed));
        }
        t.get()
    })
}

/// The scope of a closure from [`scoped_fn`]/[`scoped_monadic_fn`]: dropping it removes the Rust
/// closure from its slot.
#[must_use = "the closure may only run while its guard is alive"]
pub struct ScopeGuard {
    idx: usize,
    generation: u64,
}

impl Drop for ScopeGuard {
    fn drop(&mut self) {
        SLOTS.with(|s| {
            let mut s = s.borrow_mut();
            if let Some(slot) = s.get_mut(self.idx) {
                if slot.generation == self.generation {
                    slot.f = None;
                }
            }
            while matches!(s.last(), Some(Slot { f: None, .. })) {
                s.pop();
            }
        });
    }
}

/// Stores `f` in a fresh slot: its index and generation.
fn register(f: Rc<dyn Any>) -> (usize, u64) {
    let generation = NEXT_GENERATION.fetch_add(1, Ordering::Relaxed);
    SLOTS.with(|s| {
        let mut s = s.borrow_mut();
        slean_base::mem::with_room(&mut *s).push(Slot {
            generation,
            f: Some(f),
        });
        (s.len() - 1, generation)
    })
}

/// The Rust closure of slot `idx` (of `generation`, on thread `tag`), as `T`; no borrow of the
/// slots is held while it runs, so it may build and run scoped closures of its own.
fn lookup<T: 'static>(idx: usize, generation: u64, tag: u64) -> Rc<dyn Any> {
    assert_eq!(
        thread_tag(),
        tag,
        "a scoped Lean closure ran on another thread (spec 003 FR13)"
    );
    let f = SLOTS.with(|s| {
        s.borrow()
            .get(idx)
            .filter(|slot| slot.generation == generation)
            .and_then(|slot| slot.f.clone())
    });
    let f = f.expect("a scoped Lean closure ran after its scope (spec 003 FR13)");
    debug_assert!(f.is::<T>());
    f
}

type PureFn = Box<dyn Fn(Vec<Obj>) -> Obj>;

/// A Lean closure of `arity` arguments running `f`, valid while the guard lives.
pub fn scoped_fn(arity: usize, f: impl Fn(Vec<Obj>) -> Obj + 'static) -> (Closure, ScopeGuard) {
    let boxed: PureFn = Box::new(f);
    let (idx, generation) = register(Rc::new(boxed));
    let tag = thread_tag();
    let c = Closure::from_fn_with(Vec::new(), arity, move |_caps, args| {
        let f = lookup::<PureFn>(idx, generation, tag);
        let f = f.downcast_ref::<PureFn>().expect("a pure scoped closure");
        f(args)
    });
    (c, ScopeGuard { idx, generation })
}

/// The Rust closure type of a monadic scoped closure of the monad family `M`.
type MonadicFn<M> =
    Box<dyn for<'a> Fn(&mut <M as MonadFamily>::Handle<'a>, Vec<Obj>) -> Result<Obj, Obj>>;

/// A Lean closure of `arity` arguments in the monad family `M` (its context arguments after them,
/// as compiled code passes them) running `f`, valid while the guard lives.
pub fn scoped_monadic_fn<M: MonadFamily + 'static>(
    arity: usize,
    f: impl for<'a> Fn(&mut M::Handle<'a>, Vec<Obj>) -> Result<Obj, Obj> + 'static,
) -> (Closure, ScopeGuard) {
    let boxed: MonadicFn<M> = Box::new(f);
    let (idx, generation) = register(Rc::new(boxed));
    let tag = thread_tag();
    let c = Closure::from_monadic_fn_with::<M>(Vec::new(), arity, move |m, _caps, args| {
        let f = lookup::<MonadicFn<M>>(idx, generation, tag);
        let f = f
            .downcast_ref::<MonadicFn<M>>()
            .expect("a monadic scoped closure");
        f(m, args)
    });
    (c, ScopeGuard { idx, generation })
}

/// [`scoped_monadic_fn`] for a continuation run at most once (`FnOnce`).
pub fn scoped_monadic_fn_once<M: MonadFamily + 'static>(
    arity: usize,
    f: impl for<'a> FnOnce(&mut M::Handle<'a>, Vec<Obj>) -> Result<Obj, Obj> + 'static,
) -> (Closure, ScopeGuard) {
    let cell = RefCell::new(Some(f));
    scoped_monadic_fn::<M>(arity, move |m, args| {
        let f = cell
            .borrow_mut()
            .take()
            .expect("a run-once scoped closure ran twice");
        f(m, args)
    })
}
