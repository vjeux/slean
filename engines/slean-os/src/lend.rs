//! What a thread lends to others from its own stack (spec 010 FR116): a function that borrows, which threads that live longer may call for as long as its
//! owner waits. `slean_base::desks` hands out all work by this one, and has no `unsafe` of its own.
//!
//! std's `thread::scope` does the same for threads that it starts itself. Those of a pool are there before and after, and have what they were given as
//! `'static`. So here a loan has a gate: whoever wants to call the function goes in by it ([`Loan::enter`]) and is counted until he has left. At the
//! end of [`lend`], by a return or a panic, the owner closes it and waits until nobody is inside. Whoever comes later finds it closed.
//!
//! **Why nobody calls the function once its owner has gone on.** The gate is one atomic number: how many are inside, and [`CLOSED`]. All who go in, leave and
//! close it change that number, so all of that has one order. An entry that comes after the closing finds [`CLOSED`] in what it changes, and
//! calls nothing. One that comes before it is counted there, until it has left. So once the owner has closed the gate and then finds nobody inside,
//! nobody is, or ever will be. Leaving is `Release` and the owner's look is `Acquire`: what was done inside comes before what the owner does next.
//!
//! **Two ways past that end.** A thread that's stopped for good never comes there, and gives the memory of its stack back (spec 044 FR10); and an error can leave
//! an evaluation, whose stack goes back with its session (spec 015 FR90). Both ask [`lent_above`] first: what a thread has lent stays, and it isn't left. So [`lend`] notes where
//! its frame is, as `slean_base::sync::scope` does.
//!
//! What this can't do is let go of a loan too early: a guard that's forgotten (`mem::forget`), or a thread that stops for good inside, leaves the owner
//! waiting for ever.

use std::cell::Cell;
use std::marker::PhantomData;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread::Thread;

/// A function that's lent out ([`lend`]).
pub struct Loan<A: ?Sized + 'static> {
    /// (private, and given to nobody: [`In::call`] calls it)
    f: &'static (dyn Fn(&A) + Sync),
    /// How many are inside, and [`CLOSED`].
    gate: AtomicUsize,
    owner: Thread,
}

/// [`Loan::gate`]: nobody gets in any more.
const CLOSED: usize = 1 << (usize::BITS - 1);

/// Somebody inside: the function may be called until this is dropped.
pub struct In<'a, A: ?Sized + 'static>(&'a Loan<A>);

thread_local! {
    /// Where on this thread's stack the innermost function is that lends from the frames above it, 0 in none.
    static LENDS_AT: Cell<usize> = const { Cell::new(0) };
}

/// The calling thread lends to others from its stack above an address, until this is dropped.
pub struct Lends {
    /// What was noted before.
    outer: usize,
    /// (it's dropped on the thread that it speaks of)
    _here: PhantomData<*const ()>,
}

impl Lends {
    /// From the address `at` up. (The function that says so is never inlined: a function's frame is below its caller's, and the values of one frame
    /// lie in any order.)
    pub fn above(at: usize) -> Lends {
        Lends {
            outer: LENDS_AT.replace(at),
            _here: PhantomData,
        }
    }
}

impl Drop for Lends {
    fn drop(&mut self) {
        LENDS_AT.set(self.outer);
    }
}

/// The address on the calling thread's stack above which other threads may read ([`lend`], `slean_base::sync::scope`); `None` when it lends nothing. For a
/// signal handler too.
pub fn lent_above() -> Option<usize> {
    LENDS_AT.try_with(Cell::get).ok().filter(|&at| at != 0)
}

/// `with(loan)`, while whoever has a clone of that loan may call `f`. Once this returns nobody does any more: it waits for those who are at it.
#[inline(never)]
pub fn lend<A: ?Sized + 'static, R>(
    f: &(dyn Fn(&A) + Sync),
    with: impl FnOnce(&Arc<Loan<A>>) -> R,
) -> R {
    // SAFETY: only the lifetime changes. The reference is private to the loan, and used by `In::call` alone: inside the gate. `_back` is dropped before
    // `f`'s borrow ends, however `with` ends, and that waits until the gate is closed and nobody is inside, now or later (above). `f` is `Sync`, so any
    // number of threads may call it.
    let f =
        unsafe { core::mem::transmute::<&(dyn Fn(&A) + Sync), &'static (dyn Fn(&A) + Sync)>(f) };
    let loan = Arc::new(Loan {
        f,
        gate: AtomicUsize::new(0),
        owner: std::thread::current(),
    });
    // (dropped last: it's lent for as long as `_back` waits)
    let _lends = Lends::above(crate::stack_pointer());
    let _back = Back(&loan);
    with(&loan)
}

/// The loan is over when this is dropped.
struct Back<'a, A: ?Sized + 'static>(&'a Loan<A>);

impl<A: ?Sized> Drop for Back<'_, A> {
    fn drop(&mut self) {
        // order: `AcqRel`, as each change of the gate: what was done inside by those who have left is done
        let mut inside = self.0.gate.fetch_or(CLOSED, Ordering::AcqRel);
        while inside & !CLOSED != 0 {
            // (the last one to leave says so; an unpark meant for something else makes this look once more)
            std::thread::park();
            inside = self.0.gate.load(Ordering::Acquire);
        }
    }
}

impl<A: ?Sized> Loan<A> {
    /// The calling thread goes in; `None` once the owner has closed the gate.
    pub fn enter(&self) -> Option<In<'_, A>> {
        let before = self.gate.fetch_add(1, Ordering::AcqRel);
        let inside = In(self);
        // (dropped, it leaves again)
        (before & CLOSED == 0).then_some(inside)
    }
}

impl<A: ?Sized> In<'_, A> {
    /// Calls the function that's lent.
    pub fn call(&self, a: &A) {
        (self.0.f)(a);
    }
}

impl<A: ?Sized> Drop for In<'_, A> {
    fn drop(&mut self) {
        // (the owner may be gone right after this, with the function. Not the loan: whoever has `self.0` has an `Arc` of it)
        if self.0.gate.fetch_sub(1, Ordering::AcqRel) == CLOSED + 1 {
            self.0.owner.unpark();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;
    use std::sync::atomic::AtomicBool;

    /// spec 010 FR116: threads that live longer than the loan call its function while it's there, all that they did is done when `lend` returns, and
    /// nobody gets in after that.
    #[test]
    fn what_is_lent_is_used_by_nobody_once_its_owner_goes_on() {
        let there: Mutex<Vec<Arc<Loan<usize>>>> = Mutex::default();
        let there = &*Box::leak(Box::new(there));
        let ends = &*Box::leak(Box::new(AtomicBool::new(false)));
        let called = &*Box::leak(Box::new(AtomicUsize::new(0)));
        let others: Vec<_> = (0..8)
            .map(|k| {
                std::thread::spawn(move || {
                    while !ends.load(Ordering::Relaxed) {
                        let all = there.lock().unwrap().clone();
                        for loan in &all {
                            if let Some(inside) = loan.enter() {
                                inside.call(&k);
                                inside.call(&(k + 100));
                                called.fetch_add(2, Ordering::Relaxed);
                            }
                        }
                    }
                })
            })
            .collect();
        let mut in_all = 0;
        for round in 0..20_000_usize {
            // (on this stack, and another value each time)
            let sum = AtomicUsize::new(0);
            let mine = [round; 16];
            let f = |k: &usize| {
                assert!(mine.iter().all(|&m| m == round));
                sum.fetch_add(1 + k % 100, Ordering::Relaxed);
            };
            let gone = lend(&f, |loan| {
                let mut all = there.lock().unwrap();
                // (old ones stay there for a while: nobody gets in)
                all.push(loan.clone());
                if all.len() > 4 {
                    all.remove(0);
                }
                drop(all);
                if round % 3 == 0 {
                    std::thread::yield_now();
                }
                // (now and then until somebody has called it: a busy machine may run none of the others for as long as all rounds take)
                while round % 1_000 == 0 && sum.load(Ordering::Relaxed) == 0 {
                    std::thread::yield_now();
                }
                loan.clone()
            });
            assert!(gone.enter().is_none());
            in_all += sum.load(Ordering::Relaxed);
        }
        ends.store(true, Ordering::Relaxed);
        others.into_iter().for_each(|t| t.join().unwrap());
        assert!(in_all > 0 && called.load(Ordering::Relaxed) > 0);
    }

    /// spec 010 FR116: a panic of the owner's ends the loan as a return does.
    #[test]
    fn a_panic_ends_a_loan() {
        let kept = Mutex::new(None);
        let f = |_: &()| {};
        let lends = || {
            lend(&f, |loan| {
                *kept.lock().unwrap() = Some(loan.clone());
                assert!(loan.enter().is_some());
                panic!("the owner's");
            })
        };
        let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(lends));
        assert!(ended.is_err());
        let loan = kept
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
            .unwrap();
        assert!(loan.enter().is_none());
    }
}
