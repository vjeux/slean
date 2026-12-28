//! spec 001 FR5: which numbers of the engine's are heartbeats. In Lean a number that has no room in a pointer is an object, and each object
//! that's made is a heartbeat. The engine's numbers are no objects of Lean's. So the arithmetic that stands for Lean's own functions
//! ([`rational`](crate::rational), [`linarith`](crate::linarith), [`linear`](crate::linear)) says here of each number that Lean's compiled
//! code makes in the same place whether it's an object there, and the thread's count of heartbeats (`slean_rt_core::alloc`) has these with
//! its own.
//!
//! So whoever computes with those types counts what Lean counts, and nobody can leave it out: a search whose numbers get longer and longer
//! ends at its limit where it ends in Lean. Each function here gives the number that it was given.

use crate::number::{Integer, Natural};
use std::borrow::Borrow;
use std::cell::Cell;

thread_local! {
    /// The objects that Lean would have made of this thread's numbers since [`start_again`].
    static MADE: Cell<u64> = const { Cell::new(0) };
    /// The cells of its chains, such as a polynomial's terms, since then ([`cells`]).
    static CELLS: Cell<u64> = const { Cell::new(0) };
}

/// How many objects Lean would have made of this thread's numbers and chains since [`start_again`].
pub fn made() -> u64 {
    MADE.get().wrapping_add(CELLS.get())
}

/// Counts from 0 again: what there was is in the count of whoever calls this.
pub fn start_again() {
    MADE.set(0);
    CELLS.set(0);
}

/// Lean makes `n` cells of a chain here, whose links stand in one block in the engine.
#[inline]
pub fn cells(n: usize) {
    CELLS.set(CELLS.get().wrapping_add(n as u64));
}

/// `f`, whose arguments nobody else holds in Lean: its compiled code writes over their cells, so it makes none. (Its numbers count.)
pub fn in_place<T>(f: impl FnOnce() -> T) -> T {
    let before = CELLS.get();
    let made = f();
    CELLS.set(before);
    made
}

#[inline]
fn one_more_if(is_object: bool) {
    if is_object {
        MADE.set(MADE.get().wrapping_add(1));
    }
}

/// `n`, a `Nat` that Lean makes here.
#[inline]
pub fn nat<N: Borrow<Natural>>(n: N) -> N {
    one_more_if(n.borrow().is_object());
    n
}

/// `n`, an `Int` that Lean makes here.
#[inline]
pub fn int<N: Borrow<Integer>>(n: N) -> N {
    one_more_if(n.borrow().is_object());
    n
}

/// `Int.natAbs n`. (`lean_nat_abs` makes `-n` of a number below 0, and then the `Nat` anew.)
#[inline]
pub fn nat_abs(n: &Integer) -> &Natural {
    one_more_if(n.is_below_zero() && Integer::is_object_of(false, n.magnitude()));
    nat(n.magnitude())
}

/// `Int.ofNat n`. (`lean_nat_to_int`: a `Nat` that's an object is that `Int`, too; one that's none may be too long for an `Int` that's none.)
#[inline]
pub fn as_int(n: &Natural) -> &Natural {
    one_more_if(!n.is_object() && Integer::is_object_of(false, n));
    n
}
