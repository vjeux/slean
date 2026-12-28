//! What the ring solver's steps count as heartbeats (spec 001 FR5): what Lean v4.37.0's compiled functions allocate for each, as counted
//! beside official Lean on thousands of random polynomials for each step ([`crate::beats::charged`] takes a quarter off). `c`: whether the
//! ring has a characteristic that isn't 0. The cells and the long numbers of the polynomials themselves aren't in here: they're counted where
//! they're made (`slean_base::ring`).

use slean_base::ring::{Rewritten, Spol};

/// What every call of `SafePoly`'s functions takes, a `some` around its answer included.
fn frame(c: bool) -> usize {
    if c { 6 } else { 4 }
}

/// `mkEqCnstr`
pub const EQ_CNSTR: usize = 7;

/// `addToQueue`
pub const QUEUED: usize = 10;

/// `simplifyUsingNumEq0`, `checkConstant`
pub const LOOK: usize = 1;

/// `getNext?`, of a queue of `n` afterwards.
pub fn next(n: usize) -> usize {
    8 + (n + 1).ilog2() as usize
}

/// `addToBasisCore`, behind `n` others.
pub fn based(n: usize) -> usize {
    6 + n
}

/// `simplify`, of so many steps, beside these.
pub fn simplify(steps: usize) -> usize {
    8 + if steps == 1 { 1 } else { 0 }
}

/// `Poly.findSimp?`: `n` terms that no equation rewrites, and whether one was found behind them.
pub fn find(n: usize, found: bool) -> usize {
    4 * n + if found { 7 } else { 1 }
}

/// `simplifyWithCore` and `PolyDerivation.simplifyWith`, whose `simpM?` gives nothing.
pub const NOT_REWRITTEN: usize = 5 + 3;

/// `simplifyWithCore` and `PolyDerivation.simplifyWith`: `simpM?`, with a new cell for each term before the one that's rewritten.
pub fn rewritten(r: &Rewritten, c: bool) -> usize {
    // (`mulMonM`, `mulConstM` and `combineM`, which writes over the products' cells; a remainder step has no `mulConstM`)
    let back = r.before * if c { 5 } else { 2 };
    let calls = if r.goes { 3 } else { 2 };
    5 + 3 + calls * frame(c) + 2 + r.steps + back
}

/// `spolM` in `superposeWith`, beside `mkEqCnstr`'s and the queue's.
pub fn superposed(s: &Spol, c: bool) -> usize {
    1 + 3 * frame(c) + 1 + s.steps
}

/// `superposeWith`, beside its partners.
pub const SUPERPOSE: usize = 4;

/// `toMonic`, of an equation whose first coefficient isn't 1.
pub const MONIC: usize = 3;

/// `SafePoly.combine`, of so many steps.
pub fn sum(steps: usize) -> usize {
    3 + steps
}

/// `SafePoly.mul`, for each term, beside its sum.
pub fn times(c: bool) -> usize {
    if c { 4 } else { 3 }
}

/// `SafePoly.mulConst` and `mulMon`, and `toPoly?` of a variable or a number.
pub const SAFE: usize = 2;
