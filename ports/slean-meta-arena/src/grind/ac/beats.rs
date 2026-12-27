//! What the solver's steps count as heartbeats (spec 001 FR5): what Lean v4.36.0's compiled functions allocate for each, measured on
//! states made for them; where a step's count goes by what it finds, the least. ([`crate::beats::charged`] takes a quarter off.)

/// `norm`: of a sequence of `n`, sorted or not.
pub fn norm(n: usize, sorts: bool) -> usize {
    if sorts && n > 1 { 2 * n } else { n }
}

/// `mkEqCnstr`
pub const EQ_CNSTR: usize = 7;

/// One round of `simplify`'s, but for the equations of the basis that it looks at.
pub const SIMPLIFY: usize = 18;

/// What a hit in it takes beside the new sequence.
pub const REWRITE: usize = 13;

/// `simplifyWith`, in `simplifyBasis`.
pub const SIMPLIFY_ONE: usize = 3;

/// One round of `simplifyRHS`'s.
pub const SIMPLIFY_RHS: usize = 12;

/// `addToQueue`, of a queue of `n`.
pub fn queued(n: usize) -> usize {
    6 + (n + 1).ilog2() as usize
}

/// `getNext?`, of a queue of `n` afterwards.
pub fn next(n: usize) -> usize {
    8 + (n + 1).ilog2() as usize
}

/// `addToBasisCore`, behind `n` others.
pub fn based(n: usize) -> usize {
    6 + n
}

/// A new equation in `superposeWith`, with `n` variables on its two sides, beside `mkEqCnstr`'s and the queue's.
pub fn superposed(n: usize) -> usize {
    9 + n
}
