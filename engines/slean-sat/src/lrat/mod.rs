//! An LRAT checker with the verdicts of Lean v4.37.0's `Std.Tactic.BVDecide.LRAT.check`
//! (`Std.Tactic.BVDecide.LRAT.Internal.check`, src/Std/Tactic/BVDecide/LRAT/Internal/Checker.lean
//! and the files it imports; Copyright (c) 2026 Lean FRO, LLC, Apache 2.0), over flat buffers.
//!
//! Lean's checker keeps the formula as an `Array (Option (CNF.Clause Nat))` and the assignment as a
//! `Std.HashMap Nat AssignValue`, rebuilt for every step. This one packs the formula and the proof
//! into one `u32` buffer ([`Problem`]), keeps one byte per atom for the assignment and undoes it
//! through a trail, so a step costs a few loads per literal and allocates nothing.
//!
//! Lean's semantics, kept exactly (every point is covered by a test in `tests.rs`):
//! - The ids written in the proof's steps are ignored: the input clauses are clauses `1..=n` and
//!   each added clause takes the next number. A hint or deletion names a clause by position, and
//!   id `0` names clause `1` (`idx - 1` on natural numbers).
//! - A RUP step's clause is turned into the assignment falsifying it; a clause with a literal in
//!   both polarities passes at once (`Assignment.ofClause` returns `none`). Each hint must name a
//!   live clause, which unit propagation then reads literal by literal in order: a literal that is
//!   true counts as the unit unless another literal already did, an unassigned one is assigned and
//!   becomes the unit unless one exists (otherwise the step fails), and a false literal of the
//!   unit's own atom fails the step. A hint clause with no unit is a conflict and ends the step.
//! - A RAT step first needs its pivot among the clause's literals, then propagates its RUP hints
//!   (a conflict passes, a failure fails), then needs every live clause holding the negated pivot
//!   to be named by a RAT hint group (by its raw id, so a group naming id `0` covers nothing),
//!   and each group, starting from the RUP-extended assignment, to be satisfied by the named
//!   clause or to propagate to a conflict.
//! - Deleting an id that names no clause (yet) does nothing. The proof is valid exactly when the
//!   first empty-clause step is reached and passes; steps after it are not read.
//!
//! An atom may be any number: large ones get the next free numbers in the buffer, as only whether two
//! atoms are the same matters. A problem of 2^31 atoms, 2^32 clauses, or 2^32 literals and
//! clauses at one time is [`Unsupported`], and gets no verdict. Ids past `u32::MAX` are kept as
//! `u32::MAX`, which names no clause: no formula has 2^32.

mod check;
mod dimacs;
pub mod format;
pub mod model;
mod numbers;
mod parse;
mod print;
mod problem;
pub mod random;
#[cfg(test)]
mod tests;
mod trim;

pub use check::{Checker, Verdict, check};
pub use dimacs::DimacsWriter;
pub use numbers::{Int, Nat, Numbers};
pub use parse::{Groups, Reject, Sink, Step, parse};
pub use print::{Binary, Text};
pub use problem::{Held, Problem, Signs, Unsupported};
pub use trim::Proof;
