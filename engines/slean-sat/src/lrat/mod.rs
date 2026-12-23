//! An LRAT checker with the verdicts of Lean v4.34.1's `Std.Tactic.BVDecide.LRAT.check`
//! (`compactLratChecker (CNF.convertLRAT cnf) proof`, src/Std/Tactic/BVDecide/LRAT/Checker.lean and
//! the files it imports, Internal/*.lean and Internal/Formula/*.lean; Copyright Amazon.com, Inc. or
//! its affiliates and (c) 2026 Lean FRO, LLC, Apache 2.0), over flat buffers.
//!
//! Lean's checker keeps a `DefaultFormula`: the clauses as an `Array (Option (DefaultClause n))`
//! and an `Array Assignment`. This one packs the formula and the proof into one `u32` buffer
//! ([`Problem`]) and keeps one byte per variable for the assignment, so a step costs a few loads
//! per literal and allocates nothing.
//!
//! Lean's semantics, kept exactly (every point is covered by a test in `tests.rs`):
//! - Variables are numbered from `1`: input atom `a` is variable `a + 1`, a proof literal `±v`
//!   variable `v`, and `n` is one more than the largest variable of the formula. Index `0` of the
//!   formula is no clause, the input clauses are `1..=m`, and each added clause takes the next
//!   index; the ids written in the proof's steps are ignored. A hint or deletion names a clause by
//!   index.
//! - A clause's literals are deduplicated through a hash map, and kept in its order (its buckets,
//!   the latest inserted first in one); a clause with a variable in both polarities is no clause
//!   (an input clause's index then holds none).
//! - A step whose clause has a literal `0` or a variable from `n` on, or no clause (both
//!   polarities), or whose pivot is `0`, from `n` on or not in its clause, is skipped.
//! - Each unit clause of the formula, input or added, assigns its literal (`pos`, `neg`, or `both`
//!   for units of both polarities), and deleting one unassigns it.
//! - A RUP step assigns its negated literals; one that meets the other polarity proves the clause
//!   at once. Each hint must name a live clause, reduced against the assignment in its literal
//!   order: a `both` variable ends it as a conflict, no literal left as a conflict, one unrefuted
//!   literal as the unit (assigned if new), two as an error that fails the step.
//! - A RAT step needs the indices of the live clauses holding its negated pivot to be exactly its
//!   groups' ids, in order; its negation meeting the assignment, or its RUP hints refuting it,
//!   fail it; then each group's clause, without the negated pivot, negated, must meet the
//!   assignment or its hints must refute it.
//! - Deleting an index past the formula's clauses panics in Lean and does nothing (counted in
//!   [`Verdict::out_of_bounds_deletes`] for the caller to report). The proof is valid exactly when
//!   the first empty-clause step is reached and passes; steps after it are not read.
//!
//! Input atoms that do not fit the buffer (beyond [`MAX_ATOM`]), and counts beyond `u32`, make
//! [`Problem`]'s builder return [`Unsupported`]. A proof literal or pivot beyond them, of any size,
//! is beyond the formula's variables, and ids past `u32::MAX` are kept as `u32::MAX`, which names no
//! clause: no formula has 2^32 clauses.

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

pub use check::{Verdict, check};
pub use dimacs::DimacsWriter;
pub use numbers::{Int, Nat, Numbers};
pub use parse::{Groups, Reject, Sink, Step, parse};
pub use print::{Binary, Text};
pub use problem::{MAX_ATOM, Problem, Unsupported};
pub use trim::Proof;
