//! What the solver's steps count as heartbeats (spec 001 FR5): what Lean v4.36.0's compiled functions allocate for each, measured on states
//! made for them; where a step's count goes by what it finds, the least. ([`crate::beats::charged`] takes a quarter off. What the port makes
//! of Lean's objects beside, terms and sets of variables, counts by itself, and so does each number that's an object in Lean:
//! [`slean_base::heartbeats`].)

use super::cnstr::{DiseqRef, Givens, IneqRef};

/// `Poly.eval?`, `satisfied`: of `n` terms.
pub fn eval(n: usize) -> usize {
    1 + 2 * n
}

/// A constraint of `p.mul k |>.combine (q.mul l)`, of `p` and `q` terms, and its proof.
pub fn combined(p: usize, q: usize) -> usize {
    2 + p + q
}

/// `Expr.norm`, which gives `n` terms.
pub fn norm(n: usize) -> usize {
    2 * n
}

/// `IneqCnstr.assert`, beside [`eval`].
pub const INEQ: usize = 10;

/// `DiseqCnstr.assert`, beside [`eval`] and its substitutions.
pub const DISEQ: usize = 8;

/// `EqCnstr.assert`, beside its substitutions and [`OCCURRENCES`].
pub const EQ: usize = 14;

/// `EqCnstr.norm`: of `n` terms, whose signs change or don't.
pub fn normal(n: usize, turns: bool) -> usize {
    5 + if turns { n } else { 0 }
}

/// `findVarToSubst`, of `n` terms, and what's around it in `applySubsts`; where one is found, the next constraint is beside.
pub fn substitute(n: usize, found: bool) -> usize {
    if found { 5 } else { 1 + n }
}

/// `updateLowers`, `updateUppers` or `updateDiseqs` for one variable.
pub const OCCURRENCES: usize = 12;

/// `searchAssignment`, of one structure.
pub const SEARCH: usize = 8;

/// One round of it, beside the variable's bounds and its value.
pub const ROUND: usize = 11;

/// `getBestLower?` or `getBestUpper?`, of these.
pub fn bounds<'a, G: Givens + 'a>(all: impl Iterator<Item = &'a IneqRef<G>>) -> usize {
    let each = all.map(|c| 2 + eval(c.p.len().saturating_sub(1)));
    5 + each.sum::<usize>()
}

/// `getDiseqValues`, of these.
pub fn left_out<'a, G: Givens + 'a>(all: impl Iterator<Item = &'a DiseqRef<G>>) -> usize {
    let each = all.map(|c| 3 + eval(c.p.len().saturating_sub(1)));
    5 + each.sum::<usize>()
}

/// `setAssignment`
pub const VALUE: usize = 4;

/// `DiseqCnstr.split`: a new decision, or one that was there.
pub fn split(is_new: bool) -> usize {
    if is_new { 24 } else { 5 }
}

/// `resolveConflict`, whose constraint rests on `n`.
pub fn conflict(n: usize) -> usize {
    30 + 5 * n
}

/// `assignElimVars`, for one variable, beside [`eval`].
pub const ELIMINATED: usize = 8;
