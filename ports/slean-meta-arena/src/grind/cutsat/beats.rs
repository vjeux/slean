//! What the parts of the solver's steps count as heartbeats (spec 001 FR5): as many objects as Lean v4.37.0's compiled functions make for each.
//! They're charged as they are, without the quarter that [`crate::beats::charged`] takes off, since `steps_of_cutsat_count_as_in_stock_lean` holds them to
//! stock Lean's step by step: a step may count a few more, all of a search together doesn't. (While one number stood for a whole step, a search
//! could end just below the limit where Lean stops, and its proof took minutes.) What the port makes of Lean's objects itself, names, sets of
//! variables and terms, isn't in here, nor are the numbers that are objects in Lean ([`slean_base::heartbeats`]).

/// `eval?`, `satisfied`: of `n` terms whose variables all have a value.
pub fn eval(n: usize) -> usize {
    3 + 2 * n
}

/// The same where one has none.
pub const NO_VALUE: usize = 1;

/// A constraint and its proof, beside its polynomial.
pub const CNSTR: usize = 2;

/// A constraint made of one with `n` terms by dividing it, or by putting its terms into another order.
pub fn made(n: usize) -> usize {
    3 + n
}

/// `p.mul k |>.combine (q.mul l)`, of `p` and `q` terms, which `combine` puts into the same cells.
pub fn combined(p: usize, q: usize) -> usize {
    2 + p + q
}

/// The same for `p` and `q` without the first term of each.
pub fn combined_tails(p: usize, q: usize) -> usize {
    combined(p, q).saturating_sub(2)
}

/// `applyEq`: a constraint of `n` terms by an equation of `m`, and its proof.
pub fn applied(n: usize, m: usize) -> usize {
    substituted(n, m) + 1
}

/// The same in `applySubsts` of an equation or a disequality (`substVar`).
pub fn substituted(n: usize, m: usize) -> usize {
    combined(n, m) + CNSTR
}

/// `findVarToSubst` where there's none, of `n` terms, and what's around it in `applySubsts`.
pub fn looked(n: usize) -> usize {
    1 + n
}

/// The same where there's one, behind `n` other terms.
pub fn found(n: usize) -> usize {
    4 + n
}

/// `LeCnstr.assert`, beside [`looked`].
pub const LE: usize = 3;

/// The rest of it for a bound of `n` terms that's kept.
pub fn le_kept(n: usize) -> usize {
    21 + n
}

/// `DvdCnstr.assert`, beside [`looked`].
pub const DVD: usize = 3;

/// The rest of it for one of `n` terms that's kept, whose coefficients are taken modulo the divisor twice.
pub fn dvd_kept(n: usize) -> usize {
    8 + 5 * n
}

/// `DiseqCnstr.assert`, beside [`looked`].
pub const DISEQ: usize = 2;

/// The rest of it for one of `n` terms that's kept.
pub fn diseq_kept(n: usize) -> usize {
    18 + n
}

/// `EqCnstr.assert`, beside [`looked`].
pub const EQ: usize = 2;

/// `setInconsistent` in a search that has split.
pub const CONFLICT: usize = 6;

/// `resetAssignmentFrom`
pub const RESET: usize = 2;

/// `updateOccsAt`, of a variable without constraints.
pub const OCCURS_AT: usize = 12;

/// A round of `searchAssignmentMain` that looks at a variable (`processVar`), but for what's named here by itself.
pub const ROUND: usize = 9;

/// `setAssignment`
pub const VALUE: usize = 7;

/// `Rat.ofInt`, of a value that's a whole number.
pub const WHOLE: usize = 1;

/// What `findIntVal` finds.
pub const FOUND: usize = 1;

/// A round of `findRatVal`.
pub const BETWEEN: usize = 2;

/// `skipAssignment`
pub const SKIPPED: usize = 5;

/// `getBestLower?`, `getBestUpper?` and `getDiseqValues`, each beside its constraints.
pub const BOUNDS: usize = 6;

/// A bound of `n` terms that `getBestLower?` or `getBestUpper?` looks at, beside its two [`eval`]s: `tightUsingDvds` goes through it twice, with
/// three objects for each term. One that's better than those before it, by the constraints that depend on no decision, or not.
pub fn bound(n: usize, is_better: bool) -> usize {
    9 + 6 * n + usize::from(is_better)
}

/// `tightUsingDvds.tighten`, up to where it knows whether a bound changes: `n` terms of a divisibility constraint times a number, taken from the
/// bound's, of which `left` stay.
pub fn tried(n: usize, left: usize) -> usize {
    1 + n.max(left + 1)
}

/// The rest of it for a bound of `n` terms that changes.
pub fn tightened(n: usize) -> usize {
    4 + n
}

/// `reorderVars` with `vars` variables and constraints of so many terms, beside what `assert` takes for each.
pub fn renamed(vars: usize, terms: impl Iterator<Item = usize>) -> usize {
    56 * vars + terms.map(|n| 18 + 11 * n).sum::<usize>()
}

/// A disequality that `getDiseqValues` looks at, beside its [`eval`]: one that leaves a value out, or not.
pub fn left_out(is_one: bool) -> usize {
    if is_one { 3 } else { 1 }
}

/// `DvdCnstr.getSolutions?`, beside its [`eval`]: where it has some, or not.
pub fn solved(has_some: bool) -> usize {
    if has_some { 2 } else { 0 }
}

/// `setImprecise`, and `getSolutions?`'s result then.
pub const IMPRECISE: usize = 2;

/// `mkCase`, beside its name.
pub const CASE: usize = 14;

/// A case of a split on two bounds: the split's kind for `mkCase`, the decision that the case is, and the case.
pub const SPLIT: usize = 3;

/// `assignElimVars`, for one variable, beside [`eval`].
pub const ELIMINATED: usize = 5;

/// A round of `searchAssignmentMain` that resolves a conflict, but for the set of its decisions and what's named here by itself.
/// `collectDecVars` sees `seen` constraints in it, comes to one of them `again` times more, and finds decisions `found` times.
pub fn resolved(seen: usize, again: usize, found: usize) -> usize {
    RESOLVED + 3 * seen + again + found
}

/// The part of [`resolved`] that each such round has.
const RESOLVED: usize = 15;
