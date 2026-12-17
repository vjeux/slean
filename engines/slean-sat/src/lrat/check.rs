//! The checker over a [`Problem`]: Lean's `Std.Tactic.BVDecide.LRAT.Internal.check` (its `go`
//! loop, `State.checkRup`/`checkEmpty`/`checkRat`, `propagateHints`, `Assignment.ofClause` and
//! `extendOfClauseWithout`), with the formula as records in one compact arena and the assignment as
//! one byte per atom, undone through a trail.

use super::problem::{NO_LIT, Problem, TAG_DEL, TAG_EMPTY, TAG_RAT, TAG_RUP};

/// The result of [`check`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// Lean's verdict: the proof derives the empty clause from the formula.
    pub valid: bool,
    /// The literals read, the measure of the work done (heartbeats are charged from it).
    pub work: u64,
}

/// A deleted clause's entry in [`Clauses::starts`]: no record starts at `u32::MAX` (the arena is
/// shorter).
const DEAD: u32 = u32::MAX;

/// No atom: atoms are at most `MAX_ATOM`.
const NO_ATOM: u32 = u32::MAX;

/// An atom's value in [`Assign::vals`]: `0` unassigned, `1` false, `2` true. The value making `l`
/// true.
#[inline(always)]
fn true_val(l: u32) -> u8 {
    1 + (l & 1) as u8
}

/// The value making `l` false.
#[inline(always)]
fn false_val(l: u32) -> u8 {
    2 - (l & 1) as u8
}

/// `PropagateResult`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Propagated {
    Conflict,
    Extended,
    Error,
}

/// Lean's `State.formula`: every clause so far, input then added, as `[len, lit...]` records in one
/// arena (only clauses, so hint clauses are read from dense memory), by number minus one.
struct Clauses {
    arena: Vec<u32>,
    /// The position of each clause's record, or [`DEAD`] once deleted (`Option.none` in Lean's
    /// array).
    starts: Vec<u32>,
}

impl Clauses {
    #[inline(always)]
    fn record(&self, start: u32) -> &[u32] {
        let s = start as usize;
        &self.arena[s + 1..s + 1 + self.arena[s] as usize]
    }

    /// `State.get? id`: the live clause `id` names (`formula.getD (id - 1) none`, so id `0` names
    /// clause `1`).
    #[inline(always)]
    fn get(&self, id: u32) -> Option<&[u32]> {
        match self.starts.get(id.saturating_sub(1) as usize) {
            Some(&s) if s != DEAD => Some(self.record(s)),
            _ => None,
        }
    }

    /// `State.add`: the clause takes the next number.
    fn push(&mut self, clause: &[u32]) {
        self.starts.push(self.arena.len() as u32);
        self.arena.push(clause.len() as u32);
        self.arena.extend_from_slice(clause);
    }
}

/// The assignment: a value per atom ([`true_val`]) and the atoms assigned, in order, for undoing.
struct Assign {
    vals: Vec<u8>,
    trail: Vec<u32>,
    work: u64,
}

impl Assign {
    /// Unassigns every atom assigned since the trail had length `mark`.
    #[inline]
    fn undo(&mut self, mark: usize) {
        for &a in &self.trail[mark..] {
            self.vals[a as usize] = 0;
        }
        self.trail.truncate(mark);
    }

    /// Falsifies every literal of `clause` but `skip`: `Assignment.ofClause` (from the empty
    /// assignment, `skip` = [`NO_LIT`]) and `Assignment.extendOfClauseWithout`. `false` when a
    /// literal is already true (Lean's `none`); the atoms assigned until then stay on the trail.
    #[inline]
    fn falsify(&mut self, clause: &[u32], skip: u32) -> bool {
        self.work += clause.len() as u64;
        for &l in clause {
            if l == skip {
                continue;
            }
            let a = (l >> 1) as usize;
            let v = self.vals[a];
            if v != 0 {
                if v == true_val(l) {
                    return false;
                }
            } else {
                self.vals[a] = false_val(l);
                self.trail.push(a as u32);
            }
        }
        true
    }

    /// `State.propagateHints`: unit propagation over the clauses `hints` names, in order.
    fn propagate(&mut self, f: &Clauses, hints: &[u32]) -> Propagated {
        for &h in hints {
            let Some(clause) = f.get(h) else {
                return Propagated::Error;
            };
            self.work += clause.len() as u64;
            // The common cases first, without data-dependent branches: no literal left that is not
            // false (Lean's loop finds no unit: a conflict), or exactly one, unassigned (Lean's loop
            // passes the false ones, assigns that one and finds nothing after it: it is the unit).
            // Anything else replays Lean's loop literal by literal, whose outcome depends on the
            // order of the literals.
            let mut not_false = 0u32;
            let mut last = 0u32;
            for &l in clause {
                let is_false = self.vals[(l >> 1) as usize] == false_val(l);
                not_false += !is_false as u32;
                last = if is_false { last } else { l };
            }
            if not_false == 0 {
                return Propagated::Conflict;
            }
            if not_false == 1 && self.vals[(last >> 1) as usize] == 0 {
                self.vals[(last >> 1) as usize] = true_val(last);
                self.trail.push(last >> 1);
                continue;
            }
            if !self.propagate_clause(clause) {
                return Propagated::Error;
            }
        }
        Propagated::Extended
    }

    /// Lean's loop over one hint clause (`propagateHints`' inner `for`), when the clause is not
    /// all false: `false` for `.error`, `true` when it found a unit (which it may have assigned).
    #[inline(never)]
    fn propagate_clause(&mut self, clause: &[u32]) -> bool {
        let mut unit = NO_ATOM;
        for &l in clause {
            let a = l >> 1;
            let v = self.vals[a as usize];
            if v != 0 {
                if v == true_val(l) {
                    // A true literal: the unit, unless another atom already is.
                    if unit == NO_ATOM {
                        unit = a;
                    } else if unit != a {
                        return false;
                    }
                } else if unit == a {
                    // A false literal of the unit's atom.
                    return false;
                }
            } else {
                // An unassigned literal: assigned true, and the unit, unless there is one.
                if unit != NO_ATOM {
                    return false;
                }
                unit = a;
                self.vals[a as usize] = true_val(l);
                self.trail.push(a);
            }
        }
        // Not all false, so some literal was true or unassigned and became the unit.
        debug_assert!(unit != NO_ATOM);
        true
    }

    /// `State.checkRup` (and `checkEmpty`, with the empty clause). The assignment is empty before
    /// and after.
    fn check_rup(&mut self, f: &Clauses, clause: &[u32], hints: &[u32]) -> bool {
        let ok = !self.falsify(clause, NO_LIT) || self.propagate(f, hints) == Propagated::Conflict;
        self.undo(0);
        ok
    }

    /// `State.checkRat`. `groups` holds the `ng` RAT hint groups `(id, nh, hint...)`; `covered`
    /// is scratch space, all `false` before and after. The assignment is empty before and after.
    #[allow(clippy::too_many_arguments)]
    fn check_rat(
        &mut self,
        f: &Clauses,
        covered: &mut Vec<bool>,
        clause: &[u32],
        pivot: u32,
        hints: &[u32],
        groups: &[u32],
        ng: usize,
    ) -> bool {
        if !clause.contains(&pivot) {
            return false;
        }
        if !self.falsify(clause, NO_LIT) {
            self.undo(0);
            return true;
        }
        match self.propagate(f, hints) {
            Propagated::Conflict => {
                self.undo(0);
                return true;
            }
            Propagated::Error => {
                self.undo(0);
                return false;
            }
            Propagated::Extended => {}
        }
        let ok = self.rat_exhaustive(f, covered, pivot ^ 1, groups, ng)
            && self.rat_groups(f, pivot ^ 1, groups, ng);
        self.undo(0);
        ok
    }

    /// `State.checkRatHintsExhaustive`: every live clause containing `neg_pivot` is named by a
    /// group's raw id (clause `j` is named by id `j`, so id `0` names none).
    fn rat_exhaustive(
        &mut self,
        f: &Clauses,
        covered: &mut Vec<bool>,
        neg_pivot: u32,
        groups: &[u32],
        ng: usize,
    ) -> bool {
        let n = f.starts.len();
        if covered.len() < n {
            covered.resize(n, false);
        }
        let mark = |covered: &mut Vec<bool>, value: bool| {
            let mut g = 0;
            for _ in 0..ng {
                let id = groups[g] as usize;
                if id >= 1 && id <= n {
                    covered[id - 1] = value;
                }
                g += 2 + groups[g + 1] as usize;
            }
        };
        mark(covered, true);
        let mut ok = true;
        for (j, &s) in f.starts.iter().enumerate() {
            if s == DEAD || covered[j] {
                continue;
            }
            let c = f.record(s);
            self.work += c.len() as u64;
            if c.contains(&neg_pivot) {
                ok = false;
                break;
            }
        }
        mark(covered, false);
        ok
    }

    /// The groups of `State.checkRat`, each from the RUP-extended assignment: the named clause is
    /// live, and either already satisfied (with every literal but `neg_pivot` falsified) or the
    /// group's hints propagate to a conflict.
    fn rat_groups(&mut self, f: &Clauses, neg_pivot: u32, groups: &[u32], ng: usize) -> bool {
        let mark = self.trail.len();
        let mut g = 0;
        for _ in 0..ng {
            let id = groups[g];
            let nh = groups[g + 1] as usize;
            let hints = &groups[g + 2..g + 2 + nh];
            g += 2 + nh;
            let Some(clause) = f.get(id) else {
                return false;
            };
            let ok = !self.falsify(clause, neg_pivot)
                || self.propagate(f, hints) == Propagated::Conflict;
            self.undo(mark);
            if !ok {
                return false;
            }
        }
        true
    }
}

/// Checks the proof in `p` against its formula, with the verdict of Lean's
/// `Std.Tactic.BVDecide.LRAT.check proof cnf`.
pub fn check(p: &Problem) -> Verdict {
    let w = &p.words[..];
    // The input clauses' records are already compact: they start the arena.
    let mut f = Clauses {
        arena: Vec::with_capacity(p.formula_end + (w.len() - p.formula_end) / 2),
        starts: Vec::with_capacity(p.formula_clauses + p.added),
    };
    f.arena.extend_from_slice(&w[..p.formula_end]);
    let mut pos = 0;
    while pos < p.formula_end {
        f.starts.push(pos as u32);
        pos += 1 + w[pos] as usize;
    }
    let mut a = Assign {
        vals: vec![0; p.atoms],
        trail: Vec::new(),
        work: 0,
    };
    let mut covered = Vec::new();
    // A step's `[len, lit...]` clause record at `c`.
    let record = |c: usize| &w[c + 1..c + 1 + w[c] as usize];
    let valid = loop {
        let Some(&tag) = w.get(pos) else {
            // The proof ended before an empty-clause step.
            break false;
        };
        match tag {
            TAG_EMPTY => {
                let nh = w[pos + 1] as usize;
                break a.check_rup(&f, &[], &w[pos + 2..pos + 2 + nh]);
            }
            TAG_RUP => {
                let clause = record(pos + 1);
                let h = pos + 2 + clause.len();
                let nh = w[h] as usize;
                if !a.check_rup(&f, clause, &w[h + 1..h + 1 + nh]) {
                    break false;
                }
                f.push(clause);
                pos = h + 1 + nh;
            }
            TAG_RAT => {
                let clause = record(pos + 1);
                let pivot = w[pos + 2 + clause.len()];
                let h = pos + 3 + clause.len();
                let nh = w[h] as usize;
                let hints = &w[h + 1..h + 1 + nh];
                let gs = h + 1 + nh;
                let ng = w[gs] as usize;
                let mut end = gs + 1;
                for _ in 0..ng {
                    end += 2 + w[end + 1] as usize;
                }
                if !a.check_rat(&f, &mut covered, clause, pivot, hints, &w[gs + 1..end], ng) {
                    break false;
                }
                f.push(clause);
                pos = end;
            }
            TAG_DEL => {
                let n = w[pos + 1] as usize;
                for &id in &w[pos + 2..pos + 2 + n] {
                    // `formula.setIfInBounds (id - 1) none`.
                    if let Some(s) = f.starts.get_mut(id.saturating_sub(1) as usize) {
                        *s = DEAD;
                    }
                }
                pos += 2 + n;
            }
            _ => unreachable!("not a step tag: {tag}"),
        }
    };
    Verdict {
        valid,
        work: a.work,
    }
}
