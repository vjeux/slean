//! The checker over a [`Problem`]: Lean's `Std.Tactic.BVDecide.LRAT.Internal.check` (its `go`
//! loop, `State.checkRup`/`checkEmpty`/`checkRat`, `propagateHints`, `Assignment.ofClause` and
//! `extendOfClauseWithout`), with the formula as positions into the word buffer and the assignment
//! as one byte per atom, undone through a trail.

use super::problem::{NO_LIT, Problem, TAG_DEL, TAG_EMPTY, TAG_RAT, TAG_RUP};

/// The result of [`check`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// Lean's verdict: the proof derives the empty clause from the formula.
    pub valid: bool,
    /// The literals read, the measure of the work done (heartbeats are charged from it).
    pub work: u64,
}

/// A deleted clause's entry in `State::starts`: no record starts at `u32::MAX` (the buffer is
/// shorter).
const DEAD: u32 = u32::MAX;

/// No atom: atoms are at most `MAX_ATOM`.
const NO_ATOM: u32 = u32::MAX;

/// An atom's value in `State::vals`: `0` unassigned, `1` false, `2` true. The value making `l` true.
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

struct State<'a> {
    w: &'a [u32],
    /// Every clause so far, input then added, by number minus one: the position of its
    /// `[len, lit...]` record, or [`DEAD`] once deleted (`Option.none` in Lean's array).
    starts: Vec<u32>,
    /// The assignment, per atom ([`true_val`]).
    vals: Vec<u8>,
    /// The atoms assigned, in order, for undoing.
    trail: Vec<u32>,
    /// Clauses named by the current RAT step's hint groups, by number minus one.
    covered: Vec<bool>,
    work: u64,
}

impl<'a> State<'a> {
    /// The literals of the record at `start`.
    #[inline(always)]
    fn record(&self, start: u32) -> &'a [u32] {
        let w = self.w;
        let s = start as usize;
        &w[s + 1..s + 1 + w[s] as usize]
    }

    /// `State.get? id`: the live clause `id` names (`formula.getD (id - 1) none`, so id `0` names
    /// clause `1`).
    #[inline(always)]
    fn get(&self, id: u32) -> Option<&'a [u32]> {
        match self.starts.get(id.saturating_sub(1) as usize) {
            Some(&s) if s != DEAD => Some(self.record(s)),
            _ => None,
        }
    }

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
    fn propagate(&mut self, hints: &[u32]) -> Propagated {
        for &h in hints {
            let Some(clause) = self.get(h) else {
                return Propagated::Error;
            };
            self.work += clause.len() as u64;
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
                            return Propagated::Error;
                        }
                    } else if unit == a {
                        // A false literal of the unit's atom.
                        return Propagated::Error;
                    }
                } else {
                    // An unassigned literal: assigned true, and the unit, unless there is one.
                    if unit != NO_ATOM {
                        return Propagated::Error;
                    }
                    unit = a;
                    self.vals[a as usize] = true_val(l);
                    self.trail.push(a);
                }
            }
            if unit == NO_ATOM {
                return Propagated::Conflict;
            }
        }
        Propagated::Extended
    }

    /// `State.checkRup` (and `checkEmpty`, with the empty clause). The assignment is empty before
    /// and after.
    fn check_rup(&mut self, clause: &[u32], hints: &[u32]) -> bool {
        let ok = !self.falsify(clause, NO_LIT) || self.propagate(hints) == Propagated::Conflict;
        self.undo(0);
        ok
    }

    /// `State.checkRat`. `groups` holds the `ng` RAT hint groups `(id, nh, hint...)`. The
    /// assignment is empty before and after.
    fn check_rat(
        &mut self,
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
        match self.propagate(hints) {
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
        let ok =
            self.rat_exhaustive(pivot ^ 1, groups, ng) && self.rat_groups(pivot ^ 1, groups, ng);
        self.undo(0);
        ok
    }

    /// `State.checkRatHintsExhaustive`: every live clause containing `neg_pivot` is named by a
    /// group's raw id (clause `j` is named by id `j`, so id `0` names none).
    fn rat_exhaustive(&mut self, neg_pivot: u32, groups: &[u32], ng: usize) -> bool {
        let n = self.starts.len();
        if self.covered.len() < n {
            self.covered.resize(n, false);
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
        mark(&mut self.covered, true);
        let mut ok = true;
        for j in 0..n {
            let s = self.starts[j];
            if s == DEAD || self.covered[j] {
                continue;
            }
            let c = self.record(s);
            self.work += c.len() as u64;
            if c.contains(&neg_pivot) {
                ok = false;
                break;
            }
        }
        mark(&mut self.covered, false);
        ok
    }

    /// The groups of `State.checkRat`, each from the RUP-extended assignment: the named clause is
    /// live, and either already satisfied (with every literal but `neg_pivot` falsified) or the
    /// group's hints propagate to a conflict.
    fn rat_groups(&mut self, neg_pivot: u32, groups: &[u32], ng: usize) -> bool {
        let mark = self.trail.len();
        let mut g = 0;
        for _ in 0..ng {
            let id = groups[g];
            let nh = groups[g + 1] as usize;
            let hints = &groups[g + 2..g + 2 + nh];
            g += 2 + nh;
            let Some(clause) = self.get(id) else {
                return false;
            };
            let ok =
                !self.falsify(clause, neg_pivot) || self.propagate(hints) == Propagated::Conflict;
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
    let mut st = State {
        w,
        starts: Vec::with_capacity(p.formula_clauses + p.added),
        vals: vec![0; p.atoms],
        trail: Vec::new(),
        covered: Vec::new(),
        work: 0,
    };
    let mut pos = 0;
    while pos < p.formula_end {
        st.starts.push(pos as u32);
        pos += 1 + w[pos] as usize;
    }
    let valid = loop {
        let Some(&tag) = w.get(pos) else {
            // The proof ended before an empty-clause step.
            break false;
        };
        match tag {
            TAG_EMPTY => {
                let nh = w[pos + 1] as usize;
                break st.check_rup(&[], &w[pos + 2..pos + 2 + nh]);
            }
            TAG_RUP => {
                let c = pos + 1;
                let clause = st.record(c as u32);
                let h = c + 1 + clause.len();
                let nh = w[h] as usize;
                if !st.check_rup(clause, &w[h + 1..h + 1 + nh]) {
                    break false;
                }
                st.starts.push(c as u32);
                pos = h + 1 + nh;
            }
            TAG_RAT => {
                let c = pos + 1;
                let clause = st.record(c as u32);
                let pivot = w[c + 1 + clause.len()];
                let h = c + 2 + clause.len();
                let nh = w[h] as usize;
                let hints = &w[h + 1..h + 1 + nh];
                let gs = h + 1 + nh;
                let ng = w[gs] as usize;
                let mut end = gs + 1;
                for _ in 0..ng {
                    end += 2 + w[end + 1] as usize;
                }
                if !st.check_rat(clause, pivot, hints, &w[gs + 1..end], ng) {
                    break false;
                }
                st.starts.push(c as u32);
                pos = end;
            }
            TAG_DEL => {
                let n = w[pos + 1] as usize;
                for &id in &w[pos + 2..pos + 2 + n] {
                    // `formula.setIfInBounds (id - 1) none`.
                    if let Some(s) = st.starts.get_mut(id.saturating_sub(1) as usize) {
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
        work: st.work,
    }
}
