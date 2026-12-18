//! The checker over a [`Problem`]: Lean v4.34.1's `Std.Tactic.BVDecide.LRAT.check`, which is
//! `compactLratChecker (CNF.convertLRAT cnf) proof` (src/Std/Tactic/BVDecide/LRAT/Checker.lean and
//! Internal/{CompactLRATChecker,Actions,Convert,Clause,Assignment}.lean,
//! Internal/Formula/Implementation.lean), with the formula as records in one arena, numbered as
//! `DefaultFormula.clauses` numbers them, and its `assignments` as one byte per variable.

use super::problem::{Problem, TAG_DEL, TAG_EMPTY, TAG_RAT, TAG_RUP};

/// The result of [`check`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// Lean's verdict: the proof derives the empty clause from the formula.
    pub valid: bool,
    /// The literals read, the measure of the work done (heartbeats are charged from it).
    pub work: u64,
    /// The deletions read that name an index past the formula's clauses. Lean's `deleteOne`
    /// reads `clauses[id]!` there, which panics ("index out of bounds") and deletes nothing.
    pub out_of_bounds_deletes: u64,
}

/// A deleted clause's entry in [`Clauses::starts`] (`Option.none`): no record starts at `u32::MAX`
/// (the arena is shorter).
const DEAD: u32 = u32::MAX;

/// `Assignment`, as bits: [`POS`] for `pos`, [`NEG`] for `neg`, both for `both`, none for
/// `unassigned`. `addAssignment`, `removeAssignment` and `hasAssignment` set, clear and test one.
const POS: u8 = 1;
const NEG: u8 = 2;

/// The `Assignment` bit of literal `l`'s polarity.
#[inline(always)]
fn bit(l: u32) -> u8 {
    if l & 1 == 1 { POS } else { NEG }
}

/// Literal `l`'s variable.
#[inline(always)]
fn var(l: u32) -> usize {
    (l >> 1) as usize
}

/// `DefaultFormula.clauses`: index `0` is `none`, then the input clauses, then each added clause,
/// as `[len, lit...]` records in one arena.
struct Clauses {
    arena: Vec<u32>,
    /// The position of each index's record, or [`DEAD`] (`none`).
    starts: Vec<u32>,
}

impl Clauses {
    #[inline(always)]
    fn record(&self, start: u32) -> &[u32] {
        let s = start as usize;
        &self.arena[s + 1..s + 1 + self.arena[s] as usize]
    }

    /// `clauses[id]?` when it is `some (some c)`: `c`.
    #[inline(always)]
    fn get(&self, id: u32) -> Option<&[u32]> {
        match self.starts.get(id as usize) {
            Some(&s) if s != DEAD => Some(self.record(s)),
            _ => None,
        }
    }

    /// `clauses.push c` (`none` for `None`).
    fn push(&mut self, clause: Option<&[u32]>) {
        match clause {
            Some(c) => {
                self.starts.push(self.arena.len() as u32);
                self.arena.push(c.len() as u32);
                self.arena.extend_from_slice(c);
            }
            None => self.starts.push(DEAD),
        }
    }
}

/// `ReduceResult`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reduced {
    EncounteredBoth,
    ToEmpty,
    ToUnit(u32),
    ToNonunit,
}

/// Which units an insertion goes to: `rupUnits` or `ratUnits`.
#[derive(Clone, Copy)]
enum Units {
    Rup,
    Rat,
}

/// The rest of `DefaultFormula`: `assignments`, `rupUnits` and `ratUnits`, plus the literals a
/// RUP check derived (`derivedLits`, for `restoreAssignments`) and scratch space.
struct State {
    assign: Vec<u8>,
    rup_units: Vec<u32>,
    rat_units: Vec<u32>,
    derived: Vec<u32>,
    /// [`State::of_array`]'s scratch: (variable or bucket, position) of each literal.
    order: Vec<(u64, u32)>,
    work: u64,
    out_of_bounds_deletes: u64,
}

/// `Nat.nextPowerOfTwo n`: the least power of two at least `n` (`1` for `0`).
fn next_power_of_two(n: usize) -> usize {
    n.max(1).next_power_of_two()
}

/// The bucket of variable `v` among `buckets` (a power of two): `mkIdx` of `hash v`, which for a
/// `PosFin` is its value's (`UInt64.ofNat`), through `scrambleHash`.
#[inline]
pub(crate) fn bucket(v: u64, buckets: usize) -> u64 {
    let fold = v ^ (v >> 32);
    (fold ^ (fold >> 16)) & (buckets as u64 - 1)
}

impl State {
    /// `DefaultClause.ofArray lits` into `out`: the literals with duplicates dropped, `false` for a
    /// variable in both polarities (`none`). The literals come in the order of the
    /// `Std.HashMap (PosFin n) Bool` that dedups them, `toList`'s: by bucket (of
    /// `emptyWithCapacity lits.size`, which never grows here, holding at most `lits.size` keys),
    /// the latest inserted first within one; a variable is inserted at its first literal.
    fn of_array(&mut self, lits: &[u32], out: &mut Vec<u32>) -> bool {
        out.clear();
        self.order.clear();
        self.order.extend(
            lits.iter()
                .enumerate()
                .map(|(i, &l)| (var(l) as u64, i as u32)),
        );
        self.order.sort_unstable();
        // Each variable's first literal, unless another has the other polarity.
        let mut kept = 0;
        for j in 0..self.order.len() {
            let (v, i) = self.order[j];
            if j > 0 && self.order[j - 1].0 == v {
                let first = self.order[kept - 1].1;
                if lits[i as usize] != lits[first as usize] {
                    return false;
                }
                continue;
            }
            self.order[kept] = (v, i);
            kept += 1;
        }
        self.order.truncate(kept);
        let buckets = next_power_of_two(lits.len() * 4 / 3);
        for e in self.order.iter_mut() {
            e.0 = bucket(e.0, buckets);
        }
        self.order
            .sort_unstable_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));
        out.extend(self.order.iter().map(|&(_, i)| lits[i as usize]));
        true
    }

    /// `Clause.reduce c assignments`.
    #[inline]
    fn reduce(&mut self, clause: &[u32]) -> Reduced {
        self.work += clause.len() as u64;
        let mut r = Reduced::ToEmpty;
        for &l in clause {
            let a = self.assign[var(l)];
            r = match r {
                Reduced::ToEmpty => match a {
                    0 => Reduced::ToUnit(l),
                    3 => return Reduced::EncounteredBoth,
                    _ if a == bit(l) => Reduced::ToUnit(l),
                    _ => Reduced::ToEmpty,
                },
                Reduced::ToUnit(u) => match a {
                    3 => return Reduced::EncounteredBoth,
                    _ if a == 0 || a == bit(l) => return Reduced::ToNonunit,
                    _ => Reduced::ToUnit(u),
                },
                Reduced::EncounteredBoth | Reduced::ToNonunit => return r,
            };
        }
        r
    }

    /// `insertRupUnits`/`insertRatUnits` of the negation of `clause` (without its literal `skip`,
    /// for `negate (c.delete negPivot)`): each negated literal not yet assigned its polarity is
    /// assigned and kept as a unit. Whether one met the other polarity (`foundContradiction`).
    fn insert_units(&mut self, which: Units, clause: &[u32], skip: Option<u32>) -> bool {
        self.work += clause.len() as u64;
        let mut found = false;
        for &l in clause {
            if Some(l) == skip {
                continue;
            }
            let n = l ^ 1;
            let cur = self.assign[var(n)];
            if cur & bit(n) != 0 {
                continue;
            }
            self.assign[var(n)] = cur | bit(n);
            match which {
                Units::Rup => self.rup_units.push(n),
                Units::Rat => self.rat_units.push(n),
            }
            found |= cur != 0;
        }
        found
    }

    /// `clearRupUnits`/`clearRatUnits`.
    fn clear_units(&mut self, which: Units) {
        let units = match which {
            Units::Rup => &mut self.rup_units,
            Units::Rat => &mut self.rat_units,
        };
        for &n in units.iter() {
            self.assign[var(n)] &= !bit(n);
        }
        units.clear();
    }

    /// `restoreAssignments` of the literals derived since `mark`.
    fn restore(&mut self, mark: usize) {
        for &l in &self.derived[mark..] {
            self.assign[var(l)] &= !bit(l);
        }
        self.derived.truncate(mark);
    }

    /// `performRupCheck f hints` (`confirmRupHint` over the hints): `(derivedEmpty,
    /// encounteredError)`, the derived literals pushed to `derived`.
    fn rup_check(&mut self, f: &Clauses, hints: &[u32]) -> (bool, bool) {
        for &h in hints {
            let Some(c) = f.get(h) else {
                return (false, true);
            };
            match self.reduce(c) {
                Reduced::EncounteredBoth | Reduced::ToEmpty => return (true, false),
                Reduced::ToUnit(l) => {
                    if self.assign[var(l)] & bit(l) == 0 {
                        self.assign[var(l)] |= bit(l);
                        self.derived.push(l);
                    }
                }
                Reduced::ToNonunit => return (false, true),
            }
        }
        (false, false)
    }

    /// `DefaultFormula.insert f c`.
    fn insert(&mut self, f: &mut Clauses, clause: &[u32]) {
        if let [l] = clause {
            self.assign[var(*l)] |= bit(*l);
        }
        f.push(Some(clause));
    }

    /// `performRupAdd f c hints`: whether it succeeds (then `c` is inserted). A failure ends the
    /// proof, so the state it leaves is not restored.
    fn rup_add(&mut self, f: &mut Clauses, clause: &[u32], hints: &[u32]) -> bool {
        if self.insert_units(Units::Rup, clause, None) {
            self.clear_units(Units::Rup);
            self.insert(f, clause);
            return true;
        }
        let mark = self.derived.len();
        let (empty, error) = self.rup_check(f, hints);
        if error || !empty {
            return false;
        }
        self.restore(mark);
        self.clear_units(Units::Rup);
        self.insert(f, clause);
        true
    }

    /// `performRatAdd f c pivot hints ratHints`, `groups` holding the `ng` RAT hint groups
    /// `(id, nh, hint...)`: whether it succeeds (then `c` is inserted).
    #[allow(clippy::too_many_arguments)]
    fn rat_add(
        &mut self,
        f: &mut Clauses,
        clause: &[u32],
        pivot: u32,
        hints: &[u32],
        groups: &[u32],
        ng: usize,
    ) -> bool {
        let neg_pivot = pivot ^ 1;
        // `ratHintsExhaustive`: the indices of the clauses holding `negPivot`, in order, are the
        // groups' ids.
        let (mut g, mut k) = (0, 0);
        for (i, &s) in f.starts.iter().enumerate() {
            if s == DEAD {
                continue;
            }
            let c = f.record(s);
            self.work += c.len() as u64;
            if c.contains(&neg_pivot) {
                if k == ng || groups[g] as usize != i {
                    return false;
                }
                k += 1;
                g += 2 + groups[g + 1] as usize;
            }
        }
        if k != ng {
            return false;
        }
        // A contradiction, or a RUP proof, means this should have been a RUP step: it fails.
        if self.insert_units(Units::Rup, clause, None) {
            return false;
        }
        let mark = self.derived.len();
        let (empty, error) = self.rup_check(f, hints);
        if error || empty {
            return false;
        }
        let mut g = 0;
        for _ in 0..ng {
            let id = groups[g];
            let nh = groups[g + 1] as usize;
            let group_hints = &groups[g + 2..g + 2 + nh];
            g += 2 + nh;
            if !self.rat_check(f, neg_pivot, id, group_hints) {
                return false;
            }
        }
        self.restore(mark);
        self.clear_units(Units::Rup);
        self.insert(f, clause);
        true
    }

    /// `performRatCheck f negPivot (id, hints)`: the units and derived literals it adds are
    /// removed again.
    fn rat_check(&mut self, f: &Clauses, neg_pivot: u32, id: u32, hints: &[u32]) -> bool {
        // `clauses[id]!`: the exhaustiveness check made `id` an index, of a clause.
        let Some(c) = f.get(id) else {
            return false;
        };
        if self.insert_units(Units::Rat, c, Some(neg_pivot)) {
            self.clear_units(Units::Rat);
            return true;
        }
        let mark = self.derived.len();
        let (empty, error) = self.rup_check(f, hints);
        self.restore(mark);
        self.clear_units(Units::Rat);
        !error && empty
    }

    /// `deleteOne f id`.
    fn delete_one(&mut self, f: &mut Clauses, id: u32) {
        let Some(&s) = f.starts.get(id as usize) else {
            self.out_of_bounds_deletes += 1;
            return;
        };
        if s == DEAD {
            return;
        }
        if let [l] = *f.record(s) {
            self.assign[var(l)] &= !bit(l);
        }
        f.starts[id as usize] = DEAD;
    }

    /// `intActionToDefaultClauseAction`'s clause: every literal's variable in `1..n`
    /// (`intToLiteral`), then `Clause.ofArray`. `false` when the step converts to `none`.
    fn convert(&mut self, lits: &[u32], out: &mut Vec<u32>) -> bool {
        let n = self.assign.len();
        lits.iter().all(|&l| var(l) != 0 && var(l) < n) && self.of_array(lits, out)
    }
}

/// Checks the proof in `p` against its formula, with the verdict of Lean v4.34.1's
/// `Std.Tactic.BVDecide.LRAT.check proof cnf`.
pub fn check(p: &Problem) -> Verdict {
    let w = &p.words[..];
    // `CNF.convertLRAT`: `n = cnf.numLiterals + 1` variables (`0` unused), index `0` none.
    let n = p.formula_atoms + 1;
    let mut st = State {
        assign: vec![0; n],
        rup_units: Vec::new(),
        rat_units: Vec::new(),
        derived: Vec::new(),
        order: Vec::new(),
        work: 0,
        out_of_bounds_deletes: 0,
    };
    let mut f = Clauses {
        arena: Vec::with_capacity(p.formula_end + (w.len() - p.formula_end) / 2),
        starts: Vec::with_capacity(1 + p.formula_clauses + p.added),
    };
    f.push(None);
    let mut clause = Vec::new();
    let mut pos = 0;
    while pos < p.formula_end {
        let lits = &w[pos + 1..pos + 1 + w[pos] as usize];
        if st.of_array(lits, &mut clause) {
            // `DefaultFormula.ofArray`: each unit clause's literal is assigned.
            if let [l] = clause[..] {
                st.assign[var(l)] |= bit(l);
            }
            f.push(Some(&clause));
        } else {
            f.push(None);
        }
        pos += 1 + w[pos] as usize;
    }
    // A step's `[len, lit...]` clause record at `c`.
    let record = |c: usize| &w[c + 1..c + 1 + w[c] as usize];
    let valid = loop {
        let Some(&tag) = w.get(pos) else {
            // `.outOfProof`.
            break false;
        };
        match tag {
            TAG_EMPTY => {
                let nh = w[pos + 1] as usize;
                break st.rup_add(&mut f, &[], &w[pos + 2..pos + 2 + nh]);
            }
            TAG_RUP => {
                let lits = record(pos + 1);
                let h = pos + 2 + lits.len();
                let nh = w[h] as usize;
                if st.convert(lits, &mut clause)
                    && !st.rup_add(&mut f, &clause, &w[h + 1..h + 1 + nh])
                {
                    break false;
                }
                pos = h + 1 + nh;
            }
            TAG_RAT => {
                let lits = record(pos + 1);
                let pivot = w[pos + 2 + lits.len()];
                let h = pos + 3 + lits.len();
                let nh = w[h] as usize;
                let hints = &w[h + 1..h + 1 + nh];
                let gs = h + 1 + nh;
                let ng = w[gs] as usize;
                let mut end = gs + 1;
                for _ in 0..ng {
                    end += 2 + w[end + 1] as usize;
                }
                // A step whose pivot or clause does not convert, or whose pivot is not in its
                // clause, is skipped.
                if var(pivot) != 0
                    && var(pivot) < n
                    && st.convert(lits, &mut clause)
                    && clause.contains(&pivot)
                    && !st.rat_add(&mut f, &clause, pivot, hints, &w[gs + 1..end], ng)
                {
                    break false;
                }
                pos = end;
            }
            TAG_DEL => {
                let k = w[pos + 1] as usize;
                for &id in &w[pos + 2..pos + 2 + k] {
                    st.delete_one(&mut f, id);
                }
                pos += 2 + k;
            }
            _ => unreachable!("not a step tag: {tag}"),
        }
    };
    Verdict {
        valid,
        work: st.work,
        out_of_bounds_deletes: st.out_of_bounds_deletes,
    }
}
