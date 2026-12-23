//! A reference model of Lean v4.34.1's `Std.Tactic.BVDecide.LRAT.check`, written as directly as
//! possible from its Lean source (`compactLratChecker (CNF.convertLRAT cnf)`:
//! src/Std/Tactic/BVDecide/LRAT/Checker.lean and Internal/*.lean, Internal/Formula/*.lean;
//! Copyright Amazon.com, Inc. or its affiliates and (c) 2026 Lean FRO, LLC, Apache 2.0): the
//! `DefaultFormula` with its clauses, units and assignments, each clause's literals in the order of
//! the hash map `DefaultClause.ofArray` dedups them with (its buckets replayed), numbers wide
//! enough for big ids and literals. It exists to test the flat checker against (differential tests
//! and fuzzing) and to describe test cases: [`Case`] encodes into a [`Problem`] and prints as the
//! input of the Lean differential driver.

use super::numbers::{Int, Nat};
use super::problem::{Problem, Unsupported};
use std::collections::HashMap;

/// `Std.Sat.Literal Nat`.
pub type Literal = (u128, bool);

/// A clause of the input formula (`CNF.Clause Nat`, iterated as `(atom, polarity)`).
pub type Clause = Vec<Literal>;

/// `Std.Tactic.BVDecide.LRAT.IntAction`, with numbers wide enough to stand for Lean's big ones.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    AddEmpty {
        id: u128,
        hints: Vec<u128>,
    },
    AddRup {
        id: u128,
        clause: Vec<i128>,
        hints: Vec<u128>,
    },
    AddRat {
        id: u128,
        clause: Vec<i128>,
        pivot: Literal,
        hints: Vec<u128>,
        rat_hints: Vec<(u128, Vec<u128>)>,
    },
    Del {
        ids: Vec<u128>,
    },
}

/// A checker input: `LRAT.check proof cnf`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Case {
    pub cnf: Vec<Clause>,
    pub proof: Vec<Action>,
}

pub(super) fn limbs(n: u128) -> Vec<u64> {
    let mut limbs = vec![n as u64, (n >> 64) as u64];
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    limbs
}

/// Numbers and literals as the checker is given them, which borrows the big ones.
struct Held(Vec<Vec<u64>>);

impl Held {
    fn of(ns: impl IntoIterator<Item = u128>) -> Held {
        Held(ns.into_iter().map(limbs).collect())
    }

    fn nats(&self) -> impl Iterator<Item = Nat<'_>> {
        self.0.iter().map(|n| Nat::Big(n).normal())
    }

    fn ints<'a>(&'a self, of: &'a [i128]) -> impl Iterator<Item = Int<'a>> {
        self.0
            .iter()
            .zip(of)
            .map(|(limbs, &i)| match i64::try_from(i) {
                Ok(i) => Int::Small(i),
                Err(_) => Int::Big {
                    positive: i > 0,
                    limbs,
                },
            })
    }
}

impl Case {
    /// The case as a flat [`Problem`].
    pub fn encode(&self) -> Result<Problem, Unsupported> {
        let of = |ns: &[u128]| Held::of(ns.iter().copied());
        let literals = |clause: &[i128]| Held::of(clause.iter().map(|i| i.unsigned_abs()));
        let mut p = Problem::new();
        for c in &self.cnf {
            let atoms = Held::of(c.iter().map(|&(a, _)| a));
            p.push_formula_clause(atoms.nats().zip(c).map(|(a, &(_, b))| (a, b)))?;
        }
        for a in &self.proof {
            match a {
                Action::AddEmpty { hints, .. } => p.push_add_empty(of(hints).nats())?,
                Action::AddRup { clause, hints, .. } => {
                    p.push_add_rup(literals(clause).ints(clause), of(hints).nats())?
                }
                Action::AddRat {
                    clause,
                    pivot,
                    hints,
                    rat_hints,
                    ..
                } => {
                    let ids = Held::of(rat_hints.iter().map(|(id, _)| *id));
                    let lists: Vec<Held> = rat_hints.iter().map(|(_, hs)| of(hs)).collect();
                    p.push_add_rat(
                        literals(clause).ints(clause),
                        (Nat::Big(&limbs(pivot.0)), pivot.1),
                        of(hints).nats(),
                        ids.nats().zip(&lists).map(|(id, list)| (id, list.nats())),
                    )?
                }
                Action::Del { ids } => p.push_del(of(ids).nats())?,
            }
        }
        Ok(p)
    }

    /// The case in the line format of the Lean differential driver (`xtask sat-diff`): `c` and the
    /// literals `atom:0|1` of each input clause, then one line per action: `e id hints`,
    /// `r id lits ; hints`, `t id lits ; pivotAtom pivotPol ; hints ; ratId hints ; ...`,
    /// `d ids`, and `end`.
    pub fn to_lines(&self, out: &mut String) {
        use std::fmt::Write as _;
        let list = |out: &mut String, xs: &mut dyn Iterator<Item = String>| {
            for x in xs {
                out.push(' ');
                out.push_str(&x);
            }
        };
        for c in &self.cnf {
            out.push('c');
            list(out, &mut c.iter().map(|(a, b)| format!("{a}:{}", *b as u8)));
            out.push('\n');
        }
        for a in &self.proof {
            match a {
                Action::AddEmpty { id, hints } => {
                    let _ = write!(out, "e {id} ;");
                    list(out, &mut hints.iter().map(|h| h.to_string()));
                }
                Action::AddRup { id, clause, hints } => {
                    let _ = write!(out, "r {id} ;");
                    list(out, &mut clause.iter().map(|h| h.to_string()));
                    out.push_str(" ;");
                    list(out, &mut hints.iter().map(|h| h.to_string()));
                }
                Action::AddRat {
                    id,
                    clause,
                    pivot,
                    hints,
                    rat_hints,
                } => {
                    let _ = write!(out, "t {id} ;");
                    list(out, &mut clause.iter().map(|h| h.to_string()));
                    let _ = write!(out, " ; {} {} ;", pivot.0, pivot.1 as u8);
                    list(out, &mut hints.iter().map(|h| h.to_string()));
                    for (rid, hs) in rat_hints {
                        let _ = write!(out, " ; {rid}");
                        list(out, &mut hs.iter().map(|h| h.to_string()));
                    }
                }
                Action::Del { ids } => {
                    out.push('d');
                    list(out, &mut ids.iter().map(|h| h.to_string()));
                }
            }
            out.push('\n');
        }
        out.push_str("end\n");
    }
}

/// `Literal (PosFin n)`: a variable (`1..n`) and its polarity.
type Lit = (u128, bool);

/// `DefaultClause n`, as its `clause` list.
type DClause = Vec<Lit>;

/// `Assignment`'s `pos` and `neg` bits (`both` has both, `unassigned` neither).
const POS: u8 = 1;
const NEG: u8 = 2;

fn bit(pol: bool) -> u8 {
    if pol { POS } else { NEG }
}

/// `DefaultClause.ofArray ls`: the literals through a `Std.HashMap (PosFin n) Bool` made with
/// `emptyWithCapacity ls.size` (`getThenInsertIfNew?`, `toList`), its buckets replayed: `None` for
/// a variable in both polarities.
pub fn of_array(ls: &[Lit]) -> Option<DClause> {
    // `numBucketsForCapacity`, `nextPowerOfTwo`.
    let mut n = 1;
    while n < ls.len() * 4 / 3 {
        n *= 2;
    }
    let mut buckets: Vec<Vec<Lit>> = vec![Vec::new(); n];
    let mut size = 0;
    for &(v, pol) in ls {
        let b = super::check::bucket(v as u64, buckets.len()) as usize;
        if let Some(&(_, p)) = buckets[b].iter().find(|e| e.0 == v) {
            if p != pol {
                return None;
            }
            continue;
        }
        // `AssocList.cons`: the latest first.
        buckets[b].insert(0, (v, pol));
        size += 1;
        // `expandIfNecessary`.
        if size * 4 / 3 > buckets.len() {
            let mut target: Vec<Vec<Lit>> = vec![Vec::new(); buckets.len() * 2];
            for old in buckets {
                for e in old {
                    let j = super::check::bucket(e.0 as u64, target.len()) as usize;
                    target[j].insert(0, e);
                }
            }
            buckets = target;
        }
    }
    Some(buckets.into_iter().flatten().collect())
}

/// `ReduceResult`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reduced {
    EncounteredBoth,
    ToEmpty,
    ToUnit(Lit),
    ToNonunit,
}

/// `DefaultFormula n`, its `assignments` as a map (absent: `unassigned`).
struct Formula {
    clauses: Vec<Option<DClause>>,
    rup_units: Vec<Lit>,
    rat_units: Vec<Lit>,
    assignments: HashMap<u128, u8>,
}

/// The result of `performRupCheck`: `(derivedLits, derivedEmpty, encounteredError)`.
type RupCheck = (Vec<Lit>, bool, bool);

impl Formula {
    /// `DefaultFormula.ofArray clauses`.
    fn of_array(clauses: Vec<Option<DClause>>) -> Formula {
        let mut assignments = HashMap::new();
        for c in clauses.iter().flatten() {
            if let [(v, pol)] = c[..] {
                *assignments.entry(v).or_insert(0) |= bit(pol);
            }
        }
        Formula {
            clauses,
            rup_units: Vec::new(),
            rat_units: Vec::new(),
            assignments,
        }
    }

    /// `assignments[v]`.
    fn get(&self, v: u128) -> u8 {
        self.assignments.get(&v).copied().unwrap_or(0)
    }

    /// `assignments.modify v (addAssignment pol)`.
    fn add(&mut self, v: u128, pol: bool) {
        *self.assignments.entry(v).or_insert(0) |= bit(pol);
    }

    /// `assignments.modify v (removeAssignment pol)`.
    fn remove(&mut self, v: u128, pol: bool) {
        *self.assignments.entry(v).or_insert(0) &= !bit(pol);
    }

    /// `insert f c`.
    fn insert(&mut self, c: DClause) {
        if let [(v, pol)] = c[..] {
            self.add(v, pol);
        }
        self.clauses.push(Some(c));
    }

    /// `deleteOne f id`: whether `clauses[id]!` was out of bounds (Lean panics there).
    fn delete_one(&mut self, id: u128) -> bool {
        let Some(slot) = usize::try_from(id)
            .ok()
            .and_then(|i| self.clauses.get_mut(i))
        else {
            return true;
        };
        if let Some(c) = slot.take()
            && let [(v, pol)] = c[..]
        {
            self.remove(v, pol);
        }
        false
    }

    /// `insertUnit` over `ls` into the rup units (`rat` false) or the rat units: whether one met
    /// the other polarity (`foundContradiction`).
    fn insert_units(&mut self, ls: &[Lit], rat: bool) -> bool {
        let mut found = false;
        for &(v, pol) in ls {
            let cur = self.get(v);
            if cur & bit(pol) != 0 {
                continue;
            }
            if rat {
                self.rat_units.push((v, pol));
            } else {
                self.rup_units.push((v, pol));
            }
            self.add(v, pol);
            found = found || cur != 0;
        }
        found
    }

    /// `clearRupUnits` (`rat` false) or `clearRatUnits`.
    fn clear_units(&mut self, rat: bool) {
        let units = if rat {
            std::mem::take(&mut self.rat_units)
        } else {
            std::mem::take(&mut self.rup_units)
        };
        for (v, pol) in units {
            self.remove(v, pol);
        }
    }

    /// `restoreAssignments assignments derivedLits`.
    fn restore(&mut self, derived: &[Lit]) {
        for &(v, pol) in derived {
            self.remove(v, pol);
        }
    }

    /// `c.reduce assignments`.
    fn reduce(&self, c: &[Lit]) -> Reduced {
        c.iter().fold(Reduced::ToEmpty, |acc, &(v, pol)| {
            let a = self.get(v);
            match acc {
                Reduced::EncounteredBoth => Reduced::EncounteredBoth,
                Reduced::ToEmpty => match a {
                    POS if pol => Reduced::ToUnit((v, pol)),
                    POS => Reduced::ToEmpty,
                    NEG if !pol => Reduced::ToUnit((v, pol)),
                    NEG => Reduced::ToEmpty,
                    0 => Reduced::ToUnit((v, pol)),
                    _ => Reduced::EncounteredBoth,
                },
                Reduced::ToUnit(u) => match a {
                    POS if pol => Reduced::ToNonunit,
                    POS => Reduced::ToUnit(u),
                    NEG if !pol => Reduced::ToNonunit,
                    NEG => Reduced::ToUnit(u),
                    0 => Reduced::ToNonunit,
                    _ => Reduced::EncounteredBoth,
                },
                Reduced::ToNonunit => Reduced::ToNonunit,
            }
        })
    }

    /// `performRupCheck f rupHints` (`confirmRupHint` folded over the hints).
    fn rup_check(&mut self, hints: &[u128]) -> RupCheck {
        let (mut derived, mut empty, mut error) = (Vec::new(), false, false);
        for &id in hints {
            if error || empty {
                continue;
            }
            let c = usize::try_from(id)
                .ok()
                .and_then(|i| self.clauses.get(i))
                .cloned()
                .flatten();
            match c {
                Some(c) => match self.reduce(&c) {
                    Reduced::EncounteredBoth | Reduced::ToEmpty => empty = true,
                    Reduced::ToUnit((v, pol)) => {
                        if self.get(v) & bit(pol) == 0 {
                            self.add(v, pol);
                            derived.insert(0, (v, pol));
                        }
                    }
                    Reduced::ToNonunit => error = true,
                },
                None => error = true,
            }
        }
        (derived, empty, error)
    }

    /// `performRupAdd f c rupHints`.
    fn rup_add(&mut self, c: DClause, hints: &[u128]) -> bool {
        let neg: Vec<Lit> = c.iter().map(|&(v, p)| (v, !p)).collect();
        if self.insert_units(&neg, false) {
            self.clear_units(false);
            self.insert(c);
            return true;
        }
        let (derived, empty, error) = self.rup_check(hints);
        if error || !empty {
            return false;
        }
        self.restore(&derived);
        self.clear_units(false);
        self.insert(c);
        true
    }

    /// `performRatCheck f negPivot ratHint`.
    fn rat_check(&mut self, neg_pivot: Lit, id: u128, hints: &[u128]) -> bool {
        let c = usize::try_from(id)
            .ok()
            .and_then(|i| self.clauses.get(i))
            .cloned()
            .flatten();
        let Some(mut c) = c else {
            return false;
        };
        // `c.delete negPivot`: `List.erase`.
        if let Some(i) = c.iter().position(|&l| l == neg_pivot) {
            c.remove(i);
        }
        let neg: Vec<Lit> = c.iter().map(|&(v, p)| (v, !p)).collect();
        if self.insert_units(&neg, true) {
            self.clear_units(true);
            return true;
        }
        let (derived, empty, error) = self.rup_check(hints);
        self.restore(&derived);
        self.clear_units(true);
        !error && empty
    }

    /// `performRatAdd f c pivot rupHints ratHints`.
    fn rat_add(
        &mut self,
        c: DClause,
        pivot: Lit,
        hints: &[u128],
        rat_hints: &[(u128, Vec<u128>)],
    ) -> bool {
        let neg_pivot = (pivot.0, !pivot.1);
        // `ratHintsExhaustive`.
        let indices: Vec<u128> = (0..self.clauses.len())
            .filter(|&i| {
                self.clauses[i]
                    .as_ref()
                    .is_some_and(|c| c.contains(&neg_pivot))
            })
            .map(|i| i as u128)
            .collect();
        let hinted: Vec<u128> = rat_hints.iter().map(|h| h.0).collect();
        if indices != hinted {
            return false;
        }
        let neg: Vec<Lit> = c.iter().map(|&(v, p)| (v, !p)).collect();
        if self.insert_units(&neg, false) {
            return false;
        }
        let (derived, empty, error) = self.rup_check(hints);
        if error || empty {
            return false;
        }
        for (id, hs) in rat_hints {
            if !self.rat_check(neg_pivot, *id, hs) {
                return false;
            }
        }
        self.restore(&derived);
        self.clear_units(false);
        self.insert(c);
        true
    }
}

/// `intToLiteral`: `±v` with `v` in `1..n`.
fn int_to_literal(i: i128, n: u128) -> Option<Lit> {
    let v = i.unsigned_abs();
    (v < n && i != 0).then_some((v, i > 0))
}

/// What a step converts to (`intActionToDefaultClauseAction`): `None` skips it.
enum Step<'a> {
    Empty(&'a [u128]),
    Rup(DClause, &'a [u128]),
    Rat(DClause, Lit, &'a [u128], &'a [(u128, Vec<u128>)]),
    Del(&'a [u128]),
}

fn convert(action: &Action, n: u128) -> Option<Step<'_>> {
    let clause = |c: &[i128]| -> Option<DClause> {
        let lits: Option<Vec<Lit>> = c.iter().map(|&i| int_to_literal(i, n)).collect();
        of_array(&lits?)
    };
    Some(match action {
        Action::AddEmpty { hints, .. } => Step::Empty(hints),
        Action::AddRup {
            clause: c, hints, ..
        } => Step::Rup(clause(c)?, hints),
        Action::AddRat {
            clause: c,
            pivot,
            hints,
            rat_hints,
            ..
        } => {
            // `natLiteralToPosFinLiteral`.
            if pivot.0 >= n || pivot.0 == 0 {
                return None;
            }
            Step::Rat(clause(c)?, *pivot, hints, rat_hints)
        }
        Action::Del { ids } => Step::Del(ids),
    })
}

/// What [`check_counting`] finds: Lean's verdict and the deletions that panicked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checked {
    pub valid: bool,
    pub out_of_bounds_deletes: u64,
}

/// `Std.Tactic.BVDecide.LRAT.check proof cnf`, by the model.
pub fn check(case: &Case) -> bool {
    check_counting(case).valid
}

/// [`check`], with the deletions of an index past the clauses counted.
pub fn check_counting(case: &Case) -> Checked {
    // `CNF.convertLRAT`: `numLiterals + 1` variables, the input atoms lifted by one (`CNF.lift`).
    let n = case
        .cnf
        .iter()
        .flatten()
        .map(|l| l.0 + 1)
        .max()
        .unwrap_or(0)
        + 1;
    let mut clauses = vec![None];
    for c in &case.cnf {
        let lits: Vec<Lit> = c.iter().map(|&(a, p)| (a + 1, p)).collect();
        clauses.push(of_array(&lits));
    }
    let mut f = Formula::of_array(clauses);
    let mut out_of_bounds_deletes = 0;
    let mut valid = false;
    // `compactLratChecker.go`.
    for action in &case.proof {
        let Some(step) = convert(action, n) else {
            continue;
        };
        match step {
            Step::Empty(hints) => {
                valid = f.rup_add(Vec::new(), hints);
                break;
            }
            Step::Rup(c, hints) => {
                if !f.rup_add(c, hints) {
                    break;
                }
            }
            Step::Rat(c, pivot, hints, rat_hints) => {
                if c.contains(&pivot) && !f.rat_add(c, pivot, hints, rat_hints) {
                    break;
                }
            }
            Step::Del(ids) => {
                for &id in ids {
                    out_of_bounds_deletes += f.delete_one(id) as u64;
                }
            }
        }
    }
    Checked {
        valid,
        out_of_bounds_deletes,
    }
}
