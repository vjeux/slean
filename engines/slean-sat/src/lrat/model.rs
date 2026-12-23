//! A reference model of Lean v4.36.0's `Std.Tactic.BVDecide.LRAT.check`, written as directly as
//! possible from its Lean source (src/Std/Tactic/BVDecide/LRAT/Internal/*.lean; Copyright (c)
//! 2026 Lean FRO, LLC, Apache 2.0): the formula as an array of optional clauses, the assignment as
//! a hash map rebuilt for each step, numbers wide enough for big ids and atoms. It exists to test
//! the flat checker against (differential tests and fuzzing) and to describe test cases: [`Case`]
//! encodes into a [`Problem`] and prints as the input of the Lean differential driver.

use super::numbers::{Int, Nat};
use super::problem::{Problem, Unsupported};
use std::collections::{HashMap, HashSet};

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

impl Action {
    /// Pushes the step to `p`.
    pub fn encode(&self, p: &mut Problem) -> Result<(), Unsupported> {
        let of = |ns: &[u128]| Held::of(ns.iter().copied());
        let literals = |clause: &[i128]| Held::of(clause.iter().map(|i| i.unsigned_abs()));
        match self {
            Action::AddEmpty { hints, .. } => p.push_add_empty(of(hints).nats()),
            Action::AddRup { clause, hints, .. } => {
                let (literals, hints) = (literals(clause), of(hints));
                p.push_add_rup(literals.ints(clause), hints.nats())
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
                let groups = ids.nats().zip(rat_hints).zip(&lists);
                let (literals, hints) = (literals(clause), of(hints));
                p.push_add_rat(
                    literals.ints(clause),
                    (Nat::Big(&limbs(pivot.0)), pivot.1),
                    hints.nats(),
                    groups.map(|((id, (_, hs)), list)| {
                        // (its key: the first group with its hints)
                        let key = rat_hints.iter().position(|(_, first)| first == hs);
                        (id, key, list.nats())
                    }),
                )
            }
            Action::Del { ids } => p.push_del(of(ids).nats()),
        }
    }
}

impl Case {
    /// The case as a flat [`Problem`] (numbers beyond 64 bits become Lean's big numbers).
    pub fn encode(&self) -> Result<Problem, Unsupported> {
        let mut p = self.encode_formula()?;
        self.proof.iter().try_for_each(|a| a.encode(&mut p))?;
        Ok(p)
    }

    /// The formula alone: what clauses have in common held once, all of it, their atoms or their signs.
    pub fn encode_formula(&self) -> Result<Problem, Unsupported> {
        use std::collections::HashMap;
        let mut p = Problem::new();
        let (mut whole, mut over, mut signed) = (HashMap::new(), HashMap::new(), HashMap::new());
        for c in &self.cnf {
            let (atoms, signs): (Vec<u128>, Vec<bool>) = c.iter().copied().unzip();
            if let Some(&held) = whole.get(c) {
                p.push_same_clause(held)?;
                continue;
            }
            let held = match over.get(&atoms) {
                Some(&of) => {
                    let signs = match signed.get(&signs) {
                        Some(&held) => held,
                        None => {
                            let held = p.push_signs(signs.iter().copied())?;
                            *signed.entry(signs).or_insert(held)
                        }
                    };
                    p.push_signed_clause(of, signs)?
                }
                None => {
                    let lits: Vec<_> = c.iter().map(|&(a, b)| (limbs(a), b)).collect();
                    let held =
                        p.push_formula_clause(lits.iter().map(|(a, b)| (Nat::Big(a), *b)))?;
                    *over.entry(atoms).or_insert(held)
                }
            };
            whole.insert(c, held);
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

/// `Internal.State`: the formula, with deleted clauses as `None`.
struct State {
    formula: Vec<Option<Clause>>,
}

/// `PropagateResult`.
enum Propagated {
    Conflict,
    Extended(HashMap<u128, bool>),
    Error,
}

impl State {
    /// `State.get? idx = formula.getD (idx - 1) none`.
    fn get(&self, idx: u128) -> Option<&Clause> {
        let i = idx.saturating_sub(1);
        usize::try_from(i)
            .ok()
            .and_then(|i| self.formula.get(i))
            .and_then(|c| c.as_ref())
    }

    /// `State.propagateHints`.
    fn propagate_hints(&self, assign: HashMap<u128, bool>, hints: &[u128]) -> Propagated {
        let mut assign = assign;
        for &hint_idx in hints {
            let Some(hint_clause) = self.get(hint_idx) else {
                return Propagated::Error;
            };
            let mut unit: Option<u128> = None;
            for &(atom, pol) in hint_clause {
                match assign.get(&atom) {
                    Some(&value) => {
                        if value == pol {
                            match unit {
                                Some(u) => {
                                    if u == atom {
                                        continue;
                                    } else {
                                        return Propagated::Error;
                                    }
                                }
                                None => unit = Some(atom),
                            }
                        } else {
                            let is_unit = unit == Some(atom);
                            if is_unit {
                                return Propagated::Error;
                            }
                        }
                    }
                    None => match unit {
                        None => {
                            unit = Some(atom);
                            assign.insert(atom, pol);
                        }
                        Some(_) => return Propagated::Error,
                    },
                }
            }
            if unit.is_none() {
                return Propagated::Conflict;
            }
        }
        Propagated::Extended(assign)
    }

    /// `State.checkPropagate`.
    fn check_propagate(&self, assign: HashMap<u128, bool>, hints: &[u128]) -> bool {
        matches!(self.propagate_hints(assign, hints), Propagated::Conflict)
    }

    /// `State.checkRup`.
    fn check_rup(&self, clause: &Clause, hints: &[u128]) -> bool {
        match of_clause(clause) {
            None => true,
            Some(a) => self.check_propagate(a, hints),
        }
    }

    /// `State.all p`: `p (i + 1) c` for every live clause `c` at index `i`.
    fn all(&self, p: impl Fn(u128, &Clause) -> bool) -> bool {
        self.formula
            .iter()
            .enumerate()
            .all(|(i, c)| c.as_ref().is_none_or(|c| p(i as u128 + 1, c)))
    }

    /// `State.checkRat`.
    fn check_rat(
        &self,
        clause: &Clause,
        pivot: Literal,
        rup_hints: &[u128],
        rat_hints: &[(u128, Vec<u128>)],
    ) -> bool {
        if !clause.contains(&pivot) {
            return false;
        }
        let Some(assign) = of_clause(clause) else {
            return true;
        };
        match self.propagate_hints(assign, rup_hints) {
            Propagated::Conflict => true,
            Propagated::Error => false,
            Propagated::Extended(assign) => {
                let neg_pivot = (pivot.0, !pivot.1);
                // `checkRatHintsExhaustive`
                let set: HashSet<u128> = rat_hints.iter().map(|x| x.0).collect();
                if !self.all(|idx, c| !c.contains(&neg_pivot) || set.contains(&idx)) {
                    return false;
                }
                rat_hints.iter().all(|(idx, hints)| match self.get(*idx) {
                    Some(c) => match extend_of_clause_without(&assign, c, neg_pivot) {
                        Some(a) => self.check_propagate(a, hints),
                        None => true,
                    },
                    None => false,
                })
            }
        }
    }
}

/// `Assignment.ofClause`: the assignment falsifying `clause`, `None` if it has a literal in both
/// polarities.
fn of_clause(clause: &Clause) -> Option<HashMap<u128, bool>> {
    let mut assign = HashMap::new();
    for &(atom, pol) in clause {
        if let Some(&value) = assign.get(&atom) {
            if value == pol {
                return None;
            }
        } else {
            assign.insert(atom, !pol);
        }
    }
    Some(assign)
}

/// `Assignment.extendOfClauseWithout`.
fn extend_of_clause_without(
    assign: &HashMap<u128, bool>,
    c: &Clause,
    lit: Literal,
) -> Option<HashMap<u128, bool>> {
    let mut new_assign = assign.clone();
    for &l in c {
        if l == lit {
            continue;
        }
        if let Some(&value) = new_assign.get(&l.0) {
            if value == l.1 {
                return None;
            }
        } else {
            new_assign.insert(l.0, !l.1);
        }
    }
    Some(new_assign)
}

/// `check.convertClause`.
pub fn convert_clause(clause: &[i128]) -> Clause {
    clause
        .iter()
        .filter_map(|&i| {
            if i > 0 {
                Some((i.unsigned_abs() - 1, true))
            } else if i < 0 {
                Some((i.unsigned_abs() - 1, false))
            } else {
                None
            }
        })
        .collect()
}

/// `Std.Tactic.BVDecide.LRAT.check proof cnf`, by the model.
pub fn check(case: &Case) -> bool {
    let mut state = State {
        formula: case.cnf.iter().cloned().map(Some).collect(),
    };
    for step in &case.proof {
        match step {
            Action::AddEmpty { hints, .. } => return state.check_rup(&Vec::new(), hints),
            Action::AddRup { clause, hints, .. } => {
                let clause = convert_clause(clause);
                if state.check_rup(&clause, hints) {
                    state.formula.push(Some(clause));
                } else {
                    return false;
                }
            }
            Action::AddRat {
                clause,
                pivot,
                hints,
                rat_hints,
                ..
            } => {
                let clause = convert_clause(clause);
                if state.check_rat(
                    &clause,
                    (pivot.0.saturating_sub(1), pivot.1),
                    hints,
                    rat_hints,
                ) {
                    state.formula.push(Some(clause));
                } else {
                    return false;
                }
            }
            Action::Del { ids } => {
                for &id in ids {
                    // `deleteOne`: `formula.setIfInBounds (idx - 1) none`.
                    if let Ok(i) = usize::try_from(id.saturating_sub(1))
                        && let Some(c) = state.formula.get_mut(i)
                    {
                        *c = None;
                    }
                }
            }
        }
    }
    false
}
