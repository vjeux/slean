//! An LRAT proof held as it was read, and `LRAT.trim` (src/Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean, Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0): the steps that the empty clause depends on, renumbered without gaps, each clause deleted after its
//! last use.

use super::numbers::Numbers;
use super::parse::{Groups, Reject, Sink, Step, parse};
use super::problem::Unsupported;
use slean_base::hash::table::FxHashMap;

/// `Array IntAction` in flat buffers, with what its big numbers are.
#[derive(Clone, Debug, Default)]
pub struct Proof {
    pub numbers: Numbers,
    steps: Vec<Held>,
    literals: Vec<i64>,
    ids: Vec<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Empty,
    Rup,
    Rat { positive: bool },
    Del,
}

/// A step: each of its lists begins where the one before it ends, and ends here.
#[derive(Clone, Copy, Debug)]
struct Held {
    kind: Kind,
    id: u64,
    /// The pivot's atom.
    pivot: u64,
    clause: usize,
    hints: usize,
    groups: usize,
}

impl Sink for Proof {
    fn step(&mut self, step: Step<'_>, _: &Numbers) -> Result<(), Unsupported> {
        let (kind, pivot, deleted): (_, _, &[u64]) = match step {
            Step::AddEmpty { .. } => (Kind::Empty, 0, &[]),
            Step::AddRup { .. } => (Kind::Rup, 0, &[]),
            Step::AddRat {
                pivot: (pivot, positive),
                ..
            } => (Kind::Rat { positive }, pivot, &[]),
            Step::Del { ids } => (Kind::Del, 0, ids),
        };
        let added = step.added().unwrap_or((0, &[], deleted, Groups(&[])));
        let (id, clause, hints, groups) = added;
        self.literals.extend_from_slice(clause);
        self.ids.extend_from_slice(hints);
        let hints = self.ids.len();
        self.ids.extend_from_slice(groups.0);
        self.steps.push(Held {
            kind,
            id,
            pivot,
            clause: self.literals.len(),
            hints,
            groups: self.ids.len(),
        });
        Ok(())
    }
}

impl Proof {
    /// `LRAT.parseLRATProof input`.
    pub fn parse(input: &[u8]) -> Result<Proof, Reject> {
        let mut proof = Proof::default();
        proof.numbers = parse(input, &mut proof)?;
        Ok(proof)
    }

    /// `proof.size`.
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// `proof[i]`.
    #[inline]
    fn step(&self, i: usize) -> Step<'_> {
        let s = self.steps[i];
        let (clause, ids) = match i.checked_sub(1) {
            Some(before) => (self.steps[before].clause, self.steps[before].groups),
            None => (0, 0),
        };
        let (id, clause) = (s.id, &self.literals[clause..s.clause]);
        let hints = &self.ids[ids..s.hints];
        match s.kind {
            Kind::Empty => Step::AddEmpty { id, hints },
            Kind::Rup => Step::AddRup { id, clause, hints },
            Kind::Rat { positive } => Step::AddRat {
                id,
                clause,
                pivot: (s.pivot, positive),
                hints,
                groups: Groups(&self.ids[s.hints..s.groups]),
            },
            Kind::Del => Step::Del { ids: hints },
        }
    }

    /// Each step into `sink`.
    pub fn each(&self, sink: &mut impl Sink) -> Result<(), Unsupported> {
        (0..self.len()).try_for_each(|i| sink.step(self.step(i), &self.numbers))
    }

    /// `LRAT.trim proof` into `sink`: how many steps. Lean's code reads its tables with `!`, and on a proof that no solver
    /// writes goes on with a default after a panic: `panicked` is told the message of each.
    pub fn trim(
        &self,
        sink: &mut impl Sink,
        panicked: &mut dyn FnMut(&'static str),
    ) -> Result<usize, Reject> {
        let mut added = (0..self.len()).filter(|&i| self.steps[i].kind != Kind::Del);
        // `findInitialId` and `findEmptyId`
        let Some(first) = added.next() else {
            let what = "LRAT proof doesn't contain a proper first proof step.";
            return Err(Reject::Lean(what.to_string()));
        };
        let Some(empty) = self.steps.iter().rfind(|s| s.kind == Kind::Empty) else {
            let what = "LRAT proof doesn't contain the empty clause.";
            return Err(Reject::Lean(what.to_string()));
        };
        let steps = ById::of(self, std::iter::once(first).chain(added));
        let first = self.steps[first].id;
        let clauses = usize::try_from(first).ok();
        let clauses = clauses.and_then(|n| n.checked_add(steps.len()));
        let clauses = clauses.filter(|&n| n <= isize::MAX as usize / 8);
        let mut t = Trimming {
            first,
            used: vec![false; steps.len()],
            mapped: vec![0; steps.len()],
            last_use: vec![-1; clauses.ok_or(Unsupported("2^60 clauses"))?],
            panicked,
        };
        t.analyse(empty.id, |id| Some(self.step(steps.get(id)?)));

        // `mapping`: the used steps up to the empty clause
        let (mut trimmed, mut next) = (0, first);
        let (mut mapped_hints, mut mapped_groups) = (Vec::new(), Vec::new());
        let mut deleted: Vec<u64> = Vec::new();
        for id in first..=empty.id {
            if !t.is_used(id) {
                continue;
            }
            let i = t.index(id);
            t.mapped[i] = next;
            let step = steps.get(id).map(|i| self.step(i)).unwrap_or_else(|| {
                (t.panicked)("PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none");
                // (`Inhabited IntAction`)
                Step::AddEmpty { id: 0, hints: &[] }
            });
            let (of_step, _, hints, groups) = step.added().expect("a deletion has no id");
            deleted.clear();
            if id != empty.id && !matches!(step, Step::AddEmpty { .. }) {
                let mut hint = |h: u64| {
                    if t.last_use(h) == id as i64 {
                        deleted.push(h);
                    }
                };
                hints.iter().for_each(|&h| hint(h));
                for (group, hints) in groups {
                    hint(group);
                    hints.iter().for_each(|&h| hint(h));
                }
            }
            // `mapStep`
            let id = t.map(of_step);
            mapped_hints.clear();
            mapped_hints.extend(hints.iter().map(|&h| t.map(h)));
            mapped_groups.clear();
            for (group, hints) in groups {
                mapped_groups.extend([t.map(group), hints.len() as u64]);
                mapped_groups.extend(hints.iter().map(|&h| t.map(h)));
            }
            let hints = &mapped_hints[..];
            let new = match step {
                Step::AddRup { clause, .. } => Step::AddRup { id, clause, hints },
                Step::AddRat { clause, pivot, .. } => Step::AddRat {
                    id,
                    clause,
                    pivot,
                    hints,
                    groups: Groups(&mapped_groups),
                },
                _ => Step::AddEmpty { id, hints },
            };
            sink.step(new, &self.numbers)?;
            trimmed += 1;
            if !deleted.is_empty() {
                deleted.iter_mut().for_each(|h| *h = t.map(*h));
                sink.step(Step::Del { ids: &deleted }, &self.numbers)?;
                trimmed += 1;
            }
            next += 1;
        }
        Ok(trimmed)
    }
}

/// `State.proof`: the last step of each id. (The words of ids past 2^62 may go up by one where the ids don't. There is no
/// room for a table of so many clauses, so nobody asks for one of them.)
enum ById {
    /// The ids go up by one from the first, as a solver's do: the steps in order.
    InARow {
        first: u64,
        steps: Vec<usize>,
    },
    Any(FxHashMap<u64, usize>),
}

impl ById {
    fn of(proof: &Proof, added: impl Iterator<Item = usize>) -> ById {
        let steps: Vec<usize> = added.collect();
        let id = |i: usize| proof.steps[i].id;
        if steps.windows(2).all(|two| id(two[1]) == id(two[0]) + 1) {
            let first = id(steps[0]);
            return ById::InARow { first, steps };
        }
        ById::Any(steps.into_iter().map(|i| (id(i), i)).collect())
    }

    /// `proof.size`.
    fn len(&self) -> usize {
        match self {
            ById::InARow { steps, .. } => steps.len(),
            ById::Any(steps) => steps.len(),
        }
    }

    /// `proof[id]?`.
    #[inline]
    fn get(&self, id: u64) -> Option<usize> {
        match self {
            ById::InARow { first, steps } => {
                let i = usize::try_from(id.checked_sub(*first)?).ok()?;
                steps.get(i).copied()
            }
            ById::Any(steps) => steps.get(&id).copied(),
        }
    }
}

/// `trim.Context` and what of `trim.State` changes. (An id past 2^62, whose word isn't the number, is past the end of each
/// table, as the number is.)
struct Trimming<'a> {
    /// `initialId`.
    first: u64,
    /// Of each id from `first` on, whether the empty clause depends on it.
    used: Vec<bool>,
    /// Of each id from `first` on, the id in the trimmed proof, 0 before it has one.
    mapped: Vec<u64>,
    /// Of each clause, the last step that uses it, or -1.
    last_use: Vec<i64>,
    panicked: &'a mut dyn FnMut(&'static str),
}

/// What `as[i]!` and `as.set! i a` of an array say past its end (lean.h).
const PAST_ARRAY: &str = "Error: index out of bounds";

/// The same of a `ByteArray`'s `bs[i]!`.
const PAST_BYTES: &str = "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds";

impl Trimming<'_> {
    /// `M.idIndex id`.
    #[inline]
    fn index(&self, id: u64) -> usize {
        id.saturating_sub(self.first) as usize
    }

    /// `M.isUsed id`.
    #[inline]
    fn is_used(&mut self, id: u64) -> bool {
        match self.used.get(self.index(id)) {
            Some(&used) => used,
            None => {
                (self.panicked)(PAST_BYTES);
                false
            }
        }
    }

    /// `M.markUsed id`: a clause of the formula isn't trimmed.
    #[inline]
    fn mark_used(&mut self, id: u64) {
        let i = self.index(id);
        if let Some(used) = self.used.get_mut(i)
            && id >= self.first
        {
            *used = true;
        }
    }

    /// `M.updateLastUse hint user`.
    #[inline]
    fn update_last_use(&mut self, hint: u64, user: u64) {
        match self.last_use.get_mut(hint as usize) {
            Some(last) => *last = (*last).max(user as i64),
            None => {
                // (read, and written)
                (self.panicked)(PAST_ARRAY);
                (self.panicked)(PAST_ARRAY);
            }
        }
    }

    /// `lastUse[hint]!`.
    #[inline]
    fn last_use(&mut self, hint: u64) -> i64 {
        match self.last_use.get(hint as usize) {
            Some(&last) => last,
            None => {
                (self.panicked)(PAST_ARRAY);
                0
            }
        }
    }

    /// `M.mapIdent id`.
    #[inline]
    fn map(&mut self, id: u64) -> u64 {
        if id < self.first {
            return id;
        }
        match self.mapped.get(self.index(id)) {
            Some(&new) => new,
            None => {
                (self.panicked)(PAST_ARRAY);
                0
            }
        }
    }

    /// `useAnalysis`: from the empty clause up, depth first.
    fn analyse<'p>(&mut self, empty: u64, step: impl Fn(u64) -> Option<Step<'p>>) {
        let mut worklist = vec![empty];
        while let Some(id) = worklist.pop() {
            if self.is_used(id) {
                continue;
            }
            self.mark_used(id);
            match step(id) {
                None | Some(Step::Del { .. }) => {}
                Some(Step::AddEmpty { hints, .. } | Step::AddRup { hints, .. }) => {
                    hints.iter().for_each(|&h| self.update_last_use(h, id));
                    worklist.extend(hints);
                }
                Some(Step::AddRat { hints, groups, .. }) => {
                    // (Lean does this twice.)
                    for h in hints.iter().chain(hints) {
                        self.update_last_use(*h, id);
                    }
                    for (group, hints) in groups {
                        for h in std::iter::once(&group).chain(hints) {
                            self.update_last_use(*h, id);
                            worklist.push(*h);
                        }
                    }
                    worklist.extend(hints);
                }
            }
        }
    }
}
