//! The flat encoding of an LRAT problem: the clauses and the proof in two `u32` buffers.
//!
//! Literals are `2 * atom + polarity` (polarity `1` is positive), the atom by its number in the buffer
//! ([`Problem::atom`]). A clause is a record `[len, lit...]`, or `[SAME, of, signs]`: the literals of the
//! record at `of` with the signs at `signs`, `[len, bits...]`. The proof's steps:
//! - `[TAG_EMPTY, nh, hint...]`: add the empty clause;
//! - `[TAG_RUP, nc, lit..., nh, hint...]`: add a clause by reverse unit propagation;
//! - `[TAG_RAT, nc, lit..., pivot, nh, hint..., ng, group...]`: add a clause by RAT; a group is
//!   `[id, nh, hint...]`, or `[id, SAME, at]` with the hints of the group whose `nh` is at `at` words from
//!   the first group ([`group`]);
//! - `[TAG_DEL, n, id...]`: delete clauses.
//!
//! What a problem takes here is less than Lean's checker is given and keeps, whatever of it is shared: a
//! clause that is several of the formula's is held once ([`Problem::push_same_clause`]), and so are the
//! atoms of several clauses, their signs ([`Problem::push_signed_clause`]) and the hints of several
//! groups; the room of deleted clauses is used again ([`Clauses::push`]); and a proof can be checked as
//! it is read ([`super::Checker::steps`]). A word here is 8 bytes or more of Lean's objects.

use super::numbers::{self, Int, Nat, Numbers};
use super::parse::{Sink, Step};
use slean_base::hash::table::FxHashMap;

/// The largest number of an atom. Literals are `2 * atom + polarity`, which keeps the two largest
/// `u32`s free to stand for no literal at all ([`NO_LIT`] and its negation).
const MAX_ATOM: usize = (1 << 31) - 2;

/// Atoms below this are their own numbers, unless a problem says otherwise ([`Problem::with_atoms`]). The
/// checker keeps a byte for every number up to the largest.
const OWN_NUMBERS: usize = 1 << 24;

/// A pivot no clause can contain.
pub(crate) const NO_LIT: u32 = u32::MAX;

pub(crate) const TAG_EMPTY: u32 = 0;
pub(crate) const TAG_RUP: u32 = 1;
pub(crate) const TAG_RAT: u32 = 2;
pub(crate) const TAG_DEL: u32 = 3;

/// In the place of a RAT group's number of hints, or of a clause's length: they are another's.
const SAME: u32 = u32::MAX;

/// The RAT group at `g` in `groups`: the id of the clause it is for, its hints, and where the next one is.
#[inline]
pub(super) fn group(groups: &[u32], g: usize) -> (u32, &[u32], usize) {
    let list = |at: usize| &groups[at + 1..at + 1 + groups[at] as usize];
    match groups[g + 1] {
        SAME => (groups[g], list(groups[g + 2] as usize), g + 3),
        n => (groups[g], list(g + 1), g + 2 + n as usize),
    }
}

/// Why a problem cannot be held: 2^31 atoms, 2^32 clauses, or 2^32 literals and clauses at one time, atoms
/// and signs that clauses share counted once. The verdict is then unknown, and a caller must give none: a proof can use
/// a `false` as well as a `true` (spec 028 FR3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported(pub &'static str);

/// An encoded LRAT problem (see the module documentation), built with the `push_*` methods; after one of
/// them returns [`Unsupported`], the problem is incomplete and must not be checked.
#[derive(Clone, Debug, Default)]
pub struct Problem {
    pub(super) clauses: Clauses,
    pub(super) proof: Vec<u32>,
    /// One more than the largest number of an atom.
    pub(super) atoms: usize,
    /// Atoms below this are their own numbers. The others get the next free ones, from here on: `renamed`
    /// by the atom, `renamed_big` by its limbs past 64 bits.
    own_numbers: usize,
    renamed: FxHashMap<u64, u32>,
    renamed_big: FxHashMap<Box<[u64]>, u32>,
    /// The number of proof steps pushed.
    steps: usize,
}

/// Lean's `State.formula`: every clause so far, input then added, by number minus one, their records in
/// one arena (only clauses, so hint clauses are read from dense memory).
#[derive(Clone, Debug, Default)]
pub(super) struct Clauses {
    arena: Vec<u32>,
    /// The position of each clause's record, or [`DEAD`] once deleted (`Option.none` in Lean's
    /// array).
    starts: Vec<u32>,
    /// The size of the arena at which the records of deleted clauses are looked for.
    sweep_at: usize,
}

/// The size of an arena in which no other record can start.
const FULL: usize = DEAD as usize;

/// An arena smaller than this keeps its deleted clauses.
const SWEPT: usize = if cfg!(test) { 16 } else { 1 << 24 };

/// A deleted clause's entry in [`Clauses::starts`]: no record starts there.
pub(super) const DEAD: u32 = u32::MAX;

impl Clauses {
    /// The literals of the clause at `start`; `scratch` is for those that no record holds so.
    #[inline(always)]
    pub(super) fn record<'a>(&'a self, start: u32, scratch: &'a mut Vec<u32>) -> &'a [u32] {
        let s = start as usize;
        match self.arena[s] {
            SAME => {
                self.signed(s, scratch);
                scratch
            }
            n => &self.arena[s + 1..s + 1 + n as usize],
        }
    }

    /// The list at `at`.
    fn list(&self, at: u32) -> &[u32] {
        let at = at as usize;
        &self.arena[at + 1..at + 1 + self.arena[at] as usize]
    }

    /// The literals of the clause at `s`, another's with signs of its own, into `lits`.
    #[cold]
    fn signed(&self, s: usize, lits: &mut Vec<u32>) {
        let (of, signs) = (self.list(self.arena[s + 1]), self.list(self.arena[s + 2]));
        let signs = signs.iter().flat_map(|w| (0..32).map(move |i| w >> i & 1));
        lits.clear();
        lits.extend(of.iter().zip(signs).map(|(l, sign)| l & !1 | sign));
    }

    /// Where each clause's record is ([`Clauses::record`]), or [`DEAD`].
    #[inline(always)]
    pub(super) fn starts(&self) -> &[u32] {
        &self.starts
    }

    /// `State.get? id`: the live clause `id` names (`formula.getD (id - 1) none`, so id `0` names
    /// clause `1`).
    #[inline(always)]
    pub(super) fn get<'a>(&'a self, id: u32, scratch: &'a mut Vec<u32>) -> Option<&'a [u32]> {
        match self.starts.get(id.saturating_sub(1) as usize) {
            Some(&s) if s != DEAD => Some(self.record(s, scratch)),
            _ => None,
        }
    }

    /// `State.deleteOne id`: `formula.setIfInBounds (id - 1) none`.
    pub(super) fn delete(&mut self, id: u32) {
        if let Some(s) = self.starts.get_mut(id.saturating_sub(1) as usize) {
            *s = DEAD;
        }
    }

    /// `State.add`: the clause takes the next number. (No [`Held`] is good after it: records move when
    /// deleted ones leave.)
    pub(super) fn push(&mut self, clause: &[u32]) -> Result<(), Unsupported> {
        if self.arena.len() + clause.len() >= self.sweep_at {
            self.sweep();
        }
        let at = self.arena.len();
        self.arena.push(len32(clause.len())?);
        self.arena.extend_from_slice(clause);
        self.name(at)
    }

    /// Moves the live clauses' records over the deleted ones', and says when to look again: when the arena
    /// has grown by as much as this looked at, and to twice the size, or when it is full.
    #[cold]
    fn sweep(&mut self) {
        if self.sweep_at > 0 {
            // Each live record once, however many clauses it is, in the order of the arena; with those
            // that a live one names.
            let live = self.starts.iter().filter(|&&s| s != DEAD);
            let mut from: Vec<u32> = live.copied().collect();
            for k in 0..from.len() {
                let s = from[k] as usize;
                if self.arena[s] == SAME {
                    from.extend([self.arena[s + 1], self.arena[s + 2]]);
                }
            }
            from.sort_unstable();
            from.dedup();
            let mut to = Vec::with_capacity(from.len());
            let mut end = 0;
            for &s in &from {
                let s = s as usize;
                let n = match self.arena[s] {
                    SAME => 3,
                    n => 1 + n as usize,
                };
                self.arena.copy_within(s..s + n, end);
                // fits: no further than `s`
                to.push(end as u32);
                end += n;
            }
            self.arena.truncate(end);
            let moved = |s: u32| to[from.binary_search(&s).expect("a live record")];
            for &s in &to {
                if let [SAME, of, signs, ..] = &mut self.arena[s as usize..] {
                    (*of, *signs) = (moved(*of), moved(*signs));
                }
            }
            for s in self.starts.iter_mut().filter(|s| **s != DEAD) {
                *s = moved(*s);
            }
        }
        let grown = self.arena.len() + self.arena.len().max(self.starts.len());
        self.sweep_at = SWEPT.max(grown).min(FULL);
    }

    /// Gives the record at `at` the next number: a `u32`, all of which past the last name no clause.
    fn name(&mut self, at: usize) -> Result<(), Unsupported> {
        let at = u32::try_from(at).ok().filter(|&s| s != DEAD);
        let at = at.ok_or(Unsupported("2^32 literals"))?;
        if self.starts.len() + 2 >= u32::MAX as usize {
            return Err(Unsupported("2^32 clauses"));
        }
        self.starts.push(at);
        Ok(())
    }
}

fn len32(n: usize) -> Result<u32, Unsupported> {
    let n = u32::try_from(n).ok().filter(|&n| n != SAME);
    n.ok_or(Unsupported("a list of 2^32 numbers"))
}

/// A clause of the formula, to be another of its clauses too ([`Problem::push_same_clause`]), or to give
/// it its atoms ([`Problem::push_signed_clause`]).
#[derive(Clone, Copy, Debug)]
pub struct Held(u32);

/// The signs of a clause, to be another's too.
#[derive(Clone, Copy, Debug)]
pub struct Signs(u32);

/// Ids past `u32::MAX` name no clause, as `u32::MAX` itself does not (the number of clauses stays
/// below it).
#[inline]
fn id(n: Nat<'_>) -> u32 {
    match n {
        Nat::Small(v) => v.min(u32::MAX as u64) as u32,
        Nat::Big(_) => u32::MAX,
    }
}

impl Problem {
    pub fn new() -> Problem {
        Problem::with_capacity(0, 0)
    }

    /// A problem whose buffers have room for `clauses` and `proof` words.
    pub fn with_capacity(clauses: usize, proof: usize) -> Problem {
        Problem {
            clauses: Clauses {
                arena: Vec::with_capacity(clauses),
                ..Clauses::default()
            },
            proof: Vec::with_capacity(proof),
            own_numbers: OWN_NUMBERS,
            ..Problem::default()
        }
    }

    /// The problem, still empty, of a formula with every atom below `n`: they are their own numbers.
    pub fn with_atoms(mut self, n: usize) -> Problem {
        assert_eq!(self.atoms, 0, "before the first atom");
        self.own_numbers = n.clamp(OWN_NUMBERS, MAX_ATOM + 1);
        self
    }

    /// The number of input clauses.
    pub fn formula_clauses(&self) -> usize {
        self.clauses.starts.len()
    }

    /// The words its clauses take, those that are one clause once.
    pub fn clause_words(&self) -> usize {
        self.clauses.arena.len()
    }

    /// The words the steps pushed since the last check take.
    pub fn proof_words(&self) -> usize {
        self.proof.len()
    }

    /// The number of proof steps.
    pub fn steps(&self) -> usize {
        self.steps
    }

    /// The number of `atom`: itself below `own_numbers`, and from there on the next free one, the same
    /// wherever the atom is. The checker, like Lean's, only ever asks whether two atoms are the same.
    #[inline]
    fn atom(&mut self, atom: Nat<'_>) -> Result<usize, Unsupported> {
        let n = match atom {
            Nat::Small(a) if a < self.own_numbers as u64 => a as usize,
            _ => self.rename(atom)?,
        };
        if n >= self.atoms {
            self.atoms = n + 1;
        }
        Ok(n)
    }

    #[cold]
    fn rename(&mut self, atom: Nat<'_>) -> Result<usize, Unsupported> {
        if let Some(n) = self.number(atom) {
            return Ok(n as usize);
        }
        let n = self.own_numbers + self.renamed.len() + self.renamed_big.len();
        if n > MAX_ATOM {
            return Err(Unsupported("2^31 atoms"));
        }
        // fits: `MAX_ATOM` does
        match atom.normal() {
            Nat::Small(a) => self.renamed.insert(a, n as u32),
            Nat::Big(limbs) => self.renamed_big.insert(limbs.into(), n as u32),
        };
        Ok(n)
    }

    /// The number of `atom`, unless it is one that no clause so far has.
    fn number(&self, atom: Nat<'_>) -> Option<u32> {
        match atom.normal() {
            // fits: `own_numbers` does
            Nat::Small(a) if a < self.own_numbers as u64 => Some(a as u32),
            Nat::Small(a) => self.renamed.get(&a).copied(),
            Nat::Big(limbs) => self.renamed_big.get(limbs).copied(),
        }
    }

    /// The literal of `atom` with polarity `pol`.
    #[inline]
    fn lit(&mut self, atom: Nat<'_>, pol: bool) -> Result<u32, Unsupported> {
        Ok(2 * self.atom(atom)? as u32 + pol as u32)
    }

    /// A proof clause's literal as Lean's checker converts it (`check.convertClause`): `i > 0` is
    /// atom `i - 1` positive, `i < 0` atom `-i - 1` negative, and `0` is dropped.
    #[inline]
    fn int_lit(&mut self, i: Int<'_>) -> Result<Option<u32>, Unsupported> {
        match i {
            Int::Small(0) => Ok(None),
            Int::Small(v) => self.lit(Nat::Small(v.unsigned_abs() - 1), v > 0).map(Some),
            Int::Big { positive, limbs } => self
                .lit(Nat::Big(&numbers::pred(limbs)), positive)
                .map(Some),
        }
    }

    /// Pushes a placeholder count and returns its position, for [`Problem::close`].
    #[inline]
    fn open(&mut self) -> usize {
        self.proof.push(0);
        self.proof.len() - 1
    }

    /// Writes the number of words pushed since `at` (from [`Problem::open`]) at `at`.
    #[inline]
    fn close(&mut self, at: usize) -> Result<(), Unsupported> {
        self.proof[at] = len32(self.proof.len() - at - 1)?;
        Ok(())
    }

    /// Pushes `ids` after their count.
    fn push_ids<'a, I: IntoIterator<Item = Nat<'a>>>(&mut self, ids: I) -> Result<(), Unsupported> {
        let at = self.open();
        self.proof.extend(ids.into_iter().map(id));
        self.close(at)
    }

    /// Pushes a proof clause's record, `[len, lit...]`.
    fn push_proof_clause<'a, C: IntoIterator<Item = Int<'a>>>(
        &mut self,
        clause: C,
    ) -> Result<(), Unsupported> {
        let at = self.open();
        for i in clause {
            if let Some(l) = self.int_lit(i)? {
                self.proof.push(l);
            }
        }
        self.close(at)
    }

    fn begin_step(&mut self, tag: u32) {
        self.steps += 1;
        self.proof.push(tag);
    }

    /// Adds an input clause, given as Lean's `CNF.Clause Nat` iterates it: `(atom, polarity)`.
    pub fn push_formula_clause<'a, I: IntoIterator<Item = (Nat<'a>, bool)>>(
        &mut self,
        lits: I,
    ) -> Result<Held, Unsupported> {
        let at = self.clauses.arena.len();
        self.clauses.arena.push(0);
        for (atom, pol) in lits {
            let l = self.lit(atom, pol)?;
            self.clauses.arena.push(l);
        }
        self.clauses.arena[at] = len32(self.clauses.arena.len() - at - 1)?;
        self.clauses.name(at)?;
        // fits: it has a name
        Ok(Held(at as u32))
    }

    /// Adds an input clause that is `held` again.
    pub fn push_same_clause(&mut self, held: Held) -> Result<(), Unsupported> {
        self.clauses.name(held.0 as usize)
    }

    /// Holds the signs of a clause, `true` for positive.
    pub fn push_signs<I: IntoIterator<Item = bool>>(
        &mut self,
        signs: I,
    ) -> Result<Signs, Unsupported> {
        let at = self.clauses.arena.len();
        self.clauses.arena.push(0);
        let mut signs = signs.into_iter().fuse().peekable();
        while signs.peek().is_some() {
            let word = signs.by_ref().take(32).zip(0..);
            let word = word.fold(0, |w, (sign, i)| w | (sign as u32) << i);
            self.clauses.arena.push(word);
        }
        self.clauses.arena[at] = len32(self.clauses.arena.len() - at - 1)?;
        let at = u32::try_from(at).map_err(|_| Unsupported("2^32 literals"))?;
        Ok(Signs(at))
    }

    /// Adds an input clause with the atoms of `atoms`, in order, and `signs`, one for each. `atoms` was
    /// given with its literals.
    pub fn push_signed_clause(&mut self, atoms: Held, signs: Signs) -> Result<Held, Unsupported> {
        let c = &mut self.clauses;
        assert_ne!(
            c.arena[atoms.0 as usize], SAME,
            "a clause with its literals"
        );
        let n = c.list(atoms.0).len();
        assert_eq!(
            c.list(signs.0).len(),
            n.div_ceil(32),
            "a sign for each atom"
        );
        let at = c.arena.len();
        c.arena.extend([SAME, atoms.0, signs.0]);
        c.name(at)?;
        // fits: it has a name
        Ok(Held(at as u32))
    }

    /// `.addEmpty id rupHints` (the id is ignored).
    pub fn push_add_empty<'a, H: IntoIterator<Item = Nat<'a>>>(
        &mut self,
        rup_hints: H,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_EMPTY);
        self.push_ids(rup_hints)
    }

    /// `.addRup id clause rupHints` (the id is ignored).
    pub fn push_add_rup<'a, C: IntoIterator<Item = Int<'a>>, H: IntoIterator<Item = Nat<'a>>>(
        &mut self,
        clause: C,
        rup_hints: H,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_RUP);
        self.push_proof_clause(clause)?;
        self.push_ids(rup_hints)
    }

    /// `.addRat id clause pivot rupHints ratHints` (the id is ignored). The checker reads the
    /// pivot as Lean's does, `⟨pivot.1 - 1, pivot.2⟩` on natural numbers. A group of `rat_hints` is the id
    /// of a clause, a key that only groups with these same hints have, if others may, and the hints.
    pub fn push_add_rat<'a, C, H, G, GH>(
        &mut self,
        clause: C,
        pivot: (Nat<'_>, bool),
        rup_hints: H,
        rat_hints: G,
    ) -> Result<(), Unsupported>
    where
        C: IntoIterator<Item = Int<'a>>,
        H: IntoIterator<Item = Nat<'a>>,
        G: IntoIterator<Item = (Nat<'a>, Option<usize>, GH)>,
        GH: IntoIterator<Item = Nat<'a>>,
    {
        self.begin_step(TAG_RAT);
        self.push_proof_clause(clause)?;
        // An atom without a number is in no clause so far, and so not in this one: the step fails at
        // `pivot ∉ clause`, as Lean's does.
        let number = match pivot.0.normal() {
            Nat::Small(p) => self.number(Nat::Small(p.saturating_sub(1))),
            Nat::Big(limbs) => self.number(Nat::Big(&numbers::pred(limbs))),
        };
        self.proof
            .push(number.map_or(NO_LIT, |n| 2 * n + pivot.1 as u32));
        self.push_ids(rup_hints)?;
        let at = self.open();
        let mut groups = 0usize;
        let mut lists: FxHashMap<usize, u32> = FxHashMap::default();
        for (rid, key, hints) in rat_hints {
            self.proof.push(id(rid));
            groups += 1;
            if let Some(&list) = key.and_then(|k| lists.get(&k)) {
                self.proof.extend([SAME, list]);
                continue;
            }
            // (none past 2^32 words is found again)
            if let (Some(k), Ok(list)) = (key, u32::try_from(self.proof.len() - at - 1)) {
                lists.insert(k, list);
            }
            self.push_ids(hints)?;
        }
        self.proof[at] = len32(groups)?;
        Ok(())
    }

    /// `.del ids`.
    pub fn push_del<'a, I: IntoIterator<Item = Nat<'a>>>(
        &mut self,
        ids: I,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_DEL);
        self.push_ids(ids)
    }
}

/// A certificate's steps as [`super::parse`] reads them.
impl Sink for Problem {
    fn step(&mut self, step: Step<'_>, numbers: &Numbers) -> Result<(), Unsupported> {
        let nat = |&n: &u64| numbers.nat(n);
        let int = |&l: &i64| numbers.int(l);
        match step {
            Step::AddEmpty { hints, .. } => self.push_add_empty(hints.iter().map(nat)),
            Step::AddRup { clause, hints, .. } => {
                self.push_add_rup(clause.iter().map(int), hints.iter().map(nat))
            }
            Step::AddRat {
                clause,
                pivot,
                hints,
                groups,
                ..
            } => self.push_add_rat(
                clause.iter().map(int),
                (numbers.nat(pivot.0), pivot.1),
                hints.iter().map(nat),
                groups.map(|(id, hints)| (numbers.nat(id), None, hints.iter().map(nat))),
            ),
            Step::Del { ids } => self.push_del(ids.iter().map(nat)),
        }
    }
}
