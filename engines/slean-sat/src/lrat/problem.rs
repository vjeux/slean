//! The flat encoding of an LRAT problem: the clauses and the proof in two `u32` buffers.
//!
//! Literals are `2 * atom + polarity` (polarity `1` is positive), the atom by its number in the buffer
//! ([`Problem::atom`]). A clause is a record `[len, lit...]`. The proof's steps:
//! - `[TAG_EMPTY, nh, hint...]`: add the empty clause;
//! - `[TAG_RUP, nc, lit..., nh, hint...]`: add a clause by reverse unit propagation;
//! - `[TAG_RAT, nc, lit..., pivot, nh, hint..., ng, (id, nh, hint...)...]`: add a clause by RAT;
//! - `[TAG_DEL, n, id...]`: delete clauses.
//!
//! What a problem takes here is less than Lean's checker is given: a clause that is several of the
//! formula's is held once ([`Problem::push_same_clause`]), and a proof can be checked as it is read
//! ([`super::Checker::steps`]).

use super::dimacs::Atom;
use super::limbs;
use crate::aig::FxHashMap;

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

/// A clause's id: by value when it fits a `u64`, otherwise only known to be big, which names no
/// clause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nat {
    Small(u64),
    Big,
}

/// A Lean `Int`, a proof clause's literal: by value when it fits an `i64`, otherwise by its sign and
/// its magnitude's little-endian limbs (no leading zero limb).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Int {
    Small(i64),
    Big { positive: bool, limbs: Box<[u64]> },
}

/// Why a problem cannot be held: 2^31 atoms, 2^32 clauses, or 2^32 literals in different clauses. The
/// verdict is then unknown, and a caller must give none: a proof can use a `false` as well as a
/// `true` (spec 028 FR3).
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
}

/// A deleted clause's entry in [`Clauses::starts`]: no record starts there.
pub(super) const DEAD: u32 = u32::MAX;

impl Clauses {
    #[inline(always)]
    pub(super) fn record(&self, start: u32) -> &[u32] {
        let s = start as usize;
        &self.arena[s + 1..s + 1 + self.arena[s] as usize]
    }

    /// Where each clause's record is ([`Clauses::record`]), or [`DEAD`].
    #[inline(always)]
    pub(super) fn starts(&self) -> &[u32] {
        &self.starts
    }

    /// `State.get? id`: the live clause `id` names (`formula.getD (id - 1) none`, so id `0` names
    /// clause `1`).
    #[inline(always)]
    pub(super) fn get(&self, id: u32) -> Option<&[u32]> {
        match self.starts.get(id.saturating_sub(1) as usize) {
            Some(&s) if s != DEAD => Some(self.record(s)),
            _ => None,
        }
    }

    /// `State.deleteOne id`: `formula.setIfInBounds (id - 1) none`.
    pub(super) fn delete(&mut self, id: u32) {
        if let Some(s) = self.starts.get_mut(id.saturating_sub(1) as usize) {
            *s = DEAD;
        }
    }

    /// `State.add`: the clause takes the next number.
    pub(super) fn push(&mut self, clause: &[u32]) -> Result<(), Unsupported> {
        let at = self.arena.len();
        self.arena.push(len32(clause.len())?);
        self.arena.extend_from_slice(clause);
        self.name(at)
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
    u32::try_from(n).map_err(|_| Unsupported("a list of 2^32 numbers"))
}

/// A clause of the formula, to be another of its clauses too ([`Problem::push_same_clause`]).
#[derive(Clone, Copy, Debug)]
pub struct Held(u32);

/// Ids past `u32::MAX` name no clause, as `u32::MAX` itself does not (the number of clauses stays
/// below it).
#[inline]
fn id(n: Nat) -> u32 {
    match n {
        Nat::Small(v) => v.min(u32::MAX as u64) as u32,
        Nat::Big => u32::MAX,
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
                starts: Vec::new(),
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

    /// The number of proof steps.
    pub fn steps(&self) -> usize {
        self.steps
    }

    /// The number of `atom`: itself below `own_numbers`, and from there on the next free one, the same
    /// wherever the atom is. The checker, like Lean's, only ever asks whether two atoms are the same.
    #[inline]
    fn atom(&mut self, atom: Atom<'_>) -> Result<usize, Unsupported> {
        let n = match atom {
            Atom::Small(a) if a < self.own_numbers as u64 => a as usize,
            _ => self.rename(atom)?,
        };
        if n >= self.atoms {
            self.atoms = n + 1;
        }
        Ok(n)
    }

    #[cold]
    fn rename(&mut self, atom: Atom<'_>) -> Result<usize, Unsupported> {
        if let Some(n) = self.number(atom) {
            return Ok(n as usize);
        }
        let n = self.own_numbers + self.renamed.len() + self.renamed_big.len();
        if n > MAX_ATOM {
            return Err(Unsupported("2^31 atoms"));
        }
        // fits: `MAX_ATOM` does
        match atom.normal() {
            Atom::Small(a) => self.renamed.insert(a, n as u32),
            Atom::Big(limbs) => self.renamed_big.insert(limbs.into(), n as u32),
        };
        Ok(n)
    }

    /// The number of `atom`, unless it is one that no clause so far has.
    fn number(&self, atom: Atom<'_>) -> Option<u32> {
        match atom.normal() {
            // fits: `own_numbers` does
            Atom::Small(a) if a < self.own_numbers as u64 => Some(a as u32),
            Atom::Small(a) => self.renamed.get(&a).copied(),
            Atom::Big(limbs) => self.renamed_big.get(limbs).copied(),
        }
    }

    /// The literal of `atom` with polarity `pol`.
    #[inline]
    fn lit(&mut self, atom: Atom<'_>, pol: bool) -> Result<u32, Unsupported> {
        Ok(2 * self.atom(atom)? as u32 + pol as u32)
    }

    /// A proof clause's literal as Lean's checker converts it (`check.convertClause`): `i > 0` is
    /// atom `i - 1` positive, `i < 0` atom `-i - 1` negative, and `0` is dropped.
    #[inline]
    fn int_lit(&mut self, i: Int) -> Result<Option<u32>, Unsupported> {
        match i {
            Int::Small(0) => Ok(None),
            Int::Small(v) => self.lit(Atom::Small(v.unsigned_abs() - 1), v > 0).map(Some),
            Int::Big { positive, limbs } => self
                .lit(Atom::Big(&limbs::pred(&limbs)), positive)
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
    fn push_ids<I: IntoIterator<Item = Nat>>(&mut self, ids: I) -> Result<(), Unsupported> {
        let at = self.open();
        self.proof.extend(ids.into_iter().map(id));
        self.close(at)
    }

    /// Pushes a proof clause's record, `[len, lit...]`.
    fn push_proof_clause<C: IntoIterator<Item = Int>>(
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
    pub fn push_formula_clause<'a, I: IntoIterator<Item = (Atom<'a>, bool)>>(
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

    /// `.addEmpty id rupHints` (the id is ignored).
    pub fn push_add_empty<H: IntoIterator<Item = Nat>>(
        &mut self,
        rup_hints: H,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_EMPTY);
        self.push_ids(rup_hints)
    }

    /// `.addRup id clause rupHints` (the id is ignored).
    pub fn push_add_rup<C: IntoIterator<Item = Int>, H: IntoIterator<Item = Nat>>(
        &mut self,
        clause: C,
        rup_hints: H,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_RUP);
        self.push_proof_clause(clause)?;
        self.push_ids(rup_hints)
    }

    /// `.addRat id clause pivot rupHints ratHints` (the id is ignored). The checker reads the
    /// pivot as Lean's does, `⟨pivot.1 - 1, pivot.2⟩` on natural numbers.
    pub fn push_add_rat<C, H, G, GH>(
        &mut self,
        clause: C,
        pivot: (Atom<'_>, bool),
        rup_hints: H,
        rat_hints: G,
    ) -> Result<(), Unsupported>
    where
        C: IntoIterator<Item = Int>,
        H: IntoIterator<Item = Nat>,
        G: IntoIterator<Item = (Nat, GH)>,
        GH: IntoIterator<Item = Nat>,
    {
        self.begin_step(TAG_RAT);
        self.push_proof_clause(clause)?;
        // An atom without a number is in no clause so far, and so not in this one: the step fails at
        // `pivot ∉ clause`, as Lean's does.
        let number = match pivot.0.normal() {
            Atom::Small(p) => self.number(Atom::Small(p.saturating_sub(1))),
            Atom::Big(limbs) => self.number(Atom::Big(&limbs::pred(limbs))),
        };
        self.proof
            .push(number.map_or(NO_LIT, |n| 2 * n + pivot.1 as u32));
        self.push_ids(rup_hints)?;
        let at = self.open();
        let mut groups = 0usize;
        for (rid, hints) in rat_hints {
            self.proof.push(id(rid));
            self.push_ids(hints)?;
            groups += 1;
        }
        self.proof[at] = len32(groups)?;
        Ok(())
    }

    /// `.del ids`.
    pub fn push_del<I: IntoIterator<Item = Nat>>(&mut self, ids: I) -> Result<(), Unsupported> {
        self.begin_step(TAG_DEL);
        self.push_ids(ids)
    }
}
