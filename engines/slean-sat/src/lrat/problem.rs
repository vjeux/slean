//! The flat encoding of an LRAT problem: the input formula and the proof in one `u32` buffer.
//!
//! Literals are `2 * var + polarity` (polarity `1` is positive), with variables numbered as Lean
//! v4.33.1's checker numbers them (`PosFin`): an input clause's atom `a` is variable `a + 1`
//! (`CNF.lift`), a proof literal `±v` is variable `v`, and a RAT step's pivot `(v, polarity)` is
//! variable `v`. So variable `0` is a proof literal or pivot `0`, and [`NO_LIT`] stands for one
//! beyond [`MAX_VAR`]: neither names a variable of any formula the buffer holds, and the checker
//! skips a step holding one, as Lean's does (`intToLiteral`, `natLiteralToPosFinLiteral`). The
//! buffer holds the formula's clauses as records `[len, lit...]`, then the proof's steps:
//! - `[TAG_EMPTY, nh, hint...]`: add the empty clause;
//! - `[TAG_RUP, nc, lit..., nh, hint...]`: add a clause by reverse unit propagation;
//! - `[TAG_RAT, nc, lit..., pivot, nh, hint..., ng, (id, nh, hint...)...]`: add a clause by RAT;
//! - `[TAG_DEL, n, id...]`: delete clauses.
//!
//! A step's clause is a `[len, lit...]` record too (at its second word), so the checker names
//! every clause, input or added, by the position of its record.

use super::numbers::{Int, Nat, Numbers};
use super::parse::{Sink, Step};

/// The largest input atom the buffer holds: its variable, [`MAX_VAR`], keeps literals below the two
/// largest `u32`s, which stand for no variable at all ([`NO_LIT`] and its negation).
pub const MAX_ATOM: u64 = (1 << 31) - 3;

/// The largest variable a literal of the buffer names: [`MAX_ATOM`]'s.
pub(crate) const MAX_VAR: u64 = MAX_ATOM + 1;

/// A proof literal or pivot whose variable is beyond [`MAX_VAR`], so beyond every formula's
/// variables (a variable of a formula is at most `MAX_ATOM + 1`).
pub(crate) const NO_LIT: u32 = u32::MAX;

pub(crate) const TAG_EMPTY: u32 = 0;
pub(crate) const TAG_RUP: u32 = 1;
pub(crate) const TAG_RAT: u32 = 2;
pub(crate) const TAG_DEL: u32 = 3;

/// Why a problem cannot be encoded: some number does not fit the buffer. The caller then checks
/// the proof with Lean's own checker, which has no such limits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported(pub &'static str);

/// An encoded LRAT problem (see the module documentation). Build it with the `push_*` methods,
/// formula clauses first; after a method returns [`Unsupported`], the problem is incomplete and
/// must not be checked.
#[derive(Clone, Debug, Default)]
pub struct Problem {
    pub(crate) words: Vec<u32>,
    /// The number of input clauses, whose records are `words[..formula_end]`.
    pub(crate) formula_clauses: usize,
    pub(crate) formula_end: usize,
    /// One more than the largest atom of an input clause, `0` if they have none: Lean's
    /// `CNF.numLiterals`.
    pub(crate) formula_atoms: usize,
    /// The number of proof steps, and of those that add a clause (RUP and RAT).
    pub(crate) steps: usize,
    pub(crate) added: usize,
}

/// Ids past `u32::MAX` name no clause, as `u32::MAX` itself does not (the number of clauses stays
/// below it).
#[inline]
fn id(n: Nat<'_>) -> u32 {
    match n.normal() {
        Nat::Small(v) => v.min(u32::MAX as u64) as u32,
        Nat::Big(_) => u32::MAX,
    }
}

impl Problem {
    pub fn new() -> Problem {
        Problem::default()
    }

    /// A problem whose buffer has room for `words` words.
    pub fn with_capacity(words: usize) -> Problem {
        Problem {
            words: Vec::with_capacity(words),
            ..Problem::default()
        }
    }

    /// The number of input clauses.
    pub fn formula_clauses(&self) -> usize {
        self.formula_clauses
    }

    /// The number of proof steps.
    pub fn steps(&self) -> usize {
        self.steps
    }

    /// The literal of variable `var` with polarity `pol`, [`NO_LIT`] beyond [`MAX_VAR`].
    #[inline]
    fn var_lit(var: Nat<'_>, pol: bool) -> u32 {
        match var.normal() {
            Nat::Small(var) if var <= MAX_VAR => 2 * var as u32 + pol as u32,
            _ => NO_LIT,
        }
    }

    /// A proof clause's literal: `±v` is variable `v` (`intToLiteral`'s), `0` variable `0`.
    #[inline]
    fn int_lit(i: Int<'_>) -> u32 {
        match i {
            Int::Small(v) => Self::var_lit(Nat::Small(v.unsigned_abs()), v > 0),
            Int::Big { positive, limbs } => Self::var_lit(Nat::Big(limbs), positive),
        }
    }

    /// Pushes a placeholder count and returns its position, for [`Problem::close`].
    #[inline]
    fn open(&mut self) -> usize {
        self.words.push(0);
        self.words.len() - 1
    }

    /// Writes the number of words pushed since `at` (from [`Problem::open`]) at `at`.
    #[inline]
    fn close(&mut self, at: usize) -> Result<(), Unsupported> {
        let n = self.words.len() - at - 1;
        if n > u32::MAX as usize || self.words.len() > u32::MAX as usize {
            return Err(Unsupported("a buffer beyond 2^32 words"));
        }
        self.words[at] = n as u32;
        Ok(())
    }

    /// Pushes `ids` after their count.
    fn push_ids<'a, I: IntoIterator<Item = Nat<'a>>>(&mut self, ids: I) -> Result<(), Unsupported> {
        let at = self.open();
        for n in ids {
            self.words.push(id(n));
        }
        self.close(at)
    }

    /// Pushes a proof clause's record, `[len, lit...]`.
    fn push_proof_clause<'a, C: IntoIterator<Item = Int<'a>>>(
        &mut self,
        clause: C,
    ) -> Result<(), Unsupported> {
        let at = self.open();
        for i in clause {
            self.words.push(Self::int_lit(i));
        }
        self.close(at)
    }

    fn begin_step(&mut self, tag: u32, adds: bool) -> Result<(), Unsupported> {
        // Clause numbers stay below `u32::MAX`, which every id past them is kept as.
        if adds {
            if self.formula_clauses + self.added + 2 >= u32::MAX as usize {
                return Err(Unsupported("2^32 clauses"));
            }
            self.added += 1;
        }
        self.steps += 1;
        self.words.push(tag);
        Ok(())
    }

    /// Adds an input clause, given as Lean's `CNF.Clause Nat` iterates it: `(atom, polarity)`.
    /// Every input clause comes before the first proof step.
    pub fn push_formula_clause<'a, I: IntoIterator<Item = (Nat<'a>, bool)>>(
        &mut self,
        lits: I,
    ) -> Result<(), Unsupported> {
        assert_eq!(self.steps, 0, "input clauses come before the proof");
        if self.formula_clauses + 2 >= u32::MAX as usize {
            return Err(Unsupported("2^32 clauses"));
        }
        let at = self.open();
        for (atom, pol) in lits {
            let atom = match atom.normal() {
                Nat::Small(atom) if atom <= MAX_ATOM => atom,
                _ => return Err(Unsupported("an atom beyond 2^31 - 3")),
            };
            self.formula_atoms = self.formula_atoms.max(atom as usize + 1);
            self.words.push(Self::var_lit(Nat::Small(atom + 1), pol));
        }
        self.close(at)?;
        self.formula_clauses += 1;
        self.formula_end = self.words.len();
        Ok(())
    }

    /// `.addEmpty id rupHints` (the id is ignored).
    pub fn push_add_empty<'a, H: IntoIterator<Item = Nat<'a>>>(
        &mut self,
        rup_hints: H,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_EMPTY, false)?;
        self.push_ids(rup_hints)
    }

    /// `.addRup id clause rupHints` (the id is ignored).
    pub fn push_add_rup<'a, C: IntoIterator<Item = Int<'a>>, H: IntoIterator<Item = Nat<'a>>>(
        &mut self,
        clause: C,
        rup_hints: H,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_RUP, true)?;
        self.push_proof_clause(clause)?;
        self.push_ids(rup_hints)
    }

    /// `.addRat id clause pivot rupHints ratHints` (the id is ignored). The pivot `(v, polarity)` is
    /// variable `v`, as `natLiteralToPosFinLiteral` reads it.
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
        G: IntoIterator<Item = (Nat<'a>, GH)>,
        GH: IntoIterator<Item = Nat<'a>>,
    {
        self.begin_step(TAG_RAT, true)?;
        self.push_proof_clause(clause)?;
        self.words.push(Self::var_lit(pivot.0, pivot.1));
        self.push_ids(rup_hints)?;
        let at = self.open();
        let mut groups = 0usize;
        for (rid, hints) in rat_hints {
            self.words.push(id(rid));
            self.push_ids(hints)?;
            groups += 1;
        }
        if groups > u32::MAX as usize {
            return Err(Unsupported("2^32 RAT hint groups"));
        }
        self.words[at] = groups as u32;
        Ok(())
    }

    /// `.del ids`.
    pub fn push_del<'a, I: IntoIterator<Item = Nat<'a>>>(
        &mut self,
        ids: I,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_DEL, false)?;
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
                groups.map(|(id, hints)| (numbers.nat(id), hints.iter().map(nat))),
            ),
            Step::Del { ids } => self.push_del(ids.iter().map(nat)),
        }
    }
}
