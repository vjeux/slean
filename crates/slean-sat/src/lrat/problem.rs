//! The flat encoding of an LRAT problem: the input formula and the proof in one `u32` buffer.
//!
//! Literals are `2 * atom + polarity` (polarity `1` is positive). The buffer holds the formula's
//! clauses as records `[len, lit...]`, then the proof's steps:
//! - `[TAG_EMPTY, nh, hint...]`: add the empty clause;
//! - `[TAG_RUP, nc, lit..., nh, hint...]`: add a clause by reverse unit propagation;
//! - `[TAG_RAT, nc, lit..., pivot, nh, hint..., ng, (id, nh, hint...)...]`: add a clause by RAT;
//! - `[TAG_DEL, n, id...]`: delete clauses.
//!
//! A step's clause is a `[len, lit...]` record too (at its second word), so the checker names
//! every clause, input or added, by the position of its record.

/// The largest atom the buffer holds. Literals are `2 * atom + polarity`, which keeps the two
/// largest `u32`s free to stand for no literal at all ([`NO_LIT`] and its negation).
pub const MAX_ATOM: u64 = (1 << 31) - 2;

/// A pivot no clause can contain: a RAT step's pivot whose atom is beyond [`MAX_ATOM`].
pub(crate) const NO_LIT: u32 = u32::MAX;

pub(crate) const TAG_EMPTY: u32 = 0;
pub(crate) const TAG_RUP: u32 = 1;
pub(crate) const TAG_RAT: u32 = 2;
pub(crate) const TAG_DEL: u32 = 3;

/// A Lean `Nat` as the checker needs it: by value when it fits a `u64`, otherwise only known to be
/// big (Lean keeps it as a GMP number).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nat {
    Small(u64),
    Big,
}

/// A Lean `Int`: by value when it fits an `i64`, otherwise only known to be big (with its sign).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Int {
    Small(i64),
    Big { positive: bool },
}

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
    /// One more than the largest atom of any clause (formula or proof).
    pub(crate) atoms: usize,
    /// The number of proof steps, and of those that add a clause (RUP and RAT).
    pub(crate) steps: usize,
    pub(crate) added: usize,
}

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

    /// The literal of `atom` with polarity `pol`.
    #[inline]
    fn lit(&mut self, atom: u64, pol: bool) -> Result<u32, Unsupported> {
        if atom > MAX_ATOM {
            return Err(Unsupported("an atom beyond 2^31 - 2"));
        }
        let atom = atom as usize;
        if atom >= self.atoms {
            self.atoms = atom + 1;
        }
        Ok(2 * atom as u32 + pol as u32)
    }

    /// A proof clause's literal as Lean's checker converts it (`check.convertClause`): `i > 0` is
    /// atom `i - 1` positive, `i < 0` atom `-i - 1` negative, and `0` is dropped.
    #[inline]
    fn int_lit(&mut self, i: Int) -> Result<Option<u32>, Unsupported> {
        match i {
            Int::Small(0) => Ok(None),
            Int::Small(v) => self.lit(v.unsigned_abs() - 1, v > 0).map(Some),
            Int::Big { .. } => Err(Unsupported("a literal beyond 64 bits")),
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
    fn push_ids<I: IntoIterator<Item = Nat>>(&mut self, ids: I) -> Result<(), Unsupported> {
        let at = self.open();
        for n in ids {
            self.words.push(id(n));
        }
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
                self.words.push(l);
            }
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
    pub fn push_formula_clause<I: IntoIterator<Item = (Nat, bool)>>(
        &mut self,
        lits: I,
    ) -> Result<(), Unsupported> {
        assert_eq!(self.steps, 0, "input clauses come before the proof");
        if self.formula_clauses + 2 >= u32::MAX as usize {
            return Err(Unsupported("2^32 clauses"));
        }
        let at = self.open();
        for (atom, pol) in lits {
            let Nat::Small(atom) = atom else {
                return Err(Unsupported("an atom beyond 64 bits"));
            };
            let l = self.lit(atom, pol)?;
            self.words.push(l);
        }
        self.close(at)?;
        self.formula_clauses += 1;
        self.formula_end = self.words.len();
        Ok(())
    }

    /// `.addEmpty id rupHints` (the id is ignored).
    pub fn push_add_empty<H: IntoIterator<Item = Nat>>(
        &mut self,
        rup_hints: H,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_EMPTY, false)?;
        self.push_ids(rup_hints)
    }

    /// `.addRup id clause rupHints` (the id is ignored).
    pub fn push_add_rup<C: IntoIterator<Item = Int>, H: IntoIterator<Item = Nat>>(
        &mut self,
        clause: C,
        rup_hints: H,
    ) -> Result<(), Unsupported> {
        self.begin_step(TAG_RUP, true)?;
        self.push_proof_clause(clause)?;
        self.push_ids(rup_hints)
    }

    /// `.addRat id clause pivot rupHints ratHints` (the id is ignored). The checker reads the
    /// pivot as Lean's does, `⟨pivot.1 - 1, pivot.2⟩` on natural numbers.
    pub fn push_add_rat<C, H, G, GH>(
        &mut self,
        clause: C,
        pivot: (Nat, bool),
        rup_hints: H,
        rat_hints: G,
    ) -> Result<(), Unsupported>
    where
        C: IntoIterator<Item = Int>,
        H: IntoIterator<Item = Nat>,
        G: IntoIterator<Item = (Nat, GH)>,
        GH: IntoIterator<Item = Nat>,
    {
        self.begin_step(TAG_RAT, true)?;
        self.push_proof_clause(clause)?;
        // A pivot beyond MAX_ATOM is in no clause (all of theirs fit), so the step fails at
        // `pivot ∉ clause`, as Lean's does.
        let pivot = match pivot.0 {
            Nat::Small(p) if p.saturating_sub(1) <= MAX_ATOM => {
                2 * (p.saturating_sub(1) as u32) + pivot.1 as u32
            }
            _ => NO_LIT,
        };
        self.words.push(pivot);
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
    pub fn push_del<I: IntoIterator<Item = Nat>>(&mut self, ids: I) -> Result<(), Unsupported> {
        self.begin_step(TAG_DEL, false)?;
        self.push_ids(ids)
    }
}
