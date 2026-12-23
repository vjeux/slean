//! `Std.Sat.CNF.dimacs`'s text written into bytes (spec 028 FR7): the problem `runExternal` gives
//! the solver.

use super::numbers::{self, Nat, push_u64};
use slean_base::mag::cmp_mag;
use std::cmp::Ordering;

/// `Std.Sat.CNF.dimacs cnf` (src/Std/Sat/CNF/Dimacs.lean, Copyright (c) 2024 Lean FRO, LLC,
/// Apache 2.0), written into bytes (spec 028 FR7): each clause's literals as `atom + 1`, negated
/// for a negative literal, each followed by a space, then `0` and a newline; the header `p cnf
/// <largest atom + 1> <clauses>` (`1` for no literal) before them. Atoms of any size: a number past
/// 64 bits comes as its limbs ([`Nat::Big`]), so no compiled `dimacs` is needed (spec 002 FR29).
#[derive(Default)]
pub struct DimacsWriter {
    body: Vec<u8>,
    max_atom: u64,
    /// The largest atom when it is `u64::MAX` or beyond, by its limbs (then above `max_atom`).
    max_big: Option<Vec<u64>>,
    clauses: u64,
}

impl DimacsWriter {
    pub fn new() -> DimacsWriter {
        DimacsWriter::default()
    }

    /// The next clause, its literals as `(atom, polarity)` in `CNF.Clause`'s order. Always `true`:
    /// `u64::MAX`, whose `atom + 1` does not fit 64 bits, is written as a big number.
    #[must_use]
    pub fn clause(&mut self, lits: impl IntoIterator<Item = (u64, bool)>) -> bool {
        self.clause_atoms(lits.into_iter().map(|(a, p)| (Nat::Small(a), p)));
        true
    }

    /// The next clause, its atoms of any size, in `CNF.Clause`'s order.
    pub fn clause_atoms<'a>(&mut self, lits: impl IntoIterator<Item = (Nat<'a>, bool)>) {
        self.clauses += 1;
        for (atom, positive) in lits {
            if !positive {
                self.body.push(b'-');
            }
            match atom {
                Nat::Small(a) if a < u64::MAX => {
                    self.max_atom = self.max_atom.max(a);
                    push_u64(&mut self.body, a + 1);
                }
                Nat::Small(a) => self.big(&[a]),
                Nat::Big(limbs) => self.big(limbs),
            }
            self.body.push(b' ');
        }
        self.body.extend_from_slice(b"0\n");
    }

    /// A literal's `atom + 1` for an atom that is `u64::MAX` or beyond (`limbs`), noted as the
    /// largest atom when it is.
    fn big(&mut self, limbs: &[u64]) {
        if self
            .max_big
            .as_deref()
            .is_none_or(|m| cmp_mag(m, limbs) == Ordering::Less)
        {
            self.max_big = Some(limbs.to_vec());
        }
        numbers::push(&mut self.body, Nat::Big(&numbers::succ(limbs)));
    }

    /// The text: the header, then the clauses.
    pub fn finish(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.body.len() + 32);
        out.extend_from_slice(b"p cnf ");
        match &self.max_big {
            Some(limbs) => numbers::push(&mut out, Nat::Big(&numbers::succ(limbs))),
            None => push_u64(&mut out, self.max_atom + 1),
        }
        out.push(b' ');
        push_u64(&mut out, self.clauses);
        out.push(b'\n');
        out.extend_from_slice(&self.body);
        out
    }
}
