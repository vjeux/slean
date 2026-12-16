//! A solver's LRAT proof checked against the DIMACS problem it was given (spec 028 FR6): the
//! portfolio's check of a proof before it stands for the bundled solver's.
//!
//! The problem is the text `Std.Sat.CNF.dimacs` writes (`p cnf` header, clauses of non-zero
//! literals ended by `0`, variable `v` for the CNF's atom `v - 1`), read back into the input
//! clauses `LRAT.check` gets; the proof is parsed by [`super::parse`] (either format).

use super::problem::{Nat, Problem};

/// Whether `proof` refutes the DIMACS problem `dimacs`, by Lean's `LRAT.check` verdict on them;
/// `None` when either cannot be read (malformed, or numbers beyond the flat checker).
pub fn check_dimacs(dimacs: &[u8], proof: &[u8]) -> Option<bool> {
    let mut p = Problem::with_capacity(dimacs.len() / 2 + proof.len() / 3);
    let mut clause: Vec<(Nat, bool)> = Vec::new();
    for line in dimacs.split(|&b| b == b'\n') {
        let line = line.strip_suffix(b"\r").unwrap_or(line);
        let first = line.iter().find(|b| !b.is_ascii_whitespace());
        if matches!(first, None | Some(b'c') | Some(b'p')) {
            continue;
        }
        for word in line
            .split(|b| b.is_ascii_whitespace())
            .filter(|w| !w.is_empty())
        {
            let lit: i64 = std::str::from_utf8(word).ok()?.parse().ok()?;
            if lit == 0 {
                p.push_formula_clause(clause.drain(..)).ok()?;
            } else {
                clause.push((Nat::Small(lit.unsigned_abs() - 1), lit > 0));
            }
        }
    }
    if !clause.is_empty() {
        return None;
    }
    super::parse(proof, &mut p).ok()?;
    Some(super::check(&p).valid)
}

/// `Std.Sat.CNF.dimacs cnf` (src/Std/Sat/CNF/Dimacs.lean, Copyright (c) 2024 Lean FRO, LLC,
/// Apache 2.0), written into bytes (spec 028 FR7): each clause's literals as `atom + 1`, negated
/// for a negative literal, each followed by a space, then `0` and a newline; the header `p cnf
/// <largest atom + 1> <clauses>` (`1` for no literal) before them. Atoms of any size: a number past
/// 64 bits comes as its limbs ([`Atom::Big`]), so no compiled `dimacs` is needed (spec 002 FR29).
#[derive(Default)]
pub struct DimacsWriter {
    body: Vec<u8>,
    max_atom: u64,
    /// The largest atom when it is `u64::MAX` or beyond, by its limbs (then above `max_atom`).
    max_big: Option<Vec<u64>>,
    clauses: u64,
}

/// A clause's atom: a 64-bit number, or a bigger one by its little-endian limbs (no leading zero
/// limb), as a Lean `Nat` holds it.
#[derive(Clone, Copy, Debug)]
pub enum Atom<'a> {
    Small(u64),
    Big(&'a [u64]),
}

impl DimacsWriter {
    pub fn new() -> DimacsWriter {
        DimacsWriter::default()
    }

    /// The next clause, its literals as `(atom, polarity)` in `CNF.Clause`'s order. Always `true`:
    /// `u64::MAX`, whose `atom + 1` does not fit 64 bits, is written as a big number.
    #[must_use]
    pub fn clause(&mut self, lits: impl IntoIterator<Item = (u64, bool)>) -> bool {
        self.clause_atoms(lits.into_iter().map(|(a, p)| (Atom::Small(a), p)));
        true
    }

    /// The next clause, its atoms of any size, in `CNF.Clause`'s order.
    pub fn clause_atoms<'a>(&mut self, lits: impl IntoIterator<Item = (Atom<'a>, bool)>) {
        self.clauses += 1;
        for (atom, positive) in lits {
            if !positive {
                self.body.push(b'-');
            }
            match atom {
                Atom::Small(a) if a < u64::MAX => {
                    self.max_atom = self.max_atom.max(a);
                    push_u64(&mut self.body, a + 1);
                }
                Atom::Small(a) => self.big(&[a]),
                Atom::Big(limbs) => self.big(limbs),
            }
            self.body.push(b' ');
        }
        self.body.extend_from_slice(b"0\n");
    }

    /// A literal's `atom + 1` for an atom that is `u64::MAX` or beyond (`limbs`), noted as the
    /// largest atom when it is.
    fn big(&mut self, limbs: &[u64]) {
        if self.max_big.as_deref().is_none_or(|m| limbs_lt(m, limbs)) {
            self.max_big = Some(limbs.to_vec());
        }
        push_succ_limbs(&mut self.body, limbs);
    }

    /// The text: the header, then the clauses.
    pub fn finish(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.body.len() + 32);
        out.extend_from_slice(b"p cnf ");
        match &self.max_big {
            Some(limbs) => push_succ_limbs(&mut out, limbs),
            None => push_u64(&mut out, self.max_atom + 1),
        }
        out.push(b' ');
        push_u64(&mut out, self.clauses);
        out.push(b'\n');
        out.extend_from_slice(&self.body);
        out
    }
}

/// Appends `x` in decimal.
fn push_u64(s: &mut Vec<u8>, mut x: u64) {
    let mut buf = [0u8; 20];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (x % 10) as u8;
        x /= 10;
        if x == 0 {
            break;
        }
    }
    s.extend_from_slice(&buf[i..]);
}

/// Whether the number with little-endian limbs `a` is below the one with limbs `b` (no leading zero
/// limb in either).
fn limbs_lt(a: &[u64], b: &[u64]) -> bool {
    a.len() < b.len() || (a.len() == b.len() && a.iter().rev().lt(b.iter().rev()))
}

/// Appends the number with little-endian limbs `limbs`, plus one, in decimal.
fn push_succ_limbs(s: &mut Vec<u8>, limbs: &[u64]) {
    let mut n = limbs.to_vec();
    let mut carry = true;
    for l in n.iter_mut() {
        let (v, c) = l.overflowing_add(1);
        *l = v;
        if !c {
            carry = false;
            break;
        }
    }
    if carry {
        n.push(1);
    }
    // Chunks of 19 decimal digits (10^19 < 2^64), least significant first.
    const CHUNK: u64 = 10_000_000_000_000_000_000;
    let mut chunks = Vec::new();
    while n.iter().any(|&l| l != 0) {
        let mut rem: u128 = 0;
        for l in n.iter_mut().rev() {
            let cur = (rem << 64) | *l as u128;
            *l = (cur / CHUNK as u128) as u64;
            rem = cur % CHUNK as u128;
        }
        chunks.push(rem as u64);
        while n.last() == Some(&0) {
            n.pop();
        }
    }
    let mut chunks = chunks.into_iter().rev();
    push_u64(s, chunks.next().unwrap_or(0));
    for c in chunks {
        let d = c.to_string();
        s.extend(std::iter::repeat_n(b'0', 19 - d.len()));
        s.extend_from_slice(d.as_bytes());
    }
}
