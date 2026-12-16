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
/// <largest atom + 1> <clauses>` (`1` for no literal) before them.
#[derive(Default)]
pub struct DimacsWriter {
    body: Vec<u8>,
    max_atom: u64,
    clauses: u64,
}

impl DimacsWriter {
    pub fn new() -> DimacsWriter {
        DimacsWriter::default()
    }

    /// The next clause, its literals as `(atom, polarity)` in `CNF.Clause`'s order. `false` (and the
    /// writer is to be dropped) for the atom `u64::MAX`, whose `atom + 1` does not fit 64 bits.
    #[must_use]
    pub fn clause(&mut self, lits: impl IntoIterator<Item = (u64, bool)>) -> bool {
        self.clauses += 1;
        for (atom, positive) in lits {
            if atom == u64::MAX {
                return false;
            }
            self.max_atom = self.max_atom.max(atom);
            if !positive {
                self.body.push(b'-');
            }
            push_u64(&mut self.body, atom + 1);
            self.body.push(b' ');
        }
        self.body.extend_from_slice(b"0\n");
        true
    }

    /// The text: the header, then the clauses.
    pub fn finish(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.body.len() + 32);
        out.extend_from_slice(b"p cnf ");
        push_u64(&mut out, self.max_atom + 1);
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
