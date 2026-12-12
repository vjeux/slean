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
