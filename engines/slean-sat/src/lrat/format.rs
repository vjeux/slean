//! Lean's LRAT printers (`LRAT.lratProofToString`, `LRAT.lratProofToBinary`, Parser.lean) and a
//! [`Sink`] that records what a parser reports, for round-trip and differential tests of
//! [`super::parse`].

use super::dimacs::Atom;
use super::model::Action;
use super::parse::Sink;
use super::problem::{Int, Nat, Unsupported};
use std::fmt::Write as _;

/// `LRAT.lratProofToString`: one line per action (`1 d` for deletions: their step id does not
/// matter).
pub fn to_text(proof: &[Action]) -> String {
    let mut s = String::new();
    let ids = |s: &mut String, xs: &[u128]| {
        for x in xs {
            let _ = write!(s, "{x} ");
        }
    };
    let lits = |s: &mut String, xs: &[i128]| {
        for x in xs {
            let _ = write!(s, "{x} ");
        }
    };
    for a in proof {
        match a {
            Action::AddEmpty { id, hints } => {
                let _ = write!(s, "{id} 0 ");
                ids(&mut s, hints);
                s.push('0');
            }
            Action::AddRup { id, clause, hints } => {
                let _ = write!(s, "{id} ");
                lits(&mut s, clause);
                s.push_str("0 ");
                ids(&mut s, hints);
                s.push('0');
            }
            Action::AddRat {
                id,
                clause,
                hints,
                rat_hints,
                ..
            } => {
                let _ = write!(s, "{id} ");
                lits(&mut s, clause);
                s.push_str("0 ");
                ids(&mut s, hints);
                for (rid, hs) in rat_hints {
                    let _ = write!(s, "-{rid} ");
                    ids(&mut s, hs);
                }
                s.push('0');
            }
            Action::Del { ids: xs } => {
                s.push_str("1 d ");
                ids(&mut s, xs);
                s.push('0');
            }
        }
        s.push('\n');
    }
    s
}

/// `lratProofToBinary.variableLengthEncode`.
fn varint(out: &mut Vec<u8>, mut v: u64) {
    while v != 0 {
        let chunk = if v > 127 {
            (v as u8 & 127) | 128
        } else {
            v as u8 & 127
        };
        out.push(chunk);
        v >>= 7;
    }
}

/// `lratProofToBinary.addInt` (numbers must fit 63 bits).
fn add_int(out: &mut Vec<u8>, i: i128) {
    let mapped = if i > 0 {
        2 * i.unsigned_abs()
    } else {
        2 * i.unsigned_abs() + 1
    };
    varint(out, mapped as u64);
}

/// `LRAT.lratProofToBinary`.
pub fn to_binary(proof: &[Action]) -> Vec<u8> {
    let mut out = Vec::new();
    for a in proof {
        match a {
            Action::AddEmpty { id, hints } => {
                out.push(b'a');
                add_int(&mut out, *id as i128);
                out.push(0);
                hints.iter().for_each(|&h| add_int(&mut out, h as i128));
                out.push(0);
            }
            Action::AddRup { id, clause, hints } => {
                out.push(b'a');
                add_int(&mut out, *id as i128);
                clause.iter().for_each(|&l| add_int(&mut out, l));
                out.push(0);
                hints.iter().for_each(|&h| add_int(&mut out, h as i128));
                out.push(0);
            }
            Action::AddRat {
                id,
                clause,
                hints,
                rat_hints,
                ..
            } => {
                out.push(b'a');
                add_int(&mut out, *id as i128);
                clause.iter().for_each(|&l| add_int(&mut out, l));
                out.push(0);
                hints.iter().for_each(|&h| add_int(&mut out, h as i128));
                for (rid, hs) in rat_hints {
                    add_int(&mut out, -(*rid as i128));
                    hs.iter().for_each(|&h| add_int(&mut out, h as i128));
                }
                out.push(0);
            }
            Action::Del { ids } => {
                out.push(b'd');
                ids.iter().for_each(|&h| add_int(&mut out, h as i128));
                out.push(0);
            }
        }
    }
    out
}

/// A [`Sink`] printing each action on one line, numbers beyond 64 bits as `B`: the form the Lean
/// differential driver prints `parseLRATProof`'s result in.
#[derive(Default)]
pub struct Recorder(pub String);

fn nat(s: &mut String, n: Nat) {
    match n {
        Nat::Small(v) => {
            let _ = write!(s, " {v}");
        }
        Nat::Big => s.push_str(" B"),
    }
}

fn int(s: &mut String, i: &Int) {
    match i {
        Int::Small(v) => {
            let _ = write!(s, " {v}");
        }
        Int::Big { .. } => s.push_str(" B"),
    }
}

impl Sink for Recorder {
    fn add_empty(&mut self, id: Nat, rup_hints: &[Nat]) -> Result<(), Unsupported> {
        let s = &mut self.0;
        s.push('e');
        nat(s, id);
        s.push_str(" ;");
        rup_hints.iter().for_each(|&h| nat(s, h));
        s.push('\n');
        Ok(())
    }

    fn add_rup(&mut self, id: Nat, clause: &[Int], rup_hints: &[Nat]) -> Result<(), Unsupported> {
        let s = &mut self.0;
        s.push('r');
        nat(s, id);
        s.push_str(" ;");
        clause.iter().for_each(|l| int(s, l));
        s.push_str(" ;");
        rup_hints.iter().for_each(|&h| nat(s, h));
        s.push('\n');
        Ok(())
    }

    fn add_rat(
        &mut self,
        id: Nat,
        clause: &[Int],
        pivot: (Atom<'_>, bool),
        rup_hints: &[Nat],
        rat_hints: &[(Nat, Vec<Nat>)],
    ) -> Result<(), Unsupported> {
        let s = &mut self.0;
        s.push('t');
        nat(s, id);
        s.push_str(" ;");
        clause.iter().for_each(|l| int(s, l));
        s.push_str(" ;");
        match pivot.0 {
            Atom::Small(v) => nat(s, Nat::Small(v)),
            Atom::Big(_) => nat(s, Nat::Big),
        }
        s.push_str(if pivot.1 { " 1 ;" } else { " 0 ;" });
        rup_hints.iter().for_each(|&h| nat(s, h));
        for (rid, hs) in rat_hints {
            s.push_str(" ;");
            nat(s, *rid);
            hs.iter().for_each(|&h| nat(s, h));
        }
        s.push('\n');
        Ok(())
    }

    fn del(&mut self, ids: &[Nat]) -> Result<(), Unsupported> {
        let s = &mut self.0;
        s.push('d');
        ids.iter().for_each(|&h| nat(s, h));
        s.push('\n');
        Ok(())
    }
}
