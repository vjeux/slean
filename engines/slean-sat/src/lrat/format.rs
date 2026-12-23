//! For tests of [`super::parse`]: what the model's proofs are as steps, and a [`Sink`] that records what a parser reports.

use super::model::{self, Action};
use super::numbers::{self, Nat, Numbers};
use super::parse::{Groups, Sink, Step};
use super::problem::Unsupported;
use super::{Binary, Text};

/// Each action of `proof` into `sink`. With what its big numbers are.
pub fn each(proof: &[Action], sink: &mut impl Sink) -> Numbers {
    let mut numbers = Numbers::default();
    for a in proof {
        let mut words = |ns: &[u128]| -> Vec<u64> {
            let word = |&n| numbers.word(Nat::Big(&model::limbs(n)));
            ns.iter().map(word).collect()
        };
        let (id, literals, hints, groups): (_, &[i128], _, &[(u128, Vec<u128>)]) = match a {
            Action::AddEmpty { id, hints } => (*id, &[], hints, &[]),
            Action::AddRup { id, clause, hints } => (*id, clause, hints, &[]),
            Action::AddRat {
                id,
                clause,
                hints,
                rat_hints,
                ..
            } => (*id, clause, hints, rat_hints),
            Action::Del { ids } => (0, &[], ids, &[]),
        };
        let (id, hints) = (words(&[id])[0], words(hints));
        let mut flat = Vec::new();
        for (group, hints) in groups {
            flat.extend(words(&[*group]));
            flat.push(hints.len() as u64);
            flat.extend(words(hints));
        }
        let mut clause = Vec::new();
        for &l in literals {
            let word = words(&[l.unsigned_abs()])[0] as i64;
            clause.push(if l > 0 { word } else { -word });
        }
        let (clause, hints) = (&clause[..], &hints[..]);
        let step = match a {
            Action::AddEmpty { .. } => Step::AddEmpty { id, hints },
            Action::AddRup { .. } => Step::AddRup { id, clause, hints },
            Action::AddRat { pivot, .. } => Step::AddRat {
                id,
                clause,
                pivot: (words(&[pivot.0])[0], pivot.1),
                hints,
                groups: Groups(&flat),
            },
            Action::Del { .. } => Step::Del { ids: hints },
        };
        sink.step(step, &numbers).expect("a sink without a limit");
    }
    numbers
}

/// `LRAT.lratProofToString`.
pub fn to_text(proof: &[Action]) -> String {
    let mut text = Text::default();
    each(proof, &mut text);
    text.into_string()
}

/// `LRAT.lratProofToBinary`.
pub fn to_binary(proof: &[Action]) -> Vec<u8> {
    let mut binary = Binary::default();
    each(proof, &mut binary);
    binary.bytes
}

/// A [`Sink`] printing each action on one line: the form the Lean differential driver prints
/// `parseLRATProof`'s result in.
#[derive(Default)]
pub struct Recorder(pub String);

impl Sink for Recorder {
    fn step(&mut self, step: Step<'_>, numbers: &Numbers) -> Result<(), Unsupported> {
        let mut line = Vec::new();
        let nats = |line: &mut Vec<u8>, ns: &[u64]| {
            for &n in ns {
                line.push(b' ');
                numbers::push(line, numbers.nat(n));
            }
        };
        let (kind, ids) = match step {
            Step::AddEmpty { .. } => (b'e', &[][..]),
            Step::AddRup { .. } => (b'r', &[][..]),
            Step::AddRat { .. } => (b't', &[][..]),
            Step::Del { ids } => (b'd', ids),
        };
        line.push(kind);
        nats(&mut line, ids);
        if let Some((id, clause, hints, groups)) = step.added() {
            nats(&mut line, &[id]);
            line.extend(b" ;");
            if kind != b'e' {
                for &l in clause {
                    line.extend(if l < 0 { &b" -"[..] } else { b" " });
                    numbers::push(&mut line, numbers.nat(l.unsigned_abs()));
                }
                line.extend(b" ;");
            }
            if let Step::AddRat { pivot, .. } = step {
                nats(&mut line, &[pivot.0]);
                line.extend(if pivot.1 { b" 1 ;" } else { b" 0 ;" });
            }
            nats(&mut line, hints);
            for (group, hints) in groups {
                line.extend(b" ;");
                nats(&mut line, &[group]);
                nats(&mut line, hints);
            }
        }
        line.push(b'\n');
        self.0.push_str(std::str::from_utf8(&line).expect("ASCII"));
        Ok(())
    }
}
