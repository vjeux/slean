//! Lean's LRAT printers (`LRAT.lratProofToString` and `LRAT.lratProofToBinary`, src/Std/Tactic/BVDecide/LRAT/Parser.lean,
//! Copyright (c) 2024 Lean FRO, LLC, Apache 2.0), as [`Sink`]s that print each step they get.

use super::numbers::{self, Nat, Numbers};
use super::parse::{Sink, Step};
use super::problem::Unsupported;

/// `lratProofToString`: a line for each step (deletions with the step id 1, which doesn't matter).
#[derive(Default)]
pub struct Text(Vec<u8>);

impl Text {
    /// With room for `bytes`.
    pub fn with_capacity(bytes: usize) -> Text {
        Text(Vec::with_capacity(bytes))
    }

    pub fn into_string(self) -> String {
        String::from_utf8(self.0).expect("ASCII")
    }

    #[inline]
    fn nat(&mut self, n: u64, numbers: &Numbers) {
        numbers::push(&mut self.0, numbers.nat(n));
        self.0.push(b' ');
    }

    #[inline]
    fn nats(&mut self, ns: &[u64], numbers: &Numbers) {
        ns.iter().for_each(|&n| self.nat(n, numbers));
    }
}

impl Sink for Text {
    fn step(&mut self, step: Step<'_>, numbers: &Numbers) -> Result<(), Unsupported> {
        if let Step::Del { ids } = step {
            self.0.extend_from_slice(b"1 d ");
            self.nats(ids, numbers);
        }
        let Some((id, clause, hints, groups)) = step.added() else {
            self.0.extend_from_slice(b"0\n");
            return Ok(());
        };
        self.nat(id, numbers);
        for &l in clause {
            if l < 0 {
                self.0.push(b'-');
            }
            self.nat(l.unsigned_abs(), numbers);
        }
        self.0.extend_from_slice(b"0 ");
        self.nats(hints, numbers);
        for (group, hints) in groups {
            self.0.push(b'-');
            self.nat(group, numbers);
            self.nats(hints, numbers);
        }
        self.0.extend_from_slice(b"0\n");
        Ok(())
    }
}

/// `lratProofToBinary`: drat-trim's format.
#[derive(Default)]
pub struct Binary {
    pub bytes: Vec<u8>,
    /// How many of `addInt`'s assertions failed, that a number has 64 bits with its sign. `ByteArray`'s default follows
    /// each: what was printed is gone.
    pub failed: usize,
}

impl Binary {
    /// `addInt lit`: `2 * |lit|`, plus one when `lit ≤ 0`, by `variableLengthEncode`, which writes nothing once the rest is
    /// 0. `n` is the word of `|lit|`.
    fn int(&mut self, n: u64, positive: bool, numbers: &Numbers) {
        let mapped = match numbers.nat(n) {
            Nat::Small(n) => n.checked_mul(2),
            Nat::Big(_) => None,
        };
        let Some(mapped) = mapped else {
            self.failed += 1;
            self.bytes.clear();
            return;
        };
        let mut v = if positive { mapped } else { mapped | 1 };
        while v != 0 {
            let low = v as u8 & 127;
            self.bytes.push(if v > 127 { low | 128 } else { low });
            v >>= 7;
        }
    }

    /// `addNat` for each.
    fn nats(&mut self, ns: &[u64], numbers: &Numbers) {
        ns.iter().for_each(|&n| self.int(n, n > 0, numbers));
    }
}

impl Sink for Binary {
    fn step(&mut self, step: Step<'_>, numbers: &Numbers) -> Result<(), Unsupported> {
        if let Step::Del { ids } = step {
            self.bytes.push(b'd');
            self.nats(ids, numbers);
        }
        let Some((id, clause, hints, groups)) = step.added() else {
            self.bytes.push(0);
            return Ok(());
        };
        self.bytes.push(b'a');
        self.nats(&[id], numbers);
        for &l in clause {
            self.int(l.unsigned_abs(), l > 0, numbers);
        }
        self.bytes.push(0);
        self.nats(hints, numbers);
        for (group, hints) in groups {
            self.int(group, false, numbers);
            self.nats(hints, numbers);
        }
        self.bytes.push(0);
        Ok(())
    }
}
