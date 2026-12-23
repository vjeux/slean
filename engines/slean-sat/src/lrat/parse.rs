//! Lean's two LRAT formats (src/Std/Tactic/BVDecide/LRAT/Parser.lean, Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0), parsed straight into a [`Sink`]: the checker's [`super::Problem`], a
//! [`super::Proof`] to be trimmed, or an `Array IntAction` (slean-init).
//!
//! [`parse`] accepts exactly what Lean's `LRAT.parseLRATProof` accepts and reports the same
//! actions, in the same order, with the same fields; anything else is a [`Reject`] with Lean's
//! message. For that it keeps to the semantics of `Std.Internal.Parsec.ByteArray`: a failing step
//! fails where it stands (after what it consumed), `attempt` rewinds, `many` and `<|>` go on only
//! after a failure that consumed nothing, and `Parser.run` reports `offset <pos>: <error>`.
//!
//! The text grammar:
//! ```text
//! file    := line+                        (the input ends right after a newline)
//! line    := 'c' [^\r\n]* NL | action NL
//! NL      := '\n' | '\r\n'
//! action  := POS ' ' ('d' ' ' (POS ' ')* '0' | add)
//! add     := (LIT ' ')* '0' ' ' (POS ' ')* (NEG ' ' (POS ' ')*)* '0'
//! POS     := digit+ whose value is not 0    NEG := '-' POS    LIT := POS | NEG
//! ```
//! An add step with no literals and no RAT hints is `addEmpty`; no literals with RAT hints is an
//! error; literals and no RAT hints is `addRup`, or `addRat` with no hints at all if it has no
//! RUP hints either; literals and RAT hints is `addRat`. A RAT step's pivot is its first literal.
//!
//! The binary format (drat-trim's, as Lean reads it): steps `'a' id lit* 0 hint* (-id hint*)* 0`
//! and `'d' id* 0`, each number a variable-length unsigned integer whose low bit is the sign; an
//! input starting with `a` or `d` is binary, anything else text.

use super::numbers::{self, Nat, Numbers, OWN};
use super::problem::Unsupported;

/// Why there is no answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reject {
    /// Lean's function fails too, with this error.
    Lean(String),
    /// The sink cannot hold a number of the input.
    Unsupported(Unsupported),
}

impl From<Unsupported> for Reject {
    fn from(u: Unsupported) -> Reject {
        Reject::Unsupported(u)
    }
}

/// `Std.Tactic.BVDecide.LRAT.IntAction`, its numbers as words ([`Numbers`]).
#[derive(Clone, Copy, Debug)]
pub enum Step<'a> {
    AddEmpty {
        id: u64,
        hints: &'a [u64],
    },
    AddRup {
        id: u64,
        clause: &'a [i64],
        hints: &'a [u64],
    },
    AddRat {
        id: u64,
        clause: &'a [i64],
        pivot: (u64, bool),
        hints: &'a [u64],
        groups: Groups<'a>,
    },
    Del {
        ids: &'a [u64],
    },
}

/// What a step that adds a clause has: its id, the clause, its hints and its groups.
pub type Added<'a> = (u64, &'a [i64], &'a [u64], Groups<'a>);

impl<'a> Step<'a> {
    /// The step's fields, unless it's a deletion. (Of a RAT step, all but the pivot.)
    #[inline]
    pub fn added(self) -> Option<Added<'a>> {
        match self {
            Step::AddEmpty { id, hints } => Some((id, &[], hints, Groups(&[]))),
            Step::AddRup { id, clause, hints } => Some((id, clause, hints, Groups(&[]))),
            Step::AddRat {
                id,
                clause,
                hints,
                groups,
                ..
            } => Some((id, clause, hints, groups)),
            Step::Del { .. } => None,
        }
    }
}

/// The hints of a RAT step's groups: of each, the id of its clause, how many there are, and these.
#[derive(Clone, Copy, Debug)]
pub struct Groups<'a>(pub &'a [u64]);

impl<'a> Iterator for Groups<'a> {
    type Item = (u64, &'a [u64]);

    fn next(&mut self) -> Option<Self::Item> {
        let (&[id, n], rest) = self.0.split_first_chunk()?;
        let (hints, rest) = rest.split_at(n as usize);
        self.0 = rest;
        Some((id, hints))
    }
}

/// Where a proof's steps go.
pub trait Sink {
    fn step(&mut self, step: Step<'_>, numbers: &Numbers) -> Result<(), Unsupported>;
}

/// `LRAT.parseLRATProof input` into `sink`: binary if the input starts with `a` or `d`, text
/// otherwise. With what its big numbers are.
pub fn parse(input: &[u8], sink: &mut impl Sink) -> Result<Numbers, Reject> {
    let mut p = Parser {
        s: input,
        at: 0,
        numbers: Numbers::default(),
    };
    let parsed = p.peek().and_then(|b| match b {
        b'a' | b'd' => binary(&mut p, sink),
        _ => text(&mut p, sink),
    });
    let what = match parsed {
        Ok(()) => return Ok(p.numbers),
        Err(E::Unsupported(u)) => return Err(u.into()),
        Err(E::Eof) => "unexpected end of input".to_string(),
        Err(E::Byte(want)) => format!("expected: '{want}'"),
        Err(E::Bytes { want, got }) => format!("expected byte {want}, got {got}"),
        Err(E::Discr(got)) => format!("Expected a or d got: {got}"),
        Err(E::Other(what)) => what.to_string(),
    };
    Err(Reject::Lean(format!("offset {}: {what}", p.at)))
}

/// `Std.Internal.Parsec.Error`. (A message is written only for the one that ends the parse.)
enum E {
    Eof,
    Byte(u8),
    Bytes { want: u8, got: u8 },
    Discr(u8),
    Other(&'static str),
    Unsupported(Unsupported),
}

type R<T> = Result<T, E>;

/// The fields of a step being read.
#[derive(Default)]
struct Fields {
    clause: Vec<i64>,
    hints: Vec<u64>,
    /// As [`Groups`] has them.
    groups: Vec<u64>,
}

impl Fields {
    fn clear(&mut self) {
        self.clause.clear();
        self.hints.clear();
        self.groups.clear();
    }

    /// `parseRat`'s and `parseAdd`'s choice of action.
    fn add(&self, id: u64) -> R<Step<'_>> {
        let (clause, hints) = (&self.clause[..], &self.hints[..]);
        // `getPivot`: the first literal
        let rat = |l: i64| Step::AddRat {
            id,
            clause,
            pivot: (l.unsigned_abs(), l > 0),
            hints,
            groups: Groups(&self.groups),
        };
        match (clause.first(), self.groups.is_empty()) {
            (None, true) => Ok(Step::AddEmpty { id, hints }),
            (None, false) => Err(E::Other(
                "There cannot be any ratHints for adding the empty clause",
            )),
            // An addition without any hints can only be checked as a RAT step without resolution
            // candidates, e.g. a BVA definition clause on a fresh pivot variable.
            (Some(&l), true) if hints.is_empty() => Ok(rat(l)),
            (Some(_), true) => Ok(Step::AddRup { id, clause, hints }),
            (Some(&l), false) => Ok(rat(l)),
        }
    }
}

/// A `ByteArray.Iterator`: after a failure `at` is where Parsec's error stands.
struct Parser<'a> {
    s: &'a [u8],
    at: usize,
    numbers: Numbers,
}

impl Parser<'_> {
    /// `peek!`.
    #[inline]
    fn peek(&self) -> R<u8> {
        self.s.get(self.at).copied().ok_or(E::Eof)
    }

    /// `skipByte c`.
    #[inline]
    fn byte(&mut self, c: u8) -> R<()> {
        if self.peek()? != c {
            return Err(E::Byte(c));
        }
        self.at += 1;
        Ok(())
    }

    /// `attempt p`, for a caller that goes on without it.
    #[inline]
    fn attempt<T>(&mut self, p: impl FnOnce(&mut Self) -> R<T>) -> Option<T> {
        let at = self.at;
        let r = p(self).ok();
        if r.is_none() {
            self.at = at;
        }
        r
    }

    fn emit(&mut self, step: Step<'_>, sink: &mut impl Sink) -> R<()> {
        sink.step(step, &self.numbers).map_err(E::Unsupported)
    }

    // `Parser.Text`:

    /// `parsePos` (and `parseId`): `digits`, not 0.
    #[inline]
    fn pos(&mut self) -> R<u64> {
        let from = self.at;
        // (under 2^62, there is room for one more digit)
        let mut n = 0;
        while let Some(d @ b'0'..=b'9') = self.s.get(self.at)
            && n < OWN / 10
        {
            n = n * 10 + u64::from(d - b'0');
            self.at += 1;
        }
        if self.at == from {
            self.peek()?;
            return Err(E::Other("digit expected"));
        }
        if self.s.get(self.at).is_some_and(u8::is_ascii_digit) {
            while self.s.get(self.at).is_some_and(u8::is_ascii_digit) {
                self.at += 1;
            }
            let limbs = numbers::from_decimal(&self.s[from..self.at]);
            n = self.numbers.word(Nat::Big(&limbs));
        }
        match n {
            0 => Err(E::Other("id was 0")),
            n => Ok(n),
        }
    }

    /// `parseLit`.
    #[inline]
    fn lit(&mut self) -> R<i64> {
        if self.peek()? != b'-' {
            return self.pos().map(|n| n as i64);
        }
        self.at += 1;
        self.pos().map(|n| -(n as i64))
    }

    /// `parseIdList`: `many (do let ident ← attempt parseId; skipByteChar ' '; return ident)`.
    #[inline]
    fn ids(&mut self, out: &mut Vec<u64>) -> R<()> {
        while let Some(id) = self.attempt(Self::pos) {
            self.byte(b' ')?;
            out.push(id);
        }
        Ok(())
    }

    /// `parseRes`, as the last of `groups`.
    fn group(&mut self, groups: &mut Vec<u64>) -> R<()> {
        self.byte(b'-')?;
        let id = self.pos()?;
        self.byte(b' ')?;
        let at = groups.len();
        groups.extend([id, 0]);
        self.ids(groups)?;
        groups[at + 1] = (groups.len() - at - 2) as u64;
        Ok(())
    }

    /// `skipNewline`: `skipByteChar '\n' <|> skipString "\r\n"`.
    fn newline(&mut self) -> R<()> {
        if self.peek()? == b'\n' {
            self.at += 1;
            return Ok(());
        }
        for want in *b"\r\n" {
            let got = self.peek()?;
            if got != want {
                return Err(E::Bytes { want, got });
            }
            self.at += 1;
        }
        Ok(())
    }

    // `Parser.Binary`:

    /// `parseLit`: at most five bytes (a 32-bit `uidx`), no zero byte.
    #[inline]
    fn varint(&mut self) -> R<i64> {
        let (mut uidx, mut shift) = (0u64, 0);
        loop {
            let uch = self.peek()?;
            self.at += 1;
            if shift == 28 && uch & !15 != 0 {
                return Err(E::Other("Excessive literal"));
            }
            if uch == 0 {
                return Err(E::Other("Invalid zero byte in literal"));
            }
            uidx |= u64::from(uch & 127) << shift;
            if uch & 128 == 0 {
                let idx = (uidx >> 1) as i64;
                return Ok(if uidx & 1 != 0 { -idx } else { idx });
            }
            shift += 7;
        }
    }

    /// `parsePos` (and `parseId`).
    #[inline]
    fn positive(&mut self) -> R<u64> {
        match self.varint()? {
            l @ 1.. => Ok(l as u64),
            _ => Err(E::Other(
                "parsed non positive lit where positive was expected",
            )),
        }
    }

    /// `parseIdList`: `manyTillNegOrZero parseId`.
    #[inline]
    fn positives(&mut self, out: &mut Vec<u64>) -> R<()> {
        loop {
            let b = self.peek()?;
            if b & 1 != 0 || b == 0 {
                return Ok(());
            }
            out.push(self.positive()?);
        }
    }
}

/// `Text.parseActions`.
fn text(p: &mut Parser<'_>, sink: &mut impl Sink) -> R<()> {
    let mut f = Fields::default();
    loop {
        if p.peek()? == b'c' {
            // `many (satisfy (· ∉ ['\n', '\r']))`
            let rest = &p.s[p.at..];
            let end = rest.iter().position(|b| matches!(b, b'\n' | b'\r'));
            p.at += end.unwrap_or(rest.len());
        } else {
            // `parseAction`
            let id = p.pos()?;
            p.byte(b' ')?;
            f.clear();
            if p.peek()? == b'd' {
                p.at += 1;
                p.byte(b' ')?;
                p.ids(&mut f.hints)?;
                p.byte(b'0')?;
                p.emit(Step::Del { ids: &f.hints }, sink)?;
            } else {
                // `parseRat`
                while let Some(l) = p.attempt(Parser::lit) {
                    p.byte(b' ')?;
                    f.clause.push(l);
                }
                p.byte(b'0')?;
                p.byte(b' ')?;
                p.ids(&mut f.hints)?;
                // `many (attempt parseRes)`: one that fails anywhere is none.
                loop {
                    let n = f.groups.len();
                    if p.attempt(|p| p.group(&mut f.groups)).is_none() {
                        f.groups.truncate(n);
                        break;
                    }
                }
                p.byte(b'0')?;
                p.emit(f.add(id)?, sink)?;
            }
        }
        p.newline()?;
        if p.at == p.s.len() {
            return Ok(());
        }
    }
}

/// `Binary.parseActions`: `many parseAction` then the end of the input.
fn binary(p: &mut Parser<'_>, sink: &mut impl Sink) -> R<()> {
    let mut f = Fields::default();
    while let Some(&discr) = p.s.get(p.at) {
        p.at += 1;
        f.clear();
        match discr {
            b'a' => {
                let id = p.positive()?;
                // `manyTillZero parseLit`
                while p.peek()? != 0 {
                    f.clause.push(p.varint()?);
                }
                p.byte(0)?;
                p.positives(&mut f.hints)?;
                // `manyTillZero parseRes`: `parseNeg` then `parseIdList`
                while p.peek()? != 0 {
                    let l = p.varint()?;
                    if l >= 0 {
                        return Err(E::Other(
                            "parsed non negative lit where negative was expected",
                        ));
                    }
                    let at = f.groups.len();
                    f.groups.extend([l.unsigned_abs(), 0]);
                    p.positives(&mut f.groups)?;
                    f.groups[at + 1] = (f.groups.len() - at - 2) as u64;
                }
                p.byte(0)?;
                p.emit(f.add(id)?, sink)?;
            }
            b'd' => {
                p.positives(&mut f.hints)?;
                p.byte(0)?;
                p.emit(Step::Del { ids: &f.hints }, sink)?;
            }
            _ => return Err(E::Discr(discr)),
        }
    }
    Ok(())
}
