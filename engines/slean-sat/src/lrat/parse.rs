//! Lean's two LRAT formats (src/Std/Tactic/BVDecide/LRAT/Parser.lean, Copyright (c) 2024 Lean
//! FRO, LLC, Apache 2.0), parsed straight into a [`Sink`] (usually a [`Problem`]) instead of an
//! `Array IntAction`.
//!
//! [`parse`] accepts exactly what Lean's `LRAT.parseLRATProof` accepts and reports the same
//! actions, in the same order, with the same fields; anything else is a [`Reject`]. Callers that
//! must give Lean's verdict on any input fall back to Lean's parser on a reject (the reject's
//! reason is not Lean's error message).
//!
//! The text grammar, from Lean's `Std.Internal.Parsec` combinators (`many` stops at a failure that
//! consumed nothing and fails at one that consumed input; `attempt` makes a failure consume
//! nothing):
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

use super::dimacs::Atom;
use super::limbs;
use super::problem::{Int, Nat, Problem, Unsupported};

/// Why [`parse`] gave up.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reject {
    /// Lean's parser fails on the input too (with its own message).
    Syntax(&'static str),
    /// The sink cannot hold a number of the input.
    Unsupported(Unsupported),
}

impl From<Unsupported> for Reject {
    fn from(u: Unsupported) -> Reject {
        Reject::Unsupported(u)
    }
}

/// Where parsed actions go: `Std.Tactic.BVDecide.LRAT.IntAction`'s constructors.
pub trait Sink {
    fn add_empty(&mut self, id: Nat, rup_hints: &[Nat]) -> Result<(), Unsupported>;
    fn add_rup(&mut self, id: Nat, clause: &[Int], rup_hints: &[Nat]) -> Result<(), Unsupported>;
    fn add_rat(
        &mut self,
        id: Nat,
        clause: &[Int],
        pivot: (Atom<'_>, bool),
        rup_hints: &[Nat],
        rat_hints: &[(Nat, Vec<Nat>)],
    ) -> Result<(), Unsupported>;
    fn del(&mut self, ids: &[Nat]) -> Result<(), Unsupported>;
}

impl Sink for Problem {
    fn add_empty(&mut self, _id: Nat, rup_hints: &[Nat]) -> Result<(), Unsupported> {
        self.push_add_empty(rup_hints.iter().copied())
    }

    fn add_rup(&mut self, _id: Nat, clause: &[Int], rup_hints: &[Nat]) -> Result<(), Unsupported> {
        self.push_add_rup(clause.iter().cloned(), rup_hints.iter().copied())
    }

    fn add_rat(
        &mut self,
        _id: Nat,
        clause: &[Int],
        pivot: (Atom<'_>, bool),
        rup_hints: &[Nat],
        rat_hints: &[(Nat, Vec<Nat>)],
    ) -> Result<(), Unsupported> {
        self.push_add_rat(
            clause.iter().cloned(),
            pivot,
            rup_hints.iter().copied(),
            rat_hints
                .iter()
                .map(|(id, hints)| (*id, None, hints.iter().copied())),
        )
    }

    fn del(&mut self, ids: &[Nat]) -> Result<(), Unsupported> {
        self.push_del(ids.iter().copied())
    }
}

/// `LRAT.parseLRATProof proof` into `sink`: binary if the input starts with `a` or `d`, text
/// otherwise (an empty input is an error).
pub fn parse<S: Sink>(input: &[u8], sink: &mut S) -> Result<(), Reject> {
    match input.first() {
        None => Err(Reject::Syntax("empty input")),
        Some(b'a' | b'd') => parse_binary(input, sink),
        Some(_) => parse_text(input, sink),
    }
}

/// Reusable buffers for one step's fields.
#[derive(Default)]
struct Step {
    clause: Vec<Int>,
    hints: Vec<Nat>,
    rat: Vec<(Nat, Vec<Nat>)>,
}

impl Step {
    fn clear(&mut self) {
        self.clause.clear();
        self.hints.clear();
        self.rat.clear();
    }

    /// `parseRat`'s (and the binary `parseAdd`'s) choice of action.
    fn emit<S: Sink>(&self, id: Nat, sink: &mut S) -> Result<(), Reject> {
        match (self.clause.first(), self.rat.is_empty()) {
            (None, true) => Ok(sink.add_empty(id, &self.hints)?),
            (None, false) => Err(Reject::Syntax(
                "There cannot be any ratHints for adding the empty clause",
            )),
            (Some(first), true) if self.hints.is_empty() => {
                Ok(sink.add_rat(id, &self.clause, pivot(first), &[], &[])?)
            }
            (Some(_), true) => Ok(sink.add_rup(id, &self.clause, &self.hints)?),
            (Some(first), false) => {
                Ok(sink.add_rat(id, &self.clause, pivot(first), &self.hints, &self.rat)?)
            }
        }
    }
}

/// `getPivot`: the first literal as `(natAbs, positive)`.
fn pivot(first: &Int) -> (Atom<'_>, bool) {
    match first {
        Int::Small(v) => (Atom::Small(v.unsigned_abs()), *v > 0),
        Int::Big { positive, limbs } => (Atom::Big(limbs), *positive),
    }
}

/// The text parser's cursor.
struct Text<'a> {
    s: &'a [u8],
    i: usize,
}

impl Text<'_> {
    #[inline]
    fn peek(&self) -> Option<u8> {
        self.s.get(self.i).copied()
    }

    /// `skipByteChar c`.
    #[inline]
    fn byte(&mut self, c: u8, what: &'static str) -> Result<(), Reject> {
        if self.peek() == Some(c) {
            self.i += 1;
            Ok(())
        } else {
            Err(Reject::Syntax(what))
        }
    }

    /// `attempt parsePos` (`digits`, then not `0`): the number, or `None` with nothing consumed.
    #[inline]
    fn pos(&mut self) -> Option<Nat> {
        let start = self.i;
        let mut v: u64 = 0;
        let mut big = false;
        while let Some(d @ b'0'..=b'9') = self.peek() {
            self.i += 1;
            match v
                .checked_mul(10)
                .and_then(|x| x.checked_add((d - b'0') as u64))
            {
                Some(x) => v = x,
                None => big = true,
            }
        }
        if self.i == start || (!big && v == 0) {
            self.i = start;
            return None;
        }
        Some(if big { Nat::Big } else { Nat::Small(v) })
    }

    /// `attempt parseLit`.
    #[inline]
    fn lit(&mut self) -> Option<Int> {
        let start = self.i;
        let neg = self.peek() == Some(b'-');
        if neg {
            self.i += 1;
        }
        let digits = self.i;
        let int = match self.pos() {
            Some(Nat::Small(v)) if v <= i64::MAX as u64 => {
                Int::Small(if neg { -(v as i64) } else { v as i64 })
            }
            Some(_) => Int::Big {
                positive: !neg,
                limbs: limbs::from_decimal(&self.s[digits..self.i]),
            },
            None => {
                self.i = start;
                return None;
            }
        };
        Some(int)
    }

    /// `parseIdList`: `many (attempt parseId <* ' ')` into `out`.
    #[inline]
    fn ids(&mut self, out: &mut Vec<Nat>) -> Result<(), Reject> {
        while let Some(id) = self.pos() {
            self.byte(b' ', "expected ' ' after an id")?;
            out.push(id);
        }
        Ok(())
    }

    /// `skipNewline`: `'\n' <|> "\r\n"`.
    fn newline(&mut self) -> Result<(), Reject> {
        match self.peek() {
            Some(b'\n') => {
                self.i += 1;
                Ok(())
            }
            Some(b'\r') if self.s.get(self.i + 1) == Some(&b'\n') => {
                self.i += 2;
                Ok(())
            }
            _ => Err(Reject::Syntax("expected a newline")),
        }
    }
}

/// `Text.parseActions`.
fn parse_text<S: Sink>(input: &[u8], sink: &mut S) -> Result<(), Reject> {
    let mut t = Text { s: input, i: 0 };
    let mut step = Step::default();
    loop {
        match t.peek() {
            None => return Err(Reject::Syntax("unexpected end of input")),
            Some(b'c') => {
                while matches!(t.peek(), Some(b) if b != b'\n' && b != b'\r') {
                    t.i += 1;
                }
            }
            Some(_) => {
                // `parseAction`: an id (not under `attempt`: a `0` id fails the parse).
                let id = t.pos().ok_or(Reject::Syntax("expected a step id"))?;
                t.byte(b' ', "expected ' ' after the step id")?;
                step.clear();
                if t.peek() == Some(b'd') {
                    t.i += 1;
                    t.byte(b' ', "expected ' ' after 'd'")?;
                    t.ids(&mut step.hints)?;
                    t.byte(b'0', "expected the deletion's 0")?;
                    sink.del(&step.hints)?;
                } else {
                    // `parseRat`.
                    while let Some(l) = t.lit() {
                        t.byte(b' ', "expected ' ' after a literal")?;
                        step.clause.push(l);
                    }
                    t.byte(b'0', "expected the clause's 0")?;
                    t.byte(b' ', "expected ' ' after the clause's 0")?;
                    t.ids(&mut step.hints)?;
                    // `many (attempt parseRes)`: a group that fails anywhere is not a group.
                    loop {
                        let start = t.i;
                        if t.peek() != Some(b'-') {
                            break;
                        }
                        t.i += 1;
                        let Some(rid) = t.pos() else {
                            t.i = start;
                            break;
                        };
                        let mut hints = Vec::new();
                        if t.byte(b' ', "").is_err() || t.ids(&mut hints).is_err() {
                            t.i = start;
                            break;
                        }
                        step.rat.push((rid, hints));
                    }
                    t.byte(b'0', "expected the step's 0")?;
                    step.emit(id, sink)?;
                }
            }
        }
        t.newline()?;
        if t.i == input.len() {
            return Ok(());
        }
    }
}

/// The binary parser's cursor.
struct Binary<'a> {
    s: &'a [u8],
    i: usize,
}

impl Binary<'_> {
    /// `peek!`.
    #[inline]
    fn peek(&self) -> Result<u8, Reject> {
        self.s
            .get(self.i)
            .copied()
            .ok_or(Reject::Syntax("unexpected end of input"))
    }

    /// `Binary.parseLit`: at most five bytes (a 32-bit `uidx`), no zero byte.
    #[inline]
    fn lit(&mut self) -> Result<i64, Reject> {
        let mut uidx: u64 = 0;
        let mut shift = 0;
        loop {
            let uch = self.peek()?;
            self.i += 1;
            if shift == 28 && uch & !15 != 0 {
                return Err(Reject::Syntax("Excessive literal"));
            }
            if uch == 0 {
                return Err(Reject::Syntax("Invalid zero byte in literal"));
            }
            uidx |= ((uch & 127) as u64) << shift;
            if uch & 128 == 0 {
                let idx = (uidx >> 1) as i64;
                return Ok(if uidx & 1 != 0 { -idx } else { idx });
            }
            shift += 7;
        }
    }

    /// `Binary.parsePos`.
    #[inline]
    fn pos(&mut self) -> Result<Nat, Reject> {
        let l = self.lit()?;
        if l > 0 {
            Ok(Nat::Small(l as u64))
        } else {
            Err(Reject::Syntax(
                "parsed non positive lit where positive was expected",
            ))
        }
    }

    /// `parseIdList`: `manyTillNegOrZero parseId`.
    #[inline]
    fn ids(&mut self, out: &mut Vec<Nat>) -> Result<(), Reject> {
        loop {
            let b = self.peek()?;
            if b & 1 != 0 || b == 0 {
                return Ok(());
            }
            out.push(self.pos()?);
        }
    }

    /// `parseZero`.
    #[inline]
    fn zero(&mut self) -> Result<(), Reject> {
        if self.peek()? == 0 {
            self.i += 1;
            Ok(())
        } else {
            Err(Reject::Syntax("expected a zero byte"))
        }
    }
}

/// `Binary.parseActions`: `many parseAction` then the end of the input.
fn parse_binary<S: Sink>(input: &[u8], sink: &mut S) -> Result<(), Reject> {
    let mut b = Binary { s: input, i: 0 };
    let mut step = Step::default();
    while b.i < input.len() {
        let discr = input[b.i];
        b.i += 1;
        step.clear();
        match discr {
            b'a' => {
                let id = b.pos()?;
                // `manyTillZero parseLit`.
                while b.peek()? != 0 {
                    step.clause.push(Int::Small(b.lit()?));
                }
                b.zero()?;
                b.ids(&mut step.hints)?;
                // `manyTillZero parseRes`: `parseNeg` then `parseIdList`.
                while b.peek()? != 0 {
                    let l = b.lit()?;
                    if l >= 0 {
                        return Err(Reject::Syntax(
                            "parsed non negative lit where negative was expected",
                        ));
                    }
                    let mut hints = Vec::new();
                    b.ids(&mut hints)?;
                    step.rat.push((Nat::Small(l.unsigned_abs()), hints));
                }
                b.zero()?;
                step.emit(id, sink)?;
            }
            b'd' => {
                b.ids(&mut step.hints)?;
                b.zero()?;
                sink.del(&step.hints)?;
            }
            _ => return Err(Reject::Syntax("Expected a or d")),
        }
    }
    Ok(())
}
