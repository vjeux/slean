//! Std/Tactic/BVDecide/LRAT/Parser.lean (Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002
//! FR29): LRAT proofs read and written in their two formats, drat-trim's binary one and the text
//! one, line for line over `Std.Internal.Parsec.ByteArray`'s semantics: a failing step fails where
//! it stands (after what it consumed), `attempt` rewinds, `<|>` and `many` take the other branch or
//! stop only on a failure that consumed nothing, and `Parser.run` reports `offset <pos>: <error>`.

use lean_obj::{Int, LArray, LByteArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, Inhabited};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::lean_std::tactic::bv_decide::lrat::actions::{Action, ActionApi, ActionView};
use lean_types::{ByteArray, Prod, ProdApi};
use std::fmt::Write as _;

/// `Std.Tactic.BVDecide.LRAT.IntAction`.
pub type IntAction = Action<LArray<Int>, Nat>;

/// `Std.Internal.Parsec.Error`.
enum E {
    Eof,
    Other(String),
}

type R<T> = Result<T, E>;

fn fail<T>(msg: impl Into<String>) -> R<T> {
    Err(E::Other(msg.into()))
}

/// A `ByteArray.Iterator`: the input and the position of the next byte. A failed step leaves
/// `pos` where Parsec's error stands.
struct P<'a> {
    b: &'a [u8],
    pos: usize,
}

impl P<'_> {
    /// `peek!`.
    fn peek(&self) -> R<u8> {
        self.b.get(self.pos).copied().ok_or(E::Eof)
    }
    /// `any`.
    fn any(&mut self) -> R<u8> {
        let c = self.peek()?;
        self.pos += 1;
        Ok(c)
    }
    /// `isEof`.
    fn is_eof(&self) -> bool {
        self.pos >= self.b.len()
    }
    /// `eof`.
    fn eof(&self) -> R<()> {
        if self.is_eof() {
            Ok(())
        } else {
            fail("expected end of input")
        }
    }
    /// `skipByte b` (`pbyte b`): fails where it stands.
    fn skip_byte(&mut self, b: u8) -> R<()> {
        let got = self.peek()?;
        if got == b {
            self.pos += 1;
            Ok(())
        } else {
            fail(format!("expected: '{b}'"))
        }
    }
    /// `skipString s` (`skipBytes`): fails at the first byte that differs.
    fn skip_bytes(&mut self, s: &[u8]) -> R<()> {
        for &want in s {
            let got = self.peek()?;
            if got != want {
                return fail(format!("expected byte {want}, got {got}"));
            }
            self.pos += 1;
        }
        Ok(())
    }
    /// `attempt p`: a failure of `p` stands where `p` started.
    fn attempt<T>(&mut self, p: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let start = self.pos;
        let r = p(self);
        if r.is_err() {
            self.pos = start;
        }
        r
    }
    /// `tryCatch p some (fun _ => none)`: `None` when `p` failed without consuming input.
    fn optional<T>(&mut self, p: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        let start = self.pos;
        match p(self) {
            Ok(v) => Ok(Some(v)),
            Err(_) if self.pos == start => Ok(None),
            Err(e) => Err(e),
        }
    }
    /// `many p`.
    fn many<T>(&mut self, mut p: impl FnMut(&mut Self) -> R<T>) -> R<Vec<T>> {
        let mut acc = Vec::new();
        while let Some(v) = self.optional(&mut p)? {
            acc.push(v);
        }
        Ok(acc)
    }
    /// `digits`: a `digit` (attempted), then `digitsCore`'s `acc * 10 + digit` to the last digit.
    fn digits(&mut self) -> R<Nat> {
        let first = self.attempt(|p| {
            let b = p.any()?;
            if b.is_ascii_digit() {
                Ok(b - b'0')
            } else {
                fail("digit expected")
            }
        })?;
        let mut small = u64::from(first);
        let mut big: Option<Nat> = None;
        while let Some(&c) = self.b.get(self.pos) {
            if !c.is_ascii_digit() {
                break;
            }
            let d = u64::from(c - b'0');
            big = match big {
                Some(n) => Some(n.mul(&Nat::from_u64(10)).add(&Nat::from_u64(d))),
                None => match small.checked_mul(10).and_then(|x| x.checked_add(d)) {
                    Some(v) => {
                        small = v;
                        None
                    }
                    None => Some(
                        Nat::from_u64(small)
                            .mul(&Nat::from_u64(10))
                            .add(&Nat::from_u64(d)),
                    ),
                },
            };
            self.pos += 1;
        }
        Ok(big.unwrap_or_else(|| Nat::from_u64(small)))
    }
}

/// `Parser.getPivot clause`: its first literal, as a variable and a polarity.
fn get_pivot(clause: &[Int]) -> Obj {
    let pivot = &clause[0];
    let positive = *pivot > Int::from_i64(0);
    Prod::<Nat, Obj>::new(pivot.nat_abs(), Obj::boxed(usize::from(positive))).into_obj()
}

fn nats(v: Vec<Nat>) -> LArray<Nat> {
    LArray::from_vec(v)
}

/// `parseRat`'s and `parseAdd`'s choice of action by the sizes of the clause and the RAT hints.
fn add_action(
    ident: Nat,
    clause: Vec<Int>,
    rup_hints: Vec<Nat>,
    rat_hints: Vec<(Nat, Vec<Nat>)>,
) -> R<IntAction> {
    match (clause.len(), rat_hints.len()) {
        (0, 0) => Ok(IntAction::add_empty(ident, nats(rup_hints))),
        (0, _) => fail("There cannot be any ratHints for adding the empty clause"),
        (_, 0) if rup_hints.is_empty() => {
            // An addition without any hints can only be checked as a RAT step without resolution
            // candidates, e.g. a BVA definition clause on a fresh pivot variable.
            let pivot = get_pivot(&clause);
            Ok(IntAction::add_rat(
                ident,
                LArray::from_vec(clause),
                pivot,
                LArray::new(),
                LArray::new(),
            ))
        }
        (_, 0) => Ok(IntAction::add_rup(
            ident,
            LArray::from_vec(clause),
            nats(rup_hints),
        )),
        (_, _) => {
            let pivot = get_pivot(&clause);
            let rat = rat_hints
                .into_iter()
                .map(|(n, ids)| Prod::new(n, nats(ids)))
                .collect();
            Ok(IntAction::add_rat(
                ident,
                LArray::from_vec(clause),
                pivot,
                nats(rup_hints),
                LArray::from_vec(rat),
            ))
        }
    }
}

/// `Parser.Text`.
mod text {
    use super::*;

    /// `skipNewline`: `skipByteChar '\n' <|> skipString "\r\n"`.
    fn skip_newline(p: &mut P<'_>) -> R<()> {
        match p.optional(|p| p.skip_byte(b'\n'))? {
            Some(()) => Ok(()),
            None => p.skip_bytes(b"\r\n"),
        }
    }
    /// `parsePos` (and `parseId`).
    fn parse_pos(p: &mut P<'_>) -> R<Nat> {
        let ident = p.digits()?;
        if ident.is_zero() {
            fail("id was 0")
        } else {
            Ok(ident)
        }
    }
    /// `parseNeg`.
    fn parse_neg(p: &mut P<'_>) -> R<Int> {
        p.skip_byte(b'-')?;
        let nat = parse_pos(p)?;
        Ok(Int::of_nat(&nat).neg())
    }
    /// `parseZero`.
    fn parse_zero(p: &mut P<'_>) -> R<()> {
        p.skip_byte(b'0')
    }
    /// `parseIdList`: `many idWs`.
    fn parse_id_list(p: &mut P<'_>) -> R<Vec<Nat>> {
        p.many(|p| {
            let ident = p.attempt(parse_pos)?;
            p.skip_byte(b' ')?;
            Ok(ident)
        })
    }
    /// `parseDelete`.
    fn parse_delete(p: &mut P<'_>) -> R<IntAction> {
        p.skip_byte(b'd')?;
        p.skip_byte(b' ')?;
        let ids = parse_id_list(p)?;
        parse_zero(p)?;
        Ok(IntAction::del(nats(ids)))
    }
    /// `parseLit`.
    fn parse_lit(p: &mut P<'_>) -> R<Int> {
        if p.peek()? == b'-' {
            parse_neg(p)
        } else {
            Ok(Int::of_nat(&parse_pos(p)?))
        }
    }
    /// `parseClause`: `many litWs`, then `parseZero`.
    fn parse_clause(p: &mut P<'_>) -> R<Vec<Int>> {
        let lits = p.many(|p| {
            let lit = p.attempt(parse_lit)?;
            p.skip_byte(b' ')?;
            Ok(lit)
        })?;
        parse_zero(p)?;
        Ok(lits)
    }
    /// `parseRes`.
    fn parse_res(p: &mut P<'_>) -> R<(Nat, Vec<Nat>)> {
        let lhs = parse_neg(p)?;
        p.skip_byte(b' ')?;
        let idents = parse_id_list(p)?;
        Ok((lhs.nat_abs(), idents))
    }
    /// `parseRat ident`.
    fn parse_rat(p: &mut P<'_>, ident: Nat) -> R<IntAction> {
        let clause = parse_clause(p)?;
        p.skip_byte(b' ')?;
        let rup_hints = parse_id_list(p)?;
        let rat_hints = p.many(|p| p.attempt(parse_res))?;
        parse_zero(p)?;
        add_action(ident, clause, rup_hints, rat_hints)
    }
    /// `parseAction`.
    fn parse_action(p: &mut P<'_>) -> R<IntAction> {
        let ident = parse_pos(p)?;
        p.skip_byte(b' ')?;
        if p.peek()? == b'd' {
            parse_delete(p)
        } else {
            parse_rat(p, ident)
        }
    }
    /// `parseActions` (`go #[]`): comment lines skipped, an action per other line, to the end.
    pub(super) fn parse_actions(p: &mut P<'_>) -> R<Vec<IntAction>> {
        let mut actions = Vec::new();
        loop {
            if p.peek()? == b'c' {
                // `many (satisfy (· ∉ ['\n', '\r']))`: `satisfy` fails without consuming input.
                while let Some(&c) = p.b.get(p.pos) {
                    if c == b'\n' || c == b'\r' {
                        break;
                    }
                    p.pos += 1;
                }
                skip_newline(p)?;
            } else {
                let action = parse_action(p)?;
                skip_newline(p)?;
                actions.push(action);
            }
            if p.is_eof() {
                return Ok(actions);
            }
        }
    }
}

/// `Parser.Binary`.
mod binary {
    use super::*;

    /// `parseZero`.
    fn parse_zero(p: &mut P<'_>) -> R<()> {
        p.skip_byte(0)
    }
    /// `parseLit` (`go 0 0`): seven bits a byte, low byte first, the low bit of the number its
    /// sign.
    fn parse_lit(p: &mut P<'_>) -> R<Int> {
        let (mut uidx, mut shift) = (0u64, 0u64);
        loop {
            let uch = p.any()?;
            if shift == 28 && (uch & !15) != 0 {
                return fail("Excessive literal");
            } else if uch == 0 {
                return fail("Invalid zero byte in literal");
            }
            uidx |= u64::from(uch & 127) << shift;
            if uch & 128 == 0 {
                let idx = Int::of_nat(&Nat::from_u64(uidx >> 1));
                return Ok(if uidx & 1 != 0 { idx.neg() } else { idx });
            }
            shift += 7;
        }
    }
    /// `parseNeg`.
    fn parse_neg(p: &mut P<'_>) -> R<Nat> {
        let lit = parse_lit(p)?;
        if lit < Int::from_i64(0) {
            Ok(lit.nat_abs())
        } else {
            fail("parsed non negative lit where negative was expected")
        }
    }
    /// `parsePos` (and `parseId`).
    fn parse_pos(p: &mut P<'_>) -> R<Nat> {
        let lit = parse_lit(p)?;
        if lit > Int::from_i64(0) {
            Ok(lit.nat_abs())
        } else {
            fail("parsed non positive lit where positive was expected")
        }
    }
    /// `manyTillZero parser`.
    fn many_till_zero<T>(p: &mut P<'_>, parser: impl Fn(&mut P<'_>) -> R<T>) -> R<Vec<T>> {
        let mut acc = Vec::new();
        while p.peek()? != 0 {
            acc.push(parser(p)?);
        }
        Ok(acc)
    }
    /// `manyTillNegOrZero parser`: up to a byte that ends a negative number's first byte, or 0.
    fn many_till_neg_or_zero<T>(p: &mut P<'_>, parser: impl Fn(&mut P<'_>) -> R<T>) -> R<Vec<T>> {
        let mut acc = Vec::new();
        loop {
            let byte = p.peek()?;
            if (1 & byte) != 0 || byte == 0 {
                return Ok(acc);
            }
            acc.push(parser(p)?);
        }
    }
    /// `parseIdList`.
    fn parse_id_list(p: &mut P<'_>) -> R<Vec<Nat>> {
        many_till_neg_or_zero(p, parse_pos)
    }
    /// `parseRes`.
    fn parse_res(p: &mut P<'_>) -> R<(Nat, Vec<Nat>)> {
        let lhs = parse_neg(p)?;
        let idents = parse_id_list(p)?;
        Ok((lhs, idents))
    }
    /// `parseAction`, with its `parseAdd` and `parseDelete`.
    fn parse_action(p: &mut P<'_>) -> R<IntAction> {
        let discr = p.any()?;
        if discr == b'a' {
            let ident = parse_pos(p)?;
            let clause = many_till_zero(p, parse_lit)?;
            parse_zero(p)?;
            let rup_hints = parse_id_list(p)?;
            let rat_hints = many_till_zero(p, parse_res)?;
            parse_zero(p)?;
            add_action(ident, clause, rup_hints, rat_hints)
        } else if discr == b'd' {
            let ids = parse_id_list(p)?;
            parse_zero(p)?;
            Ok(IntAction::del(nats(ids)))
        } else {
            fail(format!("Expected a or d got: {discr}"))
        }
    }
    /// `parseActions`.
    pub(super) fn parse_actions(p: &mut P<'_>) -> R<Vec<IntAction>> {
        let actions = p.many(parse_action)?;
        p.eof()?;
        Ok(actions)
    }
}

/// `Parser.parseActions` run on `proof` (`Parser.run`): binary if it starts with `a` or `d`.
fn run(proof: &[u8]) -> Result<LArray<IntAction>, String> {
    let mut p = P { b: proof, pos: 0 };
    let r = p.peek().and_then(|byte| {
        if byte == b'a' || byte == b'd' {
            binary::parse_actions(&mut p)
        } else {
            text::parse_actions(&mut p)
        }
    });
    match r {
        Ok(actions) => Ok(LArray::from_vec(actions)),
        Err(e) => {
            let msg = match e {
                E::Eof => "unexpected end of input".to_owned(),
                E::Other(m) => m,
            };
            Err(format!("offset {}: {msg}", p.pos))
        }
    }
}

fn bytes(b: &ByteArray) -> &[u8] {
    LByteArray::cast_ref(b.as_obj()).as_slice()
}

fn byte_array(v: &[u8]) -> ByteArray {
    ByteArray::from_obj(LByteArray::from_slice(v).into_obj())
}

/// `LRAT.loadLRATProof path`: `path`'s bytes parsed, a parse error thrown as a user error.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.loadLRATProof", io, boxed)]
pub fn load_lrat_proof(path: &FilePath) -> Result<LArray<IntAction>, IoError> {
    let proof = crate::system::init::system::io::read_bin_file(path)?;
    run(bytes(&proof)).map_err(|err| IoError::user_error(LString::new(&err)))
}

/// `LRAT.parseLRATProof proof`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.parseLRATProof")]
pub fn parse_lrat_proof(proof: ByteArray) -> Except<LString, LArray<IntAction>> {
    match run(bytes(&proof)) {
        Ok(actions) => Except::ok(actions),
        Err(err) => Except::error(LString::new(&err)),
    }
}

/// `LRAT.lratProofToString proof`: an action a line (deletions with step id 1: a deletion's id does
/// not matter).
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.lratProofToString", boxed)]
pub fn lrat_proof_to_string(proof: &LArray<IntAction>) -> LString {
    let mut s = String::new();
    let ids = |s: &mut String, xs: &LArray<Nat>| {
        for x in xs.iter() {
            let _ = write!(s, "{x} ");
        }
    };
    let clause = |s: &mut String, xs: &LArray<Int>| {
        for x in xs.iter() {
            let _ = write!(s, "{x} ");
        }
    };
    for a in proof.iter() {
        match a.view() {
            ActionView::AddEmpty { id, rup_hints } => {
                let _ = write!(s, "{id} 0 ");
                ids(&mut s, rup_hints);
                s.push('0');
            }
            ActionView::AddRup { id, c, rup_hints } => {
                let _ = write!(s, "{id} ");
                clause(&mut s, c);
                s.push_str("0 ");
                ids(&mut s, rup_hints);
                s.push('0');
            }
            ActionView::AddRat {
                id,
                c,
                rup_hints,
                rat_hints,
                ..
            } => {
                let _ = write!(s, "{id} ");
                clause(&mut s, c);
                s.push_str("0 ");
                ids(&mut s, rup_hints);
                for h in rat_hints.iter() {
                    let _ = write!(s, "-{} ", h.fst());
                    ids(&mut s, h.snd());
                }
                s.push('0');
            }
            ActionView::Del { ids: del } => {
                s.push_str("1 d ");
                ids(&mut s, del);
                s.push('0');
            }
            ActionView::_Phantom(never, _) => match never {},
        }
        s.push('\n');
    }
    LString::new(&s)
}

/// `LRAT.lratProofToBinary proof`: drat-trim's binary format.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.lratProofToBinary", boxed)]
pub fn lrat_proof_to_binary(proof: &LArray<IntAction>) -> ByteArray {
    let mut acc: Vec<u8> = Vec::with_capacity(4 * proof.len());
    for a in proof.iter() {
        match a.view() {
            ActionView::AddEmpty { id, rup_hints } => {
                acc.push(b'a');
                add_nat(&mut acc, id);
                acc.push(0);
                rup_hints.iter().for_each(|n| add_nat(&mut acc, n));
                acc.push(0);
            }
            ActionView::AddRup { id, c, rup_hints } => {
                acc.push(b'a');
                add_nat(&mut acc, id);
                c.iter().for_each(|l| add_int(&mut acc, l));
                acc.push(0);
                rup_hints.iter().for_each(|n| add_nat(&mut acc, n));
                acc.push(0);
            }
            ActionView::AddRat {
                id,
                c,
                rup_hints,
                rat_hints,
                ..
            } => {
                acc.push(b'a');
                add_nat(&mut acc, id);
                c.iter().for_each(|l| add_int(&mut acc, l));
                acc.push(0);
                rup_hints.iter().for_each(|n| add_nat(&mut acc, n));
                for h in rat_hints.iter() {
                    add_int(&mut acc, &Int::of_nat(h.fst()).neg());
                    h.snd().iter().for_each(|n| add_nat(&mut acc, n));
                }
                acc.push(0);
            }
            ActionView::Del { ids } => {
                acc.push(b'd');
                ids.iter().for_each(|n| add_nat(&mut acc, n));
                acc.push(0);
            }
            ActionView::_Phantom(never, _) => match never {},
        }
    }
    byte_array(&acc)
}

/// `lratProofToBinary.addNat`.
fn add_nat(acc: &mut Vec<u8>, n: &Nat) {
    add_int(acc, &Int::of_nat(n));
}

/// `lratProofToBinary.addInt`: `2 * |lit|`, plus one when `lit ≤ 0`, variable-length encoded. A
/// literal past 64 bits fails its `assert!`, whose panic leaves `ByteArray`'s default (empty).
fn add_int(acc: &mut Vec<u8>, lit: &Int) {
    let two = Nat::from_u64(2);
    let abs2 = lit.nat_abs().mul(&two);
    let mapped = if *lit > Int::from_i64(0) {
        abs2
    } else {
        abs2.add(&Nat::from_u64(1))
    };
    let Some(mut v) = mapped.to_u64() else {
        add_int_panic();
        acc.clear();
        return;
    };
    // `variableLengthEncode`: nothing once the rest is 0.
    while v != 0 {
        let low = (v as u8) & 127;
        acc.push(if v > 127 { low | 128 } else { low });
        v >>= 7;
    }
}

/// `addInt`'s `assert!` failure: Lean's panic message (`panic` returns the default, which the
/// caller substitutes).
fn add_int_panic() {
    let msg = crate::system::init::util::mk_panic_message_with_decl(
        &LString::new("Std.Tactic.BVDecide.LRAT.Parser"),
        &LString::new(
            "_private.Std.Tactic.BVDecide.LRAT.Parser.0.Std.Tactic.BVDecide.LRAT.lratProofToBinary.addInt",
        ),
        &Nat::from_u64(400),
        &Nat::from_u64(4),
        &LString::new(
            "assertion violation: mapped ≤ (2^64 - 1) -- our parser \"only\" supports 64 bit literals\n    ",
        ),
    );
    let inst = Inhabited::<Obj>::from_obj(LByteArray::new().into_obj());
    let _ = lean_types::externs::init::prelude::panic_core(&inst, msg);
}

/// `LRAT.dumpLRATProof path proof binaryProofs`: the proof written to `path` in the binary or the
/// text format.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.dumpLRATProof", io, boxed)]
pub fn dump_lrat_proof(
    path: &FilePath,
    proof: &LArray<IntAction>,
    binary_proofs: bool,
) -> Result<(), IoError> {
    let out = if binary_proofs {
        lrat_proof_to_binary(proof)
    } else {
        byte_array(lrat_proof_to_string(proof).as_bytes())
    };
    crate::system::init::system::io::write_bin_file(path, &out).map(drop)
}
