//! Lean/Data/Json/Parser.lean: `Json.parse`, the JSON reader (a `Std.Internal.Parsec` string
//! parser in Lean), with Parsec's error positions and messages: `offset <byte>: <message>`, the
//! position being where the failing step stood (after the character it consumed, if any), and
//! `attempt … <|> …` rewinding as Parsec's `tryCatch` does.

use super::json::{from_int, shiftl, shiftr};
use lean_containers::TreeMapExt;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonNumber, JsonNumberApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;

type Map = TreeMap<LString, Json>;

/// `Parsec.Error`.
pub(crate) enum E {
    Eof,
    Other(String),
}
pub(crate) type R<T> = Result<T, E>;

pub(crate) fn fail<T>(msg: &str) -> R<T> {
    Err(E::Other(msg.to_owned()))
}

pub(crate) struct P<'a> {
    pub(crate) s: &'a str,
    pub(crate) pos: usize,
}

impl P<'_> {
    /// `peek!`.
    pub(crate) fn peek(&self) -> R<char> {
        self.s[self.pos..].chars().next().ok_or(E::Eof)
    }
    /// `any`.
    pub(crate) fn any(&mut self) -> R<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        Ok(c)
    }
    /// `skip` after a successful `peek!` of `c`.
    fn skip(&mut self, c: char) {
        self.pos += c.len_utf8();
    }
    fn is_eof(&self) -> bool {
        self.pos >= self.s.len()
    }
    /// `ws`: tabs, newlines, carriage returns and spaces.
    fn ws(&mut self) {
        let b = self.s.as_bytes();
        while let Some(c) = b.get(self.pos) {
            if matches!(c, b'\t' | b'\n' | b'\r' | b' ') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }
    /// `skipString lit`.
    pub(crate) fn skip_string(&mut self, lit: &str) -> R<()> {
        if self.s[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            fail(&format!("expected: {lit}"))
        }
    }
    /// `lookahead p desc`.
    fn lookahead(&self, p: impl Fn(char) -> bool, desc: &str) -> R<()> {
        let c = self.peek()?;
        if p(c) {
            Ok(())
        } else {
            fail(&format!("expected {desc}"))
        }
    }
    fn hex_char(&mut self) -> R<u16> {
        let c = self.any()?;
        match c {
            '0'..='9' => Ok(c as u16 - '0' as u16),
            'a'..='f' => Ok(c as u16 - 'a' as u16 + 10),
            'A'..='F' => Ok(c as u16 - 'A' as u16 + 10),
            _ => fail("invalid hex character"),
        }
    }
    fn finish_surrogate_pair(&mut self, low: u16) -> R<char> {
        if self.any()? != '\\' {
            return fail("");
        }
        if self.any()? != 'u' {
            return fail("");
        }
        let c = self.any()?;
        if c != 'd' && c != 'D' {
            return fail("");
        }
        let u2 = self.hex_char()?;
        let u3 = self.hex_char()?;
        let u4 = self.hex_char()?;
        let val = (u2 << 8) | (u3 << 4) | u4;
        if val < 0xC00 {
            return fail("");
        }
        let char_val = (((low as u32 & 0x3FF) << 10) | (val as u32 & 0x3FF)) + 0x10000;
        match char::from_u32(char_val) {
            Some(c) => Ok(c),
            None => fail(""),
        }
    }
    fn escaped_char(&mut self) -> R<char> {
        let c = self.any()?;
        Ok(match c {
            '\\' => '\\',
            '"' => '"',
            '/' => '/',
            'b' => '\x08',
            'f' => '\x0c',
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            'u' => {
                let u1 = self.hex_char()?;
                let u2 = self.hex_char()?;
                let u3 = self.hex_char()?;
                let u4 = self.hex_char()?;
                let val = (u1 << 12) | (u2 << 8) | (u3 << 4) | u4;
                if !(0xD800..0xE000).contains(&val) {
                    char::from_u32(val as u32).unwrap_or('\u{fffd}')
                } else if val < 0xDC00 {
                    // `attempt (finishSurrogatePair val) <|> pure '\ufffd'`.
                    let start = self.pos;
                    match self.finish_surrogate_pair(val) {
                        Ok(c) => c,
                        Err(_) => {
                            self.pos = start;
                            '\u{fffd}'
                        }
                    }
                } else {
                    '\u{fffd}'
                }
            }
            _ => return fail("illegal \\u escape"),
        })
    }
    /// `str` after the opening quote.
    pub(crate) fn str(&mut self) -> R<String> {
        let mut acc = String::new();
        loop {
            let c = self.peek()?;
            if c == '"' {
                self.skip(c);
                return Ok(acc);
            }
            let c = self.any()?;
            if c == '\\' {
                acc.push(self.escaped_char()?);
            } else if c as u32 >= 0x20 {
                acc.push(c);
            } else {
                return fail("unexpected character in string");
            }
        }
    }
    /// `natCoreNumDigits 0 0` (and `natCore 0`): the digits from here, with their count.
    fn digits(&mut self) -> (Nat, usize) {
        let start = self.pos;
        let b = self.s.as_bytes();
        while b.get(self.pos).is_some_and(u8::is_ascii_digit) {
            self.pos += 1;
        }
        let ds = &self.s[start..self.pos];
        (decimal(ds), ds.len())
    }
    /// `nat`.
    fn nat(&mut self) -> R<Nat> {
        let c = self.peek()?;
        if c == '0' {
            self.skip(c);
            Ok(Nat::small(0))
        } else {
            self.lookahead(|c| ('1'..='9').contains(&c), "1-9")?;
            Ok(self.digits().0)
        }
    }
    /// `num`.
    pub(crate) fn num(&mut self) -> R<JsonNumber> {
        let n = self.num_with_decimals()?;
        self.exponent(n)
    }
    fn num_with_decimals(&mut self) -> R<JsonNumber> {
        let c = self.peek()?;
        let neg = c == '-';
        if neg {
            self.skip(c);
        }
        let whole = self.nat()?;
        let signed = |n: &Nat| {
            let i = n.to_int();
            if neg { i.neg() } else { i }
        };
        if self.is_eof() {
            return Ok(from_int(signed(&whole)));
        }
        let c = self.peek()?;
        if c == '.' {
            self.skip(c);
            self.lookahead(|c| c.is_ascii_digit(), "digit")?;
            let (n, d) = self.digits();
            let mantissa = signed(&whole.mul(&pow10(d)).add(&n));
            Ok(JsonNumber::mk(mantissa, Nat::small(d)))
        } else {
            Ok(from_int(signed(&whole)))
        }
    }
    fn exponent(&mut self, value: JsonNumber) -> R<JsonNumber> {
        if self.is_eof() {
            return Ok(value);
        }
        let c = self.peek()?;
        if c != 'e' && c != 'E' {
            return Ok(value);
        }
        self.skip(c);
        let c = self.peek()?;
        if c == '-' {
            self.skip(c);
            self.lookahead(|c| c.is_ascii_digit(), "0-9")?;
            let (n, _) = self.digits();
            Ok(shiftr(value, &n))
        } else {
            if c == '+' {
                self.skip(c);
            }
            self.lookahead(|c| c.is_ascii_digit(), "0-9")?;
            let (n, _) = self.digits();
            if n > Nat::small(100_000) {
                return fail("exponent too large");
            }
            Ok(shiftl(value, &n))
        }
    }
    fn array_core(&mut self) -> R<Vec<Json>> {
        let mut acc = Vec::with_capacity(4);
        loop {
            acc.push(self.any_core()?);
            let c = self.any()?;
            if c == ']' {
                self.ws();
                return Ok(acc);
            } else if c == ',' {
                self.ws();
            } else {
                return fail("unexpected character in array");
            }
        }
    }
    fn object_core(&mut self) -> R<Map> {
        let mut kvs = Map::empty();
        loop {
            self.lookahead(|c| c == '"', "\"")?;
            self.pos += 1;
            let k = LString::new(&self.str()?);
            self.ws();
            if kvs.contains(cmp, &k) {
                let q = lean_calls::init::data::repr::string_quote(k);
                return fail(&format!("duplicate object key {}", q.as_str()));
            }
            self.lookahead(|c| c == ':', ":")?;
            self.pos += 1;
            self.ws();
            let v = self.any_core()?;
            let c = self.any()?;
            kvs = kvs.insert(cmp, k, v);
            if c == '}' {
                self.ws();
                return Ok(kvs);
            } else if c == ',' {
                self.ws();
            } else {
                return fail("unexpected character in object");
            }
        }
    }
    fn any_core(&mut self) -> R<Json> {
        let c = self.peek()?;
        match c {
            '[' => {
                self.skip(c);
                self.ws();
                let c = self.peek()?;
                if c == ']' {
                    self.skip(c);
                    self.ws();
                    Ok(Json::arr(LArray::from_vec(Vec::new())))
                } else {
                    Ok(Json::arr(LArray::from_vec(self.array_core()?)))
                }
            }
            '{' => {
                self.skip(c);
                self.ws();
                let c = self.peek()?;
                let kvs = if c == '}' {
                    self.skip(c);
                    self.ws();
                    Map::empty()
                } else {
                    self.object_core()?
                };
                Ok(Json::obj_(Raw::from_obj(kvs.into_obj())))
            }
            '"' => {
                self.skip(c);
                let s = self.str()?;
                self.ws();
                Ok(Json::str(LString::new(&s)))
            }
            'f' => {
                self.skip_string("false")?;
                self.ws();
                Ok(Json::bool(false))
            }
            't' => {
                self.skip_string("true")?;
                self.ws();
                Ok(Json::bool(true))
            }
            'n' => {
                self.skip_string("null")?;
                self.ws();
                Ok(Json::null())
            }
            '-' | '0'..='9' => {
                let n = self.num()?;
                self.ws();
                Ok(Json::num(n))
            }
            _ => fail("unexpected input"),
        }
    }
}

fn cmp(a: &LString, b: &LString) -> std::cmp::Ordering {
    a.as_str().cmp(b.as_str())
}
/// The value of a run of decimal digits.
fn decimal(ds: &str) -> Nat {
    if ds.len() <= 19 {
        return Nat::from_u64(ds.parse::<u64>().unwrap_or(0));
    }
    // 18-digit chunks: `acc * 10^18 + chunk`.
    let mut acc = Nat::small(0);
    let mut rest = ds;
    let head = rest.len() % 18;
    if head > 0 {
        acc = Nat::from_u64(rest[..head].parse::<u64>().unwrap_or(0));
        rest = &rest[head..];
    }
    let chunk = Nat::from_u64(1_000_000_000_000_000_000);
    while !rest.is_empty() {
        acc = acc
            .mul(&chunk)
            .add(&Nat::from_u64(rest[..18].parse::<u64>().unwrap_or(0)));
        rest = &rest[18..];
    }
    acc
}
fn pow10(d: usize) -> Nat {
    let mut r = Nat::small(1);
    let mut base = Nat::small(10);
    let mut e = d;
    while e > 0 {
        if e & 1 == 1 {
            r = r.mul(&base);
        }
        base = base.mul(&base);
        e >>= 1;
    }
    r
}

/// `Json.parse s`: one JSON value with optional surrounding whitespace; duplicate object keys are
/// rejected.
/// `Parser.run`'s message for an error at `pos`.
pub(crate) fn error_message(pos: usize, e: E) -> String {
    let msg = match e {
        E::Eof => "unexpected end of input".to_owned(),
        E::Other(m) => m,
    };
    format!("offset {pos}: {msg}")
}
pub fn parse(s: LString) -> Except<LString, Json> {
    let mut p = P {
        s: s.as_str(),
        pos: 0,
    };
    p.ws();
    let r = p.any_core().and_then(|j| {
        if p.is_eof() {
            Ok(j)
        } else {
            fail("expected end of input")
        }
    });
    match r {
        Ok(j) => Except::ok(j),
        Err(e) => Except::error(LString::new(&error_message(p.pos, e))),
    }
}
