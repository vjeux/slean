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
            // The run of plain characters up to the next quote, backslash or control character,
            // taken at once (spec 031 FR85 step 2.1: Lake's traces are mostly such strings; the
            // characters one by one were a tenth of a no-op build's instructions).
            let b = self.s.as_bytes();
            let start = self.pos;
            let mut end = start;
            while let Some(&c) = b.get(end) {
                if c == b'"' || c == b'\\' || c < 0x20 {
                    break;
                }
                end += 1;
            }
            acc.push_str(&self.s[start..end]);
            self.pos = end;
            let c = self.peek()?;
            if c == '"' {
                self.skip(c);
                return Ok(acc);
            }
            let c = self.any()?;
            if c == '\\' {
                acc.push(self.escaped_char()?);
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
            // v4.36 bounds the exponent at 100000; v4.35 at `USize.size` (2^64), with its message.

            if n > Nat::small(100_000) {
                return fail("exponent too large");
            };
            Ok(shiftl(value, &n))
        }
    }
    fn array_core(&mut self) -> R<Vec<Json>> {
        self.array_core_d(TOP_DEPTH)
    }
    /// `arrayCore depth acc` (v4.37's `depth`: levels of nesting still allowed).
    fn array_core_d(&mut self, depth: usize) -> R<Vec<Json>> {
        let mut acc = Vec::with_capacity(4);
        loop {
            acc.push(self.any_core_d(depth)?);
            if self.array_sep()? {
                return Ok(acc);
            }
        }
    }
    /// `arrayCore`'s step after an element: `]` closes the array (true), `,` goes on.
    fn array_sep(&mut self) -> R<bool> {
        let c = self.any()?;
        if c == ']' {
            self.ws();
            Ok(true)
        } else if c == ',' {
            self.ws();
            Ok(false)
        } else {
            fail("unexpected character in array")
        }
    }
    /// `objectCore kvs`.
    fn object_core_from(&mut self, kvs: Map) -> R<Map> {
        self.object_core_from_d(kvs, TOP_DEPTH)
    }
    /// `objectCore depth kvs`.
    fn object_core_from_d(&mut self, kvs: Map, depth: usize) -> R<Map> {
        let mut kvs = kvs;
        loop {
            let k = self.key(&kvs)?;
            let v = self.any_core_d(depth)?;
            let closed = self.object_sep()?;
            kvs = kvs.insert(cmp, k, v);
            if closed {
                return Ok(kvs);
            }
        }
    }
    /// `objectCore`'s steps before a value: its key (not one of `kvs`'), `:`, whitespace.
    fn key(&mut self, kvs: &Map) -> R<LString> {
        self.lookahead(|c| c == '"', "\"")?;
        self.pos += 1;
        let k = LString::new(&self.str()?);
        self.ws();
        // v4.36 refuses a key given twice; up to v4.35 the later value replaces the earlier.
        if slean_version::LEAN_MINOR >= 36 && kvs.contains(cmp, &k) {
            let q = slean_init::core_data::init::data::repr::string_quote(k);
            return fail(&format!("duplicate object key {}", q.as_str()));
        }
        self.lookahead(|c| c == ':', ":")?;
        self.pos += 1;
        self.ws();
        Ok(k)
    }
    /// `objectCore`'s step after a value: `}` closes the object (true), `,` goes on.
    fn object_sep(&mut self) -> R<bool> {
        let c = self.any()?;
        if c == '}' {
            self.ws();
            Ok(true)
        } else if c == ',' {
            self.ws();
            Ok(false)
        } else {
            fail("unexpected character in object")
        }
    }
    fn any_core(&mut self) -> R<Json> {
        self.any_core_d(TOP_DEPTH)
    }
    /// `anyCore depth`: from v4.37 an array or object `depth` levels down fails (`maxDepth`).
    ///
    /// Lean's `anyCore`, `arrayCore` and `objectCore` recurse into each other once per level of
    /// nesting; here the open arrays and objects are a stack on the heap (innermost last), with
    /// the same steps in the same order, so that a value nests as deep as stock Lean v4.36 reads
    /// (a million levels) on any thread's stack, its errors at the same offsets (spec 003 FR18).
    fn any_core_d(&mut self, depth: usize) -> R<Json> {
        let mut open: Vec<Open> = Vec::new();
        loop {
            // A value: the outermost, or the next of the innermost open array or object.
            let mut v = match self.start(depth - open.len())? {
                Start::Value(v) => v,
                Start::Array => {
                    open.push(Open::Array(Vec::with_capacity(4)));
                    continue;
                }
                Start::Object(k) => {
                    open.push(Open::Object(Map::empty(), k));
                    continue;
                }
            };
            // `v` is read whole: it joins the innermost open array or object, which goes on (with
            // its next element, or its next key read) or closes, its value joining the next.
            loop {
                match open.pop() {
                    None => return Ok(v),
                    Some(Open::Array(mut acc)) => {
                        acc.push(v);
                        if !self.array_sep()? {
                            open.push(Open::Array(acc));
                            break;
                        }
                        v = Json::arr(LArray::from_vec(acc));
                    }
                    Some(Open::Object(kvs, k)) => {
                        let closed = self.object_sep()?;
                        let kvs = kvs.insert(cmp, k, v);
                        if !closed {
                            let k = self.key(&kvs)?;
                            open.push(Open::Object(kvs, k));
                            break;
                        }
                        v = Json::obj_(Raw::from_obj(kvs.into_obj()));
                    }
                }
            }
        }
    }
    /// `anyCore depth`'s first steps: a scalar, an empty array or an empty object read whole; or
    /// the start of an array (its first element next) or of an object (its first key read).
    fn start(&mut self, depth: usize) -> R<Start> {
        let c = self.peek()?;
        if (c == '[' || c == '{') && depth == 0 {
            return fail(&format!("nesting deeper than {MAX_DEPTH} levels"));
        }
        match c {
            '[' => {
                self.skip(c);
                self.ws();
                let c = self.peek()?;
                if c == ']' {
                    self.skip(c);
                    self.ws();
                    Ok(Start::Value(Json::arr(LArray::from_vec(Vec::new()))))
                } else {
                    Ok(Start::Array)
                }
            }
            '{' => {
                self.skip(c);
                self.ws();
                let c = self.peek()?;
                if c == '}' {
                    self.skip(c);
                    self.ws();
                    Ok(Start::Value(Json::obj_(Raw::from_obj(
                        Map::empty().into_obj(),
                    ))))
                } else {
                    Ok(Start::Object(self.key(&Map::empty())?))
                }
            }
            '"' => {
                self.skip(c);
                let s = self.str()?;
                self.ws();
                Ok(Start::Value(Json::str(LString::new(&s))))
            }
            'f' => {
                self.skip_string("false")?;
                self.ws();
                Ok(Start::Value(Json::bool(false)))
            }
            't' => {
                self.skip_string("true")?;
                self.ws();
                Ok(Start::Value(Json::bool(true)))
            }
            'n' => {
                self.skip_string("null")?;
                self.ws();
                Ok(Start::Value(Json::null()))
            }
            '-' | '0'..='9' => {
                let n = self.num()?;
                self.ws();
                Ok(Start::Value(Json::num(n)))
            }
            _ => fail("unexpected input"),
        }
    }
}

/// An array or object [`P::any_core_d`] is inside of: its elements so far, or its entries so far
/// and the key whose value comes next.
enum Open {
    Array(Vec<Json>),
    Object(Map, LString),
}

/// What [`P::start`] read.
enum Start {
    Value(Json),
    Array,
    Object(LString),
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
#[lean_obj::lean_export("Lean.Json.parse")]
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

/// spec 031 FR85 step 2.1: Lean's JSON parser read one step at a time, for a caller that decodes
/// a known shape straight into its own values (Lake's traces) without the tree [`parse`] builds.
/// Its steps are [`parse`]'s own (whitespace, strings with their escapes, any value as `Json`), so
/// it accepts and decodes as `Json.parse` does. `None` is a step that failed: the caller then reads
/// the whole text with [`parse`], for its error.
pub struct Reader<'a> {
    p: P<'a>,
}

impl<'a> Reader<'a> {
    pub fn new(s: &'a str) -> Reader<'a> {
        Reader { p: P { s, pos: 0 } }
    }

    /// The next byte, past whitespace.
    pub fn peek(&mut self) -> Option<u8> {
        self.p.ws();
        self.p.s.as_bytes().get(self.p.pos).copied()
    }

    /// The byte `c`, past whitespace.
    pub fn eat(&mut self, c: u8) -> Option<()> {
        (self.peek()? == c).then(|| self.p.pos += 1)
    }

    /// A string, past whitespace: its text itself when it holds no escape (the run up to the
    /// closing quote searched for over the bytes), else what `Json.Parser.str` decodes.
    pub fn string(&mut self) -> Option<std::borrow::Cow<'a, str>> {
        self.eat(b'"')?;
        let (s, start) = (self.p.s, self.p.pos);
        let rest = &s.as_bytes()[start..];
        let n = rest
            .iter()
            .position(|&c| c == b'"' || c == b'\\' || c < 0x20)?;
        if rest[n] == b'"' {
            self.p.pos = start + n + 1;
            return Some(std::borrow::Cow::Borrowed(&s[start..start + n]));
        }
        self.p.str().ok().map(std::borrow::Cow::Owned)
    }

    /// `true` or `false`, past whitespace.
    pub fn boolean(&mut self) -> Option<bool> {
        self.p.ws();
        for (lit, b) in [("true", true), ("false", false)] {
            if self.p.skip_string(lit).is_ok() {
                return Some(b);
            }
        }
        None
    }

    /// Any value, past whitespace, as `Json.parse` reads it.
    pub fn value(&mut self) -> Option<Json> {
        self.p.ws();
        self.p.any_core().ok()
    }

    /// Whether only whitespace is left.
    pub fn at_end(&mut self) -> bool {
        self.p.ws();
        self.p.is_eof()
    }
}

// The parser's combinators as entries: `Parser α` runs on `(s : String) × s.Pos`, a string and
// a valid position in it.

use lean_obj::{Obj, Value};
use lean_types::init::core::{Sigma, SigmaApi};
use lean_types::init::data::string::defs::{StringPos, StringPosApi};
use lean_types::init::prelude::{PUnit, PUnitApi, PosRaw, PosRawApi};
use lean_types::lean_std::internal::parsec::basic::{
    Error as PError, ErrorApi, ParseResult, ParseResultApi,
};
use lean_types::{Boxed, BoxedApi, Prod, ProdApi};

type It = Sigma<LString, StringPos>;
type PR<T> = ParseResult<T, It>;

/// `p` run from `it`'s position, its result and position (where the failing step stood) as
/// Parsec's. The position is valid by its type; one past the string's characters reads as the
/// end of the input.
fn run_at<T: Value>(it: It, p: impl FnOnce(&mut P<'_>) -> R<T>) -> PR<T> {
    let s = it.fst().clone();
    let len = s.as_str().len();
    let pos = it
        .snd()
        .offset()
        .byte_idx()
        .to_u64()
        .map_or(len, |p| p as usize);
    let pos = if pos <= len && s.as_str().is_char_boundary(pos) {
        pos
    } else {
        len
    };
    let mut st = P { s: s.as_str(), pos };
    let r = p(&mut st);
    let end = st.pos;
    let it = It::mk(
        s.clone(),
        StringPos::mk(PosRaw::mk(Nat::from_u64(end as u64))),
    );
    match r {
        Ok(v) => PR::success(it, v),
        Err(E::Eof) => PR::error(it, PError::eof()),
        Err(E::Other(m)) => PR::error(it, PError::other(LString::new(&m))),
    }
}

/// `Json.Parser.hexChar`.
#[lean_obj::lean_export("Lean.Json.Parser.hexChar")]
pub fn hex_char(it: It) -> PR<Boxed<u16>> {
    run_at(it, |p| p.hex_char().map(Boxed::new))
}
/// `Json.Parser.finishSurrogatePair low`.
#[lean_obj::lean_export("Lean.Json.Parser.finishSurrogatePair", boxed)]
pub fn finish_surrogate_pair(low: u16, it: It) -> PR<Boxed<u32>> {
    run_at(it, |p| {
        p.finish_surrogate_pair(low).map(|c| Boxed::new(c as u32))
    })
}
/// `Json.Parser.escapedChar`.
#[lean_obj::lean_export("Lean.Json.Parser.escapedChar")]
pub fn escaped_char(it: It) -> PR<Boxed<u32>> {
    run_at(it, |p| p.escaped_char().map(|c| Boxed::new(c as u32)))
}
/// `Json.Parser.strCore acc`: `acc` and the string's characters up to its closing quote.
#[lean_obj::lean_export("Lean.Json.Parser.strCore")]
pub fn str_core(acc: LString, it: It) -> PR<LString> {
    run_at(it, move |p| p.str().map(|s| acc.append(&s)))
}
/// `Json.Parser.str`.
#[lean_obj::lean_export("Lean.Json.Parser.str")]
pub fn str_(it: It) -> PR<LString> {
    run_at(it, |p| p.str().map(|s| LString::new(&s)))
}
/// `Json.Parser.natCore acc`.
#[lean_obj::lean_export("Lean.Json.Parser.natCore")]
pub fn nat_core(acc: Nat, it: It) -> PR<Nat> {
    run_at(it, move |p| {
        let (v, d) = p.digits();
        Ok(acc.mul(&pow10(d)).add(&v))
    })
}
/// `Json.Parser.natCoreNumDigits acc digits`.
#[lean_obj::lean_export("Lean.Json.Parser.natCoreNumDigits")]
pub fn nat_core_num_digits(acc: Nat, digits: Nat, it: It) -> PR<Prod<Nat, Nat>> {
    run_at(it, move |p| {
        let (v, d) = p.digits();
        Ok(Prod::new(
            acc.mul(&pow10(d)).add(&v),
            digits.add(&Nat::from_u64(d as u64)),
        ))
    })
}
/// `Json.Parser.lookahead p desc` (the decidability instance `inst` deciding `p`).
#[lean_obj::lean_export("Lean.Json.Parser.lookahead", erased = [0], boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed)]
pub fn lookahead(desc: &LString, inst: Obj, it: It) -> PR<PUnit> {
    run_at(it, move |p| {
        let c = p.peek()?;
        let f = lean_obj::closure::Closure::from_obj(inst);
        let yes = f.apply1(Boxed::<u32>::new(c as u32).into_obj());
        if yes.unbox() == Some(1) {
            Ok(PUnit::unit())
        } else {
            fail(&format!("expected {}", desc.as_str()))
        }
    })
}
/// `Json.Parser.natNonZero`.
#[lean_obj::lean_export("Lean.Json.Parser.natNonZero")]
pub fn nat_non_zero(it: It) -> PR<Nat> {
    run_at(it, |p| {
        p.lookahead(|c| ('1'..='9').contains(&c), "1-9")?;
        Ok(p.digits().0)
    })
}
/// `Json.Parser.natNumDigits`.
#[lean_obj::lean_export("Lean.Json.Parser.natNumDigits")]
pub fn nat_num_digits(it: It) -> PR<Prod<Nat, Nat>> {
    run_at(it, |p| {
        p.lookahead(|c| c.is_ascii_digit(), "digit")?;
        let (v, d) = p.digits();
        Ok(Prod::new(v, Nat::from_u64(d as u64)))
    })
}
/// `Json.Parser.natMaybeZero`.
#[lean_obj::lean_export("Lean.Json.Parser.natMaybeZero")]
pub fn nat_maybe_zero(it: It) -> PR<Nat> {
    run_at(it, |p| {
        p.lookahead(|c| c.is_ascii_digit(), "0-9")?;
        Ok(p.digits().0)
    })
}
/// `Json.Parser.numSign`.
#[lean_obj::lean_export("Lean.Json.Parser.numSign")]
pub fn num_sign(it: It) -> PR<lean_obj::Int> {
    run_at(it, |p| {
        let c = p.peek()?;
        if c == '-' {
            p.skip(c);
            Ok(lean_obj::Int::from_i64(-1))
        } else {
            Ok(lean_obj::Int::from_i64(1))
        }
    })
}
/// `Json.Parser.nat`.
#[lean_obj::lean_export("Lean.Json.Parser.nat")]
pub fn nat(it: It) -> PR<Nat> {
    run_at(it, |p| p.nat())
}
/// `Json.Parser.numWithDecimals`.
#[lean_obj::lean_export("Lean.Json.Parser.numWithDecimals")]
pub fn num_with_decimals(it: It) -> PR<JsonNumber> {
    run_at(it, |p| p.num_with_decimals())
}
/// `Json.Parser.exponent value`.
#[lean_obj::lean_export("Lean.Json.Parser.exponent")]
pub fn exponent(value: JsonNumber, it: It) -> PR<JsonNumber> {
    run_at(it, move |p| p.exponent(value))
}
/// `Json.Parser.num`.
#[lean_obj::lean_export("Lean.Json.Parser.num")]
pub fn num(it: It) -> PR<JsonNumber> {
    run_at(it, |p| p.num())
}
/// `Json.Parser.arrayCore acc`.
#[lean_obj::lean_export("Lean.Json.Parser.arrayCore")]
pub fn array_core(acc: LArray<Json>, it: It) -> PR<LArray<Json>> {
    run_at(it, move |p| {
        let elems = p.array_core()?;
        Ok(elems.into_iter().fold(acc, |acc, e| acc.push(e)))
    })
}
/// `Json.Parser.objectCore kvs`.
#[lean_obj::lean_export("Lean.Json.Parser.objectCore")]
pub fn object_core(kvs: Raw<LString, Json>, it: It) -> PR<Raw<LString, Json>> {
    run_at(it, move |p| {
        let m = p.object_core_from(Map::from_obj(kvs.into_obj()))?;
        Ok(Raw::from_obj(m.into_obj()))
    })
}
/// `Json.Parser.anyCore`.
#[lean_obj::lean_export("Lean.Json.Parser.anyCore")]
pub fn any_core(it: It) -> PR<Json> {
    run_at(it, |p| p.any_core())
}
/// `Json.Parser.any`: whitespace, a value, then the end of the input.
#[lean_obj::lean_export("Lean.Json.Parser.any")]
pub fn any(it: It) -> PR<Json> {
    run_at(it, |p| {
        p.ws();
        let j = p.any_core()?;
        if p.is_eof() {
            Ok(j)
        } else {
            fail("expected end of input")
        }
    })
}

/// `Json.Parser.maxDepth` (v4.37): the deepest nesting of arrays and objects `Json.parse` accepts.
const MAX_DEPTH: usize = 10000;
/// The nesting a top-level value may have: v4.37's `maxDepth`, none before.
const TOP_DEPTH: usize = if slean_version::LEAN_MINOR >= 37 {
    MAX_DEPTH
} else {
    usize::MAX
};

#[cfg(test)]
mod str_tests {
    use super::{E, P, Reader};

    /// spec 031 FR85 step 2.1: a [`Reader`]'s steps are the parser's: strings borrowed without
    /// escapes and decoded with them, booleans, any value, whitespace between, and a failed step
    /// (a control character in a string, another byte than the one expected).
    #[test]
    fn a_reader_reads_as_the_parser() {
        let mut r = Reader::new(" { \"a\" : \"x\\ny\", \"b\": [1, true] , \"c\":false } ");
        assert_eq!(r.eat(b'{'), Some(()));
        assert!(matches!(r.string(), Some(std::borrow::Cow::Borrowed("a"))));
        assert_eq!(r.eat(b':'), Some(()));
        assert_eq!(r.string().as_deref(), Some("x\ny"));
        assert_eq!(r.eat(b','), Some(()));
        assert_eq!(r.string().as_deref(), Some("b"));
        assert_eq!(r.eat(b':'), Some(()));
        assert!(r.value().is_some());
        assert_eq!(r.peek(), Some(b','));
        assert_eq!(r.eat(b','), Some(()));
        assert_eq!(r.string().as_deref(), Some("c"));
        assert_eq!(r.eat(b':'), Some(()));
        assert_eq!(r.boolean(), Some(false));
        assert_eq!(r.eat(b']'), None);
        assert_eq!(r.eat(b'}'), Some(()));
        assert!(r.at_end());
        assert_eq!(Reader::new("\"a\u{1}\"").string(), None);
        assert!(Reader::new("nul").value().is_none());
    }

    fn str_of(s: &str) -> (Result<String, String>, usize) {
        let mut p = P { s, pos: 0 };
        let r = p.str().map_err(|e| match e {
            E::Eof => "eof".to_string(),
            E::Other(m) => m,
        });
        (r, p.pos)
    }

    /// spec 031 FR85 step 2.1: `Json.Parser.str` takes runs of plain characters at once and
    /// reads exactly as one character at a time: escapes, non-ASCII characters, the closing
    /// quote's position, and its errors (a control character, the end of the input).
    #[test]
    fn json_strings_parse_as_leans() {
        assert_eq!(str_of("abc\" rest"), (Ok("abc".into()), 4));
        assert_eq!(str_of("\""), (Ok(String::new()), 1));
        assert_eq!(
            str_of(r#"a\"b\\c\/d\n\t\r\b\f\u0041\u00e9""#),
            (Ok("a\"b\\c/d\n\t\r\u{8}\u{c}A\u{e9}".into()), 33)
        );
        assert_eq!(str_of("é😀x\"").0, Ok("é😀x".into()));
        assert_eq!(str_of("😀\"").1, "😀\"".len());
        assert_eq!(str_of(r#"\ud83d\ude00""#).0, Ok("😀".into()));
        assert_eq!(str_of(r#"\ud83dx""#).0, Ok("\u{fffd}x".into()));
        assert_eq!(str_of("abc").0, Err("eof".into()));
        assert_eq!(
            str_of("a\u{1}b\"").0,
            Err("unexpected character in string".into())
        );
        assert_eq!(
            str_of("a\nb\"").0,
            Err("unexpected character in string".into())
        );
        assert_eq!(str_of(r#"\q""#).0, Err("illegal \\u escape".into()));
    }
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::boxed;
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_1", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_1 "Lean.Json.Parser.escapedChar._boxed_const_1" = { let x_1 = 65533u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_2", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_2 "Lean.Json.Parser.escapedChar._boxed_const_2" = { let x_1 = 9u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_3", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_3 "Lean.Json.Parser.escapedChar._boxed_const_3" = { let x_1 = 13u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_4", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_4 "Lean.Json.Parser.escapedChar._boxed_const_4" = { let x_1 = 10u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_5", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_5 "Lean.Json.Parser.escapedChar._boxed_const_5" = { let x_1 = 12u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_6", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_6 "Lean.Json.Parser.escapedChar._boxed_const_6" = { let x_1 = 8u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_7", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_7 "Lean.Json.Parser.escapedChar._boxed_const_7" = { let x_1 = 47u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_8", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_8 "Lean.Json.Parser.escapedChar._boxed_const_8" = { let x_1 = 34u32; boxed(x_1 as usize) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Json.Parser.escapedChar._boxed_const_9", module = "Lean.Data.Json.Parser")] pub c_l_lean_json_parser_escapedchar_boxed_const_9 "Lean.Json.Parser.escapedChar._boxed_const_9" = { let x_1 = 92u32; boxed(x_1 as usize) } }
}
