//! JSON as Lean reads and writes it: `src/Lean/Data/Json/Parser.lean` and `Printer.lean` of Lean v4.37.0 (Copyright
//! Gabriel Ebner, Apache 2.0), on bytes and without a tree (spec 002 FR41).
//!
//! [`P`] is a pull parser. It takes what `Lean.Json.parse` takes, says what is wrong in its words, and names the same byte.
//! A reader that knows its text's shape asks for one value after another, and a string without an escape is a piece of
//! the text; [`Tree`] is for one that has to look things up. Lean's own `Json` is built with it, too.
//!
//! What is written: [`string`], as `Lean.Json.renderString`.

#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::collections::HashSet;
use std::fmt;

/// What is wrong with a text, and where: the byte that Lean's parser is at when it gives up.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JsonError {
    pub msg: Cow<'static, str>,
    pub at: usize,
}

/// `Lean.Json.parse`'s message.
impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "offset {}: {}", self.at, self.msg)
    }
}

/// [`JsonError::msg`] where the text ends too early.
pub const END: &str = "unexpected end of input";

/// How many arrays and objects may be inside of each other: `Lean.Json.Parser.maxDepth`.
pub const MAX_DEPTH: usize = 10_000;

/// The largest exponent that a number may have.
const MAX_EXPONENT: u64 = 100_000;

pub type JResult<T> = Result<T, JsonError>;

/// A text that is being read, and how far it is.
pub struct P<'a> {
    pub s: &'a [u8],
    pub i: usize,
    /// `s`, where that is known to be UTF-8.
    text: Option<&'a str>,
    /// How many more arrays and objects may be inside of each other here, Lean's `depth`: [`MAX_DEPTH`] at first.
    pub depth: usize,
    /// The keys read so far of the objects that are open, the innermost one's last ([`Obj`]).
    keys: Vec<Cow<'a, str>>,
    /// Whether half of a surrogate pair without its other half is an error.
    pairs_whole: bool,
}

/// A value, or the array or object that begins with it.
pub enum Value<'a> {
    Null,
    Bool(bool),
    Number(Number<'a>),
    Text(Cow<'a, str>),
    Array(Arr),
    Object(Obj<'a>),
}

/// A number, in the digits that it's written with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Number<'a> {
    pub negative: bool,
    /// `0`, or digits of which the first isn't one.
    pub whole: &'a str,
    /// The digits after the point.
    pub fraction: &'a str,
    /// The exponent's digits, and whether a `-` stands before them.
    pub exponent: Option<(bool, &'a str)>,
}

impl Number<'_> {
    /// `Lean.Json.getNat?`, of a number below 2^64: `1e3` and `1.5e1` are natural numbers, `1.0` isn't.
    pub fn u64(&self) -> Option<u64> {
        let decimals = self.fraction.len() as u64;
        let zeros = match self.exponent {
            Some((true, e)) if e.bytes().any(|c| c != b'0') => return None,
            Some((false, e)) => e.parse::<u64>().ok()?.checked_sub(decimals)?,
            _ => 0u64.checked_sub(decimals)?,
        };
        let mut digits = self.whole.bytes().chain(self.fraction.bytes());
        let more = |n: u64, c| n.checked_mul(10)?.checked_add(u64::from(c - b'0'));
        match digits.try_fold(0, more)? {
            0 => Some(0),
            _ if self.negative => None,
            // (past 2^64 after 19 of them)
            n => (0..zeros).try_fold(n, |n, _| n.checked_mul(10)),
        }
    }
}

impl<'a> P<'a> {
    pub fn new(s: &'a [u8]) -> Self {
        P {
            s,
            i: 0,
            text: None,
            depth: MAX_DEPTH,
            keys: Vec::new(),
            pairs_whole: false,
        }
    }

    /// A line of an export, whose strings are sequences of characters: `LeanExport`'s reader refuses one that names half of a surrogate pair
    /// alone, where Lean's own JSON reads another character.
    pub fn of_export(s: &'a [u8]) -> Self {
        P {
            pairs_whole: true,
            ..P::new(s)
        }
    }

    /// A text from its byte `i` on.
    pub fn of_text(text: &'a str, i: usize) -> Self {
        P {
            s: text.as_bytes(),
            i,
            text: Some(text),
            depth: MAX_DEPTH,
            keys: Vec::new(),
            pairs_whole: false,
        }
    }

    pub fn err<T>(&self, msg: impl Into<Cow<'static, str>>) -> JResult<T> {
        Err(JsonError {
            msg: msg.into(),
            at: self.i,
        })
    }

    /// The bytes from `from` to `to`, which begin and end with a character.
    #[inline]
    fn piece(&self, from: usize, to: usize) -> JResult<&'a str> {
        let piece = match self.text {
            Some(t) => t.get(from..to),
            None => std::str::from_utf8(&self.s[from..to]).ok(),
        };
        piece.ok_or(JsonError {
            msg: "invalid UTF-8".into(),
            at: from,
        })
    }

    /// `ws`: past white space.
    #[inline(always)]
    pub fn ws(&mut self) {
        while let Some(b' ' | b'\t' | b'\r' | b'\n') = self.s.get(self.i) {
            self.i += 1;
        }
    }

    /// The next byte that is no white space, or 0 at the end.
    #[inline(always)]
    pub fn peek(&mut self) -> u8 {
        self.ws();
        self.s.get(self.i).copied().unwrap_or(0)
    }

    /// The byte after the next one when the next one is `c` (white space skipped), reading nothing.
    pub fn peek_after(&mut self, c: u8) -> Option<u8> {
        if self.peek() != c {
            return None;
        }
        let rest = self.s[self.i + 1..].iter();
        rest.copied()
            .find(|b| !matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
    }

    /// Whether only white space remains.
    pub fn at_end(&mut self) -> bool {
        self.ws();
        self.i >= self.s.len()
    }

    /// `eof`: that only white space remains.
    pub fn end(&mut self) -> JResult<()> {
        if self.at_end() {
            Ok(())
        } else {
            self.err("expected end of input")
        }
    }

    // ----- Lean's steps, each from the character that is next -----

    /// `peek!`.
    #[inline(always)]
    pub fn next(&self) -> JResult<u8> {
        match self.s.get(self.i) {
            Some(&c) => Ok(c),
            None => self.err(END),
        }
    }

    /// `any`: past a character. Its first byte says which it is, if it is one of those that JSON knows.
    #[inline(always)]
    pub fn any(&mut self) -> JResult<u8> {
        let c = self.next()?;
        self.i += match c {
            0..0xc0 => 1,
            0xc0..0xe0 => 2,
            0xe0..0xf0 => 3,
            _ => 4,
        };
        self.i = self.i.min(self.s.len());
        Ok(c)
    }

    /// `skipString`.
    pub fn word(&mut self, word: &'static str) -> JResult<()> {
        if self.s[self.i..].starts_with(word.as_bytes()) {
            self.i += word.len();
            Ok(())
        } else {
            self.err(format!("expected: {word}"))
        }
    }

    /// `hexChar`.
    pub fn hex_char(&mut self) -> JResult<u16> {
        Ok(match self.any()? {
            c @ b'0'..=b'9' => u16::from(c - b'0'),
            c @ b'a'..=b'f' => u16::from(c - b'a' + 10),
            c @ b'A'..=b'F' => u16::from(c - b'A' + 10),
            _ => return self.err("invalid hex character"),
        })
    }

    /// `finishSurrogatePair first`: the character whose UTF-16 is `first` and the `\u….` here.
    pub fn finish_surrogate_pair(&mut self, first: u16) -> JResult<char> {
        for expected in [b"\\\\", b"uu", b"dD"] {
            if !expected.contains(&self.any()?) {
                return self.err("");
            }
        }
        let mut v = 0;
        for _ in 0..3 {
            v = v << 4 | self.hex_char()?;
        }
        if v < 0xc00 {
            return self.err("");
        }
        let c = (u32::from(first & 0x3ff) << 10 | u32::from(v & 0x3ff)) + 0x10000;
        char::from_u32(c).map_or_else(|| self.err(""), Ok)
    }

    /// `escapedChar`: what the character after a `\` stands for.
    pub fn escaped_char(&mut self) -> JResult<char> {
        Ok(match self.any()? {
            b'\\' => '\\',
            b'"' => '"',
            b'/' => '/',
            b'b' => '\x08',
            b'f' => '\x0c',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                let mut v = 0;
                for _ in 0..4 {
                    v = v << 4 | self.hex_char()?;
                }
                match v {
                    0xd800..0xe000 if self.pairs_whole => {
                        let whole = v < 0xdc00;
                        let pair = whole.then(|| self.finish_surrogate_pair(v).ok()).flatten();
                        match pair {
                            Some(c) => c,
                            None => return self.err("half of a surrogate pair"),
                        }
                    }
                    // Half of a pair without its other half stands for U+FFFD, and what is there is read on its own.
                    0xd800..0xdc00 => {
                        let here = self.i;
                        self.finish_surrogate_pair(v).unwrap_or_else(|_| {
                            self.i = here;
                            '\u{fffd}'
                        })
                    }
                    _ => char::from_u32(u32::from(v)).unwrap_or('\u{fffd}'),
                }
            }
            _ => return self.err("illegal \\u escape"),
        })
    }

    /// `str`: a string's text, after its opening quote and past its closing one.
    pub fn text(&mut self) -> JResult<Cow<'a, str>> {
        let mut read = String::new();
        loop {
            let from = self.i;
            let rest = &self.s[from..];
            let plain = rest
                .iter()
                .position(|&c| c == b'"' || c == b'\\' || c < 0x20);
            self.i += plain.unwrap_or(rest.len());
            let piece = self.piece(from, self.i)?;
            match self.any()? {
                b'"' if read.is_empty() => return Ok(Cow::Borrowed(piece)),
                b'"' => {
                    read.push_str(piece);
                    return Ok(Cow::Owned(read));
                }
                b'\\' => {
                    read.push_str(piece);
                    read.push(self.escaped_char()?);
                }
                _ => return self.err("unexpected character in string"),
            }
        }
    }

    /// `natCore 0`: the digits here, if there are any.
    #[inline(always)]
    pub fn more_digits(&mut self) -> &'a str {
        let from = self.i;
        while self.s.get(self.i).is_some_and(u8::is_ascii_digit) {
            self.i += 1;
        }
        self.piece(from, self.i).unwrap_or_default()
    }

    /// The digits here, of which there has to be one: `what`.
    #[inline(always)]
    pub fn some_digits(&mut self, what: &'static str) -> JResult<&'a str> {
        if self.next()?.is_ascii_digit() {
            Ok(self.more_digits())
        } else {
            self.err(what)
        }
    }

    /// `nat`: `0`, or digits of which the first isn't one.
    #[inline(always)]
    pub fn nat(&mut self) -> JResult<&'a str> {
        if self.next()? == b'0' {
            self.i += 1;
            Ok("0")
        } else {
            self.some_digits("expected 1-9")
        }
    }

    /// `numSign`: whether a `-` is here.
    #[inline(always)]
    pub fn sign(&mut self) -> JResult<bool> {
        let negative = self.next()? == b'-';
        self.i += usize::from(negative);
        Ok(negative)
    }

    /// `numWithDecimals`: a number up to its exponent.
    #[inline(always)]
    pub fn decimal(&mut self) -> JResult<Number<'a>> {
        let negative = self.sign()?;
        let whole = self.nat()?;
        let mut fraction = "";
        if self.s.get(self.i) == Some(&b'.') {
            self.i += 1;
            fraction = self.some_digits("expected digit")?;
        }
        Ok(Number {
            negative,
            whole,
            fraction,
            exponent: None,
        })
    }

    /// `exponent`: a number's exponent, if one is here.
    #[inline(always)]
    pub fn exponent(&mut self) -> JResult<Option<(bool, &'a str)>> {
        let Some(b'e' | b'E') = self.s.get(self.i) else {
            return Ok(None);
        };
        self.i += 1;
        let sign = self.next()?;
        if let b'-' | b'+' = sign {
            self.i += 1;
        }
        let digits = self.some_digits("expected 0-9")?;
        let large = digits.trim_start_matches('0').parse::<u64>();
        let large = digits.bytes().any(|c| c != b'0') && large.map_or(true, |e| e > MAX_EXPONENT);
        if sign != b'-' && large {
            return self.err("exponent too large");
        }
        Ok(Some((sign == b'-', digits)))
    }

    /// `num`.
    #[inline(always)]
    pub fn num(&mut self) -> JResult<Number<'a>> {
        let mut n = self.decimal()?;
        n.exponent = self.exponent()?;
        Ok(n)
    }

    // ----- Values -----

    /// The next value: all of it, or what an array or an object begins with ([`Arr::next`], [`Obj::next_key`]).
    pub fn value(&mut self) -> JResult<Value<'a>> {
        self.ws();
        Ok(match self.next()? {
            b'[' => Value::Array(self.arr()?),
            b'{' => Value::Object(self.obj()?),
            b'"' => Value::Text(self.string()?),
            b't' | b'f' => Value::Bool(self.bool()?),
            b'n' => {
                self.word("null")?;
                Value::Null
            }
            b'-' | b'0'..=b'9' => Value::Number(self.num()?),
            _ => return self.err("unexpected input"),
        })
    }

    /// Reads any value, for that it is one.
    pub fn skip(&mut self) -> JResult<()> {
        enum Open<'a> {
            Array(Arr),
            Object(Obj<'a>),
        }
        // (as deep as the text, not the stack)
        let mut open: Vec<Open<'a>> = Vec::new();
        loop {
            match self.value()? {
                Value::Array(a) => open.push(Open::Array(a)),
                Value::Object(o) => open.push(Open::Object(o)),
                _ => {}
            }
            loop {
                let more = match open.last_mut() {
                    None => return Ok(()),
                    Some(Open::Array(a)) => a.next(self)?,
                    Some(Open::Object(o)) => o.next_key(self)?.is_some(),
                };
                if more {
                    break;
                }
                open.pop();
            }
        }
    }

    /// Whether the next value is `expected`'s; otherwise it is refused, where it begins.
    #[inline(always)]
    fn expect(&mut self, c: u8, expected: &'static str) -> JResult<()> {
        self.ws();
        if self.next()? == c {
            Ok(())
        } else {
            self.err(expected)
        }
    }

    /// Reads a string.
    pub fn string(&mut self) -> JResult<Cow<'a, str>> {
        self.expect(b'"', "expected a string")?;
        self.i += 1;
        self.text()
    }

    /// Reads `true` or `false`.
    pub fn bool(&mut self) -> JResult<bool> {
        self.ws();
        match self.next()? {
            b't' => self.word("true").map(|()| true),
            b'f' => self.word("false").map(|()| false),
            _ => self.err("expected a boolean"),
        }
    }

    /// Reads a natural number of any size: its digits.
    pub fn digits(&mut self) -> JResult<&'a str> {
        self.ws();
        let from = self.i;
        if !self.next()?.is_ascii_digit() {
            return self.err("expected a natural number");
        }
        let n = self.num()?;
        if !n.fraction.is_empty() || n.exponent.is_some() {
            self.i = from;
            return self.err("expected a natural number");
        }
        Ok(n.whole)
    }

    /// Reads a natural number below 2^64.
    #[inline]
    pub fn u64(&mut self) -> JResult<u64> {
        // (most numbers of an export are short, and end with what no number has)
        self.ws();
        let (from, mut v) = (self.i, 0u64);
        while let Some(&c) = self.s.get(self.i)
            && c.is_ascii_digit()
            && self.i < from + 19
        {
            v = v * 10 + u64::from(c - b'0');
            self.i += 1;
        }
        let digits = self.i - from;
        let short = digits > 0 && (digits == 1 || self.s[from] != b'0');
        if short && !matches!(self.s.get(self.i), Some(b'0'..=b'9' | b'.' | b'e' | b'E')) {
            return Ok(v);
        }
        self.i = from;
        let digits = self.digits()?;
        digits.parse().or_else(|_| {
            self.i = from;
            self.err("expected a number below 2^64")
        })
    }

    /// Reads an array of natural numbers below 2^64 into `out`.
    pub fn u64_array(&mut self, out: &mut Vec<u64>) -> JResult<()> {
        let mut a = self.arr()?;
        while a.next(self)? {
            out.push(self.u64()?);
        }
        Ok(())
    }

    /// Goes into an array or object.
    fn open(&mut self) -> JResult<()> {
        if self.depth == 0 {
            return self.err(format!("nesting deeper than {MAX_DEPTH} levels"));
        }
        self.depth -= 1;
        self.i += 1;
        Ok(())
    }

    /// Starts reading an object.
    pub fn obj(&mut self) -> JResult<Obj<'a>> {
        self.expect(b'{', "expected an object")?;
        self.open()?;
        Ok(Obj {
            from: self.keys.len(),
            many: None,
        })
    }

    /// Starts reading an array.
    pub fn arr(&mut self) -> JResult<Arr> {
        self.expect(b'[', "expected an array")?;
        self.open()?;
        Ok(Arr { first: true })
    }

    /// An array that is being read already: an element is next, which `depth` is for.
    pub fn in_array(&mut self) -> Arr {
        Arr { first: false }
    }

    /// An object that is being read already: these keys were, and another is next, whose value `depth` is for.
    pub fn in_object(
        &mut self,
        before: impl IntoIterator<Item = String>,
    ) -> JResult<(Obj<'a>, Cow<'a, str>)> {
        let mut o = Obj {
            from: self.keys.len(),
            many: Some(Box::new(before.into_iter().map(Cow::Owned).collect())),
        };
        let key = o.key(self)?;
        Ok((o, key))
    }

    /// Whether another entry follows in the array or object that `close` closes; `first`: whether none was read yet.
    #[inline]
    fn another(&mut self, first: bool, close: u8, unexpected: &'static str) -> JResult<bool> {
        self.ws();
        let c = self.next()?;
        if c == close {
            self.i += 1;
            // (a program may say any depth)
            self.depth = self.depth.saturating_add(1);
            return Ok(false);
        }
        if !first {
            self.any()?;
            if c != b',' {
                return self.err(unexpected);
            }
            self.ws();
        }
        Ok(true)
    }
}

/// An array that is being read.
pub struct Arr {
    first: bool,
}

impl Arr {
    /// Whether another element follows, which is then to be read.
    #[inline]
    pub fn next(&mut self, p: &mut P<'_>) -> JResult<bool> {
        let first = std::mem::replace(&mut self.first, false);
        p.another(first, b']', "unexpected character in array")
    }
}

/// An object that is being read. A key that is there twice is an error.
pub struct Obj<'a> {
    /// Where its keys begin in [`P::keys`]. Most objects have a few, which are looked through one after another.
    from: usize,
    /// All of its keys, once there are more than [`FEW`].
    many: Option<Box<HashSet<Cow<'a, str>>>>,
}

const FEW: usize = 8;

impl<'a> Obj<'a> {
    /// The next key, whose value is then to be read, or `None` at the object's end.
    #[inline]
    pub fn next_key(&mut self, p: &mut P<'a>) -> JResult<Option<Cow<'a, str>>> {
        let first = p.keys.len() == self.from && self.many.is_none();
        if p.another(first, b'}', "unexpected character in object")? {
            self.key(p).map(Some)
        } else {
            p.keys.truncate(self.from);
            Ok(None)
        }
    }

    /// The key that is here, and the `:` after it.
    fn key(&mut self, p: &mut P<'a>) -> JResult<Cow<'a, str>> {
        if p.next()? != b'"' {
            return p.err("expected \"");
        }
        p.i += 1;
        let key = p.text()?;
        p.ws();
        let few = &p.keys[self.from..];
        if few.len() == FEW && self.many.is_none() {
            self.many = Some(Box::new(few.iter().cloned().collect()));
        }
        let new = match &mut self.many {
            Some(all) => all.insert(key.clone()),
            None => !few.contains(&key),
        };
        if !new {
            return p.err(format!(
                "duplicate object key {}",
                crate::quote::string(&key)
            ));
        }
        if self.many.is_none() {
            p.keys.push(key.clone());
        }
        if p.next()? != b':' {
            return p.err("expected :");
        }
        p.i += 1;
        Ok(key)
    }
}

/// A value with all that is in it.
#[derive(Debug, PartialEq, Eq)]
pub enum Tree<'a> {
    Null,
    Bool(bool),
    Number(Number<'a>),
    Text(Cow<'a, str>),
    Array(Vec<Tree<'a>>),
    /// In the text's order, no key twice.
    Object(Vec<(Cow<'a, str>, Tree<'a>)>),
}

/// A value may be deeper than the stack: what is in it goes one after another.
impl Drop for Tree<'_> {
    fn drop(&mut self) {
        fn take<'a>(from: &mut Tree<'a>, all: &mut Vec<Tree<'a>>) {
            match from {
                Tree::Array(v) => all.append(v),
                Tree::Object(v) => all.extend(v.drain(..).map(|(_, v)| v)),
                _ => {}
            }
        }
        let mut all = Vec::new();
        take(self, &mut all);
        while let Some(mut t) = all.pop() {
            take(&mut t, &mut all);
        }
    }
}

impl<'a> Tree<'a> {
    /// All that the text is.
    pub fn of(text: &'a str) -> JResult<Tree<'a>> {
        enum Open<'a> {
            Array(Arr, Vec<Tree<'a>>),
            Object(Obj<'a>, Vec<(Cow<'a, str>, Tree<'a>)>),
        }
        let mut p = P::of_text(text, 0);
        // The arrays and objects around what is read, and the keys whose values these are.
        let mut open: Vec<Open<'a>> = Vec::new();
        let mut keys: Vec<Cow<'a, str>> = Vec::new();
        loop {
            let mut v = match p.value()? {
                Value::Null => Tree::Null,
                Value::Bool(b) => Tree::Bool(b),
                Value::Number(n) => Tree::Number(n),
                Value::Text(t) => Tree::Text(t),
                Value::Array(mut a) => {
                    if a.next(&mut p)? {
                        open.push(Open::Array(a, Vec::new()));
                        continue;
                    }
                    Tree::Array(Vec::new())
                }
                Value::Object(mut o) => {
                    if let Some(k) = o.next_key(&mut p)? {
                        open.push(Open::Object(o, Vec::new()));
                        keys.push(k);
                        continue;
                    }
                    Tree::Object(Vec::new())
                }
            };
            // `v` is whole: it goes into what is around it, which goes on or is whole, too.
            loop {
                match open.pop() {
                    None => {
                        p.end()?;
                        return Ok(v);
                    }
                    Some(Open::Array(mut a, mut read)) => {
                        read.push(v);
                        if a.next(&mut p)? {
                            open.push(Open::Array(a, read));
                            break;
                        }
                        v = Tree::Array(read);
                    }
                    Some(Open::Object(mut o, mut read)) => {
                        read.push((keys.pop().unwrap_or_default(), v));
                        if let Some(k) = o.next_key(&mut p)? {
                            open.push(Open::Object(o, read));
                            keys.push(k);
                            break;
                        }
                        v = Tree::Object(read);
                    }
                }
            }
        }
    }

    /// An object's value for a key.
    pub fn get(&self, key: &str) -> Option<&Tree<'a>> {
        match self {
            Tree::Object(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Tree::Text(t) => Some(t),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Tree::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Tree::Number(n) => n.u64(),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[Tree<'a>]> {
        match self {
            Tree::Array(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&[(Cow<'a, str>, Tree<'a>)]> {
        match self {
            Tree::Object(v) => Some(v),
            _ => None,
        }
    }
}

/// What JSON is written to.
pub trait Out {
    fn put(&mut self, text: &str);
}

impl Out for String {
    #[inline]
    fn put(&mut self, text: &str) {
        self.push_str(text);
    }
}

impl Out for Vec<u8> {
    #[inline]
    fn put(&mut self, text: &str) {
        self.extend_from_slice(text.as_bytes());
    }
}

/// `Lean.Json.escape`: `s` with `"`, `\`, a newline and a carriage return behind a `\`, and any other character below
/// U+0020 as `\u00..`. All others, those that aren't ASCII too, stay as they are.
pub fn escape(s: &str, out: &mut impl Out) {
    let mut rest = s;
    while let Some(at) = rest
        .bytes()
        .position(|c| c < 0x20 || c == b'"' || c == b'\\')
    {
        out.put(&rest[..at]);
        match rest.as_bytes()[at] {
            b'"' => out.put("\\\""),
            b'\\' => out.put("\\\\"),
            b'\n' => out.put("\\n"),
            b'\r' => out.put("\\r"),
            c => {
                let digits = "0123456789abcdef";
                let digit = |d: u8| &digits[usize::from(d)..usize::from(d) + 1];
                out.put("\\u00");
                out.put(digit(c >> 4));
                out.put(digit(c & 15));
            }
        }
        rest = &rest[at + 1..];
    }
    out.put(rest);
}

/// `s` as JSON ([`string`]).
pub fn quoted(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    string(s, &mut out);
    out
}

/// `Lean.Json.renderString`: `s` as JSON.
pub fn string(s: &str, out: &mut impl Out) {
    out.put("\"");
    escape(s, out);
    out.put("\"");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strings_and_numbers() {
        let mut p =
            P::new(br#"{"a":"x\u00e9\ud83d\ude00\n","b":[1,2,30],"c":true,"d":{"e":null}}"#);
        let mut o = p.obj().expect("obj");
        let mut seen = Vec::new();
        while let Some(k) = o.next_key(&mut p).expect("key") {
            match &*k {
                "a" => assert_eq!(p.string().expect("s"), "xé😀\n"),
                "b" => {
                    let mut v = Vec::new();
                    p.u64_array(&mut v).expect("arr");
                    assert_eq!(v, [1, 2, 30]);
                }
                "c" => assert!(p.bool().expect("b")),
                _ => p.skip().expect("skip"),
            }
            seen.push(k.into_owned());
        }
        assert_eq!(seen, ["a", "b", "c", "d"]);
        assert!(p.at_end());
    }

    /// What `Lean.Json.parse` of Lean v4.36.0 says of each text: that it is one, or its error.
    #[test]
    fn texts_are_read_as_lean_reads_them() {
        let read = |text: &str| {
            let mut p = P::new(text.as_bytes());
            let skipped = p.skip().and_then(|()| p.end());
            let tree = Tree::of(text);
            assert_eq!(skipped.clone().err(), tree.err(), "{text}");
            skipped.map_err(|e| e.to_string()).err()
        };
        for good in [
            "0",
            " -0 ",
            "12",
            "1.50",
            "-1e9",
            "2E-3",
            "0.1e+07",
            "1e100000",
            "1e-100001",
            r#"{"a":{"b":1},"b":[]}"#,
            "[ ]",
            "\t{ }\r\n",
            r#""\ud800\ud800\udc00\udc00\ud800x""#,
            "\"\u{7f}é\"",
            r#"{"a":1,"b":2,"c":3,"d":4,"e":5,"f":6,"g":7,"h":8,"i":9,"j":10}"#,
        ] {
            assert_eq!(read(good), None, "{good}");
        }
        for (bad, why) in [
            ("", "offset 0: unexpected end of input"),
            ("-", "offset 1: unexpected end of input"),
            ("01", "offset 1: expected end of input"),
            ("1.", "offset 2: unexpected end of input"),
            ("1.x", "offset 2: expected digit"),
            (".5", "offset 0: unexpected input"),
            ("1.2.3", "offset 3: expected end of input"),
            ("1e", "offset 2: unexpected end of input"),
            ("1e+-1", "offset 3: expected 0-9"),
            ("1e100001", "offset 8: exponent too large"),
            ("+1", "offset 0: unexpected input"),
            ("-x", "offset 1: expected 1-9"),
            ("1-2", "offset 1: expected end of input"),
            ("nul", "offset 0: expected: null"),
            ("[1 2]", "offset 4: unexpected character in array"),
            ("[1é]", "offset 4: unexpected character in array"),
            ("[1,]", "offset 3: unexpected input"),
            ("[1", "offset 2: unexpected end of input"),
            (r#"{"a":1,"a":2}"#, "offset 10: duplicate object key \"a\""),
            (
                r#"{"a\t" :1,"a\t" :2}"#,
                "offset 16: duplicate object key \"a\\t\"",
            ),
            (
                r#"{"a":1,"b":2,"c":3,"d":4,"e":5,"f":6,"g":7,"h":8,"i":9,"i":10}"#,
                "offset 58: duplicate object key \"i\"",
            ),
            ("{1}", "offset 1: expected \""),
            (r#"{"a" 1}"#, "offset 5: expected :"),
            (
                r#"{"a":1 "b":2}"#,
                "offset 8: unexpected character in object",
            ),
            (r#"{"a":1,}"#, "offset 7: expected \""),
            (r#""a"#, "offset 2: unexpected end of input"),
            ("\"a\n\"", "offset 3: unexpected character in string"),
            (r#""\x""#, "offset 3: illegal \\u escape"),
            (r#""\u12g4""#, "offset 6: invalid hex character"),
        ] {
            assert_eq!(read(bad).as_deref(), Some(why), "{bad}");
        }
        // `Json.maxDepth` deep, and no deeper (stock Lean v4.37.0's answers)
        let nested = |n: usize, closed: bool| {
            let ends = if closed { "]".repeat(n) } else { String::new() };
            read(&("[".repeat(n) + &ends))
        };
        let too_deep = Some("offset 10000: nesting deeper than 10000 levels");
        assert_eq!(
            nested(10_000, false).as_deref(),
            Some("offset 10000: unexpected end of input")
        );
        assert_eq!(nested(10_000, true), None);
        for n in [10_001, 300_000] {
            assert_eq!(nested(n, false).as_deref(), too_deep);
            assert_eq!(nested(n, true).as_deref(), too_deep);
        }
    }

    /// A reader that knows what it wants says so where it finds something else.
    #[test]
    fn a_value_of_another_kind_is_refused_where_it_begins() {
        let at = |r: JResult<u64>| r.map_err(|e| e.at);
        for (text, want) in [
            ("18446744073709551615", Ok(u64::MAX)),
            ("1844674407370955161", Ok(1844674407370955161)),
            (" 0,", Ok(0)),
            (" 18446744073709551616", Err(1)),
            (" 012", Ok(0)),
            ("1.5", Err(0)),
            ("1e3", Err(0)),
            ("-1", Err(0)),
            ("x", Err(0)),
            ("", Err(0)),
        ] {
            assert_eq!(at(P::new(text.as_bytes()).u64()), want, "{text}");
        }
        assert_eq!(P::new(b" 00").digits(), Ok("0"));
        assert_eq!(
            P::new(b"123456789012345678901").digits(),
            Ok("123456789012345678901")
        );
        assert_eq!(P::new(b" [").obj().err().map(|e| e.at), Some(1));
        assert_eq!(P::new(b"nul").bool().err().map(|e| e.at), Some(0));
        assert_eq!(P::new(b"\"\xff\"").string().err().map(|e| e.at), Some(1));
    }

    /// `Lean.Json.renderString`, and that a tree has what it says.
    #[test]
    fn strings_are_written_as_lean_writes_them() {
        let text = "a\"\\\n\r\t\x00\x1f\x7f é😀";
        let (mut a, mut b) = (String::new(), Vec::new());
        string(text, &mut a);
        string(text, &mut b);
        assert_eq!(a, "\"a\\\"\\\\\\n\\r\\u0009\\u0000\\u001f\x7f é😀\"");
        assert_eq!(a.as_bytes(), b);
        let all = format!(r#"{{"text":{a},"n":[7,-7,7.0],"yes":true}}"#);
        let tree = Tree::of(&all).expect("JSON");
        assert_eq!(tree.get("text").and_then(Tree::as_str), Some(text));
        assert_eq!(tree.get("yes").and_then(Tree::as_bool), Some(true));
        assert_eq!(tree.get("no"), None);
        assert_eq!(tree.as_object().map(<[_]>::len), Some(3));
        let ns = |t: &Tree<'_>| Some(t.as_array()?.iter().map(Tree::as_u64).collect::<Vec<_>>());
        assert_eq!(tree.get("n").and_then(ns), Some(vec![Some(7), None, None]));
        // `Lean.Json.getNat?`
        let all = Tree::of(
            "[-0, 1e3, 1.5e1, 15e-0, 1.50e1, 150e-1, 1e19, 1e20, 0e99999, 18446744073709551616]",
        );
        assert_eq!(
            all.ok().as_ref().and_then(ns),
            Some(vec![
                Some(0),
                Some(1000),
                Some(15),
                Some(15),
                None,
                None,
                Some(10u64.pow(19)),
                None,
                Some(0),
                None
            ])
        );
    }
}
