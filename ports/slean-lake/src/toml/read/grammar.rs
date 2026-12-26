//! spec 031 FR113: Lake's TOML grammar (`src/lake/Lake/Toml/Grammar.lean` and `ParserUtil.lean`)
//! in native Rust, with the error behavior of Lean's parser framework that Lake's grammar runs on
//! (`src/Lean/Parser/Types.lean`, `Basic.lean`), so that a bad `lakefile.toml` gets Lake's exact
//! message: the position of the failure, "unexpected X", and the expected alternatives, merged
//! across `<|>` alternatives that fail at the same position, sorted and deduplicated.
//!
//! The parser builds a concrete syntax tree with byte ranges (`Expr`, `Key`, `Val`), which
//! `super::elab` turns into TOML values. Std only (tests/toml_grammar.rs includes it on its own).

#![forbid(unsafe_code)]

/// A parse error as Lean's `Parser.Error`: an "unexpected" message and the expected list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub unexpected: String,
    pub expected: Vec<String>,
}

impl Error {
    /// `Parser.Error.merge e₁ e₂`: the second's "unexpected" unless empty, both expected lists.
    fn merge(e1: Error, e2: Error) -> Error {
        Error {
            unexpected: if e2.unexpected.is_empty() {
                e1.unexpected
            } else {
                e2.unexpected
            },
            expected: e1.expected.into_iter().chain(e2.expected).collect(),
        }
    }
}

impl std::fmt::Display for Error {
    /// `Parser.Error.toString`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut parts = Vec::new();
        if !self.unexpected.is_empty() {
            parts.push(self.unexpected.clone());
        }
        if !self.expected.is_empty() {
            let mut e = self.expected.clone();
            slean_base::sort::qsort(&mut e, |a, b| a < b);
            e.dedup();
            let n = e.len();
            let mut s = String::from("expected ");
            for (i, x) in e.iter().enumerate() {
                s.push_str(x);
                if i + 2 < n {
                    s.push_str(", ");
                } else if i + 2 == n {
                    s.push_str(" or ");
                }
            }
            parts.push(s);
        }
        write!(f, "{}", parts.join("; "))
    }
}

/// A byte range of the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Range {
    pub start: usize,
    pub stop: usize,
}

/// The kinds of literals (Lake's syntax node kinds).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lit {
    UnquotedKey,
    BasicString,
    LiteralString,
    MlBasicString,
    MlLiteralString,
    True,
    False,
    DecInt,
    Float,
    BinNum,
    OctNum,
    HexNum,
    DateTime,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Atom {
    pub kind: Lit,
    pub range: Range,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Key {
    pub parts: Vec<Atom>,
    pub range: Range,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Lit(Atom),
    Array(Vec<Val>, Range),
    Inline(Vec<KeyVal>, Range),
}

impl Val {
    pub fn range(&self) -> Range {
        match self {
            Val::Lit(a) => a.range,
            Val::Array(_, r) | Val::Inline(_, r) => *r,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct KeyVal {
    pub key: Key,
    pub val: Val,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    KeyVal(KeyVal),
    StdTable(Key, Range),
    ArrayTable(Key, Range),
}

/// The parser state: the input, the position (where the error is when one is set), the error,
/// and whether the trailing whitespace of the last token held a line break (for
/// `sepByLinebreak`'s `checkLinebreakBefore`).
struct P<'a> {
    s: &'a str,
    pos: usize,
    err: Option<Error>,
    tail_linebreak: bool,
}

type R<T> = Option<T>;

/// One alternative of [`P::orelse`].
type Alt<'f, 'a, T> = &'f mut dyn FnMut(&mut P<'a>) -> R<T>;

impl<'a> P<'a> {
    fn peek(&self) -> Option<char> {
        self.s[self.pos..].chars().next()
    }

    fn at_end(&self) -> bool {
        self.pos >= self.s.len()
    }

    fn next(&mut self) {
        if let Some(c) = self.peek() {
            self.pos += c.len_utf8();
        }
    }

    fn fail<T>(&mut self, unexpected: impl Into<String>, expected: &[&str]) -> R<T> {
        self.err = Some(Error {
            unexpected: unexpected.into(),
            expected: expected.iter().map(|s| s.to_string()).collect(),
        });
        None
    }

    fn fail_at<T>(&mut self, unexpected: &str, pos: usize) -> R<T> {
        self.pos = pos;
        self.fail(unexpected, &[])
    }

    /// `mkEOIError`.
    fn eoi<T>(&mut self, expected: &[&str]) -> R<T> {
        self.fail("unexpected end of input", expected)
    }

    /// `mkUnexpectedCharError`.
    fn unexpected_char<T>(&mut self, c: char, expected: &[&str]) -> R<T> {
        self.fail(format!("unexpected '{c}'"), expected)
    }

    /// `satisfyFn`.
    fn satisfy(&mut self, p: impl Fn(char) -> bool, expected: &[&str]) -> R<()> {
        match self.peek() {
            None => self.eoi(expected),
            Some(c) if p(c) => {
                self.next();
                Some(())
            }
            Some(c) => self.unexpected_char(c, expected),
        }
    }

    fn take_while(&mut self, p: impl Fn(char) -> bool) {
        while let Some(c) = self.peek() {
            if !p(c) {
                break;
            }
            self.next();
        }
    }

    fn ch(&mut self, c: char, expected: &[&str]) -> R<()> {
        self.satisfy(|d| d == c, expected)
    }

    fn ch_default(&mut self, c: char) -> R<()> {
        let e = format!("'{c}'");
        self.satisfy(|d| d == c, &[e.as_str()])
    }

    /// `strFn`: atomic.
    fn str_(&mut self, word: &str, expected: &[&str]) -> R<()> {
        let ini = self.pos;
        for c in word.chars() {
            if self.ch(c, expected).is_none() {
                self.pos = ini;
                return None;
            }
        }
        Some(())
    }

    /// `atomicFn`: on failure, the position goes back to where `f` started.
    fn atomic<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let ini = self.pos;
        let r = f(self);
        if r.is_none() {
            self.pos = ini;
        }
        r
    }

    /// `p <|> q` (`orelseFnCore`): `q` only when `p` failed without moving; errors of both at the
    /// starting position merge.
    fn orelse<T>(&mut self, alts: &mut [Alt<'_, 'a, T>]) -> R<T> {
        let ini = self.pos;
        let tail = self.tail_linebreak;
        let n = alts.len();
        let mut acc: Option<Error> = None;
        for (i, alt) in alts.iter_mut().enumerate() {
            self.pos = ini;
            self.tail_linebreak = tail;
            self.err = None;
            if let Some(v) = alt(self) {
                return Some(v);
            }
            let e = self.err.take().unwrap_or(Error {
                unexpected: String::new(),
                expected: vec![],
            });
            if self.pos != ini {
                // Failed after consuming input: that error stands (merged with the earlier ones
                // only when also at the starting position, which it is not).
                self.err = Some(e);
                return None;
            }
            acc = Some(match acc {
                None => e,
                Some(a) => Error::merge(a, e),
            });
            if i + 1 == n {
                self.err = acc;
                return None;
            }
        }
        None
    }

    /// `setExpectedFn`.
    fn set_expected<T>(&mut self, expected: &[&str], f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let r = f(self);
        if r.is_none()
            && let Some(e) = &mut self.err
        {
            e.expected = expected.iter().map(|s| s.to_string()).collect();
        }
        r
    }

    // ---- Whitespace -----------------------------------------------------------------------

    /// `wsFn`.
    fn ws(&mut self) {
        let start = self.pos;
        self.take_while(|c| c == ' ' || c == '\t');
        self.tail_linebreak = self.s[start..self.pos].contains('\n');
    }

    /// `crlfAuxFn`, after a '\r'.
    fn crlf_aux(&mut self) -> R<()> {
        let msg = "invalid newline; no LF after CR";
        match self.peek() {
            Some('\n') => {
                self.next();
                Some(())
            }
            _ => self.fail(msg, &[]),
        }
    }

    fn newline(&mut self) -> R<()> {
        match self.peek() {
            None => self.eoi(&["newline"]),
            Some('\n') => {
                self.next();
                Some(())
            }
            Some('\r') => {
                self.next();
                self.crlf_aux()
            }
            Some(c) => self.unexpected_char(c, &["newline"]),
        }
    }

    fn ws_newline(&mut self) -> R<()> {
        loop {
            match self.peek() {
                Some(' ' | '\t' | '\n') => self.next(),
                Some('\r') => {
                    self.next();
                    self.crlf_aux()?;
                }
                _ => return Some(()),
            }
        }
    }

    /// `commentBodyFn`: up to a control character.
    fn comment_body(&mut self) {
        self.take_while(|c| !is_control_char(c));
    }

    /// `trailingFn`: whitespace, newlines and comments, as a token's trailing whitespace.
    fn trailing(&mut self) -> R<()> {
        let start = self.pos;
        let r = (|| {
            loop {
                match self.peek() {
                    Some(' ' | '\t' | '\n') => self.next(),
                    Some('\r') => {
                        self.next();
                        self.crlf_aux()?;
                    }
                    Some('#') => {
                        self.next();
                        self.comment_body();
                    }
                    _ => return Some(()),
                }
            }
        })();
        self.tail_linebreak = self.s[start..self.pos].contains('\n');
        r
    }

    /// A token with trailing whitespace: `atomFn`/`litFn` with a `trailingFn`.
    fn token(
        &mut self,
        kind: Lit,
        f: impl FnOnce(&mut Self) -> R<()>,
        trailing: Trailing,
    ) -> R<Atom> {
        let start = self.pos;
        f(self)?;
        let range = Range {
            start,
            stop: self.pos,
        };
        match trailing {
            Trailing::None => self.tail_linebreak = false,
            Trailing::Ws => self.ws(),
            Trailing::Full => self.trailing()?,
        }
        Some(Atom { kind, range })
    }

    // ---- Strings --------------------------------------------------------------------------

    fn escape_seq(&mut self, string_gap: bool) -> R<()> {
        let expected = ["escape sequence"];
        let Some(c) = self.peek() else {
            return self.eoi(&expected);
        };
        let gap = |p: &mut Self, f: &dyn Fn(&mut Self) -> R<()>| {
            if string_gap {
                p.next();
                f(p)
            } else {
                p.fail("string gap is forbidden here", &expected)
            }
        };
        if matches!(c, 'b' | 't' | 'n' | 'f' | 'r' | '"' | '\\') {
            self.next();
            Some(())
        } else if c == 'u' || c == 'U' {
            self.next();
            for _ in 0..(if c == 'u' { 4 } else { 8 }) {
                // Lean's `hexDigitFn`.
                match self.peek() {
                    None => return self.eoi(&[]),
                    Some(d) if d.is_ascii_hexdigit() => self.next(),
                    Some(_) => return self.fail("invalid hexadecimal numeral", &[]),
                }
            }
            Some(())
        } else if c == ' ' || c == '\t' {
            gap(self, &|p| {
                p.take_while(|c| c == ' ' || c == '\t');
                p.newline()?;
                p.ws_newline()
            })
        } else if c == '\n' {
            gap(self, &|p| p.ws_newline())
        } else if c == '\r' {
            gap(self, &|p| {
                p.crlf_aux()?;
                p.ws_newline()
            })
        } else {
            self.fail("invalid escape sequence", &[])
        }
    }

    fn basic_string(&mut self) -> R<()> {
        let start = self.pos;
        self.ch('"', &["basic string"])?;
        loop {
            match self.peek() {
                None => return self.fail_at("unterminated basic string", start),
                Some('"') => {
                    self.next();
                    return Some(());
                }
                Some('\\') => {
                    self.next();
                    self.escape_seq(false)?;
                }
                Some(c) if is_control_char(c) => return self.unexpected_char(c, &[]),
                Some(_) => self.next(),
            }
        }
    }

    fn literal_string(&mut self) -> R<()> {
        let start = self.pos;
        self.ch('\'', &["literal string"])?;
        loop {
            match self.peek() {
                None => return self.fail_at("unterminated literal string", start),
                Some('\'') => {
                    self.next();
                    return Some(());
                }
                Some(c) if is_control_char(c) => return self.unexpected_char(c, &[]),
                Some(_) => self.next(),
            }
        }
    }

    /// `mlBasicStringFn` (`basic`) and `mlLiteralStringFn`.
    fn ml_string(&mut self, quote: char, basic: bool) -> R<()> {
        let start = self.pos;
        let (what, unterminated) = if basic {
            (
                "multi-line basic string",
                "unterminated multi-line basic string",
            )
        } else {
            (
                "multi-line literal string",
                "unterminated multi-line literal string",
            )
        };
        self.atomic(|p| {
            for _ in 0..3 {
                p.ch(quote, &[what])?;
            }
            Some(())
        })?;
        let mut depth = 0;
        loop {
            match self.peek() {
                None => {
                    return if depth >= 3 {
                        Some(())
                    } else {
                        self.fail_at(unterminated, start)
                    };
                }
                Some(c) if c == quote => {
                    self.next();
                    if depth >= 5 {
                        return self.fail("too many quotes", &[]);
                    }
                    depth += 1;
                }
                Some(_) if depth >= 3 => return Some(()),
                Some('\n') => {
                    self.next();
                    depth = 0;
                }
                Some('\r') => {
                    self.next();
                    self.crlf_aux()?;
                    depth = 0;
                }
                Some('\\') if basic => {
                    self.next();
                    self.escape_seq(true)?;
                    depth = 0;
                }
                Some(c) if is_control_char(c) => return self.unexpected_char(c, &[]),
                Some(_) => {
                    self.next();
                    depth = 0;
                }
            }
        }
    }

    // ---- Numbers and dates ----------------------------------------------------------------

    fn digit(&mut self, expected: &str) -> R<()> {
        self.satisfy(|c| c.is_ascii_digit(), &[expected])
    }

    fn digit_pair(&mut self, expected: &str) -> R<()> {
        self.digit(expected)?;
        self.digit(expected)
    }

    fn hour_min(&mut self) -> R<()> {
        self.digit_pair("hour digit")?;
        self.ch_default(':')?;
        self.digit_pair("minute digit")
    }

    fn time_tail(&mut self, allow_offset: bool) -> R<()> {
        let Some(mut curr) = self.peek() else {
            return Some(());
        };
        if curr == '.' {
            self.next();
            self.satisfy(|c| c.is_ascii_digit(), &["millisecond"])?;
            self.take_while(|c| c.is_ascii_digit());
            match self.peek() {
                None => return Some(()),
                Some(c) => curr = c,
            }
        }
        if curr == 'Z' || curr == 'z' {
            if allow_offset {
                self.next();
                Some(())
            } else {
                self.fail("time offset is forbidden here", &[])
            }
        } else if curr == '+' || curr == '-' {
            if allow_offset {
                self.next();
                self.hour_min()
            } else {
                self.fail("time offset is forbidden here", &[])
            }
        } else {
            Some(())
        }
    }

    fn time_aux(&mut self, allow_offset: bool) -> R<()> {
        self.digit_pair("minute digit")?;
        self.ch_default(':')?;
        self.digit_pair("second digit")?;
        self.time_tail(allow_offset)
    }

    fn time(&mut self, allow_offset: bool) -> R<()> {
        self.digit_pair("hour")?;
        self.ch_default(':')?;
        self.time_aux(allow_offset)
    }

    fn opt_time(&mut self) -> R<()> {
        let i = self.pos;
        match self.peek() {
            Some('T' | 't') => {
                self.next();
                self.time(true)
            }
            Some(' ') => {
                self.next();
                let t = self.pos;
                if self.time(true).is_some() {
                    return Some(());
                }
                if self.pos == t {
                    self.pos = i;
                    self.err = None;
                    Some(())
                } else {
                    None
                }
            }
            _ => Some(()),
        }
    }

    fn date_time_aux(&mut self) -> R<()> {
        self.digit_pair("month digit")?;
        self.ch_default('-')?;
        self.digit_pair("day digit")?;
        self.opt_time()
    }

    /// `sepByChar1Fn` (`first`) / `sepByChar1AuxFn`: digits separated by single `_`s.
    fn sep_by_char1(
        &mut self,
        p: impl Fn(char) -> bool,
        sep: char,
        expected: &[&str],
        first: bool,
    ) -> R<()> {
        let mut need_digit = first;
        loop {
            let Some(c) = self.peek() else {
                return Some(());
            };
            if need_digit {
                self.next();
                if p(c) {
                    need_digit = false;
                } else if c == sep {
                    return self.fail(format!("unexpected separator '{c}'"), expected);
                } else {
                    return self.unexpected_char(c, expected);
                }
            } else if p(c) {
                self.next();
            } else if c == sep {
                self.next();
                need_digit = true;
            } else {
                return Some(());
            }
        }
    }

    fn dec_exp(&mut self) -> R<()> {
        let expected = ["decimal exponent"];
        match self.peek() {
            None => self.eoi(&expected),
            Some('-' | '+') => {
                self.next();
                self.sep_by_char1(|c| c.is_ascii_digit(), '_', &expected, true)
            }
            Some(c) if c.is_ascii_digit() => {
                self.next();
                self.sep_by_char1(|c| c.is_ascii_digit(), '_', &expected, false)
            }
            Some(c) => self.unexpected_char(c, &expected),
        }
    }

    fn opt_dec_exp(&mut self) -> R<()> {
        match self.peek() {
            Some('e' | 'E') => {
                self.next();
                self.dec_exp()
            }
            _ => Some(()),
        }
    }

    /// `decNumberTailAuxFn` at `curr`: a fraction, an exponent, or the end of a decimal integer.
    fn dec_number_tail_aux(&mut self, curr: char) -> R<Lit> {
        if curr == '.' {
            self.next();
            self.sep_by_char1(|c| c.is_ascii_digit(), '_', &["decimal fraction"], true)?;
            self.opt_dec_exp()?;
            Some(Lit::Float)
        } else if curr == 'e' || curr == 'E' {
            self.next();
            self.dec_exp()?;
            Some(Lit::Float)
        } else {
            Some(Lit::DecInt)
        }
    }

    fn dec_number_tail(&mut self) -> R<Lit> {
        match self.peek() {
            None => Some(Lit::DecInt),
            Some(c) => self.dec_number_tail_aux(c),
        }
    }

    fn dec_number_sep(&mut self, curr: char) -> R<Lit> {
        if curr == '_' {
            self.next();
            self.dec_number()
        } else {
            self.dec_number_tail_aux(curr)
        }
    }

    fn dec_number_aux(&mut self) -> R<Lit> {
        loop {
            match self.peek() {
                None => return Some(Lit::DecInt),
                Some(c) if c.is_ascii_digit() => self.next(),
                Some(c) => return self.dec_number_sep(c),
            }
        }
    }

    fn dec_number(&mut self) -> R<Lit> {
        let expected = ["decimal integer", "float"];
        match self.peek() {
            None => self.eoi(&expected),
            Some(c) if c.is_ascii_digit() => {
                self.next();
                self.dec_number_aux()
            }
            Some(c) => self.unexpected_char(c, &expected),
        }
    }

    fn inf_nan(&mut self, rest: &str, word: &str) -> R<Lit> {
        self.str_(rest, &[word])?;
        Some(Lit::Float)
    }

    fn decimal(&mut self) -> R<Lit> {
        let expected = ["decimal integer", "float"];
        match self.peek() {
            None => self.eoi(&expected),
            Some('0') => {
                self.next();
                self.dec_number_tail()
            }
            Some(c) if c.is_ascii_digit() => {
                self.next();
                self.dec_number_aux()
            }
            Some('i') => {
                self.next();
                self.inf_nan("nf", "'inf'")
            }
            Some('n') => {
                self.next();
                self.inf_nan("an", "'nan'")
            }
            Some(c) => self.unexpected_char(c, &expected),
        }
    }

    /// `decNumeralAuxFn`, after a first nonzero digit: a number, or a date (`YYYY-`) or time
    /// (`HH:`).
    fn dec_numeral_aux(&mut self) -> R<Lit> {
        let Some(c) = self.peek() else {
            return self.eoi(&["decimal integer", "float", "date-time"]);
        };
        if !c.is_ascii_digit() {
            return self.dec_number_sep_at(c);
        }
        self.next();
        let Some(c) = self.peek() else {
            return Some(Lit::DecInt);
        };
        if c == ':' {
            self.next();
            self.time_aux(false)?;
            return Some(Lit::DateTime);
        }
        if !c.is_ascii_digit() {
            return self.dec_number_sep_at(c);
        }
        self.next();
        let Some(c) = self.peek() else {
            return Some(Lit::DecInt);
        };
        if !c.is_ascii_digit() {
            return self.dec_number_sep_at(c);
        }
        self.next();
        let Some(c) = self.peek() else {
            return Some(Lit::DecInt);
        };
        if c == '-' {
            self.next();
            self.date_time_aux()?;
            Some(Lit::DateTime)
        } else if c.is_ascii_digit() {
            self.next();
            self.dec_number_aux()
        } else {
            self.dec_number_sep_at(c)
        }
    }

    /// `decNumberSepFn` at `curr` (not yet consumed).
    fn dec_number_sep_at(&mut self, curr: char) -> R<Lit> {
        if curr == '_' {
            self.next();
            self.dec_number()
        } else {
            self.dec_number_tail_aux(curr)
        }
    }

    /// `numeralFn` (atomic).
    fn numeral(&mut self) -> R<Atom> {
        let start = self.pos;
        let kind = self.atomic(|p| {
            let expected = ["integer", "float", "date-time"];
            match p.peek() {
                None => p.eoi(&expected),
                Some('0') => {
                    p.next();
                    match p.peek() {
                        None => Some(Lit::DecInt),
                        Some('b') => {
                            p.next();
                            p.sep_by_char1(
                                |c| c == '0' || c == '1',
                                '_',
                                &["binary integer"],
                                true,
                            )?;
                            Some(Lit::BinNum)
                        }
                        Some('o') => {
                            p.next();
                            p.sep_by_char1(
                                |c| ('0'..='7').contains(&c),
                                '_',
                                &["octal integer"],
                                true,
                            )?;
                            Some(Lit::OctNum)
                        }
                        Some('x') => {
                            p.next();
                            p.sep_by_char1(is_hex_digit, '_', &["hexadecimal integer"], true)?;
                            Some(Lit::HexNum)
                        }
                        Some(c) if c.is_ascii_digit() => {
                            p.next();
                            p.ch_default(':')?;
                            p.time_aux(false)?;
                            Some(Lit::DateTime)
                        }
                        Some(c) => p.dec_number_tail_aux(c),
                    }
                }
                Some(c) if c.is_ascii_digit() => {
                    p.next();
                    p.dec_numeral_aux()
                }
                Some('+' | '-') => {
                    p.next();
                    p.decimal()
                }
                Some('i') => {
                    p.next();
                    p.inf_nan("nf", "'inf'")
                }
                Some('n') => {
                    p.next();
                    p.inf_nan("an", "'nan'")
                }
                Some(c) => p.fail(format!("unexpected '{c}'"), &expected),
            }
        })?;
        let range = Range {
            start,
            stop: self.pos,
        };
        self.tail_linebreak = false;
        Some(Atom { kind, range })
    }

    // ---- Keys, values, expressions ----------------------------------------------------------

    fn unquoted_key(&mut self) -> R<Atom> {
        self.token(
            Lit::UnquotedKey,
            |p| {
                p.satisfy(is_unquoted_key_char, &["unquoted key"])?;
                p.take_while(is_unquoted_key_char);
                Some(())
            },
            Trailing::None,
        )
    }

    fn simple_key(&mut self) -> R<Atom> {
        self.orelse(&mut [
            &mut |p: &mut Self| p.unquoted_key(),
            &mut |p: &mut Self| p.token(Lit::BasicString, |p| p.basic_string(), Trailing::None),
            &mut |p: &mut Self| p.token(Lit::LiteralString, |p| p.literal_string(), Trailing::None),
        ])
    }

    /// `key`: `sepBy1 simpleKey "." (trailingWs >> '.' >> trailingWs)`, expected "key".
    fn key(&mut self) -> R<Key> {
        let start = self.pos;
        self.set_expected(&["key"], |p| {
            let mut parts = vec![p.simple_key()?];
            loop {
                // The separator: on failure, back to before it, and the list ends.
                let (pos, tail) = (p.pos, p.tail_linebreak);
                let sep = (|| {
                    p.ws();
                    p.ch_default('.')?;
                    p.ws();
                    Some(())
                })();
                if sep.is_none() {
                    p.pos = pos;
                    p.tail_linebreak = tail;
                    p.err = None;
                    break;
                }
                // After a separator, a key is required (no trailing separator).
                parts.push(p.simple_key()?);
            }
            let stop = parts.last().map_or(start, |a| a.range.stop);
            Some(Key {
                parts,
                range: Range { start, stop },
            })
        })
    }

    fn ch_atom(&mut self, c: char, expected: Option<&str>, trailing: Trailing) -> R<Range> {
        let start = self.pos;
        match expected {
            Some(e) => self.ch(c, &[e])?,
            None => self.ch_default(c)?,
        }
        let range = Range {
            start,
            stop: self.pos,
        };
        match trailing {
            Trailing::None => self.tail_linebreak = false,
            Trailing::Ws => self.ws(),
            Trailing::Full => self.trailing()?,
        }
        Some(range)
    }

    fn keyval(&mut self) -> R<KeyVal> {
        let key = self.key()?;
        self.ws();
        self.ch_atom('=', None, Trailing::None)?;
        self.ws();
        let val = self.val()?;
        Some(KeyVal { key, val })
    }

    fn table(&mut self) -> R<Expr> {
        self.orelse(&mut [
            &mut |p: &mut Self| {
                let start = p.pos;
                p.atomic(|p| {
                    p.ch_atom('[', Some("table"), Trailing::None)?;
                    // `notFollowedBy (chAtom '[') "'['"`
                    let pos = p.pos;
                    if p.ch_default('[').is_some() {
                        p.pos = pos;
                        return p.fail("unexpected '['", &[]);
                    }
                    p.pos = pos;
                    p.err = None;
                    Some(())
                })?;
                p.ws();
                let key = p.key()?;
                p.ws();
                let r = p.ch_atom(']', None, Trailing::None)?;
                Some(Expr::StdTable(
                    key,
                    Range {
                        start,
                        stop: r.stop,
                    },
                ))
            },
            &mut |p: &mut Self| {
                let start = p.pos;
                p.atomic(|p| {
                    p.ch_atom('[', Some("table"), Trailing::None)?;
                    p.ch_atom('[', None, Trailing::None)?;
                    Some(())
                })?;
                p.ws();
                let key = p.key()?;
                p.ws();
                p.ch_atom(']', None, Trailing::None)?;
                let r = p.ch_atom(']', None, Trailing::None)?;
                Some(Expr::ArrayTable(
                    key,
                    Range {
                        start,
                        stop: r.stop,
                    },
                ))
            },
        ])
    }

    fn expression(&mut self) -> R<Expr> {
        self.orelse(&mut [
            &mut |p: &mut Self| p.keyval().map(Expr::KeyVal),
            &mut |p: &mut Self| p.table(),
        ])
    }

    fn string(&mut self) -> R<Atom> {
        self.set_expected(&["string"], |p| {
            p.orelse(&mut [
                &mut |p: &mut Self| {
                    p.token(
                        Lit::MlBasicString,
                        |p| p.ml_string('"', true),
                        Trailing::None,
                    )
                },
                &mut |p: &mut Self| p.token(Lit::BasicString, |p| p.basic_string(), Trailing::None),
                &mut |p: &mut Self| {
                    p.token(
                        Lit::MlLiteralString,
                        |p| p.ml_string('\'', false),
                        Trailing::None,
                    )
                },
                &mut |p: &mut Self| {
                    p.token(Lit::LiteralString, |p| p.literal_string(), Trailing::None)
                },
            ])
        })
    }

    fn boolean(&mut self) -> R<Atom> {
        self.orelse(&mut [
            &mut |p: &mut Self| p.token(Lit::True, |p| p.str_("true", &["'true'"]), Trailing::None),
            &mut |p: &mut Self| {
                p.token(
                    Lit::False,
                    |p| p.str_("false", &["'false'"]),
                    Trailing::None,
                )
            },
        ])
    }

    /// `sepBy (p >> trailing) "," sep allowTrailingSep`, between `open` and `close`.
    fn delimited<T>(
        &mut self,
        allow_trailing_sep: bool,
        sep_trailing: Trailing,
        mut elem: impl FnMut(&mut Self) -> R<T>,
    ) -> R<Vec<T>> {
        let mut out = Vec::new();
        let mut optional = true;
        loop {
            let (pos, tail) = (self.pos, self.tail_linebreak);
            match elem(self) {
                Some(v) => out.push(v),
                None => {
                    if self.pos > pos || !optional {
                        return None;
                    }
                    self.pos = pos;
                    self.tail_linebreak = tail;
                    self.err = None;
                    return Some(out);
                }
            }
            let (pos, tail) = (self.pos, self.tail_linebreak);
            if self.ch_atom(',', None, sep_trailing).is_none() {
                self.pos = pos;
                self.tail_linebreak = tail;
                self.err = None;
                return Some(out);
            }
            optional = allow_trailing_sep;
        }
    }

    fn array(&mut self) -> R<Val> {
        let start = self.pos;
        self.ch_atom('[', Some("array"), Trailing::Full)?;
        let vals = self.delimited(true, Trailing::Full, |p| {
            let v = p.val()?;
            p.trailing()?;
            Some(v)
        })?;
        let r = self.ch_atom(']', None, Trailing::None)?;
        Some(Val::Array(
            vals,
            Range {
                start,
                stop: r.stop,
            },
        ))
    }

    fn inline_table(&mut self) -> R<Val> {
        let start = self.pos;
        self.ch_atom('{', Some("inline-table"), Trailing::Full)?;
        let kvs = self.delimited(false, Trailing::Ws, |p| {
            let kv = p.keyval()?;
            p.ws();
            Some(kv)
        })?;
        let r = self.ch_atom('}', None, Trailing::None)?;
        Some(Val::Inline(
            kvs,
            Range {
                start,
                stop: r.stop,
            },
        ))
    }

    fn val(&mut self) -> R<Val> {
        self.orelse(&mut [
            &mut |p: &mut Self| p.string().map(Val::Lit),
            &mut |p: &mut Self| p.boolean().map(Val::Lit),
            &mut |p: &mut Self| p.numeral().map(Val::Lit),
            &mut |p: &mut Self| p.array(),
            &mut |p: &mut Self| p.inline_table(),
        ])
    }

    /// `toml`: the header's trailing whitespace, then expressions separated by line breaks
    /// (`sepByLinebreak`, a trailing line break allowed).
    fn toml(&mut self) -> R<Vec<Expr>> {
        self.trailing()?;
        let mut out = Vec::new();
        let mut first = true;
        loop {
            if !first && !self.tail_linebreak {
                return Some(out);
            }
            let pos = self.pos;
            match self.expression() {
                Some(e) => out.push(e),
                None => {
                    if self.pos > pos {
                        return None;
                    }
                    self.pos = pos;
                    self.err = None;
                    return Some(out);
                }
            }
            self.trailing()?;
            first = false;
        }
    }
}

#[derive(Clone, Copy)]
enum Trailing {
    None,
    Ws,
    Full,
}

fn is_control_char(c: char) -> bool {
    c == '\x7f' || (c < '\x20' && c != '\t')
}

fn is_hex_digit(c: char) -> bool {
    c.is_ascii_hexdigit()
}

fn is_unquoted_key_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '-'
}

/// Parses a TOML document as Lake does (`Lake.Toml.loadToml`'s parse): the expressions, or the
/// byte position of the error and its message.
pub fn parse(input: &str) -> Result<Vec<Expr>, (usize, Error)> {
    let mut p = P {
        s: input,
        pos: 0,
        err: None,
        tail_linebreak: false,
    };
    match p.toml() {
        Some(e) if p.at_end() => Ok(e),
        Some(_) => Err((
            p.pos,
            Error {
                unexpected: String::new(),
                expected: vec!["end of input".into()],
            },
        )),
        None => Err((
            p.pos,
            p.err.unwrap_or(Error {
                unexpected: String::new(),
                expected: vec![],
            }),
        )),
    }
}

/// Lean's `FileMap.toPosition`: the 1-based line and the 0-based column, in characters.
pub fn line_col(input: &str, pos: usize) -> (usize, usize) {
    let before = &input[..pos.min(input.len())];
    let line = before.matches('\n').count() + 1;
    let col = before.rsplit('\n').next().map_or(0, |l| l.chars().count());
    (line, col)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn err(input: &str) -> String {
        match parse(input) {
            Ok(_) => "ok".into(),
            Err((pos, e)) => {
                let (l, c) = line_col(input, pos);
                format!("{l}:{c}: {e}")
            }
        }
    }

    #[test]
    fn lake_messages() {
        // Messages printed by Lean v4.36.0's lake for these lakefile.toml contents.
        assert_eq!(
            err("name = \n"),
            "1:7: unexpected '\n'; expected 'false', 'true', array, date-time, float, inline-table, integer or string"
        );
        assert_eq!(
            err("name = \"x\"\nfoo = [1, \"a\"\n"),
            "3:0: unexpected end of input; expected ']'"
        );
        assert_eq!(err("name = 5\n"), "ok");
        assert_eq!(err("[[lean_lib]]\nname = \"A\"\n"), "ok");
    }

    #[test]
    fn values_parse() {
        let e = parse("a = 1\nb.c = 'x'\n[t]\nd = [1, 2.5, true, {e = 0x1F}]\n[[u]]\nf = 1979-05-27T07:32:00Z\n").unwrap();
        assert_eq!(e.len(), 6);
        assert!(matches!(&e[2], Expr::StdTable(..)));
        assert!(matches!(&e[4], Expr::ArrayTable(..)));
    }
}
