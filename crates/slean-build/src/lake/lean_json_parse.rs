//! Lean's JSON parser, `Json.parse` (`src/Lean/Data/Json/Parser.lean` over `Std.Internal.Parsec`;
//! Copyright Gabriel Ebner, Marc Huisinga, Apache 2.0), for what Lake reads as Lean does: a value
//! (numbers kept as JSON numbers), or Lean's error, `offset <byte>: <message>`, at the position
//! `Parsec` reports it.

use serde_json::{Map, Number, Value};

/// A failure: the byte offset `Parsec`'s iterator was at, and the message.
type R<T> = Result<T, (usize, String)>;

struct P<'a> {
    s: &'a str,
    i: usize,
}

impl P<'_> {
    fn fail<T>(&self, msg: impl Into<String>) -> R<T> {
        Err((self.i, msg.into()))
    }

    fn is_eof(&self) -> bool {
        self.i >= self.s.len()
    }

    /// `peek!`.
    fn peek(&self) -> R<char> {
        match self.s[self.i..].chars().next() {
            Some(c) => Ok(c),
            None => self.fail("unexpected end of input"),
        }
    }

    /// `any`.
    fn any(&mut self) -> R<char> {
        let c = self.peek()?;
        self.i += c.len_utf8();
        Ok(c)
    }

    /// `skip`.
    fn skip(&mut self) -> R<()> {
        self.any().map(drop)
    }

    /// `ws`: spaces, tabs, line feeds and carriage returns.
    fn ws(&mut self) {
        while let Some(b) = self.s.as_bytes().get(self.i) {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.i += 1;
            } else {
                break;
            }
        }
    }

    /// `skipString t` (`pstring`).
    fn skip_string(&mut self, t: &str) -> R<()> {
        if self.s[self.i..].starts_with(t) {
            self.i += t.len();
            Ok(())
        } else {
            self.fail(format!("expected: {t}"))
        }
    }

    /// `lookahead p desc`: the next character satisfies `p`, not consumed.
    fn lookahead(&self, p: impl Fn(char) -> bool, desc: &str) -> R<()> {
        if p(self.peek()?) {
            Ok(())
        } else {
            self.fail(format!("expected {desc}"))
        }
    }

    /// `hexChar`.
    fn hex_char(&mut self) -> R<u32> {
        let c = self.any()?;
        match c.to_digit(16) {
            Some(d) if c.is_ascii_hexdigit() => Ok(d),
            _ => self.fail("invalid hex character"),
        }
    }

    /// `finishSurrogatePair low`.
    fn finish_surrogate_pair(&mut self, low: u32) -> R<char> {
        if self.any()? != '\\' || self.any()? != 'u' {
            return self.fail("");
        }
        let c = self.any()?;
        if c != 'd' && c != 'D' {
            return self.fail("");
        }
        let (u2, u3, u4) = (self.hex_char()?, self.hex_char()?, self.hex_char()?);
        let val = (u2 << 8) | (u3 << 4) | u4;
        if val < 0xC00 {
            return self.fail("");
        }
        let v = (((low & 0x3FF) << 10) | (val & 0x3FF)) + 0x10000;
        match char::from_u32(v) {
            Some(c) => Ok(c),
            None => self.fail(""),
        }
    }

    /// `escapedChar`.
    fn escaped_char(&mut self) -> R<char> {
        Ok(match self.any()? {
            '\\' => '\\',
            '"' => '"',
            '/' => '/',
            'b' => '\x08',
            'f' => '\x0c',
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            'u' => {
                let (u1, u2, u3, u4) = (
                    self.hex_char()?,
                    self.hex_char()?,
                    self.hex_char()?,
                    self.hex_char()?,
                );
                let val = (u1 << 12) | (u2 << 8) | (u3 << 4) | u4;
                if val < 0xD800 || val >= 0xE000 {
                    char::from_u32(val).unwrap_or('\u{fffd}')
                } else if val < 0xDC00 {
                    // `attempt (finishSurrogatePair val) <|> pure '\ufffd'`
                    let at = self.i;
                    match self.finish_surrogate_pair(val) {
                        Ok(c) => c,
                        Err(_) => {
                            self.i = at;
                            '\u{fffd}'
                        }
                    }
                } else {
                    '\u{fffd}'
                }
            }
            _ => return self.fail("illegal \\u escape"),
        })
    }

    /// `str` (`strCore`), after the opening quote.
    fn str(&mut self) -> R<String> {
        let mut acc = String::new();
        loop {
            if self.peek()? == '"' {
                self.skip()?;
                return Ok(acc);
            }
            let c = self.any()?;
            if c == '\\' {
                acc.push(self.escaped_char()?);
            } else if c as u32 >= 0x20 {
                acc.push(c);
            } else {
                return self.fail("unexpected character in string");
            }
        }
    }

    /// `natCore` (with `natCoreNumDigits`'s count of digits): the digits from here, as a decimal
    /// string.
    fn digits(&mut self) -> String {
        let start = self.i;
        while self
            .s
            .as_bytes()
            .get(self.i)
            .is_some_and(u8::is_ascii_digit)
        {
            self.i += 1;
        }
        self.s[start..self.i].to_string()
    }

    /// `num` (`numWithDecimals`, then `exponent`): the number's text as JSON writes it.
    fn num(&mut self) -> R<Value> {
        let start = self.i;
        if self.peek()? == '-' {
            self.skip()?;
        }
        // `nat`
        if self.peek()? == '0' {
            self.skip()?;
        } else {
            self.lookahead(|c| ('1'..='9').contains(&c), "1-9")?;
            self.digits();
        }
        if !self.is_eof() && self.peek()? == '.' {
            self.skip()?;
            self.lookahead(|c| c.is_ascii_digit(), "digit")?;
            self.digits();
        }
        if !self.is_eof() && matches!(self.peek()?, 'e' | 'E') {
            self.skip()?;
            let c = self.peek()?;
            if c == '-' || c == '+' {
                self.skip()?;
            }
            self.lookahead(|c| c.is_ascii_digit(), "0-9")?;
            // `natMaybeZero`; a positive exponent at most 100000.
            let n: u128 = self.digits().parse().unwrap_or(u128::MAX);
            if c != '-' && n > 100_000 {
                return self.fail("exponent too large");
            }
        }
        let text = &self.s[start..self.i];
        let n = text
            .parse::<i64>()
            .ok()
            .map(Number::from)
            .or_else(|| text.parse::<u64>().ok().map(Number::from))
            .or_else(|| text.parse::<f64>().ok().and_then(Number::from_f64));
        Ok(n.map_or(Value::Null, Value::Number))
    }

    /// `arrayCore`, after the first value's opening bracket.
    fn array_core(&mut self) -> R<Vec<Value>> {
        let mut acc = Vec::new();
        loop {
            acc.push(self.any_core()?);
            match self.any()? {
                ']' => {
                    self.ws();
                    return Ok(acc);
                }
                ',' => self.ws(),
                _ => return self.fail("unexpected character in array"),
            }
        }
    }

    /// `objectCore`, after the opening brace.
    fn object_core(&mut self) -> R<Map<String, Value>> {
        let mut kvs = Map::new();
        loop {
            self.lookahead(|c| c == '"', "\"")?;
            self.skip()?;
            let k = self.str()?;
            self.ws();
            if kvs.contains_key(&k) {
                return self.fail(format!("duplicate object key {}", quote(&k)));
            }
            self.lookahead(|c| c == ':', ":")?;
            self.skip()?;
            self.ws();
            let v = self.any_core()?;
            kvs.insert(k, v);
            match self.any()? {
                '}' => {
                    self.ws();
                    return Ok(kvs);
                }
                ',' => self.ws(),
                _ => return self.fail("unexpected character in object"),
            }
        }
    }

    /// `anyCore`.
    fn any_core(&mut self) -> R<Value> {
        let c = self.peek()?;
        let v = match c {
            '[' => {
                self.skip()?;
                self.ws();
                if self.peek()? == ']' {
                    self.skip()?;
                    self.ws();
                    return Ok(Value::Array(Vec::new()));
                }
                return self.array_core().map(Value::Array);
            }
            '{' => {
                self.skip()?;
                self.ws();
                if self.peek()? == '}' {
                    self.skip()?;
                    self.ws();
                    return Ok(Value::Object(Map::new()));
                }
                return self.object_core().map(Value::Object);
            }
            '"' => {
                self.skip()?;
                Value::String(self.str()?)
            }
            'f' => {
                self.skip_string("false")?;
                Value::Bool(false)
            }
            't' => {
                self.skip_string("true")?;
                Value::Bool(true)
            }
            'n' => {
                self.skip_string("null")?;
                Value::Null
            }
            c if c == '-' || c.is_ascii_digit() => self.num()?,
            _ => return self.fail("unexpected input"),
        };
        self.ws();
        Ok(v)
    }
}

/// `String.quote`: `"` delimited, with Lean's escapes (`\x` and two hex digits for the other
/// control characters).
pub fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `Json.parse s`: the value, or Lean's error message (`offset <byte>: <message>`).
pub fn parse(s: &str) -> Result<Value, String> {
    let mut p = P { s, i: 0 };
    let r = (|| {
        p.ws();
        let v = p.any_core()?;
        if !p.is_eof() {
            return p.fail("expected end of input");
        }
        Ok(v)
    })();
    r.map_err(|(at, msg)| format!("offset {at}: {msg}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR53: `Json.parse`'s values, and its errors at the offsets and with the messages
    /// Lean's parser reports (as Lake logs a Reservoir answer that is not JSON): each expected
    /// error is stock Lean v4.36.0's `Json.parse` of the same input.
    #[test]
    fn json_parses_as_leans() {
        assert_eq!(
            parse(" {\"a\": [1, -2.5e3, true, null, \"x\\u00e9\\n\"], \"b\": {}} "),
            Ok(serde_json::json!({"a": [1, -2500.0, true, null, "x\u{e9}\n"], "b": {}}))
        );
        assert_eq!(parse("not json").unwrap_err(), "offset 0: expected: null");
        assert_eq!(parse("").unwrap_err(), "offset 0: unexpected end of input");
        assert_eq!(
            parse("{} x").unwrap_err(),
            "offset 3: expected end of input"
        );
        assert_eq!(
            parse("[1 2]").unwrap_err(),
            "offset 4: unexpected character in array"
        );
        assert_eq!(
            parse("{\"a\": 1, \"a\": 2}").unwrap_err(),
            "offset 12: duplicate object key \"a\""
        );
        assert_eq!(parse("{a: 1}").unwrap_err(), "offset 1: expected \"");
        assert_eq!(parse("<html>").unwrap_err(), "offset 0: unexpected input");
        assert_eq!(parse("01").unwrap_err(), "offset 1: expected end of input");
        assert_eq!(parse("-x").unwrap_err(), "offset 1: expected 1-9");
        assert_eq!(
            parse("\"\\q\"").unwrap_err(),
            "offset 3: illegal \\u escape"
        );
        assert_eq!(parse("\"\\ud800x\""), Ok(Value::String("\u{fffd}x".into())));
        assert_eq!(
            parse("\"\\ud83d\\ude00\""),
            Ok(Value::String("\u{1f600}".into()))
        );
        assert_eq!(
            parse("1e100001").unwrap_err(),
            "offset 8: exponent too large"
        );
        assert_eq!(
            parse("\"a\tb\"").unwrap_err(),
            "offset 3: unexpected character in string"
        );
        assert_eq!(parse("{\"a\" 1}").unwrap_err(), "offset 5: expected :");
        assert_eq!(
            parse("[1,").unwrap_err(),
            "offset 3: unexpected end of input"
        );
        assert_eq!(
            parse("1.").unwrap_err(),
            "offset 2: unexpected end of input"
        );
    }
}
