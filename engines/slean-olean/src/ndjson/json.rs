//! A small pull parser for the JSON objects of the NDJSON export format.
//!
//! It parses one value at a time without building a tree, so a record is read with no
//! allocation, whatever the order of its fields.

#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::collections::BTreeSet;

/// A parse error inside one line.
#[derive(Debug, Clone)]
pub struct JsonError {
    /// What went wrong.
    pub msg: String,
    /// Byte offset in the line.
    pub at: usize,
}

pub type JResult<T> = Result<T, JsonError>;

pub struct P<'a> {
    pub s: &'a [u8],
    pub i: usize,
}

impl<'a> P<'a> {
    pub fn new(s: &'a [u8]) -> Self {
        P { s, i: 0 }
    }

    pub fn err<T>(&self, msg: impl Into<String>) -> JResult<T> {
        Err(JsonError {
            msg: msg.into(),
            at: self.i,
        })
    }

    #[inline(always)]
    fn ws(&mut self) {
        while let Some(&c) = self.s.get(self.i) {
            if c == b' ' || c == b'\t' || c == b'\r' || c == b'\n' {
                self.i += 1;
            } else {
                break;
            }
        }
    }

    #[inline(always)]
    pub fn peek(&mut self) -> u8 {
        self.ws();
        self.s.get(self.i).copied().unwrap_or(0)
    }

    /// The byte after the next one when the next one is `c` (white space skipped), reading
    /// nothing.
    pub fn peek_after(&mut self, c: u8) -> Option<u8> {
        if self.peek() != c {
            return None;
        }
        let mut j = self.i + 1;
        while self
            .s
            .get(j)
            .is_some_and(|&b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
        {
            j += 1;
        }
        self.s.get(j).copied()
    }

    #[inline(always)]
    pub fn eat(&mut self, c: u8) -> JResult<()> {
        if self.peek() == c {
            self.i += 1;
            Ok(())
        } else {
            self.err(format!("expected '{}'", c as char))
        }
    }

    /// Whether only whitespace remains.
    pub fn at_end(&mut self) -> bool {
        self.ws();
        self.i >= self.s.len()
    }

    /// Reads a string. Borrowed when it has no escapes.
    pub fn string(&mut self) -> JResult<Cow<'a, str>> {
        self.eat(b'"')?;
        let start = self.i;
        let s = self.s;
        let mut j = start;
        while j < s.len() {
            match s[j] {
                b'"' => {
                    self.i = j + 1;
                    return match std::str::from_utf8(&s[start..j]) {
                        Ok(v) => Ok(Cow::Borrowed(v)),
                        Err(_) => self.err("invalid UTF-8 in string"),
                    };
                }
                b'\\' => break,
                c if c < 0x20 => {
                    self.i = j;
                    return self.err("control character in string");
                }
                _ => j += 1,
            }
        }
        self.i = j;
        self.string_slow(start)
    }

    fn string_slow(&mut self, start: usize) -> JResult<Cow<'a, str>> {
        let s = self.s;
        let mut out: Vec<u8> = s[start..self.i].to_vec();
        loop {
            let Some(&c) = s.get(self.i) else {
                return self.err("unterminated string");
            };
            self.i += 1;
            match c {
                b'"' => break,
                b'\\' => {
                    let Some(&e) = s.get(self.i) else {
                        return self.err("unterminated escape");
                    };
                    self.i += 1;
                    match e {
                        b'"' => out.push(b'"'),
                        b'\\' => out.push(b'\\'),
                        b'/' => out.push(b'/'),
                        b'b' => out.push(8),
                        b'f' => out.push(12),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'u' => {
                            let mut cp = self.hex4()?;
                            if (0xD800..0xDC00).contains(&cp) {
                                if s.get(self.i) == Some(&b'\\') && s.get(self.i + 1) == Some(&b'u')
                                {
                                    self.i += 2;
                                    let lo = self.hex4()?;
                                    if !(0xDC00..0xE000).contains(&lo) {
                                        return self.err("invalid low surrogate");
                                    }
                                    cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                                } else {
                                    return self.err("lone high surrogate");
                                }
                            } else if (0xDC00..0xE000).contains(&cp) {
                                return self.err("lone low surrogate");
                            }
                            let ch = char::from_u32(cp).ok_or_else(|| JsonError {
                                msg: "invalid code point".into(),
                                at: self.i,
                            })?;
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        }
                        _ => return self.err("invalid escape"),
                    }
                }
                c if c < 0x20 => return self.err("control character in string"),
                c => out.push(c),
            }
        }
        match String::from_utf8(out) {
            Ok(v) => Ok(Cow::Owned(v)),
            Err(_) => self.err("invalid UTF-8 in string"),
        }
    }

    fn hex4(&mut self) -> JResult<u32> {
        let Some(h) = self.s.get(self.i..self.i + 4) else {
            return self.err("short \\u escape");
        };
        let mut v = 0u32;
        for &c in h {
            let d = match c {
                b'0'..=b'9' => c - b'0',
                b'a'..=b'f' => c - b'a' + 10,
                b'A'..=b'F' => c - b'A' + 10,
                _ => return self.err("bad hex digit"),
            };
            v = v * 16 + u32::from(d);
        }
        self.i += 4;
        Ok(v)
    }

    /// Reads a non-negative integer that fits in 64 bits.
    #[inline]
    pub fn u64(&mut self) -> JResult<u64> {
        self.ws();
        let s = self.s;
        let start = self.i;
        let mut v: u64 = 0;
        let mut j = start;
        while let Some(&c) = s.get(j) {
            if c.is_ascii_digit() {
                v = match v
                    .checked_mul(10)
                    .and_then(|v| v.checked_add(u64::from(c - b'0')))
                {
                    Some(v) => v,
                    None => return self.err("integer too large"),
                };
                j += 1;
            } else {
                break;
            }
        }
        if j == start {
            return self.err("expected a non-negative integer");
        }
        if matches!(s.get(j), Some(b'.' | b'e' | b'E')) {
            self.i = j;
            return self.err("expected an integer");
        }
        if j > start + 1 && s[start] == b'0' {
            self.i = start;
            return self.err("leading zero in integer");
        }
        self.i = j;
        Ok(v)
    }

    /// Reads a non-negative integer of any size as its decimal digits.
    pub fn digits(&mut self) -> JResult<&'a str> {
        self.ws();
        let start = self.i;
        while self.s.get(self.i).is_some_and(|c| c.is_ascii_digit()) {
            self.i += 1;
        }
        if self.i == start {
            return self.err("expected a non-negative integer");
        }
        // SAFETY of from_utf8: ASCII digits.
        Ok(std::str::from_utf8(&self.s[start..self.i]).unwrap_or("0"))
    }

    pub fn bool(&mut self) -> JResult<bool> {
        self.ws();
        if self.s[self.i..].starts_with(b"true") {
            self.i += 4;
            Ok(true)
        } else if self.s[self.i..].starts_with(b"false") {
            self.i += 5;
            Ok(false)
        } else {
            self.err("expected a boolean")
        }
    }

    /// Starts reading an object.
    pub fn obj(&mut self) -> JResult<Obj<'a>> {
        self.eat(b'{')?;
        Ok(Obj {
            keys: BTreeSet::new(),
        })
    }

    /// Starts reading an array.
    pub fn arr(&mut self) -> JResult<Arr> {
        self.eat(b'[')?;
        Ok(Arr { first: true })
    }

    /// Skips any value.
    pub fn skip(&mut self) -> JResult<()> {
        match self.peek() {
            b'{' => {
                let mut o = self.obj()?;
                while o.next_key(self)?.is_some() {
                    self.skip()?;
                }
                Ok(())
            }
            b'[' => {
                let mut a = self.arr()?;
                while a.next(self)? {
                    self.skip()?;
                }
                Ok(())
            }
            b'"' => self.string().map(|_| ()),
            b't' | b'f' => self.bool().map(|_| ()),
            b'n' => {
                if self.s[self.i..].starts_with(b"null") {
                    self.i += 4;
                    Ok(())
                } else {
                    self.err("expected a value")
                }
            }
            b'-' | b'0'..=b'9' => self.number(),
            _ => self.err("expected a value"),
        }
    }

    /// Skips a number, of JSON's grammar.
    fn number(&mut self) -> JResult<()> {
        let next = |p: &Self| p.s.get(p.i).copied();
        if next(self) == Some(b'-') {
            self.i += 1;
        }
        if next(self) == Some(b'0') {
            self.i += 1;
        } else {
            self.digits()?;
        }
        if next(self) == Some(b'.') {
            self.i += 1;
            self.digits()?;
        }
        if matches!(next(self), Some(b'e' | b'E')) {
            self.i += 1;
            if matches!(next(self), Some(b'+' | b'-')) {
                self.i += 1;
            }
            self.digits()?;
        }
        Ok(())
    }

    /// Reads an array of non-negative integers into `out`.
    pub fn u64_array(&mut self, out: &mut Vec<u64>) -> JResult<()> {
        let mut a = self.arr()?;
        while a.next(self)? {
            out.push(self.u64()?);
        }
        Ok(())
    }
}

/// An object being read, and the keys read so far: Lean's JSON reader refuses an object that
/// repeats one.
pub struct Obj<'a> {
    keys: BTreeSet<Cow<'a, str>>,
}

impl<'a> Obj<'a> {
    /// The next key, or `None` at the end of the object.
    #[inline]
    pub fn next_key(&mut self, p: &mut P<'a>) -> JResult<Option<Cow<'a, str>>> {
        let c = p.peek();
        if self.keys.is_empty() {
            if c == b'}' {
                p.i += 1;
                return Ok(None);
            }
        } else if c == b',' {
            p.i += 1;
        } else if c == b'}' {
            p.i += 1;
            return Ok(None);
        } else {
            return p.err("expected ',' or '}'");
        }
        let k = p.string()?;
        if !self.keys.insert(k.clone()) {
            return p.err(format!("duplicate object key {k:?}"));
        }
        p.eat(b':')?;
        Ok(Some(k))
    }
}

pub struct Arr {
    first: bool,
}

impl Arr {
    /// Whether another element follows.
    #[inline]
    pub fn next(&mut self, p: &mut P<'_>) -> JResult<bool> {
        let c = p.peek();
        if self.first {
            self.first = false;
            if c == b']' {
                p.i += 1;
                return Ok(false);
            }
            Ok(true)
        } else if c == b',' {
            p.i += 1;
            Ok(true)
        } else if c == b']' {
            p.i += 1;
            Ok(false)
        } else {
            p.err("expected ',' or ']'")
        }
    }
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

    #[test]
    fn rejects_garbage() {
        assert!(P::new(b"012").u64().is_err());
        assert!(P::new(b"1.5").u64().is_err());
        assert!(P::new(b"99999999999999999999").u64().is_err());
        assert!(P::new(br#""abc"#).string().is_err());
        let skipped = |text: &str| {
            let mut p = P::new(text.as_bytes());
            p.skip().is_ok() && p.at_end()
        };
        for good in [
            "0",
            "-0",
            "12",
            "1.50",
            "-1e9",
            "2E-3",
            "0.1e+07",
            r#"{"a":{"b":1},"b":[]}"#,
        ] {
            assert!(skipped(good), "{good}");
        }
        for bad in [
            "-",
            "01",
            "1.",
            ".5",
            "1.2.3",
            "1e",
            "+1",
            "1-2",
            r#"{"a":1,"a":2}"#,
        ] {
            assert!(!skipped(bad), "{bad}");
        }
    }
}
