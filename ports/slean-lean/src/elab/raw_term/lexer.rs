//! Port of Lean v4.38.0-rc2's `src/Lean/Elab/RawTerm/Lexer.lean`
//! (Copyright Lean FRO, LLC, Apache 2.0): UTF-8 byte-level lexer for raw terms.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi as _};
use slean_init::core_data::init::meta::defs::{is_letter_like, is_sub_script_alnum};

#[derive(Clone, Debug)]
pub struct LexError {
    pub pos: usize,
    pub msg: String,
    pub hint: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Lexed<T> {
    pub val: T,
    pub stop: usize,
}

#[inline]
pub fn byte_at(inp: &[u8], i: usize) -> u8 {
    inp.get(i).copied().unwrap_or(0)
}

#[inline]
pub fn decode_at(inp: &[u8], i: usize) -> (char, usize) {
    let b0 = byte_at(inp, i);
    if b0 < 0x80 {
        (b0 as char, 1)
    } else if b0 < 0xE0 {
        let c = (((b0 & 0x1F) as u32) << 6) | ((byte_at(inp, i + 1) & 0x3F) as u32);
        (char::from_u32(c).unwrap_or('\0'), 2)
    } else if b0 < 0xF0 {
        let c = (((b0 & 0x0F) as u32) << 12)
            | (((byte_at(inp, i + 1) & 0x3F) as u32) << 6)
            | ((byte_at(inp, i + 2) & 0x3F) as u32);
        (char::from_u32(c).unwrap_or('\0'), 3)
    } else {
        let c = (((b0 & 0x07) as u32) << 18)
            | (((byte_at(inp, i + 1) & 0x3F) as u32) << 12)
            | (((byte_at(inp, i + 2) & 0x3F) as u32) << 6)
            | ((byte_at(inp, i + 3) & 0x3F) as u32);
        (char::from_u32(c).unwrap_or('\0'), 4)
    }
}

#[inline]
pub fn is_digit_b(b: u8) -> bool {
    b.is_ascii_digit()
}

#[inline]
pub fn is_id_first(c: char) -> bool {
    c.is_alphabetic() || c == '_' || is_letter_like(c)
}

#[inline]
pub fn is_id_rest(c: char) -> bool {
    c.is_alphanumeric()
        || matches!(c, '_' | '\'' | '!' | '?')
        || is_letter_like(c)
        || is_sub_script_alnum(c)
}

/// Skip whitespace and comments (`-- …` and non-nesting `/- … -/`).
pub fn skip_ws(inp: &[u8], mut i: usize) -> usize {
    loop {
        let b = byte_at(inp, i);
        if matches!(b, b' ' | b'\n' | b'\t' | b'\r') {
            i += 1;
        } else if b == b'-' && byte_at(inp, i + 1) == b'-' {
            i += 2;
            while i < inp.len() && byte_at(inp, i) != b'\n' {
                i += 1;
            }
            if i < inp.len() {
                i += 1;
            }
        } else if b == b'/' && byte_at(inp, i + 1) == b'-' {
            i += 2;
            while i < inp.len() {
                if byte_at(inp, i) == b'-' && byte_at(inp, i + 1) == b'/' {
                    i += 2;
                    break;
                }
                i += 1;
            }
        } else {
            return i;
        }
    }
}

pub fn scan_component(inp: &[u8], i: usize, allow_num: bool) -> usize {
    let b = byte_at(inp, i);
    if b == 0xC2 && byte_at(inp, i + 1) == 0xAB {
        // `«`
        let mut j = i + 2;
        while j < inp.len() {
            if byte_at(inp, j) == 0xC2 && byte_at(inp, j + 1) == 0xBB {
                return j + 2;
            }
            j += 1;
        }
        j
    } else if is_digit_b(b) {
        if allow_num {
            let mut j = i;
            while is_digit_b(byte_at(inp, j)) {
                j += 1;
            }
            j
        } else {
            i
        }
    } else {
        let (c, n) = decode_at(inp, i);
        if b == 0 || !is_id_first(c) {
            i
        } else {
            let mut j = i + n;
            loop {
                let b = byte_at(inp, j);
                if b < 0x80 {
                    if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'' | b'!' | b'?') {
                        j += 1;
                    } else {
                        return j;
                    }
                } else {
                    let (c, n) = decode_at(inp, j);
                    if is_id_rest(c) {
                        j += n;
                    } else {
                        return j;
                    }
                }
            }
        }
    }
}

pub fn scan_name(inp: &[u8], i: usize) -> usize {
    let mut e = scan_component(inp, i, false);
    if e == i {
        return i;
    }
    while byte_at(inp, e) == b'.' {
        let e2 = scan_component(inp, e + 1, true);
        if e2 == e + 1 {
            break;
        }
        e = e2;
    }
    e
}

pub fn substr(inp: &[u8], s: usize, e: usize) -> &str {
    std::str::from_utf8(&inp[s..e]).unwrap_or("")
}

pub fn mk_name_of(inp: &[u8], s: usize, e: usize) -> Name {
    let mut acc = Name::anonymous();
    let mut i = s;
    loop {
        let ce = scan_component(inp, i, true);
        acc = if byte_at(inp, i) == 0xC2 {
            Name::str(acc, LString::new(substr(inp, i + 2, ce.saturating_sub(2))))
        } else if is_digit_b(byte_at(inp, i)) {
            let n = substr(inp, i, ce).parse::<u64>().unwrap_or(0);
            Name::num(acc, Nat::from_u64(n))
        } else {
            Name::str(acc, LString::new(substr(inp, i, ce)))
        };
        if ce < e {
            i = ce + 1;
        } else {
            return acc;
        }
    }
}

#[inline]
pub fn is_tok_at(inp: &[u8], p: usize, tok: &str) -> bool {
    inp.get(p..)
        .is_some_and(|rest| rest.starts_with(tok.as_bytes()))
}

#[inline]
pub fn is_kw_at(inp: &[u8], p: usize, kw: &str) -> bool {
    if !is_tok_at(inp, p, kw) {
        return false;
    }
    let q = p + kw.len();
    let b = byte_at(inp, q);
    b != b'.' && (b == 0 || !is_id_rest(decode_at(inp, q).0))
}

#[inline]
pub fn is_underscore_at(inp: &[u8], p: usize) -> bool {
    byte_at(inp, p) == b'_' && !is_id_rest(decode_at(inp, p + 1).0)
}

pub fn scan_nat(inp: &[u8], p: usize) -> Option<Lexed<Nat>> {
    let mut e = p;
    while is_digit_b(byte_at(inp, e)) {
        e += 1;
    }
    if e == p {
        return None;
    }
    let mut n = Nat::small(0);
    let ten = Nat::small(10);
    for &b in &inp[p..e] {
        n = n.mul(&ten).add(&Nat::small((b - b'0') as usize));
    }
    Some(Lexed { val: n, stop: e })
}

pub fn scan_name_at_q(inp: &[u8], p: usize) -> Option<Lexed<Name>> {
    let e = scan_name(inp, p);
    if e == p {
        None
    } else {
        Some(Lexed {
            val: mk_name_of(inp, p, e),
            stop: e,
        })
    }
}

pub fn meta_name_at_q(inp: &[u8], p: usize) -> Option<Name> {
    if byte_at(inp, p) == b'$' {
        scan_name_at_q(inp, p + 1).map(|l| l.val)
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug)]
pub enum BinderBracket {
    Paren,
    Brace,
    Bracket,
    Strict,
}

impl BinderBracket {
    pub fn tokens(self) -> (&'static str, &'static str) {
        match self {
            Self::Paren => ("(", ")"),
            Self::Brace => ("{", "}"),
            Self::Bracket => ("[", "]"),
            Self::Strict => ("⦃", "⦄"),
        }
    }
}

pub fn binder_bracket_at_q(inp: &[u8], p: usize) -> Option<BinderBracket> {
    match byte_at(inp, p) {
        b'(' => Some(BinderBracket::Paren),
        b'{' => Some(BinderBracket::Brace),
        b'[' => Some(BinderBracket::Bracket),
        _ if is_tok_at(inp, p, "⦃") => Some(BinderBracket::Strict),
        _ => None,
    }
}

fn hex_digit(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some((b - b'0') as u32),
        b'a'..=b'f' => Some((b - b'a' + 10) as u32),
        b'A'..=b'F' => Some((b - b'A' + 10) as u32),
        _ => None,
    }
}

fn decode_escape(inp: &[u8], i: usize, allow_u: bool) -> Result<Lexed<u32>, LexError> {
    let err = |msg: String| LexError {
        pos: i - 1,
        msg,
        hint: None,
    };
    match byte_at(inp, i) {
        b'n' => Ok(Lexed {
            val: 10,
            stop: i + 1,
        }),
        b't' => Ok(Lexed {
            val: 9,
            stop: i + 1,
        }),
        b'r' => Ok(Lexed {
            val: 13,
            stop: i + 1,
        }),
        c @ (b'\\' | b'"' | b'\'') => Ok(Lexed {
            val: c as u32,
            stop: i + 1,
        }),
        b'x' => {
            if let (Some(h), Some(l)) = (
                hex_digit(byte_at(inp, i + 1)),
                hex_digit(byte_at(inp, i + 2)),
            ) {
                Ok(Lexed {
                    val: h * 16 + l,
                    stop: i + 3,
                })
            } else {
                Err(err(
                    "invalid escape sequence: `\\x` must be followed by two hexadecimal digits"
                        .to_string(),
                ))
            }
        }
        b'u' if allow_u => {
            let ds: Vec<u32> = (1..=4)
                .filter_map(|k| hex_digit(byte_at(inp, i + k)))
                .collect();
            if ds.len() != 4 {
                return Err(err(
                    "invalid escape sequence: `\\u` must be followed by four hexadecimal digits"
                        .to_string(),
                ));
            }
            let v = ds.into_iter().fold(0u32, |a, d| a * 16 + d);
            if char::from_u32(v).is_none() {
                return Err(err(format!(
                    "invalid escape sequence: `{}` is not a Unicode scalar value",
                    substr(inp, i - 1, (i + 5).min(inp.len()))
                )));
            }
            Ok(Lexed {
                val: v,
                stop: i + 5,
            })
        }
        b'u' => Err(err(
            "invalid escape sequence: byte array literals have no `\\u` escapes, use `\\x`"
                .to_string(),
        )),
        _ => Err(err(format!(
            "invalid escape sequence, expected one of `\\n`, `\\t`, `\\r`, `\\\\`, `\\\"`, `\\'`, `\\xHH`{}",
            if allow_u { ", `\\uHHHH`" } else { "" }
        ))),
    }
}

pub fn scan_str_lit(inp: &[u8], start: usize) -> Result<Lexed<String>, LexError> {
    let mut i = start + 1;
    let mut s = String::new();
    loop {
        if i >= inp.len() {
            return Err(LexError {
                pos: start,
                msg: "unterminated string literal".to_string(),
                hint: Some(
                    "the raw term ends at the first `⟧`, also inside string literals; write `⟧` as `\\u27e7` there"
                        .to_string(),
                ),
            });
        }
        let b = byte_at(inp, i);
        if b == b'"' {
            return Ok(Lexed {
                val: s,
                stop: i + 1,
            });
        }
        if b == b'\\' {
            let c = decode_escape(inp, i + 1, true)?;
            s.push(char::from_u32(c.val).unwrap_or('\0'));
            i = c.stop;
        } else {
            let (c, n) = decode_at(inp, i);
            s.push(c);
            i += n;
        }
    }
}

pub fn scan_byte_array_lit(inp: &[u8], start: usize) -> Result<Lexed<Vec<u8>>, LexError> {
    let mut i = start + 2;
    let mut bs = Vec::new();
    loop {
        if i >= inp.len() {
            return Err(LexError {
                pos: start,
                msg: "unterminated byte array literal".to_string(),
                hint: None,
            });
        }
        let b = byte_at(inp, i);
        if b == b'"' {
            return Ok(Lexed {
                val: bs,
                stop: i + 1,
            });
        }
        if b == b'\\' {
            let c = decode_escape(inp, i + 1, false)?;
            bs.push(c.val as u8);
            i = c.stop;
        } else if b < 128 {
            bs.push(b);
            i += 1;
        } else {
            return Err(LexError {
                pos: i,
                msg: "non-ASCII character in byte array literal, use `\\x` escapes".to_string(),
                hint: None,
            });
        }
    }
}
