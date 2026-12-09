//! Port of Lake's `Lake.Toml.Elab.Value` (`src/lake/Lake/Toml/Elab/Value.lean`): decoding TOML
//! literals and elaborating TOML value syntax in `CoreM`. `decodeFloat` (through
//! `Float.ofScientific`), the inline-table elaborator and `elabVal`, whose array and table cases
//! pass it as a closure, stay compiled.
//!
//! The syntax is Lake's TOML grammar (`Lake.Toml.Grammar`): a literal is a node of its kind
//! (`Lake.Toml.basicString`, `decInt`, ...) over one atom; `string`, `boolean` and `simpleKey`
//! are nodes over one alternative; an array is `[`, the elements separated by `,`, and `]`.

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::{BoxedApi, OptionApi, ProdApi};
use lean_types::init::prelude::{Name, NameApi, Syntax, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;
use lean_types::{Boxed, Prod};
use slean_core::rt::core_m::CoreOps;

type CoreResult<T> = Result<T, Exception>;

lean_obj::import! {
    /// `throwErrorAt ref msg` in `CoreM` (the module's specialization).
    fn throw_error_at<T0: lean_obj::Value>(m: &mut CoreM<'_>, r: &Syntax, msg: MessageData) -> core::result::Result<T0, Exception> = "l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg"(r, msg, m..2);
    /// `throwError msg` in `CoreM` (the module's specialization).
    fn throw_error<T0: lean_obj::Value>(m: &mut CoreM<'_>, msg: MessageData) -> core::result::Result<T0, Exception> = "l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg"(msg, m..2);
    /// `decodeFloat` (compiled).
    fn decode_float_compiled(s: LString) -> f64 = "l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat";
}

/// `Lake.Toml.<kind>`.
fn kind(s: &str) -> Name {
    let lake = Name::str(Name::anonymous(), LString::new("Lake"));
    Name::str(Name::str(lake, LString::new("Toml")), LString::new(s))
}

fn msg(s: &str) -> MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

fn is_of_kind(x: &Syntax, k: &str) -> bool {
    lean_calls::init::prelude::is_of_kind(x.clone(), &kind(k))
}

fn arg0(x: &Syntax) -> Syntax {
    lean_calls::init::prelude::get_arg(x, &Nat::from_u64(0))
}

fn raw(x: &TSyntax) -> &Syntax {
    Syntax::cast_ref(x.as_obj())
}

fn lit(m: &mut CoreM<'_>, k: &str, x: &Syntax, name: &str) -> CoreResult<String> {
    match lean_calls::init::meta::defs::is_lit_q(&kind(k), x).get() {
        Some(s) => Ok(s.as_str().to_string()),
        None => throw_error_at(m, x, msg(&format!("ill-formed {name} syntax")))
            .map(|s: LString| s.as_str().to_string()),
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabLit x name`: the literal's spelling.
pub fn elab_lit(m: &mut CoreM<'_>, k: &Name, x: TSyntax, name: &LString) -> CoreResult<LString> {
    let x = raw(&x);
    match lean_calls::init::meta::defs::is_lit_q(k, x).get() {
        Some(s) => Ok(s.clone()),
        None => throw_error_at(m, x, msg(&format!("ill-formed {} syntax", name.as_str()))),
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBoolean x`.
pub fn elab_boolean(m: &mut CoreM<'_>, x: TSyntax) -> CoreResult<bool> {
    let x = raw(&x);
    if is_of_kind(x, "boolean") {
        let b = arg0(x);
        if is_of_kind(&b, "true") {
            return Ok(true);
        }
        if is_of_kind(&b, "false") {
            return Ok(false);
        }
    }
    throw_error_at::<Boxed<bool>>(m, x, msg("invalid boolean")).map(|b| b.get())
}

/// `decodeDecNum`: decimal digits, `_` skipped.
fn dec_num(s: &str) -> Nat {
    let ten = Nat::from_u64(10);
    s.chars().fold(Nat::from_u64(0), |n, c| {
        if c == '_' {
            n
        } else {
            n.mul(&ten).add(&Nat::from_u64(u64::from(
                (c as u32).wrapping_sub('0' as u32),
            )))
        }
    })
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeDecNum s`.
pub fn decode_dec_num(s: &LString) -> Nat {
    dec_num(s.as_str())
}

/// `decodeSign`: a leading `-` (negative) or `+`, dropped.
fn sign(s: &str) -> (bool, &str) {
    match s.chars().next() {
        Some('-') => (true, &s[1..]),
        Some('+') => (false, &s[1..]),
        _ => (false, s),
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeSign s`.
pub fn decode_sign(s: LString) -> Prod<Boxed<bool>, LString> {
    let (neg, rest) = sign(s.as_str());
    Prod::new(Boxed::new(neg), LString::new(rest))
}

fn dec_int(s: &str) -> lean_obj::Int {
    let (neg, s) = sign(s);
    let n = dec_num(s);
    if neg {
        lean_obj::Int::of_nat(&n).neg()
    } else {
        lean_obj::Int::of_nat(&n)
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeDecInt s`.
pub fn decode_dec_int(s: LString) -> lean_obj::Int {
    dec_int(s.as_str())
}

/// `decodeMantissa s`: the digits as a number, and how many follow the `.` (0 without one).
fn mantissa(s: &str) -> (Nat, Nat) {
    let ten = Nat::from_u64(10);
    let mut m = Nat::from_u64(0);
    // `lengthAssumingAscii` is the byte size.
    let mut e = s.len() as u64;
    for c in s.chars() {
        match c {
            '_' => {}
            '.' => e = 0,
            c => {
                m = m.mul(&ten).add(&Nat::from_u64(u64::from(
                    (c as u32).wrapping_sub('0' as u32),
                )));
                e += 1;
            }
        }
    }
    let e = if e >= s.chars().count() as u64 { 0 } else { e };
    (m, Nat::from_u64(e))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeMantissa s`.
pub fn decode_mantissa(s: &LString) -> Prod<Nat, Nat> {
    let (m, e) = mantissa(s.as_str());
    Prod::new(m, e)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeFrExp s`: the mantissa and the decimal
/// exponent (the fraction's digits subtracted).
pub fn decode_fr_exp(s: LString) -> Prod<Nat, lean_obj::Int> {
    let parts: Vec<&str> = s.as_str().split(['E', 'e']).collect();
    let (m, e) = match parts.as_slice() {
        [m, exp] => {
            let exp = dec_int(exp);
            let (m, dot) = mantissa(m);
            (m, lean_obj::Int::of_nat(&dot).neg().add(&exp))
        }
        [m] => {
            let (m, e) = mantissa(m);
            (m, lean_obj::Int::of_nat(&e).neg())
        }
        _ => (Nat::from_u64(0), lean_obj::Int::from_i64(0)),
    };
    Prod::new(m, e)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeHexDigit c`.
pub fn decode_hex_digit(c: char) -> Nat {
    Nat::from_u64(u64::from(hex_digit(c as u32)))
}

fn hex_digit(c: u32) -> u32 {
    if c <= '9' as u32 {
        c.wrapping_sub('0' as u32)
    } else if c <= 'F' as u32 {
        10u32.wrapping_add(c.wrapping_sub('A' as u32))
    } else {
        10u32.wrapping_add(c.wrapping_sub('a' as u32))
    }
}

fn hex_digits(s: &str) -> Nat {
    let sixteen = Nat::from_u64(16);
    s.chars().fold(Nat::from_u64(0), |n, c| {
        n.mul(&sixteen)
            .add(&Nat::from_u64(u64::from(hex_digit(c as u32))))
    })
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeHexDigits s`.
pub fn decode_hex_digits(s: lean_types::init::prelude::SubstringRaw) -> Nat {
    hex_digits(&substring_str(&s))
}

/// A `Substring.Raw`'s text: its string between the start and stop byte positions.
fn substring_str(s: &lean_types::init::prelude::SubstringRaw) -> String {
    let c = s.as_obj().ctor().expect("a Substring.Raw");
    let text = LString::cast_ref(c.field(0)).as_str();
    let pos = |i: usize| Nat::cast_ref(c.field(i)).to_u64().unwrap_or(0) as usize;
    let (start, stop) = (pos(1).min(text.len()), pos(2).min(text.len()));
    text.get(start..stop.max(start)).unwrap_or("").to_string()
}

fn drop_initial(s: &str) -> &str {
    let mut cs = s.chars();
    match cs.next() {
        Some('\r') => {
            cs.next();
            cs.as_str()
        }
        Some('\n') => cs.as_str(),
        _ => s,
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.dropInitialNewline s`.
pub fn drop_initial_newline(s: LString) -> LString {
    let r = drop_initial(s.as_str());
    if r.len() == s.as_str().len() {
        s
    } else {
        LString::new(r)
    }
}

/// `s.drop n |>.dropEnd k |>.copy` (by characters).
fn strip(s: &str, n: usize, k: usize) -> String {
    let chars: Vec<char> = s.chars().collect();
    let end = chars.len().saturating_sub(k).max(n.min(chars.len()));
    chars[n.min(chars.len())..end].iter().collect()
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabDecInt x`.
pub fn elab_dec_int(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<lean_obj::Int> {
    Ok(dec_int(&lit(m, "decInt", raw(x), "decimal integer")?))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabFloat x`.
pub fn elab_float(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<f64> {
    let s = lit(m, "float", raw(x), "float")?;
    Ok(decode_float_compiled(LString::new(&s)))
}

fn radix(m: &mut CoreM<'_>, x: &TSyntax, k: &str, name: &str, base: u64) -> CoreResult<Nat> {
    let s = lit(m, k, raw(x), name)?;
    let b = Nat::from_u64(base);
    Ok(s.chars().skip(2).fold(Nat::from_u64(0), |n, c| {
        if c == '_' {
            n
        } else {
            let d = if base == 16 {
                hex_digit(c as u32)
            } else {
                (c as u32).wrapping_sub('0' as u32)
            };
            n.mul(&b).add(&Nat::from_u64(u64::from(d)))
        }
    }))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBinNum x`.
pub fn elab_bin_num(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<Nat> {
    radix(m, x, "binNum", "binary number", 2)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabOctNum x`.
pub fn elab_oct_num(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<Nat> {
    radix(m, x, "octNum", "octal number", 8)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabHexNum x`.
pub fn elab_hex_num(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<Nat> {
    radix(m, x, "hexNum", "hexadecimal number", 16)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabDateTime x`.
pub fn elab_date_time(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<Obj> {
    let s = lit(m, "dateTime", raw(x), "date-time")?;
    match crate::toml::date_time::date_time_of_string_q(LString::new(&s)).get() {
        Some(dt) => Ok(dt.clone()),
        None => throw_error_at(m, raw(x), msg("invalid date-time")),
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabLiteralString x`: the text between the quotes.
pub fn elab_literal_string(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<LString> {
    let s = lit(m, "literalString", raw(x), "literalString")?;
    Ok(LString::new(&strip(&s, 1, 1)))
}

/// `elabBasicStringCore lit i out`: the escapes of a basic string decoded from byte `i`.
fn basic_string_core(
    m: &mut CoreM<'_>,
    lit: &str,
    mut i: usize,
    mut out: String,
) -> CoreResult<String> {
    while let Some(curr) = lit.get(i..).and_then(|r| r.chars().next()) {
        i += curr.len_utf8();
        if curr != '\\' {
            out.push(curr);
            continue;
        }
        let Some(esc) = lit.get(i..).and_then(|r| r.chars().next()) else {
            return Ok(out);
        };
        let next = i + esc.len_utf8();
        let unicode = |n: usize| -> String { lit[next..].chars().take(n).collect() };
        match esc {
            'b' => out.push('\x08'),
            't' => out.push('\t'),
            'n' => out.push('\n'),
            'f' => out.push('\x0C'),
            'r' => out.push('\r'),
            '"' => out.push('"'),
            '\\' => out.push('\\'),
            'u' | 'U' => {
                let escape = unicode(if esc == 'u' { 4 } else { 8 });
                let val = hex_digits(&escape);
                match val
                    .to_u64()
                    .and_then(|v| u32::try_from(v).ok())
                    .and_then(char::from_u32)
                {
                    Some(ch) => {
                        out.push(ch);
                        i = next + escape.len();
                        continue;
                    }
                    None => {
                        let text = slean_core::rt::message::of_text(&format!(
                            "invalid unicode escape `{escape}`"
                        ));
                        return throw_error::<LString>(m, text).map(|s| s.as_str().to_string());
                    }
                }
            }
            _ => {
                // A line-ending backslash: the whitespace from the backslash's next character on
                // is skipped (`trimLeft` from `i`).
                let rest = &lit[i..];
                let trimmed = rest.trim_start_matches([' ', '\t', '\r', '\n']);
                i += rest.len() - trimmed.len();
                continue;
            }
        }
        i = next;
    }
    Ok(out)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBasicStringCore lit i out`.
pub fn elab_basic_string_core(
    m: &mut CoreM<'_>,
    lit: LString,
    i: lean_types::init::prelude::PosRaw,
    out: LString,
) -> CoreResult<LString> {
    // `String.Pos.Raw` is its byte index.
    let i = Nat::cast_ref(i.as_obj()).to_u64().unwrap_or(u64::MAX) as usize;
    let r = basic_string_core(m, lit.as_str(), i, out.as_str().to_string())?;
    Ok(LString::new(&r))
}

fn basic_string(
    m: &mut CoreM<'_>,
    x: &Syntax,
    k: &str,
    name: &str,
    quotes: usize,
) -> CoreResult<LString> {
    let s = lit(m, k, x, name)?;
    let body = strip(&s, quotes, quotes);
    let body = if quotes == 3 {
        drop_initial(&body).to_string()
    } else {
        body
    };
    m.with_ref(x.clone(), |m| basic_string_core(m, &body, 0, String::new()))
        .map(|s| LString::new(&s))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBasicString x`.
pub fn elab_basic_string(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<LString> {
    basic_string(m, raw(x), "basicString", "basic string", 1)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabMlLiteralString x`.
pub fn elab_ml_literal_string(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<LString> {
    let s = lit(m, "mlLiteralString", raw(x), "multi-line literal string")?;
    Ok(LString::new(drop_initial(&strip(&s, 3, 3))))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabMlBasicString x`.
pub fn elab_ml_basic_string(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<LString> {
    basic_string(m, raw(x), "mlBasicString", "multi-line basic string", 3)
}

fn string_of(m: &mut CoreM<'_>, s: &Syntax) -> Option<CoreResult<LString>> {
    if is_of_kind(s, "literalString") {
        let s = lit(m, "literalString", s, "literalString");
        Some(s.map(|s| LString::new(&strip(&s, 1, 1))))
    } else if is_of_kind(s, "basicString") {
        Some(basic_string(m, s, "basicString", "basic string", 1))
    } else if is_of_kind(s, "mlLiteralString") {
        let s = lit(m, "mlLiteralString", s, "multi-line literal string");
        Some(s.map(|s| LString::new(drop_initial(&strip(&s, 3, 3)))))
    } else if is_of_kind(s, "mlBasicString") {
        Some(basic_string(
            m,
            s,
            "mlBasicString",
            "multi-line basic string",
            3,
        ))
    } else {
        None
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabString x`.
pub fn elab_string(m: &mut CoreM<'_>, x: TSyntax) -> CoreResult<LString> {
    let x = raw(&x);
    if is_of_kind(x, "string") {
        if let Some(r) = string_of(m, &arg0(x)) {
            return r;
        }
    }
    throw_error_at(m, x, msg("ill-formed string syntax"))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabUnquotedKey x`.
pub fn elab_unquoted_key(m: &mut CoreM<'_>, x: TSyntax) -> CoreResult<LString> {
    lit(m, "unquotedKey", raw(&x), "unquoted key").map(|s| LString::new(&s))
}

/// `Lake.Toml.elabSimpleKey x`.
pub fn elab_simple_key(m: &mut CoreM<'_>, x: TSyntax) -> CoreResult<LString> {
    let x = raw(&x);
    if is_of_kind(x, "simpleKey") {
        let k = arg0(x);
        if is_of_kind(&k, "unquotedKey") {
            return lit(m, "unquotedKey", &k, "unquoted key").map(|s| LString::new(&s));
        }
        if is_of_kind(&k, "literalString") {
            let s = lit(m, "literalString", &k, "literalString")?;
            return Ok(LString::new(&strip(&s, 1, 1)));
        }
        if is_of_kind(&k, "basicString") {
            return basic_string(m, &k, "basicString", "basic string", 1);
        }
    }
    throw_error_at(m, x, msg("ill-formed simple key syntax"))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabArray x elabVal`: the elements, elaborated.
pub fn elab_array(m: &mut CoreM<'_>, x: TSyntax, elab_val: Obj) -> CoreResult<LArray<Obj>> {
    let x = raw(&x);
    if !is_of_kind(x, "array") {
        return throw_error_at(m, x, msg("ill-formed array syntax"));
    }
    // `[`, the separated elements, `]`: every other argument of the middle node.
    let elems = lean_calls::init::prelude::get_arg(x, &Nat::from_u64(1));
    let args = lean_calls::init::prelude::get_args(&elems);
    let f = lean_obj::closure::Closure::cast_ref(&elab_val);
    let mut out = Vec::new();
    for (i, e) in args.iter().enumerate() {
        if i % 2 == 0 {
            match f.call(m, vec![e.clone().into_obj()]) {
                Ok(v) => out.push(v),
                Err(e) => return Err(Exception::from_obj(e)),
            }
        }
    }
    Ok(LArray::from_vec(out))
}
