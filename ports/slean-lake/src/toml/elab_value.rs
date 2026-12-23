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
use slean_lean::core::rt::core_m::CoreOps;
use slean_lean::core::rt::monad_env::throw_error_at;

type CoreResult<T> = Result<T, Exception>;

lean_obj::import! {
    /// `decodeFloat` (compiled).
    fn decode_float_compiled(s: LString) -> f64 = "l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat";
}

/// `Lake.Toml.<kind>`.
fn kind(s: &str) -> Name {
    let lake = Name::str(Name::anonymous(), LString::new("Lake"));
    Name::str(Name::str(lake, LString::new("Toml")), LString::new(s))
}

fn msg(s: &str) -> MessageData {
    slean_lean::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

fn is_of_kind(x: &Syntax, k: &str) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(x.clone(), &kind(k))
}

fn arg0(x: &Syntax) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(x, &Nat::from_u64(0))
}

fn raw(x: &TSyntax) -> &Syntax {
    Syntax::cast_ref(x.as_obj())
}

fn lit(m: &mut CoreM<'_>, k: &str, x: &Syntax, name: &str) -> CoreResult<String> {
    match slean_init::core_data::init::meta::defs::syntax_is_lit_q(&kind(k), x).get() {
        Some(s) => Ok(s.as_str().to_string()),
        None => throw_error_at(m, x, msg(&format!("ill-formed {name} syntax")))
            .map(|s: LString| s.as_str().to_string()),
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabLit x name`: the literal's spelling.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabLit", boxed)]
pub fn elab_lit(m: &mut CoreM<'_>, k: &Name, x: TSyntax, name: &LString) -> CoreResult<LString> {
    let x = raw(&x);
    match slean_init::core_data::init::meta::defs::syntax_is_lit_q(k, x).get() {
        Some(s) => Ok(s.clone()),
        None => throw_error_at(m, x, msg(&format!("ill-formed {} syntax", name.as_str()))),
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBoolean x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBoolean", boxed)]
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
    throw_error_at(m, x, msg("invalid boolean"))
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeDecNum", boxed)]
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeSign")]
pub fn decode_sign(s: LString) -> Prod<Boxed<bool>, LString> {
    let (neg, rest) = sign(s.as_str());
    Prod::new(Boxed::new(neg), LString::new(rest))
}

/// `decodeDecInt`, on the literal's spelling (shared with the native reader, spec 031 FR113).
pub(crate) fn dec_int(s: &str) -> lean_obj::Int {
    let (neg, s) = sign(s);
    let n = dec_num(s);
    if neg {
        lean_obj::Int::of_nat(&n).neg()
    } else {
        lean_obj::Int::of_nat(&n)
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeDecInt s`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeDecInt")]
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeMantissa", boxed)]
pub fn decode_mantissa(s: &LString) -> Prod<Nat, Nat> {
    let (m, e) = mantissa(s.as_str());
    Prod::new(m, e)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeFrExp s`: the mantissa and the decimal
/// exponent (the fraction's digits subtracted).
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeFrExp")]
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeHexDigit", boxed)]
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeHexDigits")]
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

/// `dropInitialNewline`.
pub(crate) fn drop_initial(s: &str) -> &str {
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.dropInitialNewline")]
pub fn drop_initial_newline(s: LString) -> LString {
    let r = drop_initial(s.as_str());
    if r.len() == s.as_str().len() {
        s
    } else {
        LString::new(r)
    }
}

/// `s.drop n |>.dropEnd k |>.copy` (by characters).
pub(crate) fn strip(s: &str, n: usize, k: usize) -> String {
    let chars: Vec<char> = s.chars().collect();
    let end = chars.len().saturating_sub(k).max(n.min(chars.len()));
    chars[n.min(chars.len())..end].iter().collect()
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabDecInt x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabDecInt", boxed)]
pub fn elab_dec_int(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<lean_obj::Int> {
    Ok(dec_int(&lit(m, "decInt", raw(x), "decimal integer")?))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabFloat x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabFloat", boxed)]
pub fn elab_float(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<f64> {
    let s = lit(m, "float", raw(x), "float")?;
    Ok(decode_float_compiled(LString::new(&s)))
}

/// The value of a binary, octal or hexadecimal literal (`elabBinNum`'s, `elabOctNum`'s,
/// `elabHexNum`'s fold over the spelling after its `0b`/`0o`/`0x`), shared with the native reader
/// (spec 031 FR113).
pub(crate) fn decode_radix(spelling: &str, base: u64) -> Nat {
    let b = Nat::from_u64(base);
    spelling.chars().skip(2).fold(Nat::from_u64(0), |n, c| {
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
    })
}

fn radix(m: &mut CoreM<'_>, x: &TSyntax, k: &str, name: &str, base: u64) -> CoreResult<Nat> {
    let s = lit(m, k, raw(x), name)?;
    Ok(decode_radix(&s, base))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBinNum x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBinNum", boxed)]
pub fn elab_bin_num(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<Nat> {
    radix(m, x, "binNum", "binary number", 2)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabOctNum x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabOctNum", boxed)]
pub fn elab_oct_num(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<Nat> {
    radix(m, x, "octNum", "octal number", 8)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabHexNum x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabHexNum", boxed)]
pub fn elab_hex_num(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<Nat> {
    radix(m, x, "hexNum", "hexadecimal number", 16)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabDateTime x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabDateTime", boxed)]
pub fn elab_date_time(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<Obj> {
    let s = lit(m, "dateTime", raw(x), "date-time")?;
    match crate::toml::date_time::date_time_of_string_q(LString::new(&s)).get() {
        Some(dt) => Ok(dt.clone()),
        None => throw_error_at(m, raw(x), msg("invalid date-time")),
    }
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabLiteralString x`: the text between the quotes.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabLiteralString", boxed)]
pub fn elab_literal_string(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<LString> {
    let s = lit(m, "literalString", raw(x), "literalString")?;
    Ok(LString::new(&strip(&s, 1, 1)))
}

/// `elabBasicStringCore lit i out`: the escapes of a basic string decoded from byte `i`.
fn basic_string_core(m: &mut CoreM<'_>, lit: &str, i: usize, out: String) -> CoreResult<String> {
    match decode_basic_from(lit, i, out) {
        Ok(s) => Ok(s),
        Err(escape) => {
            let text = slean_lean::core::rt::message::of_text(&format!(
                "invalid unicode escape `{escape}`"
            ));
            slean_lean::core::rt::monad_env::throw_error(m, text)
        }
    }
}

/// `elabBasicStringCore lit 0 ""` (shared with the native reader, spec 031 FR113): the string,
/// or the text of a `\u`/`\U` escape that names no character.
pub(crate) fn decode_basic_string(lit: &str) -> Result<String, String> {
    decode_basic_from(lit, 0, String::new())
}

/// `elabBasicStringCore lit i out`'s decoding: the string, or the text of the escape that names
/// no character.
fn decode_basic_from(lit: &str, mut i: usize, mut out: String) -> Result<String, String> {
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
                    None => return Err(escape),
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBasicStringCore", boxed)]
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabBasicString", boxed)]
pub fn elab_basic_string(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<LString> {
    basic_string(m, raw(x), "basicString", "basic string", 1)
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabMlLiteralString x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabMlLiteralString", boxed)]
pub fn elab_ml_literal_string(m: &mut CoreM<'_>, x: &TSyntax) -> CoreResult<LString> {
    let s = lit(m, "mlLiteralString", raw(x), "multi-line literal string")?;
    Ok(LString::new(drop_initial(&strip(&s, 3, 3))))
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabMlBasicString x`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabMlBasicString", boxed)]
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabString", boxed)]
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabUnquotedKey", boxed)]
pub fn elab_unquoted_key(m: &mut CoreM<'_>, x: TSyntax) -> CoreResult<LString> {
    lit(m, "unquotedKey", raw(&x), "unquoted key").map(|s| LString::new(&s))
}

/// `Lake.Toml.elabSimpleKey x`.
#[lean_obj::lean_export("Lake.Toml.elabSimpleKey", boxed)]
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
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabArray", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn elab_array(m: &mut CoreM<'_>, x: TSyntax, elab_val: Obj) -> CoreResult<LArray<Obj>> {
    let x = raw(&x);
    if !is_of_kind(x, "array") {
        return throw_error_at(m, x, msg("ill-formed array syntax"));
    }
    // `[`, the separated elements, `]`: every other argument of the middle node.
    let elems = slean_init::core_data::init::prelude::syntax_get_arg(x, &Nat::from_u64(1));
    let args = slean_init::core_data::init::prelude::syntax_get_args(&elems);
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

// ----- `decodeFloat`, `elabInlineTable`, `elabVal`

lean_obj::import! {
    fn float_of_scientific(m: Nat, s: u8, e: Nat) -> f64 = "l_Float_ofScientific";
    pap fn name_quick_cmp_pap() -> lean_obj::closure::Closure = "l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed" / 2;
    pap fn elab_val_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_elabVal___boxed" / 4;
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeFloat s`: `±inf`, `±nan`, or the decimal
/// (`Float.ofScientific` of its mantissa and exponent), negated after a `-`.
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.decodeFloat", boxed)]
pub fn decode_float(s: LString) -> f64 {
    use std::hint::black_box;
    let (neg, rest) = sign(s.as_str());
    // `0 : Float`, the divisor of the special values (computed at run time, as compiled).
    let zero = black_box(0.0_f64);
    if rest == "inf" {
        let one = float_of_scientific(Nat::from_u64(10), 1, Nat::from_u64(1));
        return if neg { -one / zero } else { one / zero };
    }
    if rest == "nan" {
        let z = float_of_scientific(Nat::from_u64(0), 1, Nat::from_u64(1));
        return if neg { -(z / zero) } else { z / zero };
    }
    let p = decode_fr_exp(LString::new(rest));
    let (m, e) = (p.fst().clone(), p.snd().clone());
    // `e < 0` and `e.natAbs`.
    let (negative_exp, abs) = match e.to_i64() {
        Some(v) => (v < 0, Nat::from_u64(v.unsigned_abs())),
        None => {
            let (n, mag) = e.parts().expect("a big integer");
            (n, Nat::from_limbs(mag))
        }
    };
    let flt = float_of_scientific(m, negative_exp as u8, abs);
    if neg { -flt } else { flt }
}

/// `m!"cannot redefine key `{k}`"`.
fn redefine_msg(k: &Name) -> MessageData {
    let parts = vec![
        msg("cannot redefine key `"),
        slean_lean::data::vocab::message::message_of_name(k.clone()),
        msg("`"),
    ];
    use lean_types::prelude::*;
    parts
        .into_iter()
        .reduce(lean_types::lean::message::MessageData::compose)
        .unwrap()
}

/// `_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabInlineTable x elabVal`: the table of
/// `{k = v, …}` (dotted keys define their intermediate tables, which cannot be redefined).
#[lean_obj::lean_export("_private.Lake.Toml.Elab.Value.0.Lake.Toml.elabInlineTable", boxed)]
pub fn elab_inline_table(m: &mut CoreM<'_>, x: TSyntax, elab_val: Obj) -> CoreResult<Obj> {
    let x = raw(&x).clone();
    if !is_of_kind(&x, "inlineTable") {
        return throw_error_at(m, &x, msg("ill-formed inline table syntax"));
    }
    let cmp = || name_quick_cmp_pap().into_obj();
    let kvs = slean_init::core_data::init::prelude::syntax_get_args(
        &slean_init::core_data::init::prelude::syntax_get_arg(&x, &Nat::from_u64(1)),
    );
    let f = lean_obj::closure::Closure::cast_ref(&elab_val);
    // `NameDict (Option Value)`: `some` for a static value, `none` for a partial table.
    let mut t = super::dict::empty_red_arg();
    for (i, kv) in kvs.iter().enumerate() {
        if i % 2 != 0 {
            continue;
        }
        if !is_of_kind(kv, "keyval") {
            return throw_error_at(m, kv, msg("ill-formed key-value pair syntax"));
        }
        let (k, v) = (
            arg0(kv),
            slean_init::core_data::init::prelude::syntax_get_arg(kv, &Nat::from_u64(2)),
        );
        if !is_of_kind(&k, "key") {
            return throw_error_at(m, &k, msg("ill-formed key syntax"));
        }
        let ks = slean_init::core_data::init::meta::defs::syntax_get_sep_args(&arg0(&k));
        let ks: Vec<Syntax> = ks.iter().cloned().collect();
        let (tail_key, prefix) = ks.split_last().expect("a key has a simple key");
        let before = t.clone();
        let mut state = t;
        let mut key = Name::anonymous();
        for p in prefix {
            let s = elab_simple_key(m, TSyntax::from_obj(p.clone().into_obj()))?;
            key = Name::str(key, s);
            match super::dict::find_q(cmp(), key.clone().into_obj(), before.clone()).get() {
                Some(v) => {
                    if v.as_obj().ctor().is_some() {
                        return throw_error_at(m, p, redefine_msg(&key));
                    }
                }
                None => {
                    state = super::dict::push(cmp(), key.clone().into_obj(), Obj::boxed(0), state);
                }
            }
        }
        t = state;
        let s = elab_simple_key(m, TSyntax::from_obj(tail_key.clone().into_obj()))?;
        let key = Name::str(key, s);
        if super::dict::contains(cmp(), key.clone().into_obj(), t.clone()) {
            return throw_error_at(m, tail_key, redefine_msg(&key));
        }
        let val = f.call(m, vec![v.into_obj()]).map_err(Exception::from_obj)?;
        t = super::dict::push(
            cmp(),
            key.into_obj(),
            Obj::new_ctor(1, [val], 0).finish(),
            t,
        );
    }
    // `t.filterMap fun _ v => v`: the static values, in order.
    let items = t.ctor().expect("an RBDict").field(0).clone();
    let items = LArray::<Obj>::from_obj(items);
    let mut out = super::dict::empty_red_arg();
    for e in items.iter() {
        let c = e.ctor().expect("a pair");
        if let Some(v) = c.field(1).ctor() {
            out = super::dict::push(cmp(), c.field(0).clone(), v.field(0).clone(), out);
        }
    }
    Ok(out)
}

/// `Lake.Toml.elabVal x`: the TOML value of `x` (its syntax kept as the value's reference).
#[lean_obj::lean_export("Lake.Toml.elabVal", boxed)]
pub fn elab_val(m: &mut CoreM<'_>, x: TSyntax) -> CoreResult<Obj> {
    let r = raw(&x).clone();
    let mk = |tag: u8, v: Obj| Obj::new_ctor(tag, [r.clone().into_obj(), v], 0).finish();
    if is_of_kind(&r, "float") {
        let f = elab_float(m, &x)?;
        return Ok(Obj::new_ctor(2, [r.clone().into_obj()], 8)
            .f64(0, f)
            .finish());
    }
    if is_of_kind(&r, "decInt") {
        return Ok(mk(1, elab_dec_int(m, &x)?.into_obj()));
    }
    if is_of_kind(&r, "binNum") {
        return Ok(mk(
            1,
            lean_obj::Int::of_nat(&elab_bin_num(m, &x)?).into_obj(),
        ));
    }
    if is_of_kind(&r, "octNum") {
        return Ok(mk(
            1,
            lean_obj::Int::of_nat(&elab_oct_num(m, &x)?).into_obj(),
        ));
    }
    if is_of_kind(&r, "hexNum") {
        return Ok(mk(
            1,
            lean_obj::Int::of_nat(&elab_hex_num(m, &x)?).into_obj(),
        ));
    }
    if is_of_kind(&r, "dateTime") {
        return Ok(mk(4, elab_date_time(m, &x)?));
    }
    if is_of_kind(&r, "string") {
        return Ok(mk(0, elab_string(m, x.clone())?.into_obj()));
    }
    if is_of_kind(&r, "boolean") {
        let b = elab_boolean(m, x.clone())?;
        return Ok(Obj::new_ctor(3, [r.clone().into_obj()], 1)
            .u8(0, b as u8)
            .finish());
    }
    if is_of_kind(&r, "array") {
        return Ok(mk(
            5,
            elab_array(m, x.clone(), elab_val_pap().into_obj())?.into_obj(),
        ));
    }
    if is_of_kind(&r, "inlineTable") {
        return Ok(mk(
            6,
            elab_inline_table(m, x.clone(), elab_val_pap().into_obj())?,
        ));
    }
    throw_error_at(m, &r, msg("ill-formed value syntax"))
}
