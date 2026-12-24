//! Lean/Data/Json/Parser.lean: `Json.parse`, and the steps it is made of. What they take, and what they say where it
//! is wrong, is [`slean_base::json`]'s; here it becomes Lean's objects.

use super::json::{from_int, shiftl, shiftr};
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonNumber, JsonNumberApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;
use slean_base::json::{Arr, END, JResult, JsonError, MAX_DEPTH, Number, P, Value as Read};
use slean_rt::containers::TreeMapExt;

type Map = TreeMap<LString, Json>;

/// `numWithDecimals`: the number up to its exponent.
fn decimals(n: Number<'_>) -> JsonNumber {
    let signed = |v: Nat| {
        let i = v.to_int();
        if n.negative { i.neg() } else { i }
    };
    let whole = decimal(n.whole);
    match n.fraction.len() {
        0 => from_int(signed(whole)),
        d => {
            let mantissa = whole.mul(&pow10(d)).add(&decimal(n.fraction));
            JsonNumber::mk(signed(mantissa), Nat::small(d))
        }
    }
}

/// `exponent`: `n` times ten to the power of it.
fn times(n: JsonNumber, exponent: Option<(bool, &str)>) -> JsonNumber {
    match exponent {
        None => n,
        Some((true, e)) => shiftr(n, &decimal(e)),
        Some((false, e)) => shiftl(n, &decimal(e)),
    }
}

/// `num`.
pub fn number(n: Number<'_>) -> JsonNumber {
    times(decimals(n), n.exponent)
}

/// The next value of `p`. What it is inside of stands on the heap, so that a value nests as deep as stock Lean reads it,
/// on any thread's stack (spec 003 FR18).
pub fn value(p: &mut P<'_>) -> JResult<Json> {
    enum Open<'a> {
        Array(Arr, Vec<Json>),
        /// The entries so far, and the key whose value comes next.
        Object(slean_base::json::Obj<'a>, Map, LString),
    }
    let mut open: Vec<Open<'_>> = Vec::new();
    loop {
        let mut v = match p.value()? {
            Read::Null => Json::null(),
            Read::Bool(b) => Json::bool(b),
            Read::Number(n) => Json::num(number(n)),
            Read::Text(t) => Json::str(LString::new(&t)),
            Read::Array(mut a) => {
                if a.next(p)? {
                    open.push(Open::Array(a, Vec::with_capacity(4)));
                    continue;
                }
                Json::arr(LArray::from_vec(Vec::new()))
            }
            Read::Object(mut o) => {
                if let Some(k) = o.next_key(p)? {
                    open.push(Open::Object(o, Map::empty(), LString::new(&k)));
                    continue;
                }
                object(Map::empty())
            }
        };
        // `v` is whole: it goes into what is around it, which goes on or is whole, too.
        loop {
            match open.pop() {
                None => return Ok(v),
                Some(Open::Array(mut a, mut read)) => {
                    read.push(v);
                    if a.next(p)? {
                        open.push(Open::Array(a, read));
                        break;
                    }
                    v = Json::arr(LArray::from_vec(read));
                }
                Some(Open::Object(mut o, read, k)) => {
                    let read = read.insert(cmp, k, v);
                    if let Some(k) = o.next_key(p)? {
                        open.push(Open::Object(o, read, LString::new(&k)));
                        break;
                    }
                    v = object(read);
                }
            }
        }
    }
}

fn object(entries: Map) -> Json {
    Json::obj_(Raw::from_obj(entries.into_obj()))
}

fn cmp(a: &LString, b: &LString) -> std::cmp::Ordering {
    a.as_bytes().cmp(b.as_bytes())
}
/// The value of a run of decimal digits, 0 without one.
fn decimal(ds: &str) -> Nat {
    Nat::from_decimal(ds.as_bytes()).unwrap_or_else(|| Nat::small(0))
}
fn pow10(d: usize) -> Nat {
    Nat::small(10).pow(&Nat::small(d))
}

/// `Json.parse s`: one JSON value with white space around it.
#[lean_obj::lean_export("Lean.Json.parse")]
pub fn parse(s: LString) -> Except<LString, Json> {
    let mut p = P::of_text(s.as_str(), 0);
    match value(&mut p).and_then(|j| p.end().map(|()| j)) {
        Ok(j) => Except::ok(j),
        Err(e) => Except::error(LString::new(&e.to_string())),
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

pub(crate) type It = Sigma<LString, StringPos>;
pub(crate) type PR<T> = ParseResult<T, It>;

/// Where `it` is in its text. The position is valid by its type; one past the string's characters reads as the
/// end of the input.
pub(crate) fn text_of(it: &It) -> (LString, usize) {
    let s = it.fst().clone();
    let len = s.as_str().len();
    let pos = it.snd().offset().byte_idx().to_u64();
    let pos = pos.map_or(len, |p| p as usize);
    let there = pos <= len && s.as_str().is_char_boundary(pos);
    (s, if there { pos } else { len })
}

/// What `p` gives from `it`'s position on, and where it stood then, as Parsec's.
pub(crate) fn run_at<T: Value>(it: It, p: impl FnOnce(&mut P<'_>) -> JResult<T>) -> PR<T> {
    let (s, pos) = text_of(&it);
    let mut st = P::of_text(s.as_str(), pos);
    let r = p(&mut st);
    let end = Nat::from_u64(st.i as u64);
    let it = It::mk(s.clone(), StringPos::mk(PosRaw::mk(end)));
    match r {
        Ok(v) => PR::success(it, v),
        Err(JsonError { msg, .. }) if msg == END => PR::error(it, PError::eof()),
        Err(JsonError { msg, .. }) => PR::error(it, PError::other(LString::new(&msg))),
    }
}

/// `anyCore`: a value that begins here, and the white space after it.
fn any_value(p: &mut P<'_>) -> JResult<Json> {
    if let Some(b' ' | b'\t' | b'\r' | b'\n') = p.s.get(p.i) {
        return p.err("unexpected input");
    }
    let v = value(p)?;
    p.ws();
    Ok(v)
}

/// Some digits' number, with what stands before them.
fn on_from(before: &Nat, digits: &str) -> Nat {
    before.mul(&pow10(digits.len())).add(&decimal(digits))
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
    run_at(it, move |p| p.text().map(|s| acc.append(&s)))
}
/// `Json.Parser.str`.
#[lean_obj::lean_export("Lean.Json.Parser.str")]
pub fn str_(it: It) -> PR<LString> {
    run_at(it, |p| p.text().map(|s| LString::new(&s)))
}
/// `Json.Parser.natCore acc`.
#[lean_obj::lean_export("Lean.Json.Parser.natCore")]
pub fn nat_core(acc: Nat, it: It) -> PR<Nat> {
    run_at(it, move |p| Ok(on_from(&acc, p.more_digits())))
}
/// `Json.Parser.natCoreNumDigits acc digits`.
#[lean_obj::lean_export("Lean.Json.Parser.natCoreNumDigits")]
pub fn nat_core_num_digits(acc: Nat, digits: Nat, it: It) -> PR<Prod<Nat, Nat>> {
    run_at(it, move |p| {
        let more = p.more_digits();
        let all = digits.add(&Nat::from_u64(more.len() as u64));
        Ok(Prod::new(on_from(&acc, more), all))
    })
}
/// `Json.Parser.lookahead p desc` (the decidability instance `inst` deciding `p`).
#[lean_obj::lean_export("Lean.Json.Parser.lookahead", erased = [0], boxed, red_arg(x1 borrowed, x2, x3), red_arg_boxed)]
pub fn lookahead(desc: &LString, inst: Obj, it: It) -> PR<PUnit> {
    let (s, pos) = text_of(&it);
    run_at(it, move |p| {
        let Some(c) = s.as_str()[pos..].chars().next() else {
            return p.err(END);
        };
        let f = lean_obj::closure::Closure::from_obj(inst);
        let yes = f.into_apply1(Boxed::<u32>::new(c as u32).into_obj());
        if yes.unbox() == Some(1) {
            Ok(PUnit::unit())
        } else {
            p.err(format!("expected {}", desc.as_str()))
        }
    })
}
/// `Json.Parser.natNonZero`.
#[lean_obj::lean_export("Lean.Json.Parser.natNonZero")]
pub fn nat_non_zero(it: It) -> PR<Nat> {
    run_at(it, |p| match p.next()? {
        b'0' => p.err("expected 1-9"),
        _ => p.nat().map(decimal),
    })
}
/// `Json.Parser.natNumDigits`.
#[lean_obj::lean_export("Lean.Json.Parser.natNumDigits")]
pub fn nat_num_digits(it: It) -> PR<Prod<Nat, Nat>> {
    run_at(it, |p| {
        let digits = p.some_digits("expected digit")?;
        let many = Nat::from_u64(digits.len() as u64);
        Ok(Prod::new(decimal(digits), many))
    })
}
/// `Json.Parser.natMaybeZero`.
#[lean_obj::lean_export("Lean.Json.Parser.natMaybeZero")]
pub fn nat_maybe_zero(it: It) -> PR<Nat> {
    run_at(it, |p| p.some_digits("expected 0-9").map(decimal))
}
/// `Json.Parser.numSign`.
#[lean_obj::lean_export("Lean.Json.Parser.numSign")]
pub fn num_sign(it: It) -> PR<lean_obj::Int> {
    run_at(it, |p| {
        let negative = p.sign()?;
        Ok(lean_obj::Int::from_i64(if negative { -1 } else { 1 }))
    })
}
/// `Json.Parser.nat`.
#[lean_obj::lean_export("Lean.Json.Parser.nat")]
pub fn nat(it: It) -> PR<Nat> {
    run_at(it, |p| p.nat().map(decimal))
}
/// `Json.Parser.numWithDecimals`.
#[lean_obj::lean_export("Lean.Json.Parser.numWithDecimals")]
pub fn num_with_decimals(it: It) -> PR<JsonNumber> {
    run_at(it, |p| p.decimal().map(decimals))
}
/// `Json.Parser.exponent value`.
#[lean_obj::lean_export("Lean.Json.Parser.exponent")]
pub fn exponent(value: JsonNumber, it: It) -> PR<JsonNumber> {
    run_at(it, move |p| p.exponent().map(|e| times(value, e)))
}
/// `Json.Parser.num`.
#[lean_obj::lean_export("Lean.Json.Parser.num")]
pub fn num(it: It) -> PR<JsonNumber> {
    run_at(it, |p| p.num().map(number))
}
/// `depth`, the levels of nesting that may still come, as the reader counts them (a number past `usize` allows any).
fn depth_of(depth: &Nat) -> usize {
    let depth = depth.to_u64().and_then(|d| usize::try_from(d).ok());
    depth.unwrap_or(usize::MAX)
}
/// `Json.Parser.arrayCore depth acc`.
#[lean_obj::lean_export("Lean.Json.Parser.arrayCore", boxed)]
pub fn array_core(depth: &Nat, acc: LArray<Json>, it: It) -> PR<LArray<Json>> {
    let depth = depth_of(depth);
    run_at(it, move |p| {
        p.depth = depth;
        let (mut acc, mut a) = (acc, p.in_array());
        loop {
            acc = acc.push(any_value(p)?);
            if !a.next(p)? {
                p.ws();
                return Ok(acc);
            }
        }
    })
}
/// `Json.Parser.objectCore depth kvs`.
#[lean_obj::lean_export("Lean.Json.Parser.objectCore", boxed)]
pub fn object_core(depth: &Nat, kvs: Raw<LString, Json>, it: It) -> PR<Raw<LString, Json>> {
    let depth = depth_of(depth);
    run_at(it, move |p| {
        p.depth = depth;
        let mut read = Map::from_obj(kvs.into_obj());
        let before = read.foldl(Vec::new(), |mut ks, k, _| {
            ks.push(k.as_str().to_owned());
            ks
        });
        let (mut o, mut k) = p.in_object(before)?;
        loop {
            p.ws();
            let v = any_value(p)?;
            read = read.insert(cmp, LString::new(&k), v);
            match o.next_key(p)? {
                Some(next) => k = next,
                None => {
                    p.ws();
                    return Ok(Raw::from_obj(read.into_obj()));
                }
            }
        }
    })
}
/// `Json.Parser.anyCore depth`.
#[lean_obj::lean_export("Lean.Json.Parser.anyCore", boxed)]
pub fn any_core(depth: &Nat, it: It) -> PR<Json> {
    let depth = depth_of(depth);
    run_at(it, move |p| {
        p.depth = depth;
        any_value(p)
    })
}
/// `Json.Parser.maxDepth`.
#[lean_obj::lean_export("Lean.Json.Parser.maxDepth", module = "Lean.Data.Json.Parser")]
pub fn max_depth() -> Nat {
    Nat::small(MAX_DEPTH)
}
/// `Json.Parser.any`: whitespace, a value, then the end of the input.
#[lean_obj::lean_export("Lean.Json.Parser.any")]
pub fn any(it: It) -> PR<Json> {
    run_at(it, |p| {
        let j = value(p)?;
        p.end().map(|()| j)
    })
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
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
