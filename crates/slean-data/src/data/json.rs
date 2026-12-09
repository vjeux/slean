//! Lean/Data/Json/Basic.lean: JSON numbers (a mantissa and a decimal exponent) and the accessors
//! of `Json` values (objects are `Std.TreeMap.Raw String Json` by `compare`).

use lean_containers::TreeMapExt;
use lean_obj::{Int, LArray, LString, Nat, Value};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::lean::data::json::basic::{Json, JsonApi, JsonNumber, JsonNumberApi, JsonView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi, List, Prod, ProdApi};
use std::cmp::Ordering;

type Obj_ = Raw<LString, Json>;
type Map = TreeMap<LString, Json>;

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}
fn int(n: i64) -> Int {
    Int::from_i64(n)
}
fn pow10(k: &Nat) -> Nat {
    let mut r = nat(1);
    let mut i = nat(0);
    let ten = nat(10);
    while &i < k {
        r = r.mul(&ten);
        i = i.add(&nat(1));
    }
    r
}
/// `String`'s `compare` (by code points, the order of their UTF-8 bytes).
fn cmp(a: &LString, b: &LString) -> Ordering {
    a.as_str().cmp(b.as_str())
}
fn map(kvs: &Obj_) -> &Map {
    Map::cast_ref(kvs.as_obj())
}
fn err<T: Value>(msg: &str) -> Except<LString, T> {
    Except::error(LString::new(msg))
}

/// `JsonNumber.fromNat n`.
pub fn from_nat(n: Nat) -> JsonNumber {
    JsonNumber::mk(n.to_int(), nat(0))
}
/// `JsonNumber.fromInt n`.
pub fn from_int(n: Int) -> JsonNumber {
    JsonNumber::mk(n, nat(0))
}
/// `JsonNumber.shiftl ⟨m, e⟩ s`: `⟨m * 10^(s - e), e - s⟩`.
pub fn shiftl(n: JsonNumber, s: &Nat) -> JsonNumber {
    let (m, e) = (n.mantissa(), n.exponent());
    JsonNumber::mk(m.mul(&pow10(&s.sub(e)).to_int()), e.sub(s))
}
/// `JsonNumber.shiftr ⟨m, e⟩ s`: `⟨m, e + s⟩`.
pub fn shiftr(n: JsonNumber, s: &Nat) -> JsonNumber {
    let m = n.mantissa().clone();
    let e = n.exponent().add(s);
    JsonNumber::mk(m, e)
}
/// `countDigits n`: decimal digits of `n` (1 for 0).
fn count_digits(n: &Nat) -> Nat {
    let (nine, ten) = (nat(9), nat(10));
    let mut n = n.clone();
    let mut digits = nat(1);
    while n > nine {
        n = n.div(&ten);
        digits = digits.add(&nat(1));
    }
    digits
}
fn normalize_parts(n: &JsonNumber) -> (Int, Nat, Int) {
    let (m, e) = (n.mantissa(), n.exponent());
    if *m == int(0) {
        return (int(0), nat(0), int(0));
    }
    let sign = if *m > int(0) { int(1) } else { int(-1) };
    let mut m_abs = m.nat_abs();
    let n_digits = count_digits(&m_abs);
    let (ten, zero) = (nat(10), nat(0));
    let mut i = nat(0);
    while i < n_digits {
        if m_abs.modulo(&ten) == zero {
            m_abs = m_abs.div(&ten);
        } else {
            break;
        }
        i = i.add(&nat(1));
    }
    (sign, m_abs, e.to_int().neg().add(&n_digits.to_int()))
}
/// `JsonNumber.normalize n`: `(sign, mantissa without trailing zeros, exponent)`.
pub fn normalize(n: JsonNumber) -> Prod<Int, Prod<Nat, Int>> {
    let (s, m, e) = normalize_parts(&n);
    Prod::new(s, Prod::new(m, e))
}
/// `JsonNumber.lt a b`.
pub fn lt(a: JsonNumber, b: JsonNumber) -> bool {
    let (as_, am, ae) = normalize_parts(&a);
    let (bs, bm, be) = normalize_parts(&b);
    if as_ != bs {
        return as_ < bs;
    }
    if as_ == int(0) {
        return false;
    }
    let ((am, ae), (bm, be)) = if as_ == int(-1) {
        ((bm, be), (am, ae))
    } else {
        ((am, ae), (bm, be))
    };
    if ae < be {
        return true;
    }
    if ae > be {
        return false;
    }
    let (ad, bd) = (count_digits(&am), count_digits(&bm));
    let (am, bm) = if ad < bd {
        (am.mul(&pow10(&bd.sub(&ad))), bm)
    } else {
        (am, bm.mul(&pow10(&ad.sub(&bd))))
    };
    am < bm
}
/// `JsonNumber.toString n`: an integer as is; otherwise a decimal, with an exponent when it would
/// have more than nine zeros after the point.
pub fn to_string(n: JsonNumber) -> LString {
    let (m, e) = (n.mantissa(), n.exponent());
    if *e == nat(0) {
        return LString::new(&m.to_string());
    }
    let sign = if *m >= int(0) { "" } else { "-" };
    let m = m.nat_abs();
    let exp = int(9).add(&count_digits(&m).to_int()).sub(&e.to_int());
    let exp = if exp < int(0) { exp } else { int(0) };
    let e2 = pow10(&e.sub(&exp.nat_abs()));
    let left = m.div(&e2).to_string();
    let rem = m.modulo(&e2);
    if rem == nat(0) && exp == int(0) {
        return LString::new(&format!("{sign}{left}"));
    }
    let r = e2.add(&rem).to_string();
    let right = r[1..].trim_end_matches('0');
    let exp = if exp == int(0) {
        String::new()
    } else {
        format!("e{exp}")
    };
    LString::new(&format!("{sign}{left}.{right}{exp}"))
}

/// `strLt a b`.
pub fn str_lt(a: &LString, b: &LString) -> bool {
    a.as_str() < b.as_str()
}
/// `Json.isNull j`.
pub fn is_null(j: &Json) -> bool {
    matches!(j.view(), JsonView::Null)
}
/// `Json.getObj? j`.
pub fn get_obj_q(j: Json) -> Except<LString, Obj_> {
    match j.view() {
        JsonView::Obj { kv_pairs } => Except::ok(kv_pairs.clone()),
        _ => err("object expected"),
    }
}
/// `Json.getArr? j`.
pub fn get_arr_q(j: Json) -> Except<LString, LArray<Json>> {
    match j.view() {
        JsonView::Arr { elems } => Except::ok(elems.clone()),
        _ => err("array expected"),
    }
}
/// `Json.getStr? j`.
pub fn get_str_q(j: Json) -> Except<LString, LString> {
    match j.view() {
        JsonView::Str { s } => Except::ok(s.clone()),
        _ => err("String expected"),
    }
}
/// `Json.getNat? j`: a number `⟨n, 0⟩` with `n ≥ 0`.
pub fn get_nat_q(j: Json) -> Except<LString, Nat> {
    match j.view() {
        JsonView::Num { n } if *n.exponent() == nat(0) && *n.mantissa() >= int(0) => {
            Except::ok(n.mantissa().nat_abs())
        }
        _ => err("Natural number expected"),
    }
}
/// `Json.getInt? j`: a number `⟨i, 0⟩`.
pub fn get_int_q(j: Json) -> Except<LString, Int> {
    match j.view() {
        JsonView::Num { n } if *n.exponent() == nat(0) => Except::ok(n.mantissa().clone()),
        _ => err("Integer expected"),
    }
}
/// `Json.getBool? j`.
pub fn get_bool_q(j: &Json) -> Except<LString, Boxed<bool>> {
    match j.view() {
        JsonView::Bool { b } => Except::ok(Boxed::new(b)),
        _ => err("Bool expected"),
    }
}
/// `Json.getNum? j`.
pub fn get_num_q(j: Json) -> Except<LString, JsonNumber> {
    match j.view() {
        JsonView::Num { n } => Except::ok(n.clone()),
        _ => err("number expected"),
    }
}
/// `Json.getObjVal? j k`.
pub fn get_obj_val_q(j: Json, k: &LString) -> Except<LString, Json> {
    match j.view() {
        JsonView::Obj { kv_pairs } => match map(kv_pairs).get(cmp, k) {
            Some(v) => Except::ok(v.clone()),
            None => err(&format!("property not found: {}", k.as_str())),
        },
        _ => err("object expected"),
    }
}
/// `Json.getArrVal? j i`.
pub fn get_arr_val_q(j: Json, i: Nat) -> Except<LString, Json> {
    match j.view() {
        JsonView::Arr { elems } => match i.to_u64().and_then(|i| elems.get(i as usize)) {
            Some(v) => Except::ok(v.clone()),
            None => err(&format!("index out of bounds: {i}")),
        },
        _ => err("array expected"),
    }
}
/// `Json.getObjValD j k`: the value, else `null`.
pub fn get_obj_val_d(j: Json, k: &LString) -> Json {
    match j.view() {
        JsonView::Obj { kv_pairs } => map(kv_pairs)
            .get(cmp, k)
            .cloned()
            .unwrap_or_else(Json::null),
        _ => Json::null(),
    }
}
/// `Json.setObjVal! j k v`; not an object panics as the original does.
pub fn set_obj_val_bang(j: Json, k: LString, v: Json) -> Json {
    match j.view() {
        JsonView::Obj { kv_pairs } => {
            let m = map(kv_pairs).clone().insert(cmp, k, v);
            Json::obj_(Obj_::from_obj(m.into_obj()))
        }
        _ => crate::exports::lean_data_json_basic::originals::set_obj_val_bang(j, k, v),
    }
}
/// `Json.mergeObj o₁ o₂`: `o₂`'s fields inserted into `o₁`, else `o₂`.
pub fn merge_obj(a: Json, b: Json) -> Json {
    match (a.view(), b.view()) {
        (JsonView::Obj { kv_pairs: k1 }, JsonView::Obj { kv_pairs: k2 }) => {
            let m = map(k2).foldl(map(k1).clone(), |m, k, v| {
                m.insert(cmp, k.clone(), v.clone())
            });
            Json::obj_(Obj_::from_obj(m.into_obj()))
        }
        _ => b,
    }
}
/// `Json.mkObj o`: the fields inserted in order.
pub fn mk_obj(o: &List<Prod<LString, Json>>) -> Json {
    let m = o.iter().fold(Map::empty(), |m, p| {
        m.insert(cmp, p.fst().clone(), p.snd().clone())
    });
    Json::obj_(Obj_::from_obj(m.into_obj()))
}

// Lean/Data/Json/Printer.lean.

/// `escape s acc` into `out`: when a byte needs it (a control byte, `"`, `\`, any non-ASCII byte),
/// `escapeAux` on each character (non-ASCII characters are kept as they are).
fn escape_into(out: &mut String, s: &str) {
    let need = s
        .bytes()
        .any(|b| b < 0x20 || b == b'"' || b == b'\\' || b >= 0x80);
    if !need {
        out.push_str(s);
        return;
    }
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) >= 0x20 => out.push(c),
            c => {
                let n = c as u32;
                out.push_str("\\u");
                for d in [n / 4096, (n % 4096) / 256, (n % 256) / 16, n % 16] {
                    out.push(std::char::from_digit(d, 16).unwrap());
                }
            }
        }
    }
}
/// `Json.escape s acc`.
pub fn escape(s: LString, acc: LString) -> LString {
    let mut out = acc.as_str().to_string();
    escape_into(&mut out, s.as_str());
    LString::new(&out)
}
/// `Json.renderString s acc`: `acc`, then `s` quoted and escaped.
pub fn render_string(s: LString, acc: LString) -> LString {
    let mut out = acc.as_str().to_string();
    out.push('"');
    escape_into(&mut out, s.as_str());
    out.push('"');
    LString::new(&out)
}
/// `Json.compress j`: compact JSON, objects' fields in key order (an explicit stack, as Lean's
/// work queue, so deep values do not recurse).
pub fn compress(j: Json) -> LString {
    enum Item {
        Json(Json),
        Str(&'static str),
        Key(LString),
    }
    let mut out = String::new();
    let mut stack = vec![Item::Json(j)];
    while let Some(item) = stack.pop() {
        match item {
            Item::Str(s) => out.push_str(s),
            Item::Key(k) => {
                out.push('"');
                escape_into(&mut out, k.as_str());
                out.push_str("\":");
            }
            Item::Json(j) => match j.view() {
                JsonView::Null => out.push_str("null"),
                JsonView::Bool { b } => out.push_str(if b { "true" } else { "false" }),
                JsonView::Num { n } => out.push_str(to_string(n.clone()).as_str()),
                JsonView::Str { s } => {
                    out.push('"');
                    escape_into(&mut out, s.as_str());
                    out.push('"');
                }
                JsonView::Arr { elems } => {
                    out.push('[');
                    stack.push(Item::Str("]"));
                    let elems: Vec<Json> = elems.iter().cloned().collect();
                    let n = elems.len();
                    for (i, e) in elems.into_iter().enumerate().rev() {
                        if i + 1 < n {
                            stack.push(Item::Str(","));
                        }
                        stack.push(Item::Json(e));
                    }
                }
                JsonView::Obj { kv_pairs } => {
                    out.push('{');
                    stack.push(Item::Str("}"));
                    let kvs: Vec<(LString, Json)> =
                        map(kv_pairs).foldl(Vec::new(), |mut v, k, x| {
                            v.push((k.clone(), x.clone()));
                            v
                        });
                    let n = kvs.len();
                    for (i, (k, v)) in kvs.into_iter().enumerate().rev() {
                        if i + 1 < n {
                            stack.push(Item::Str(","));
                        }
                        stack.push(Item::Json(v));
                        stack.push(Item::Key(k));
                    }
                }
            },
        }
    }
    LString::new(&out)
}

// `Json.render` and `Json.pretty` (Lean/Data/Json/Printer.lean).

use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi};

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}
fn app(a: Format, b: Format) -> Format {
    Format::append(a, b)
}
/// `Format.joinSep fs sep`: `((f₀ ++ sep) ++ f₁) ++ …`.
fn join_sep(fs: Vec<Format>, sep: &Format) -> Format {
    let mut it = fs.into_iter();
    match it.next() {
        None => Format::nil(),
        Some(first) => it.fold(first, |acc, f| app(app(acc, sep.clone()), f)),
    }
}
/// `Format.bracket l f r`: `group (nest l.length (l ++ f ++ r))`.
fn bracket(l: &str, f: Format, r: &str) -> Format {
    let inner = app(app(text(l), f), text(r));
    Format::group(
        Format::nest(Int::from_i64(l.chars().count() as i64), inner),
        FlattenBehavior::AllOrNone,
    )
}
fn comma_line() -> Format {
    app(text(","), Format::line())
}
fn quoted(s: &LString) -> String {
    let mut out = String::from("\"");
    escape_into(&mut out, s.as_str());
    out.push('"');
    out
}
fn render_u(j: &Json) -> Format {
    match j.view() {
        JsonView::Null => text("null"),
        JsonView::Bool { b: true } => text("true"),
        JsonView::Bool { b: false } => text("false"),
        JsonView::Num { n } => Format::text(to_string(n.clone())),
        JsonView::Str { s } => text(&quoted(s)),
        JsonView::Arr { elems } => {
            let fs: Vec<Format> = elems.iter().map(render_u).collect();
            bracket("[", join_sep(fs, &comma_line()), "]")
        }
        JsonView::Obj { kv_pairs } => {
            // `kvs.foldl (fun acc k j => renderKV k j :: acc) []`: the keys in reverse order.
            let mut fs = map(kv_pairs).foldl(Vec::new(), |mut acc, k, v| {
                let kv = app(app(text(&(quoted(k) + ":")), Format::line()), render_u(v));
                acc.push(Format::group(kv, FlattenBehavior::AllOrNone));
                acc
            });
            fs.reverse();
            bracket("{", join_sep(fs, &comma_line()), "}")
        }
        _ => unreachable!("Json has six constructors"),
    }
}
/// `Json.render j`.
pub fn render(j: Json) -> Format {
    render_u(&j)
}
/// `Json.pretty j lineWidth`.
pub fn pretty(j: Json, line_width: &Nat) -> LString {
    lean_calls::init::data::format::basic::pretty(
        render_u(&j),
        line_width,
        Nat::small(0),
        Nat::small(0),
    )
}
