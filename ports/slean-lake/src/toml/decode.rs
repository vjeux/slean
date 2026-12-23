//! Port of Lake's `Lake.Toml.Decode` (`src/lake/Lake/Toml/Decode.lean`): decoding TOML values of
//! a fixed type, logging and throwing decode errors, and looking up and decoding table keys. The
//! decoders generic in their result type (`decodeArray`, `decodeKeyval`, the `Table.decode*`
//! family, `tryDecode*`, `optDecode*`) and the instances are the original's. Lake code is not under
//! a heartbeat budget.
//!
//! `EDecodeM α` is `EStateM Unit (Array DecodeError) α`, and `DecodeM α` the same with an empty
//! error type. A `DecodeError` holds its syntax and message. A `Value` holds its syntax first:
//! `string` 0 [ref, s], `integer` 1 [ref, i], `float` 2 [ref] + its `Float`, `boolean` 3
//! [ref] + its byte, `dateTime` 4, `array` 5 and `table'` 6 [ref, x]. A `Table` (`NameDict
//! Value`) holds its items (key and value pairs) and their indices (`Std.TreeMap Name Nat`).

#![forbid(unsafe_code)]

use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
use lean_types::Boxed;
use lean_types::Option as LOption;
use lean_types::containers::BoxedApi;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::{PUnit as Unit, PUnitApi};

use lean_types::init::prelude::{Name, NameView, Result as EResult, ResultApi, Syntax};

type Errors = LArray<Obj>;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// A `DecodeError`.
fn decode_error(r: Obj, msg: &str) -> Obj {
    Obj::new_ctor(0, [r, LString::new(msg).into_obj()], 0).finish()
}

/// `throwDecodeErrorAt ref msg`.
fn throw_at<T: Value>(r: Obj, msg: &str, es: Errors) -> EResult<Unit, Errors, T> {
    EResult::error(Unit::unit(), es.push(decode_error(r, msg)))
}

/// The value's syntax (`Value.ref`).
fn value_ref(v: &Obj) -> Obj {
    field(v, 0).clone()
}

/// `Lake.Toml.logDecodeErrorAt ref msg`.
#[lean_obj::lean_export("Lake.Toml.logDecodeErrorAt")]
pub fn log_decode_error_at(r: Syntax, msg: LString, es: Errors) -> EResult<Obj, Errors, Unit> {
    let e = Obj::new_ctor(0, [r.into_obj(), msg.into_obj()], 0).finish();
    EResult::ok(Unit::unit(), es.push(e))
}

/// The field of a value of constructor `tag`, or the error `msg` at its syntax.
fn of_tag<T: Value>(v: Obj, tag: u8, msg: &str, es: Errors) -> EResult<Unit, Errors, T> {
    let c = v.ctor().expect("a TOML value");
    if c.tag() == tag {
        EResult::ok(T::cast_ref(c.field(1)).clone(), es)
    } else {
        throw_at(c.field(0).clone(), msg, es)
    }
}

/// `Lake.Toml.Value.decodeString`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeString")]
pub fn decode_string(v: Obj, es: Errors) -> EResult<Unit, Errors, LString> {
    of_tag(v, 0, "expected string", es)
}

/// `Lake.Toml.Value.decodeName`: a string, read as a name (`String.toName`), not anonymous.
#[lean_obj::lean_export("Lake.Toml.Value.decodeName")]
pub fn decode_name(v: Obj, es: Errors) -> EResult<Unit, Errors, Name> {
    let r = value_ref(&v);
    let c = v.ctor().expect("a TOML value");
    if c.tag() != 0 {
        return throw_at(r, "expected string", es);
    }
    let n = slean_init::core_data::init::meta::defs::string_to_name(
        LString::cast_ref(c.field(1)).clone(),
    );
    if matches!(n.view(), NameView::Anonymous) {
        throw_at(r, "expected name", es)
    } else {
        EResult::ok(n, es)
    }
}

/// `Lake.Toml.Value.decodeInt`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeInt")]
pub fn decode_int(v: Obj, es: Errors) -> EResult<Unit, Errors, Int> {
    of_tag(v, 1, "expected integer", es)
}

/// `Lake.Toml.Value.decodeNat`: a nonnegative integer.
#[lean_obj::lean_export("Lake.Toml.Value.decodeNat")]
pub fn decode_nat(v: Obj, es: Errors) -> EResult<Unit, Errors, Nat> {
    let c = v.ctor().expect("a TOML value");
    if c.tag() == 1 {
        let i = Int::cast_ref(c.field(1));
        if i.cmp(&Int::from_i64(0)) != std::cmp::Ordering::Less {
            return EResult::ok(i.to_nat(), es);
        }
    }
    throw_at(c.field(0).clone(), "expected nonnegative integer", es)
}

/// `Lake.Toml.Value.decodeFloat`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeFloat")]
pub fn decode_float(v: Obj, es: Errors) -> EResult<Unit, Errors, Boxed<f64>> {
    let c = v.ctor().expect("a TOML value");
    if c.tag() == 2 {
        EResult::ok(Boxed::new(c.f64(0)), es)
    } else {
        throw_at(c.field(0).clone(), "expected float", es)
    }
}

/// `Lake.Toml.Value.decodeBool`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeBool")]
pub fn decode_bool(v: Obj, es: Errors) -> EResult<Unit, Errors, Boxed<bool>> {
    let c = v.ctor().expect("a TOML value");
    if c.tag() == 3 {
        EResult::ok(Boxed::new(c.u8(0) != 0), es)
    } else {
        throw_at(c.field(0).clone(), "expected boolean", es)
    }
}

/// `Lake.Toml.Value.decodeDateTime`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeDateTime")]
pub fn decode_date_time(v: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    of_tag(v, 4, "expected date-time", es)
}

/// `Lake.Toml.Value.decodeValueArray`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeValueArray")]
pub fn decode_value_array(v: Obj, es: Errors) -> EResult<Unit, Errors, LArray<Obj>> {
    of_tag(v, 5, "expected array", es)
}

/// `Lake.Toml.Value.decodeTable`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeTable")]
pub fn decode_table(v: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    of_tag(v, 6, "expected table", es)
}

/// `RBDict.find? k t` on a TOML table.
pub(crate) fn table_find<'a>(t: &'a Obj, k: &Name) -> Option<&'a Obj> {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    let items = LArray::<Obj>::cast_ref(field(t, 0));
    let indices = TreeMap::<Name, Nat>::cast_ref(field(t, 1));
    let i = indices
        .get(slean_rt::containers::name::quick_cmp, k)?
        .to_u64()? as usize;
    items.get(i).map(|kv| field(kv, 1))
}

/// `Lake.Toml.Table.decodeValue t k ref`: the key's value, or the error that it is missing.
#[lean_obj::lean_export("Lake.Toml.Table.decodeValue")]
pub fn decode_value(t: Obj, k: Name, r: Syntax, es: Errors) -> EResult<Unit, Errors, Obj> {
    match table_find(&t, &k) {
        Some(v) => EResult::ok(v.clone(), es),
        None => {
            let key = crate::toml::value::pp_key(k);
            throw_at(
                r.into_obj(),
                &format!("missing required key: {}", key.as_str()),
                es,
            )
        }
    }
}

/// `Lake.Toml.Table.decodeNameMap dec t`: the table's values, each decoded by the instance (its
/// `decode` function), into a name map. Since v4.37's `mergeErrors`, a value that fails to decode
/// no longer stops the rest: every value is decoded, its errors collected, and the result fails
/// if any did.
#[lean_obj::lean_export("Lake.Toml.Table.decodeNameMap", erased = [0], red_arg(x1, x2, x3))]
pub fn decode_name_map(dec: Obj, t: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    let dec = lean_obj::closure::Closure::cast_ref(&dec);
    let mut map = TreeMap::<Name, Obj>::empty();
    let mut es = es;
    let mut failed = false;
    for kv in LArray::<Obj>::cast_ref(field(&t, 0)).iter() {
        let k = Name::cast_ref(field(kv, 0)).clone();
        let r = dec.apply2(field(kv, 1).clone(), es.into_obj());
        let c = r.ctor().expect("an EStateM result");
        es = LArray::<Obj>::cast_ref(c.field(1)).clone();
        if c.tag() != 0 {
            failed = true;
        } else if !failed {
            map = map.insert(slean_rt::containers::name::quick_cmp, k, c.field(0).clone());
        }
    }
    if failed {
        return EResult::error(Unit::unit(), es);
    }
    EResult::ok(map.into_obj(), es)
}

// ----- The decoders generic in their result: an `EDecodeM`/`DecodeM` action is a closure of the
// errors; a `DecodeToml α` instance is its `decode` function; an `Inhabited α` instance is its
// default value. Results are `ok` 0 [a, es] or `error` 1 [e, es].

fn run(x: &Obj, es: Errors) -> (u8, Obj, Errors) {
    let r = lean_obj::closure::Closure::cast_ref(x).apply1(es.into_obj());
    let c = r.ctor().expect("an EStateM result");
    (
        c.tag(),
        c.field(0).clone(),
        Errors::cast_ref(c.field(1)).clone(),
    )
}

fn decode_with(dec: &Obj, v: Obj, es: Errors) -> (u8, Obj, Errors) {
    let r = lean_obj::closure::Closure::cast_ref(dec).apply2(v, es.into_obj());
    let c = r.ctor().expect("an EStateM result");
    (
        c.tag(),
        c.field(0).clone(),
        Errors::cast_ref(c.field(1)).clone(),
    )
}

fn ok<E: Value, T: Value>(a: T, es: Errors) -> EResult<E, Errors, T> {
    EResult::ok(a, es)
}

fn fail<T: Value>(es: Errors) -> EResult<Unit, Errors, T> {
    EResult::error(Unit::unit(), es)
}

/// `Lake.Toml.ensureDecode x`: `x`'s value if it logged no errors, else an error.
#[lean_obj::lean_export("Lake.Toml.ensureDecode", erased = [0])]
pub fn ensure_decode(x: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    let (_, a, es) = run(&x, es);
    if es.is_empty() { ok(a, es) } else { fail(es) }
}

/// `Lake.Toml.tryDecodeD default x`.
#[lean_obj::lean_export("Lake.Toml.tryDecodeD", erased = [0])]
pub fn try_decode_d(default: Obj, x: Obj, es: Errors) -> EResult<Obj, Errors, Obj> {
    let (tag, a, es) = run(&x, es);
    ok(if tag == 0 { a } else { default }, es)
}

/// `Lake.Toml.tryDecode? x`.
#[lean_obj::lean_export("Lake.Toml.tryDecode?", erased = [0])]
pub fn try_decode_q(x: Obj, es: Errors) -> EResult<Obj, Errors, LOption<Obj>> {
    let (tag, a, es) = run(&x, es);
    ok(
        if tag == 0 {
            LOption::some(a)
        } else {
            LOption::none()
        },
        es,
    )
}

/// `Lake.Toml.tryDecode x` (the instance's default on an error).
#[lean_obj::lean_export("Lake.Toml.tryDecode", erased = [0])]
pub fn try_decode(
    inst: lean_types::init::prelude::Inhabited<Obj>,
    x: Obj,
    es: Errors,
) -> EResult<Obj, Errors, Obj> {
    try_decode_d(inst.into_obj(), x, es)
}

/// `Lake.Toml.optDecodeD default a? f`.
#[lean_obj::lean_export("Lake.Toml.optDecodeD", erased = [0, 1])]
pub fn opt_decode_d(
    default: Obj,
    a_q: LOption<Obj>,
    f: Obj,
    es: Errors,
) -> EResult<Obj, Errors, Obj> {
    match a_q.get() {
        Some(a) => {
            let x = lean_obj::closure::Closure::from_obj(f).into_apply1(a.clone());
            try_decode_d(default, x, es)
        }
        None => ok(default, es),
    }
}

/// `Lake.Toml.optDecode a? f` (the instance's default).
#[lean_obj::lean_export("Lake.Toml.optDecode", erased = [0, 1])]
pub fn opt_decode(
    inst: lean_types::init::prelude::Inhabited<Obj>,
    a_q: LOption<Obj>,
    f: Obj,
    es: Errors,
) -> EResult<Obj, Errors, Obj> {
    opt_decode_d(inst.into_obj(), a_q, f, es)
}

/// `Lake.Toml.optDecode? a? f`: `none`, or `f a` as `some` (`none` on its error).
#[lean_obj::lean_export("Lake.Toml.optDecode?", erased = [0, 1])]
pub fn opt_decode_q(a_q: LOption<Obj>, f: Obj, es: Errors) -> EResult<Obj, Errors, LOption<Obj>> {
    match a_q.get() {
        Some(a) => {
            let x = lean_obj::closure::Closure::from_obj(f).into_apply1(a.clone());
            try_decode_q(x, es)
        }
        None => ok(LOption::none(), es),
    }
}

/// `Lake.Toml.mergeErrors x₁ x₂ f`: both values under `f`; v4.37 also runs `x₂` after an error of
/// `x₁` (collecting its errors too), failing either way.
#[lean_obj::lean_export("Lake.Toml.mergeErrors", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn merge_errors(x1: Obj, x2: Obj, f: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    let (t1, a, es) = run(&x1, es);
    let (t2, b, es) = run(&x2, es);
    if t1 != 0 || t2 != 0 {
        return fail(es);
    }
    ok(
        lean_obj::closure::Closure::from_obj(f).into_apply2(a, b),
        es,
    )
}

/// `Lake.Toml.throwDecodeErrorAt ref msg`.
#[lean_obj::lean_export("Lake.Toml.throwDecodeErrorAt", erased = [0])]
pub fn throw_decode_error_at(r: Syntax, msg: LString, es: Errors) -> EResult<Unit, Errors, Obj> {
    let e = Obj::new_ctor(0, [r.into_obj(), msg.into_obj()], 0).finish();
    fail(es.push(e))
}

/// `Lake.Toml.decodeArray vs` (v4.37: `ensureDecode <| vs.foldlM fun vs v => tryDecodeD vs do
/// return vs.push (← dec.decode v)`): every value decoded, those that decode pushed and the others'
/// errors collected; the result fails if the errors are not empty (earlier ones included, as
/// `ensureDecode` checks).
#[lean_obj::lean_export("Lake.Toml.decodeArray", erased = [0], red_arg(x1, x2, x3))]
pub fn decode_array(dec: Obj, vs: LArray<Obj>, es: Errors) -> EResult<Unit, Errors, LArray<Obj>> {
    let mut out = Vec::with_capacity(vs.len());
    let mut es = es;
    for v in vs.iter() {
        let (tag, a, es2) = decode_with(&dec, v.clone(), es);
        es = es2;
        if tag == 0 {
            out.push(a);
        }
    }
    if es.is_empty() {
        ok(LArray::from_vec(out), es)
    } else {
        fail(es)
    }
}

/// `Lake.decodeToml v` (`DecodeToml.decode`).
#[lean_obj::lean_export("Lake.decodeToml", erased = [0])]
pub fn decode_toml(dec: Obj, v: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    let (tag, a, es) = decode_with(&dec, v, es);
    if tag == 0 { ok(a, es) } else { fail(es) }
}

/// `Lake.Toml.Value.decodeArray v`: an array value, its elements decoded.
#[lean_obj::lean_export("Lake.Toml.Value.decodeArray", erased = [0])]
pub fn value_decode_array(dec: Obj, v: Obj, es: Errors) -> EResult<Unit, Errors, LArray<Obj>> {
    let c = v.ctor().expect("a TOML value");
    if c.tag() != 5 {
        return throw_at(c.field(0).clone(), "expected array", es);
    }
    decode_array(dec, LArray::<Obj>::cast_ref(c.field(1)).clone(), es)
}

/// `Lake.Toml.Value.decodeArrayOrSingleton v`: an array's elements decoded, or the one value.
#[lean_obj::lean_export("Lake.Toml.Value.decodeArrayOrSingleton", erased = [0])]
pub fn decode_array_or_singleton(
    dec: Obj,
    v: Obj,
    es: Errors,
) -> EResult<Unit, Errors, LArray<Obj>> {
    let c = v.ctor().expect("a TOML value");
    if c.tag() == 5 {
        return decode_array(dec, LArray::<Obj>::cast_ref(c.field(1)).clone(), es);
    }
    let (tag, a, es) = decode_with(&dec, v.clone(), es);
    if tag == 0 {
        ok(LArray::from_vec(vec![a]), es)
    } else {
        fail(es)
    }
}

/// `Lake.Toml.decodeKeyval k v`: the value decoded, the errors it adds prefixed with
/// `key <k>: `.
#[lean_obj::lean_export("Lake.Toml.decodeKeyval", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn decode_keyval(dec: Obj, k: Name, v: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    let ini = es.len();
    let (tag, a, es) = decode_with(&dec, v, es);
    let key = crate::toml::value::pp_key(k);
    let fixed: Vec<Obj> = es
        .iter()
        .enumerate()
        .map(|(i, e)| {
            if i >= ini {
                let c = e.ctor().expect("a DecodeError");
                let msg = format!(
                    "key {}: {}",
                    key.as_str(),
                    LString::cast_ref(c.field(1)).as_str()
                );
                Obj::new_ctor(0, [c.field(0).clone(), LString::new(&msg).into_obj()], 0).finish()
            } else {
                e.clone()
            }
        })
        .collect();
    let es = LArray::from_vec(fixed);
    if tag == 0 { ok(a, es) } else { fail(es) }
}

/// `Lake.Toml.Table.decode t k ref`: the key's value (or the missing-key error) decoded.
#[lean_obj::lean_export("Lake.Toml.Table.decode", erased = [0])]
pub fn table_decode(
    dec: Obj,
    t: Obj,
    k: Name,
    r: Syntax,
    es: Errors,
) -> EResult<Unit, Errors, Obj> {
    match table_find(&t, &k) {
        Some(v) => decode_keyval(dec, k, v.clone(), es),
        None => {
            let key = crate::toml::value::pp_key(k);
            throw_at(
                r.into_obj(),
                &format!("missing required key: {}", key.as_str()),
                es,
            )
        }
    }
}

/// `Lake.Toml.Table.decode? t k`.
#[lean_obj::lean_export("Lake.Toml.Table.decode?", erased = [0])]
pub fn table_decode_q(
    dec: Obj,
    t: Obj,
    k: Name,
    es: Errors,
) -> EResult<Unit, Errors, LOption<Obj>> {
    match table_find(&t, &k) {
        Some(v) => {
            let (tag, a, es) = {
                let r = decode_keyval(dec, k, v.clone(), es);
                let c = r.as_obj().ctor().expect("an EStateM result");
                (
                    c.tag(),
                    c.field(0).clone(),
                    Errors::cast_ref(c.field(1)).clone(),
                )
            };
            if tag == 0 {
                ok(LOption::some(a), es)
            } else {
                fail(es)
            }
        }
        None => ok(LOption::none(), es),
    }
}

/// `Lake.Toml.Table.decodeD t k default`.
#[lean_obj::lean_export("Lake.Toml.Table.decodeD", erased = [0])]
pub fn table_decode_d(
    dec: Obj,
    t: Obj,
    k: Name,
    default: Obj,
    es: Errors,
) -> EResult<Unit, Errors, Obj> {
    match table_find(&t, &k) {
        Some(v) => decode_keyval(dec, k, v.clone(), es),
        None => ok(default, es),
    }
}

/// `Lake.Toml.Table.tryDecode t k ref` (the instance's default on an error).
#[lean_obj::lean_export("Lake.Toml.Table.tryDecode", erased = [0])]
pub fn table_try_decode(
    inst: lean_types::init::prelude::Inhabited<Obj>,
    dec: Obj,
    t: Obj,
    k: Name,
    r: Syntax,
    es: Errors,
) -> EResult<Obj, Errors, Obj> {
    let res = table_decode(dec, t, k, r, es);
    let c = res.as_obj().ctor().expect("an EStateM result");
    let es = Errors::cast_ref(c.field(1)).clone();
    ok(
        if c.tag() == 0 {
            c.field(0).clone()
        } else {
            inst.into_obj()
        },
        es,
    )
}

/// `Lake.Toml.Table.tryDecode? t k`: `optDecode? (t.find? k) dec.decode`.
#[lean_obj::lean_export("Lake.Toml.Table.tryDecode?", erased = [0])]
pub fn table_try_decode_q(
    dec: Obj,
    t: Obj,
    k: Name,
    es: Errors,
) -> EResult<Obj, Errors, LOption<Obj>> {
    match table_find(&t, &k) {
        Some(v) => {
            let (tag, a, es) = decode_with(&dec, v.clone(), es);
            ok(
                if tag == 0 {
                    LOption::some(a)
                } else {
                    LOption::none()
                },
                es,
            )
        }
        None => ok(LOption::none(), es),
    }
}

/// `Lake.Toml.Table.tryDecodeD k default t`: `optDecodeD default (t.find? k) dec.decode`.
#[lean_obj::lean_export("Lake.Toml.Table.tryDecodeD", erased = [0])]
pub fn table_try_decode_d(
    dec: Obj,
    k: Name,
    default: Obj,
    t: Obj,
    es: Errors,
) -> EResult<Obj, Errors, Obj> {
    match table_find(&t, &k) {
        Some(v) => {
            let (tag, a, es) = decode_with(&dec, v.clone(), es);
            ok(if tag == 0 { a } else { default }, es)
        }
        None => ok(default, es),
    }
}

// ----- The `_redArg` forms the compiled code calls: the declarations above without their
// erased arguments, on untyped objects.

/// `Lake.Toml.ensureDecode._redArg`.
#[lean_obj::lean_export("Lake.Toml.ensureDecode._redArg")]
pub fn ensure_decode_red_arg(x: Obj, es: Obj) -> Obj {
    ensure_decode(x, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.tryDecodeD._redArg`.
#[lean_obj::lean_export("Lake.Toml.tryDecodeD._redArg")]
pub fn try_decode_d_red_arg(default: Obj, x: Obj, es: Obj) -> Obj {
    try_decode_d(default, x, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.tryDecode?._redArg`.
#[lean_obj::lean_export("Lake.Toml.tryDecode?._redArg")]
pub fn try_decode_q_red_arg(x: Obj, es: Obj) -> Obj {
    try_decode_q(x, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.tryDecode._redArg`.
#[lean_obj::lean_export("Lake.Toml.tryDecode._redArg")]
pub fn try_decode_red_arg(inst: Obj, x: Obj, es: Obj) -> Obj {
    try_decode(
        lean_types::init::prelude::Inhabited::from_obj(inst),
        x,
        Errors::from_obj(es),
    )
    .into_obj()
}

/// `Lake.Toml.optDecodeD._redArg`.
#[lean_obj::lean_export("Lake.Toml.optDecodeD._redArg")]
pub fn opt_decode_d_red_arg(default: Obj, a_q: Obj, f: Obj, es: Obj) -> Obj {
    opt_decode_d(default, LOption::from_obj(a_q), f, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.optDecode._redArg`.
#[lean_obj::lean_export("Lake.Toml.optDecode._redArg")]
pub fn opt_decode_red_arg(inst: Obj, a_q: Obj, f: Obj, es: Obj) -> Obj {
    opt_decode(
        lean_types::init::prelude::Inhabited::from_obj(inst),
        LOption::from_obj(a_q),
        f,
        Errors::from_obj(es),
    )
    .into_obj()
}

/// `Lake.Toml.optDecode?._redArg`.
#[lean_obj::lean_export("Lake.Toml.optDecode?._redArg")]
pub fn opt_decode_q_red_arg(a_q: Obj, f: Obj, es: Obj) -> Obj {
    opt_decode_q(LOption::from_obj(a_q), f, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.throwDecodeErrorAt._redArg`.
#[lean_obj::lean_export("Lake.Toml.throwDecodeErrorAt._redArg")]
pub fn throw_decode_error_at_red_arg(r: Obj, msg: Obj, es: Obj) -> Obj {
    throw_decode_error_at(
        Syntax::from_obj(r),
        LString::from_obj(msg),
        Errors::from_obj(es),
    )
    .into_obj()
}

/// `Lake.decodeToml._redArg`.
#[lean_obj::lean_export("Lake.decodeToml._redArg")]
pub fn decode_toml_red_arg(dec: Obj, v: Obj, es: Obj) -> Obj {
    decode_toml(dec, v, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.Value.decodeArray._redArg`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeArray._redArg")]
pub fn value_decode_array_red_arg(dec: Obj, v: Obj, es: Obj) -> Obj {
    value_decode_array(dec, v, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.Value.decodeArrayOrSingleton._redArg`.
#[lean_obj::lean_export("Lake.Toml.Value.decodeArrayOrSingleton._redArg")]
pub fn decode_array_or_singleton_red_arg(dec: Obj, v: Obj, es: Obj) -> Obj {
    decode_array_or_singleton(dec, v, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.Table.decode._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.decode._redArg")]
pub fn table_decode_red_arg(dec: Obj, t: Obj, k: Obj, r: Obj, es: Obj) -> Obj {
    table_decode(
        dec,
        t,
        Name::from_obj(k),
        Syntax::from_obj(r),
        Errors::from_obj(es),
    )
    .into_obj()
}

/// `Lake.Toml.Table.decode?._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.decode?._redArg")]
pub fn table_decode_q_red_arg(dec: Obj, t: Obj, k: Obj, es: Obj) -> Obj {
    table_decode_q(dec, t, Name::from_obj(k), Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.Table.decodeD._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.decodeD._redArg")]
pub fn table_decode_d_red_arg(dec: Obj, t: Obj, k: Obj, default: Obj, es: Obj) -> Obj {
    table_decode_d(dec, t, Name::from_obj(k), default, Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.Table.tryDecode._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.tryDecode._redArg")]
pub fn table_try_decode_red_arg(inst: Obj, dec: Obj, t: Obj, k: Obj, r: Obj, es: Obj) -> Obj {
    table_try_decode(
        lean_types::init::prelude::Inhabited::from_obj(inst),
        dec,
        t,
        Name::from_obj(k),
        Syntax::from_obj(r),
        Errors::from_obj(es),
    )
    .into_obj()
}

/// `Lake.Toml.Table.tryDecode?._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.tryDecode?._redArg")]
pub fn table_try_decode_q_red_arg(dec: Obj, t: Obj, k: Obj, es: Obj) -> Obj {
    table_try_decode_q(dec, t, Name::from_obj(k), Errors::from_obj(es)).into_obj()
}

/// `Lake.Toml.Table.tryDecodeD._redArg`.
#[lean_obj::lean_export("Lake.Toml.Table.tryDecodeD._redArg")]
pub fn table_try_decode_d_red_arg(dec: Obj, k: Obj, default: Obj, t: Obj, es: Obj) -> Obj {
    table_try_decode_d(dec, Name::from_obj(k), default, t, Errors::from_obj(es)).into_obj()
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn decode_bool_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeBool" / 2;
    pap fn decode_date_time_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeDateTime" / 2;
    pap fn decode_file_path_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_instDecodeTomlFilePath___lam__0" / 2;
    pap fn decode_float_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeFloat" / 2;
    pap fn decode_int_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeInt" / 2;
    pap fn decode_name_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeName" / 2;
    pap fn decode_nat_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeNat" / 2;
    pap fn decode_string_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeString" / 2;
}

/// `Lake.Toml.Value.instDecodeTomlBool`: `⟨Value.decodeBool⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlBool", module = "Lake.Toml.Decode")]
pub fn inst_decode_toml_bool() -> Obj {
    decode_bool_pap().into_obj()
}

/// `Lake.Toml.Value.instDecodeTomlDateTime`: `⟨Value.decodeDateTime⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlDateTime", module = "Lake.Toml.Decode")]
pub fn inst_decode_toml_date_time() -> Obj {
    decode_date_time_pap().into_obj()
}

/// `Lake.Toml.Value.instDecodeTomlFilePath`: `⟨fun v => FilePath.mk <$> v.decodeString⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlFilePath", module = "Lake.Toml.Decode")]
pub fn inst_decode_toml_file_path() -> Obj {
    decode_file_path_pap().into_obj()
}

/// `Lake.Toml.Value.instDecodeTomlFloat`: `⟨Value.decodeFloat⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlFloat", module = "Lake.Toml.Decode")]
pub fn inst_decode_toml_float() -> Obj {
    decode_float_pap().into_obj()
}

/// `Lake.Toml.Value.instDecodeTomlInt`: `⟨Value.decodeInt⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlInt", module = "Lake.Toml.Decode")]
pub fn inst_decode_toml_int() -> Obj {
    decode_int_pap().into_obj()
}

/// `Lake.Toml.Value.instDecodeTomlName`: `⟨Value.decodeName⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlName", module = "Lake.Toml.Decode")]
pub fn inst_decode_toml_name() -> Obj {
    decode_name_pap().into_obj()
}

/// `Lake.Toml.Value.instDecodeTomlNat`: `⟨Value.decodeNat⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlNat", module = "Lake.Toml.Decode")]
pub fn inst_decode_toml_nat() -> Obj {
    decode_nat_pap().into_obj()
}

/// `Lake.Toml.Value.instDecodeTomlString`: `⟨Value.decodeString⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlString", module = "Lake.Toml.Decode")]
pub fn inst_decode_toml_string() -> Obj {
    decode_string_pap().into_obj()
}

/// `Lake.Toml.Value.instDecodeTomlFilePath._lam_0`: `FilePath.mk <$> v.decodeString` (a path is
/// its string).
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlFilePath._lam_0")]
pub fn inst_decode_toml_file_path_lam_0(v: Obj, es: Obj) -> Obj {
    decode_string(v, Errors::from_obj(es)).into_obj()
}

// ----- The `DecodeToml` instances built from paps

lean_obj::import! {
    pap fn estate_pure_pap(e1: Obj, e2: Obj, e3: Obj) -> lean_obj::closure::Closure = "l_EStateM_pure" / 5;
    pap fn decode_table_pap() -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeTable" / 2;
    pap fn decode_array_pap(e1: Obj, inst: Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_Value_decodeArray" / 4;
    pap fn decode_name_map_k_pap(inst: Obj) -> lean_obj::closure::Closure = "l_Lake_Toml_Table_instDecodeTomlNameMap___redArg___lam__0" / 3;
    fn decode_table_c(v: Obj, s: Obj) -> Obj = "l_Lake_Toml_Value_decodeTable";
    fn decode_name_map_c(inst: Obj, t: Obj, s: Obj) -> Obj = "l_Lake_Toml_Table_decodeNameMap___redArg";
}

/// `instance : DecodeToml Value := ⟨pure⟩` (private).
#[lean_obj::lean_export(
    "_private.Lake.Toml.Decode.0.Lake.Toml.instDecodeTomlValue",
    module = "Lake.Toml.Decode"
)]
pub fn inst_decode_toml_value() -> Obj {
    estate_pure_pap(Obj::boxed(0), Obj::boxed(0), Obj::boxed(0)).into_obj()
}

/// `instance : DecodeToml Table := ⟨Value.decodeTable⟩` (private).
#[lean_obj::lean_export(
    "_private.Lake.Toml.Decode.0.Lake.Toml.Value.instDecodeTomlTable",
    module = "Lake.Toml.Decode"
)]
pub fn inst_decode_toml_table() -> Obj {
    decode_table_pap().into_obj()
}

/// `instance [DecodeToml α] : DecodeToml (Array α) := ⟨Value.decodeArray⟩`.
#[lean_obj::lean_export("Lake.Toml.Value.instDecodeTomlArray", erased = [0], red_arg(x1))]
pub fn inst_decode_toml_array(inst: Obj) -> Obj {
    decode_array_pap(Obj::boxed(0), inst).into_obj()
}

/// `instance [DecodeToml α] : DecodeToml (NameMap α)`: the value as a table, then its entries.
#[lean_obj::lean_export("Lake.Toml.Table.instDecodeTomlNameMap", erased = [0], red_arg(x1))]
pub fn inst_decode_toml_name_map(inst: Obj) -> Obj {
    decode_name_map_k_pap(inst).into_obj()
}

/// Its decoder: `decodeNameMap (← v.decodeTable)`.
#[lean_obj::lean_export("Lake.Toml.Table.instDecodeTomlNameMap._redArg._lam_0")]
pub fn inst_decode_toml_name_map_lam_0(inst: Obj, v: Obj, s: Obj) -> Obj {
    let r = decode_table_c(v, s);
    let c = r.ctor().expect("an EStateM.Result");
    if c.tag() == 0 {
        decode_name_map_c(inst, c.field(0).clone(), c.field(1).clone())
    } else {
        r
    }
}
