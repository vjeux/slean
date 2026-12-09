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
use lean_types::containers::BoxedApi;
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
pub fn decode_string(v: Obj, es: Errors) -> EResult<Unit, Errors, LString> {
    of_tag(v, 0, "expected string", es)
}

/// `Lake.Toml.Value.decodeName`: a string, read as a name (`String.toName`), not anonymous.
pub fn decode_name(v: Obj, es: Errors) -> EResult<Unit, Errors, Name> {
    let r = value_ref(&v);
    let c = v.ctor().expect("a TOML value");
    if c.tag() != 0 {
        return throw_at(r, "expected string", es);
    }
    let n = lean_calls::init::meta::defs::string_to_name(LString::cast_ref(c.field(1)).clone());
    if matches!(n.view(), NameView::Anonymous) {
        throw_at(r, "expected name", es)
    } else {
        EResult::ok(n, es)
    }
}

/// `Lake.Toml.Value.decodeInt`.
pub fn decode_int(v: Obj, es: Errors) -> EResult<Unit, Errors, Int> {
    of_tag(v, 1, "expected integer", es)
}

/// `Lake.Toml.Value.decodeNat`: a nonnegative integer.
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
pub fn decode_float(v: Obj, es: Errors) -> EResult<Unit, Errors, Boxed<f64>> {
    let c = v.ctor().expect("a TOML value");
    if c.tag() == 2 {
        EResult::ok(Boxed::new(c.f64(0)), es)
    } else {
        throw_at(c.field(0).clone(), "expected float", es)
    }
}

/// `Lake.Toml.Value.decodeBool`.
pub fn decode_bool(v: Obj, es: Errors) -> EResult<Unit, Errors, Boxed<bool>> {
    let c = v.ctor().expect("a TOML value");
    if c.tag() == 3 {
        EResult::ok(Boxed::new(c.u8(0) != 0), es)
    } else {
        throw_at(c.field(0).clone(), "expected boolean", es)
    }
}

/// `Lake.Toml.Value.decodeDateTime`.
pub fn decode_date_time(v: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    of_tag(v, 4, "expected date-time", es)
}

/// `Lake.Toml.Value.decodeValueArray`.
pub fn decode_value_array(v: Obj, es: Errors) -> EResult<Unit, Errors, LArray<Obj>> {
    of_tag(v, 5, "expected array", es)
}

/// `Lake.Toml.Value.decodeTable`.
pub fn decode_table(v: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    of_tag(v, 6, "expected table", es)
}

/// `RBDict.find? k t` on a TOML table.
pub(crate) fn table_find<'a>(t: &'a Obj, k: &Name) -> Option<&'a Obj> {
    use lean_containers::TreeMapExt;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    let items = LArray::<Obj>::cast_ref(field(t, 0));
    let indices = TreeMap::<Name, Nat>::cast_ref(field(t, 1));
    let i = indices.get(lean_containers::name::quick_cmp, k)?.to_u64()? as usize;
    items.get(i).map(|kv| field(kv, 1))
}

/// `Lake.Toml.Table.decodeValue t k ref`: the key's value, or the error that it is missing.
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
/// `decode` function), into a name map. After the first value that fails to decode, the rest
/// are not decoded (`mergeErrors` passes an earlier error through).
pub fn decode_name_map(dec: Obj, t: Obj, es: Errors) -> EResult<Unit, Errors, Obj> {
    use lean_containers::TreeMapExt;
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    let dec = lean_obj::closure::Closure::cast_ref(&dec);
    let mut map = TreeMap::<Name, Obj>::empty();
    let mut es = es;
    for kv in LArray::<Obj>::cast_ref(field(&t, 0)).iter() {
        let k = Name::cast_ref(field(kv, 0)).clone();
        let r = dec.apply2(field(kv, 1).clone(), es.into_obj());
        let c = r.ctor().expect("an EStateM result");
        es = LArray::<Obj>::cast_ref(c.field(1)).clone();
        if c.tag() != 0 {
            return EResult::error(Unit::unit(), es);
        }
        map = map.insert(lean_containers::name::quick_cmp, k, c.field(0).clone());
    }
    EResult::ok(map.into_obj(), es)
}
