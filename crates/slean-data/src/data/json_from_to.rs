//! Lean/Data/Json/FromToJson/Basic.lean: the JSON encodings of arrays, lists, options, pairs,
//! names and name maps, big numbers (`USize`/`UInt64` as strings), structured values, and the
//! helpers derived instances use (`getObjValAs?`, `setObjValAs!`, `opt`, `getTag?`,
//! `parseTagged`, `parseCtorFields`). An instance argument is the class's single method (a
//! closure), as Lean represents one-field structures.

use super::json::{compress, get_arr_q, get_obj_val_d, get_obj_val_q, get_str_q, set_obj_val_bang};
use lean_containers::TreeMapExt;
use lean_containers::name::quick_cmp;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView, Name, NameApi, NameView};
use lean_types::lean::data::json::basic::{
    Json, JsonApi, JsonView, Structured, StructuredApi, StructuredView,
};
use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;
use lean_types::prelude::*;
use lean_types::{List, Prod, ProdApi};

type LOption<T> = lean_types::Option<T>;
type Ex<T> = Except<LString, T>;

fn err<T: Value>(msg: String) -> Ex<T> {
    Except::error(LString::new(&msg))
}
fn shown(j: &Json) -> String {
    compress(j.clone()).as_str().to_owned()
}
fn str_cmp(a: &LString, b: &LString) -> std::cmp::Ordering {
    a.as_str().cmp(b.as_str())
}
/// `fromJson? j` by the instance's method.
fn from_json(inst: &Closure, j: Json) -> Result<Obj, Obj> {
    let r: Ex<Obj> = Except::from_obj(inst.apply1(j.into_obj()));
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.clone().into_obj()),
    }
}
fn to_json(inst: &Closure, a: Obj) -> Json {
    Json::from_obj(inst.apply1(a))
}
fn fail_with<T: Value>(e: Obj) -> Ex<T> {
    Except::error(LString::from_obj(e))
}

/// `Array.fromJson? j`: each element by the instance, the first error kept.
pub fn array_from_json_q(inst: FromJson<Obj>, j: Json) -> Ex<LArray<Obj>> {
    let inst = &Closure::from_obj(inst.into_obj());
    let j = &j;
    match j.view() {
        JsonView::Arr { elems } => {
            let mut out = Vec::with_capacity(elems.len());
            for e in elems.iter() {
                match from_json(inst, e.clone()) {
                    Ok(v) => out.push(v),
                    Err(e) => return fail_with(e),
                }
            }
            Except::ok(LArray::from_vec(out))
        }
        _ => err(format!("expected JSON array, got '{}'", shown(j))),
    }
}
/// `Array.toJson a`.
pub fn array_to_json(inst: ToJson<Obj>, a: LArray<Obj>) -> Json {
    let inst = &Closure::from_obj(inst.into_obj());
    Json::arr(LArray::from_vec(
        a.iter().map(|x| to_json(inst, x.clone())).collect(),
    ))
}
/// `List.fromJson? j`.
pub fn list_from_json_q(inst: FromJson<Obj>, j: Json) -> Ex<List<Obj>> {
    let r = array_from_json_q(inst, j);
    match r.view() {
        ExceptView::Ok { a0 } => Except::ok(List::from_vec(a0.iter().cloned().collect())),
        ExceptView::Error { a0 } => Except::error(a0.clone()),
    }
}
/// `List.toJson l`.
pub fn list_to_json(inst: ToJson<Obj>, l: List<Obj>) -> Json {
    let inst = &Closure::from_obj(inst.into_obj());
    Json::arr(LArray::from_vec(
        l.iter().map(|x| to_json(inst, x.clone())).collect(),
    ))
}
/// `Option.fromJson? j`: `null` is `none`.
pub fn option_from_json_q(inst: FromJson<Obj>, j: Json) -> Ex<LOption<Obj>> {
    let inst = &Closure::from_obj(inst.into_obj());
    if matches!(j.view(), JsonView::Null) {
        return Except::ok(LOption::none());
    }
    match from_json(inst, j) {
        Ok(v) => Except::ok(LOption::some(v)),
        Err(e) => fail_with(e),
    }
}
/// `Option.toJson o`.
pub fn option_to_json(inst: ToJson<Obj>, o: LOption<Obj>) -> Json {
    match o.get() {
        None => Json::null(),
        Some(a) => to_json(&Closure::from_obj(inst.into_obj()), a.clone()),
    }
}
/// `Prod.fromJson? j`: a two-element array.
pub fn prod_from_json_q(
    inst_a: FromJson<Obj>,
    inst_b: FromJson<Obj>,
    j: Json,
) -> Ex<Prod<Obj, Obj>> {
    let (inst_a, inst_b) = (
        Closure::from_obj(inst_a.into_obj()),
        Closure::from_obj(inst_b.into_obj()),
    );
    let j = &j;
    if let JsonView::Arr { elems } = j.view()
        && elems.len() == 2
    {
        let a = match from_json(&inst_a, elems.get(0).cloned().unwrap_or_else(Json::null)) {
            Ok(a) => a,
            Err(e) => return fail_with(e),
        };
        let b = match from_json(&inst_b, elems.get(1).cloned().unwrap_or_else(Json::null)) {
            Ok(b) => b,
            Err(e) => return fail_with(e),
        };
        return Except::ok(Prod::new(a, b));
    }
    err(format!("expected pair, got '{}'", shown(j)))
}
/// `Prod.toJson p`.
pub fn prod_to_json(inst_a: ToJson<Obj>, inst_b: ToJson<Obj>, p: Prod<Obj, Obj>) -> Json {
    let a = to_json(&Closure::from_obj(inst_a.into_obj()), p.fst().clone());
    let b = to_json(&Closure::from_obj(inst_b.into_obj()), p.snd().clone());
    Json::arr(LArray::from_vec(vec![a, b]))
}
fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}
/// `Name.fromJson? j`: a string; `[anonymous]` is the anonymous name.
pub fn name_from_json_q(j: Json) -> Ex<Name> {
    let s = match get_str_q(j.clone()).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    if s.as_str() == "[anonymous]" {
        return Except::ok(Name::anonymous());
    }
    let n = lean_calls::init::meta::defs::string_to_name(s);
    if is_anonymous(&n) {
        return err(format!("expected a `Name`, got '{}'", shown(&j)));
    }
    Except::ok(n)
}
/// `NameMap.fromJson? j`: an object, keys read as names in key order.
pub fn name_map_from_json_q(inst: FromJson<Obj>, j: Json) -> Ex<Obj> {
    let inst = &Closure::from_obj(inst.into_obj());
    let j = &j;
    let JsonView::Obj { kv_pairs } = j.view() else {
        return err(format!("expected a `NameMap`, got '{}'", shown(j)));
    };
    let kvs = TreeMap::<LString, Json>::cast_ref(kv_pairs.as_obj());
    let mut out: Result<TreeMap<Name, Obj>, Ex<TreeMap<Name, Obj>>> = Ok(TreeMap::empty());
    kvs.foldl((), |(), k, v| {
        let Ok(m) = std::mem::replace(&mut out, Ok(TreeMap::empty())) else {
            return;
        };
        let n = if k.as_str() == "[anonymous]" {
            Name::anonymous()
        } else {
            let n = lean_calls::init::meta::defs::string_to_name(k.clone());
            if is_anonymous(&n) {
                out = Err(err(format!("expected a `Name`, got '{}'", k.as_str())));
                return;
            }
            n
        };
        out = match from_json(inst, v.clone()) {
            Ok(x) => Ok(m.insert(quick_cmp, n, x)),
            Err(e) => Err(fail_with(e)),
        };
    });
    match out {
        Ok(m) => Except::ok(m.into_obj()),
        Err(e) => Except::from_obj(e.into_obj()),
    }
}
/// `NameMap.toJson m`: keys by `Name.toString`.
pub fn name_map_to_json(inst: ToJson<Obj>, m: Obj) -> Json {
    let inst = &Closure::from_obj(inst.into_obj());
    let m = TreeMap::<Name, Obj>::from_obj(m);
    let o = m.foldl(TreeMap::<LString, Json>::empty(), |o, k, v| {
        let key = lean_calls::init::data::to_string::name::to_string(k.clone(), true);
        o.insert(str_cmp, key, to_json(inst, v.clone()))
    });
    Json::obj_(Raw::from_obj(o.into_obj()))
}
/// `bignumFromJson? j`: a string holding a natural number literal.
pub fn bignum_from_json_q(j: Json) -> Ex<Nat> {
    let s = match get_str_q(j.clone()).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    match lean_calls::init::meta::defs::decode_nat_lit_val_q(&s).get() {
        Some(v) => Except::ok(v.clone()),
        None => err(format!(
            "expected a string-encoded number, got '{}'",
            shown(&j)
        )),
    }
}
/// `bignumToJson n`.
pub fn bignum_to_json(n: Nat) -> Json {
    Json::str(LString::new(&n.to_string()))
}
fn bounded_from_json<T: Value>(j: Json, ty: &str, mk: impl FnOnce(u64) -> T) -> Ex<T> {
    let n = match bignum_from_json_q(j.clone()).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    match n.to_u64() {
        Some(v) => Except::ok(mk(v)),
        None => err(format!("value '{}' is too large for `{ty}`", shown(&j))),
    }
}
/// `USize.fromJson? j`.
pub fn usize_from_json_q(j: Json) -> Ex<lean_types::Boxed<usize>> {
    bounded_from_json(j, "USize", |v| lean_types::Boxed::new(v as usize))
}
/// `UInt64.fromJson? j`.
pub fn uint64_from_json_q(j: Json) -> Ex<lean_types::Boxed<u64>> {
    bounded_from_json(j, "UInt64", lean_types::Boxed::new)
}
/// `Json.Structured.fromJson? j`.
pub fn structured_from_json_q(j: Json) -> Ex<Structured> {
    let j = &j;
    match j.view() {
        JsonView::Arr { elems } => Except::ok(Structured::arr(elems.clone())),
        JsonView::Obj { kv_pairs } => Except::ok(Structured::obj_(kv_pairs.clone())),
        _ => err(format!("expected structured object, got '{}'", shown(j))),
    }
}
/// `Json.Structured.toJson s`.
pub fn structured_to_json(s: Structured) -> Json {
    match s.view() {
        StructuredView::Arr { elems } => Json::arr(elems.clone()),
        StructuredView::Obj { kv_pairs } => Json::obj_(kv_pairs.clone()),
        _ => unreachable!("Structured has two constructors"),
    }
}
/// `Json.getObjValAs? j α k`.
pub fn get_obj_val_as_q(j: Json, inst: FromJson<Obj>, k: &LString) -> Ex<Obj> {
    match from_json(&Closure::from_obj(inst.into_obj()), get_obj_val_d(j, k)) {
        Ok(v) => Except::ok(v),
        Err(e) => fail_with(e),
    }
}
/// `Json.setObjValAs! j k v`.
pub fn set_obj_val_as_bang(j: Json, inst: ToJson<Obj>, k: LString, v: Obj) -> Json {
    set_obj_val_bang(j, k, to_json(&Closure::from_obj(inst.into_obj()), v))
}
/// `Json.opt k o`: `[(k, toJson a)]` for `some a`, else `[]`.
pub fn opt(inst: ToJson<Obj>, k: LString, o: LOption<Obj>) -> List<Prod<LString, Json>> {
    match o.get() {
        None => List::nil(),
        Some(a) => List::from_vec(vec![Prod::new(
            k,
            to_json(&Closure::from_obj(inst.into_obj()), a.clone()),
        )]),
    }
}
/// `Json.getTag? j`: a string, or the one key of a one-field object.
pub fn get_tag_q(j: Json) -> LOption<LString> {
    match j.view() {
        JsonView::Str { s } => LOption::some(s.clone()),
        JsonView::Obj { kv_pairs } => {
            let kvs = TreeMap::<LString, Json>::cast_ref(kv_pairs.as_obj());
            if kvs.size() == 1 {
                LOption::from_option(kvs.foldl(None, |acc, k, _| acc.or_else(|| Some(k.clone()))))
            } else {
                LOption::none()
            }
        }
        _ => LOption::none(),
    }
}
fn field_names(names: &LArray<Name>) -> Option<Vec<LString>> {
    names
        .iter()
        .map(|n| match n.view() {
            NameView::Str { str, .. } => Some(str.clone()),
            _ => None,
        })
        .collect()
}
/// The fields of a payload: by name, the payload itself (one field), or an array of `n_fields`.
fn ctor_fields(
    payload: Json,
    n_fields: &Nat,
    names: &LOption<LArray<Name>>,
) -> Option<Ex<LArray<Json>>> {
    Some(match names.get() {
        Some(names) => {
            // `Name.getString!` panics on a non-string name: the original reports it.
            let names = field_names(names)?;
            let mut out = Vec::with_capacity(names.len());
            for n in &names {
                match get_obj_val_q(payload.clone(), n).view() {
                    ExceptView::Ok { a0 } => out.push(a0.clone()),
                    ExceptView::Error { a0 } => return Some(Except::error(a0.clone())),
                }
            }
            Except::ok(LArray::from_vec(out))
        }
        None => {
            if *n_fields == Nat::small(1) {
                Except::ok(LArray::from_vec(vec![payload]))
            } else {
                match get_arr_q(payload).view() {
                    ExceptView::Ok { a0 } => {
                        if Nat::small(a0.len()) == *n_fields {
                            Except::ok(a0.clone())
                        } else {
                            err(format!(
                                "incorrect number of fields: {} ≟ {}",
                                a0.len(),
                                n_fields
                            ))
                        }
                    }
                    ExceptView::Error { a0 } => Except::error(a0.clone()),
                }
            }
        }
    })
}
/// `Json.parseTagged json tag nFields fieldNames?`.
pub fn parse_tagged(
    json: Json,
    tag: &LString,
    n_fields: Nat,
    names: &LOption<LArray<Name>>,
) -> Ex<LArray<Json>> {
    if n_fields.is_zero() {
        return match get_str_q(json).view() {
            ExceptView::Ok { a0 } => {
                if a0.as_str() == tag.as_str() {
                    Except::ok(LArray::from_vec(Vec::new()))
                } else {
                    err(format!("incorrect tag: {} ≟ {}", a0.as_str(), tag.as_str()))
                }
            }
            ExceptView::Error { a0 } => Except::error(a0.clone()),
        };
    }
    let payload = match get_obj_val_q(json.clone(), tag).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    match ctor_fields(payload, &n_fields, names) {
        Some(r) => r,
        None => crate::exports::lean_data_json_fromtojson_basic::originals::parse_tagged(
            json, tag, n_fields, names,
        ),
    }
}
/// `Json.parseCtorFields json tag nFields fieldNames?`.
pub fn parse_ctor_fields(
    json: Json,
    tag: &LString,
    n_fields: Nat,
    names: LOption<LArray<Name>>,
) -> Ex<LArray<Json>> {
    let payload = match get_obj_val_q(json.clone(), tag).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    match ctor_fields(payload, &n_fields, &names) {
        Some(r) => r,
        None => crate::exports::lean_data_json_fromtojson_basic::originals::parse_ctor_fields(
            json, tag, n_fields, names,
        ),
    }
}
