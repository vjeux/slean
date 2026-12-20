//! Lean/Data/Json/FromToJson/Basic.lean: the JSON encodings of arrays, lists, options, pairs,
//! names and name maps, big numbers (`USize`/`UInt64` as strings), structured values, and the
//! helpers derived instances use (`getObjValAs?`, `setObjValAs!`, `opt`, `getTag?`,
//! `parseTagged`, `parseCtorFields`). An instance argument is the class's single method (a
//! closure), as Lean represents one-field structures.

use super::json::{get_arr_q, get_obj_val_d, get_obj_val_q, get_str_q, set_obj_val_bang};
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
use slean_rt::containers::TreeMapExt;
use slean_rt::containers::name::quick_cmp;

type LOption<T> = lean_types::Option<T>;
type Ex<T> = Except<LString, T>;
type Map = TreeMap<LString, Json>;

fn err<T: Value>(msg: String) -> Ex<T> {
    Except::error(LString::new(&msg))
}
/// `toString j` in an `s!` message: `Json.pretty j` (width 80), as `instance : ToString Json`.
fn shown(j: &Json) -> String {
    super::json::pretty(j.clone(), &Nat::small(80))
        .as_str()
        .to_owned()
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

/// [`array_from_json_q`] at the element's view, for Rust callers holding typed views (spec 016
/// FR54: Rust callers call it directly; the export keeps the `Obj` signature).
pub fn array_from_json_q_as<T: Value>(inst: FromJson<T>, j: Json) -> Ex<LArray<T>> {
    lean_obj::retype(array_from_json_q(lean_obj::retype(inst), j))
}

/// `Array.fromJson? j`: each element by the instance, the first error kept.
#[lean_obj::lean_export("Lean.Array.fromJson?", erased = [0], red_arg(x1, x2))]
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
#[lean_obj::lean_export("Lean.Array.toJson", erased = [0], red_arg(x1, x2))]
pub fn array_to_json(inst: ToJson<Obj>, a: LArray<Obj>) -> Json {
    let inst = &Closure::from_obj(inst.into_obj());
    Json::arr(LArray::from_vec(
        a.iter().map(|x| to_json(inst, x.clone())).collect(),
    ))
}
/// `List.fromJson? j`.
#[lean_obj::lean_export("Lean.List.fromJson?", erased = [0], red_arg(x1, x2))]
pub fn list_from_json_q(inst: FromJson<Obj>, j: Json) -> Ex<List<Obj>> {
    let r = array_from_json_q(inst, j);
    match r.view() {
        ExceptView::Ok { a0 } => Except::ok(List::from_vec(a0.iter().cloned().collect())),
        ExceptView::Error { a0 } => Except::error(a0.clone()),
    }
}
/// `List.toJson l`.
#[lean_obj::lean_export("Lean.List.toJson", erased = [0], red_arg(x1, x2))]
pub fn list_to_json(inst: ToJson<Obj>, l: List<Obj>) -> Json {
    let inst = &Closure::from_obj(inst.into_obj());
    Json::arr(LArray::from_vec(
        l.iter().map(|x| to_json(inst, x.clone())).collect(),
    ))
}
/// [`option_from_json_q`] at the value's view, for Rust callers holding typed views (spec 016
/// FR54).
pub fn option_from_json_q_as<T: Value>(inst: FromJson<T>, j: Json) -> Ex<LOption<T>> {
    lean_obj::retype(option_from_json_q(lean_obj::retype(inst), j))
}

/// `Option.fromJson? j`: `null` is `none`.
#[lean_obj::lean_export("Lean.Option.fromJson?", erased = [0], red_arg(x1, x2))]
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
#[lean_obj::lean_export("Lean.Option.toJson", erased = [0], red_arg(x1, x2))]
pub fn option_to_json(inst: ToJson<Obj>, o: LOption<Obj>) -> Json {
    match o.get() {
        None => Json::null(),
        Some(a) => to_json(&Closure::from_obj(inst.into_obj()), a.clone()),
    }
}
/// `Prod.fromJson? j`: a two-element array.
#[lean_obj::lean_export("Lean.Prod.fromJson?", erased = [0, 1], red_arg(x2, x3, x4))]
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
#[lean_obj::lean_export("Lean.Prod.toJson", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn prod_to_json(inst_a: ToJson<Obj>, inst_b: ToJson<Obj>, p: Prod<Obj, Obj>) -> Json {
    let a = to_json(&Closure::from_obj(inst_a.into_obj()), p.fst().clone());
    let b = to_json(&Closure::from_obj(inst_b.into_obj()), p.snd().clone());
    Json::arr(LArray::from_vec(vec![a, b]))
}
fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}
/// `Name.fromJson? j`: a string; `[anonymous]` is the anonymous name.
#[lean_obj::lean_export("Lean.Name.fromJson?")]
pub fn name_from_json_q(j: Json) -> Ex<Name> {
    let s = match get_str_q(j.clone()).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    if s.as_str() == "[anonymous]" {
        return Except::ok(Name::anonymous());
    }
    let n = slean_init::core_data::init::meta::defs::string_to_name(s);
    if is_anonymous(&n) {
        return err(format!("expected a `Name`, got '{}'", shown(&j)));
    }
    Except::ok(n)
}
/// `NameMap.fromJson? j`: an object, keys read as names in key order.
#[lean_obj::lean_export("Lean.NameMap.fromJson?", erased = [0], red_arg(x1, x2))]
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
            let n = slean_init::core_data::init::meta::defs::string_to_name(k.clone());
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
#[lean_obj::lean_export("Lean.NameMap.toJson", erased = [0], red_arg(x1, x2))]
pub fn name_map_to_json(inst: ToJson<Obj>, m: Obj) -> Json {
    let inst = &Closure::from_obj(inst.into_obj());
    let m = TreeMap::<Name, Obj>::from_obj(m);
    let o = m.foldl(TreeMap::<LString, Json>::empty(), |o, k, v| {
        let key =
            slean_init::core_data::init::data::to_string::name::name_to_string(k.clone(), true);
        o.insert(str_cmp, key, to_json(inst, v.clone()))
    });
    Json::obj_(Raw::from_obj(o.into_obj()))
}
/// `bignumFromJson? j`: a string holding a natural number literal.
#[lean_obj::lean_export("Lean.bignumFromJson?")]
pub fn bignum_from_json_q(j: Json) -> Ex<Nat> {
    let s = match get_str_q(j.clone()).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    match slean_init::core_data::init::meta::defs::decode_nat_lit_val_q(s.clone()).get() {
        Some(v) => Except::ok(v.clone()),
        None => err(format!(
            "expected a string-encoded number, got '{}'",
            shown(&j)
        )),
    }
}
/// `bignumToJson n`.
#[lean_obj::lean_export("Lean.bignumToJson", boxed)]
pub fn bignum_to_json(n: &Nat) -> Json {
    let n = n.clone();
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
#[lean_obj::lean_export("Lean.USize.fromJson?")]
pub fn usize_from_json_q(j: Json) -> Ex<lean_types::Boxed<usize>> {
    bounded_from_json(j, "USize", |v| lean_types::Boxed::new(v as usize))
}
/// `UInt64.fromJson? j`.
#[lean_obj::lean_export("Lean.UInt64.fromJson?")]
pub fn uint64_from_json_q(j: Json) -> Ex<lean_types::Boxed<u64>> {
    bounded_from_json(j, "UInt64", lean_types::Boxed::new)
}
/// `Json.Structured.fromJson? j`.
#[lean_obj::lean_export("Lean.Json.Structured.fromJson?")]
pub fn structured_from_json_q(j: Json) -> Ex<Structured> {
    let j = &j;
    match j.view() {
        JsonView::Arr { elems } => Except::ok(Structured::arr(elems.clone())),
        JsonView::Obj { kv_pairs } => Except::ok(Structured::obj_(kv_pairs.clone())),
        _ => err(format!("expected structured object, got '{}'", shown(j))),
    }
}
/// `Json.Structured.toJson s`.
#[lean_obj::lean_export("Lean.Json.Structured.toJson")]
pub fn structured_to_json(s: Structured) -> Json {
    match s.view() {
        StructuredView::Arr { elems } => Json::arr(elems.clone()),
        StructuredView::Obj { kv_pairs } => Json::obj_(kv_pairs.clone()),
        _ => unreachable!("Structured has two constructors"),
    }
}
/// `Json.getObjValAs? j α k`.
#[lean_obj::lean_export("Lean.Json.getObjValAs?", erased = [1], boxed, red_arg(x0, x2, x3 borrowed), red_arg_boxed)]
pub fn get_obj_val_as_q(j: Json, inst: FromJson<Obj>, k: &LString) -> Ex<Obj> {
    match from_json(&Closure::from_obj(inst.into_obj()), get_obj_val_d(j, k)) {
        Ok(v) => Except::ok(v),
        Err(e) => fail_with(e),
    }
}
/// `Json.setObjValAs! j k v`.
#[lean_obj::lean_export("Lean.Json.setObjValAs!", erased = [1], red_arg(x0, x2, x3, x4))]
pub fn set_obj_val_as_bang(j: Json, inst: ToJson<Obj>, k: LString, v: Obj) -> Json {
    set_obj_val_bang(j, k, to_json(&Closure::from_obj(inst.into_obj()), v))
}
/// `Json.opt k o`: `[(k, toJson a)]` for `some a`, else `[]`.
#[lean_obj::lean_export("Lean.Json.opt", erased = [0], red_arg(x1, x2, x3))]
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
#[lean_obj::lean_export("Lean.Json.getTag?")]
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
/// The fields of a payload: by name, the payload itself (one field), or an array of `n_fields`.
/// By name, each name's `getString!` (a non-string name is its panic, looking up `""`) then the
/// lookup, stopping at the first missing field, in the original's order.
fn ctor_fields(payload: Json, n_fields: &Nat, names: &LOption<LArray<Name>>) -> Ex<LArray<Json>> {
    match names.get() {
        Some(names) => {
            let mut out = Vec::with_capacity(names.len());
            for n in names.iter() {
                let s = super::name::get_string_bang(n);
                match get_obj_val_q(payload.clone(), &s).view() {
                    ExceptView::Ok { a0 } => out.push(a0.clone()),
                    ExceptView::Error { a0 } => return Except::error(a0.clone()),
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
    }
}
/// `Json.parseTagged json tag nFields fieldNames?`.
#[lean_obj::lean_export("Lean.Json.parseTagged", boxed)]
pub fn parse_tagged(
    json: Json,
    tag: &LString,
    n_fields: &Nat,
    names: &LOption<LArray<Name>>,
) -> Ex<LArray<Json>> {
    let n_fields = n_fields.clone();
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
    let payload = match get_obj_val_q(json, tag).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    ctor_fields(payload, &n_fields, names)
}
/// `Json.parseCtorFields json tag nFields fieldNames?`.
#[lean_obj::lean_export("Lean.Json.parseCtorFields", boxed)]
pub fn parse_ctor_fields(
    json: Json,
    tag: &LString,
    n_fields: &Nat,
    names: LOption<LArray<Name>>,
) -> Ex<LArray<Json>> {
    let n_fields = n_fields.clone();
    let payload = match get_obj_val_q(json, tag).view() {
        ExceptView::Ok { a0 } => a0.clone(),
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
    };
    ctor_fields(payload, &n_fields, &names)
}

// The instances of Lean/Data/Json/FromToJson/Basic.lean: each is its class's method, a closure.

lean_obj::import! {
    pap fn get_bool_pap() -> Closure = "l_Lean_Json_getBool_x3f___boxed" / 1;
    pap fn get_int_pap() -> Closure = "l_Lean_Json_getInt_x3f" / 1;
    pap fn get_num_pap() -> Closure = "l_Lean_Json_getNum_x3f" / 1;
    pap fn get_nat_pap() -> Closure = "l_Lean_Json_getNat_x3f" / 1;
    pap fn get_str_pap() -> Closure = "l_Lean_Json_getStr_x3f" / 1;
    pap fn float_from_json_pap() -> Closure = "l_Lean_Float_fromJson_x3f" / 1;
    pap fn float_to_json_pap() -> Closure = "l_Lean_Float_toJson___boxed" / 1;
    pap fn name_from_json_pap() -> Closure = "l_Lean_Name_fromJson_x3f" / 1;
    pap fn usize_from_json_pap() -> Closure = "l_Lean_USize_fromJson_x3f" / 1;
    pap fn uint64_from_json_pap() -> Closure = "l_Lean_UInt64_fromJson_x3f" / 1;
    pap fn structured_from_json_pap() -> Closure = "l_Lean_Json_Structured_fromJson_x3f" / 1;
    pap fn structured_to_json_pap() -> Closure = "l_Lean_Json_Structured_toJson" / 1;
    pap fn id_boxed_pap(alpha: Obj) -> Closure = "l_id___boxed" / 2;
    pap fn from_json_json_lam_0_pap() -> Closure = "l_Lean_instFromJsonJson___lam__0" / 1;
    pap fn to_json_json_number_lam_0_pap() -> Closure = "l_Lean_instToJsonJsonNumber___lam__0" / 1;
    pap fn from_json_unit_lam_0_pap() -> Closure = "l_Lean_instFromJsonUnit___lam__0" / 1;
    pap fn to_json_unit_lam_0_pap() -> Closure = "l_Lean_instToJsonUnit___lam__0" / 1;
    pap fn from_json_empty_lam_0_pap() -> Closure = "l_Lean_instFromJsonEmpty___lam__0" / 1;
    pap fn to_json_empty_lam_0_pap() -> Closure = "l_Lean_instToJsonEmpty___lam__0___boxed" / 1;
    pap fn to_json_bool_lam_0_pap() -> Closure = "l_Lean_instToJsonBool___lam__0___boxed" / 1;
    pap fn to_json_nat_lam_0_pap() -> Closure = "l_Lean_instToJsonNat___lam__0" / 1;
    pap fn to_json_int_lam_0_pap() -> Closure = "l_Lean_instToJsonInt___lam__0" / 1;
    pap fn to_json_string_lam_0_pap() -> Closure = "l_Lean_instToJsonString___lam__0" / 1;
    pap fn to_json_slice_lam_0_pap() -> Closure = "l_Lean_instToJsonSlice___lam__0___boxed" / 1;
    pap fn from_json_file_path_lam_0_pap() -> Closure = "l_Lean_instFromJsonFilePath___lam__0" / 1;
    pap fn to_json_file_path_lam_0_pap() -> Closure = "l_Lean_instToJsonFilePath___lam__0" / 1;
    pap fn to_json_name_lam_0_pap() -> Closure = "l_Lean_instToJsonName___lam__0" / 1;
    pap fn to_json_usize_lam_0_pap() -> Closure = "l_Lean_instToJsonUSize___lam__0___boxed" / 1;
    pap fn to_json_uint64_lam_0_pap() -> Closure = "l_Lean_instToJsonUInt64___lam__0___boxed" / 1;
    pap fn array_from_json_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_Array_fromJson_x3f" / 3;
    pap fn array_to_json_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_Array_toJson" / 3;
    pap fn list_from_json_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_List_fromJson_x3f" / 3;
    pap fn list_to_json_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_List_toJson" / 3;
    pap fn option_from_json_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_Option_fromJson_x3f" / 3;
    pap fn option_to_json_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_Option_toJson" / 3;
    pap fn name_map_from_json_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_NameMap_fromJson_x3f" / 3;
    pap fn name_map_to_json_pap(alpha: Obj, inst: Obj) -> Closure = "l_Lean_NameMap_toJson" / 3;
    pap fn prod_from_json_pap(alpha: Obj, beta: Obj, ia: Obj, ib: Obj) -> Closure = "l_Lean_Prod_fromJson_x3f" / 5;
    pap fn prod_to_json_pap(alpha: Obj, beta: Obj, ia: Obj, ib: Obj) -> Closure = "l_Lean_Prod_toJson" / 5;
    /// `String.toSlice s`.
    fn string_to_slice(s: LString) -> Obj = "l_String_toSlice";
}

/// An instance compiled as a closed closure: built once.
macro_rules! closed_inst {
    ($(#[$doc:meta])* $name:ident: $t:ty, $e:expr) => {
        $(#[$doc])*
        pub fn $name() -> $t {
            static INST: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| Value::into_obj($e));
            Value::from_obj(INST.get().clone())
        }
    };
}

/// `instFromJsonJson`'s `Except.ok`.
#[lean_obj::lean_export("Lean.instFromJsonJson._lam_0")]
pub fn from_json_json_lam_0(j: Obj) -> Obj {
    Ex::<Json>::ok(Json::from_obj(j)).into_obj()
}
closed_inst!(
    /// `instFromJsonJson`.
    #[lean_obj::lean_export("Lean.instFromJsonJson", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_json: FromJson<Obj>,
    from_json_json_lam_0_pap()
);
closed_inst!(
    /// `instToJsonJson`: `⟨id⟩`.
    #[lean_obj::lean_export("Lean.instToJsonJson", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_json: ToJson<Obj>,
    id_boxed_pap(Obj::boxed(0))
);
closed_inst!(
    /// `instFromJsonJsonNumber`: `⟨Json.getNum?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonJsonNumber", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_json_number: FromJson<Obj>,
    get_num_pap()
);
/// `instToJsonJsonNumber`'s `Json.num`.
#[lean_obj::lean_export("Lean.instToJsonJsonNumber._lam_0")]
pub fn to_json_json_number_lam_0(n: Obj) -> Obj {
    Json::num(lean_types::lean::data::json::basic::JsonNumber::from_obj(n)).into_obj()
}
closed_inst!(
    /// `instToJsonJsonNumber`.
    #[lean_obj::lean_export("Lean.instToJsonJsonNumber", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_json_number: ToJson<Obj>,
    to_json_json_number_lam_0_pap()
);
/// `instFromJsonUnit`'s method: `()` from an empty object.
#[lean_obj::lean_export("Lean.instFromJsonUnit._lam_0")]
pub fn from_json_unit_lam_0(j: Obj) -> Obj {
    let j = Json::from_obj(j);
    if let JsonView::Obj { kv_pairs } = j.view()
        && Map::cast_ref(kv_pairs.as_obj()).foldl(true, |_, _, _| false)
    {
        return Ex::<lean_types::init::prelude::PUnit>::ok(lean_types::init::prelude::PUnit::unit())
            .into_obj();
    }
    err::<lean_types::init::prelude::PUnit>(format!(
        "expected {{}} to decode Unit, got {}",
        shown(&j)
    ))
    .into_obj()
}
closed_inst!(
    /// `instFromJsonUnit`.
    #[lean_obj::lean_export("Lean.instFromJsonUnit", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_unit: FromJson<Obj>,
    from_json_unit_lam_0_pap()
);
/// `instToJsonUnit`'s method: the empty object.
#[lean_obj::lean_export("Lean.instToJsonUnit._lam_0")]
pub fn to_json_unit_lam_0(_u: Obj) -> Obj {
    Json::obj_(Raw::from_obj(Map::empty().into_obj())).into_obj()
}
closed_inst!(
    /// `instToJsonUnit`.
    #[lean_obj::lean_export("Lean.instToJsonUnit", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_unit: ToJson<Obj>,
    to_json_unit_lam_0_pap()
);
/// `instFromJsonEmpty`'s method: always an error.
#[lean_obj::lean_export("Lean.instFromJsonEmpty._lam_0")]
pub fn from_json_empty_lam_0(j: Obj) -> Obj {
    let j = Json::from_obj(j);
    err::<Obj>(format!(
        "type Empty has no constructor to match JSON value '{}'. This occurs when deserializing a value for type Empty, e.g. at type Option Empty with code for the 'some' constructor.",
        shown(&j)
    ))
    .into_obj()
}
closed_inst!(
    /// `instFromJsonEmpty`.
    #[lean_obj::lean_export("Lean.instFromJsonEmpty", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_empty: FromJson<Obj>,
    from_json_empty_lam_0_pap()
);
lean_obj::import! {
    /// The runtime's `unreachable code` abort.
    fn lean_internal_panic_unreachable() -> Obj = "lean_internal_panic_unreachable";
}
/// `instToJsonEmpty`'s `nofun`: no value reaches it (Lean's `⊥`).
#[lean_obj::lean_export("Lean.instToJsonEmpty._lam_0", boxed)]
pub fn to_json_empty_lam_0(_e: u8) -> Obj {
    lean_internal_panic_unreachable()
}
closed_inst!(
    /// `instToJsonEmpty`.
    #[lean_obj::lean_export("Lean.instToJsonEmpty", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_empty: ToJson<Obj>,
    to_json_empty_lam_0_pap()
);
closed_inst!(
    /// `instFromJsonBool`: `⟨Json.getBool?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonBool", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_bool: FromJson<Obj>,
    get_bool_pap()
);
/// `instToJsonBool`'s method.
#[lean_obj::lean_export("Lean.instToJsonBool._lam_0", boxed)]
pub fn to_json_bool_lam_0(b: u8) -> Obj {
    Json::bool(b != 0).into_obj()
}
closed_inst!(
    /// `instToJsonBool`.
    #[lean_obj::lean_export("Lean.instToJsonBool", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_bool: ToJson<Obj>,
    to_json_bool_lam_0_pap()
);
closed_inst!(
    /// `instFromJsonNat`: `⟨Json.getNat?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonNat", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_nat: FromJson<Obj>,
    get_nat_pap()
);
/// `instToJsonNat`'s method.
#[lean_obj::lean_export("Lean.instToJsonNat._lam_0")]
pub fn to_json_nat_lam_0(n: Obj) -> Obj {
    Json::num(super::json::from_nat(Nat::from_obj(n))).into_obj()
}
closed_inst!(
    /// `instToJsonNat`.
    #[lean_obj::lean_export("Lean.instToJsonNat", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_nat: ToJson<Obj>,
    to_json_nat_lam_0_pap()
);
closed_inst!(
    /// `instFromJsonInt`: `⟨Json.getInt?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonInt", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_int: FromJson<Obj>,
    get_int_pap()
);
/// `instToJsonInt`'s method.
#[lean_obj::lean_export("Lean.instToJsonInt._lam_0")]
pub fn to_json_int_lam_0(n: Obj) -> Obj {
    Json::num(super::json::from_int(lean_obj::Int::from_obj(n))).into_obj()
}
closed_inst!(
    /// `instToJsonInt`.
    #[lean_obj::lean_export("Lean.instToJsonInt", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_int: ToJson<Obj>,
    to_json_int_lam_0_pap()
);
closed_inst!(
    /// `instFromJsonString`: `⟨Json.getStr?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonString", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_string: FromJson<Obj>,
    get_str_pap()
);
/// `instToJsonString`'s method.
#[lean_obj::lean_export("Lean.instToJsonString._lam_0")]
pub fn to_json_string_lam_0(s: Obj) -> Obj {
    Json::str(LString::from_obj(s)).into_obj()
}
closed_inst!(
    /// `instToJsonString`.
    #[lean_obj::lean_export("Lean.instToJsonString", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_string: ToJson<Obj>,
    to_json_string_lam_0_pap()
);
/// `instFromJsonSlice`'s `Except.map String.toSlice ∘ Json.getStr?`.
fn from_json_slice(j: Json) -> Ex<Obj> {
    let r = get_str_q(j);
    match r.view() {
        ExceptView::Ok { a0 } => Except::ok(string_to_slice(a0.clone())),
        ExceptView::Error { a0 } => Except::error(a0.clone()),
    }
}
closed_inst!(
    /// `instFromJsonSlice`.
    #[lean_obj::lean_export("Lean.instFromJsonSlice", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_slice: FromJson<Obj>,
    Closure::from_fn_with(Vec::new(), 1, |_caps, args| {
        let j = Json::from_obj(args.into_iter().next().expect("the JSON value"));
        from_json_slice(j).into_obj()
    })
);
/// `instToJsonSlice`'s `fun s => s.copy`.
#[lean_obj::lean_export("Lean.instToJsonSlice._lam_0", boxed)]
pub fn to_json_slice_lam_0(s: &Obj) -> Obj {
    let s = lean_types::init::data::string::defs::Slice::cast_ref(s);
    use lean_types::init::data::string::defs::SliceApi;
    let text = s.str().as_str();
    let (a, b) = (byte_pos(s.start_inclusive()), byte_pos(s.end_exclusive()));
    let piece = if a <= b && b <= text.len() && text.is_char_boundary(a) && text.is_char_boundary(b)
    {
        &text[a..b]
    } else {
        ""
    };
    Json::str(LString::new(piece)).into_obj()
}
fn byte_pos(p: &lean_types::init::data::string::defs::StringPos) -> usize {
    use lean_types::init::data::string::defs::StringPosApi;
    use lean_types::init::prelude::PosRawApi;
    p.offset()
        .byte_idx()
        .to_u64()
        .map_or(usize::MAX, |n| n as usize)
}
closed_inst!(
    /// `instToJsonSlice`.
    #[lean_obj::lean_export("Lean.instToJsonSlice", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_slice: ToJson<Obj>,
    to_json_slice_lam_0_pap()
);
/// `instFromJsonFilePath`'s `fun j => System.FilePath.mk <$> Json.getStr? j`.
#[lean_obj::lean_export("Lean.instFromJsonFilePath._lam_0")]
pub fn from_json_file_path_lam_0(j: Obj) -> Obj {
    use lean_types::init::system::file_path::{FilePath, FilePathApi};
    let r = get_str_q(Json::from_obj(j));
    match r.view() {
        ExceptView::Ok { a0 } => Ex::<FilePath>::ok(FilePath::mk(a0.clone())).into_obj(),
        ExceptView::Error { a0 } => Ex::<FilePath>::error(a0.clone()).into_obj(),
    }
}
closed_inst!(
    /// `instFromJsonFilePath`.
    #[lean_obj::lean_export("Lean.instFromJsonFilePath", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_file_path: FromJson<Obj>,
    from_json_file_path_lam_0_pap()
);
/// `instToJsonFilePath`'s `fun p => p.toString`.
#[lean_obj::lean_export("Lean.instToJsonFilePath._lam_0")]
pub fn to_json_file_path_lam_0(p: Obj) -> Obj {
    use lean_types::init::system::file_path::{FilePath, FilePathApi};
    let p = FilePath::from_obj(p);
    Json::str(p.to_string().clone()).into_obj()
}
closed_inst!(
    /// `instToJsonFilePath`.
    #[lean_obj::lean_export("Lean.instToJsonFilePath", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_file_path: ToJson<Obj>,
    to_json_file_path_lam_0_pap()
);
/// `instFromJsonArray inst`: `⟨Array.fromJson?⟩`.
#[lean_obj::lean_export("Lean.instFromJsonArray", erased = [0])]
pub fn inst_from_json_array(inst: FromJson<Obj>) -> FromJson<LArray<Obj>> {
    Value::from_obj(array_from_json_pap(Obj::boxed(0), inst.into_obj()).into_obj())
}
/// `instToJsonArray inst`: `⟨Array.toJson⟩`.
#[lean_obj::lean_export("Lean.instToJsonArray", erased = [0])]
pub fn inst_to_json_array(inst: ToJson<Obj>) -> ToJson<LArray<Obj>> {
    Value::from_obj(array_to_json_pap(Obj::boxed(0), inst.into_obj()).into_obj())
}
/// `instFromJsonList inst`.
#[lean_obj::lean_export("Lean.instFromJsonList", erased = [0])]
pub fn inst_from_json_list(inst: FromJson<Obj>) -> FromJson<List<Obj>> {
    Value::from_obj(list_from_json_pap(Obj::boxed(0), inst.into_obj()).into_obj())
}
/// `instToJsonList inst`.
#[lean_obj::lean_export("Lean.instToJsonList", erased = [0])]
pub fn inst_to_json_list(inst: ToJson<Obj>) -> ToJson<List<Obj>> {
    Value::from_obj(list_to_json_pap(Obj::boxed(0), inst.into_obj()).into_obj())
}
/// `instFromJsonOption inst`.
#[lean_obj::lean_export("Lean.instFromJsonOption", erased = [0])]
pub fn inst_from_json_option(inst: FromJson<Obj>) -> FromJson<LOption<Obj>> {
    Value::from_obj(option_from_json_pap(Obj::boxed(0), inst.into_obj()).into_obj())
}
/// `instToJsonOption inst`.
#[lean_obj::lean_export("Lean.instToJsonOption", erased = [0])]
pub fn inst_to_json_option(inst: ToJson<Obj>) -> ToJson<LOption<Obj>> {
    Value::from_obj(option_to_json_pap(Obj::boxed(0), inst.into_obj()).into_obj())
}
/// `instFromJsonProd ia ib`.
#[lean_obj::lean_export("Lean.instFromJsonProd", erased = [0, 1])]
pub fn inst_from_json_prod(ia: FromJson<Obj>, ib: FromJson<Obj>) -> FromJson<Prod<Obj, Obj>> {
    Value::from_obj(
        prod_from_json_pap(Obj::boxed(0), Obj::boxed(0), ia.into_obj(), ib.into_obj()).into_obj(),
    )
}
/// `instToJsonProd ia ib`.
#[lean_obj::lean_export("Lean.instToJsonProd", erased = [0, 1])]
pub fn inst_to_json_prod(ia: ToJson<Obj>, ib: ToJson<Obj>) -> ToJson<Prod<Obj, Obj>> {
    Value::from_obj(
        prod_to_json_pap(Obj::boxed(0), Obj::boxed(0), ia.into_obj(), ib.into_obj()).into_obj(),
    )
}
closed_inst!(
    /// `instFromJsonName`: `⟨Name.fromJson?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonName", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_name: FromJson<Obj>,
    name_from_json_pap()
);
/// `instToJsonName`'s `fun n => toString n`.
#[lean_obj::lean_export("Lean.instToJsonName._lam_0")]
pub fn to_json_name_lam_0(n: Obj) -> Obj {
    let s =
        slean_init::core_data::init::data::to_string::name::name_to_string(Name::from_obj(n), true);
    Json::str(s).into_obj()
}
closed_inst!(
    /// `instToJsonName`.
    #[lean_obj::lean_export("Lean.instToJsonName", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_name: ToJson<Obj>,
    to_json_name_lam_0_pap()
);
/// `instFromJsonNameMap inst`.
#[lean_obj::lean_export("Lean.instFromJsonNameMap", erased = [0])]
pub fn inst_from_json_name_map(inst: FromJson<Obj>) -> FromJson<Obj> {
    Value::from_obj(name_map_from_json_pap(Obj::boxed(0), inst.into_obj()).into_obj())
}
/// `instToJsonNameMap inst`.
#[lean_obj::lean_export("Lean.instToJsonNameMap", erased = [0])]
pub fn inst_to_json_name_map(inst: ToJson<Obj>) -> ToJson<Obj> {
    Value::from_obj(name_map_to_json_pap(Obj::boxed(0), inst.into_obj()).into_obj())
}
closed_inst!(
    /// `instFromJsonUSize`: `⟨USize.fromJson?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonUSize", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_usize: FromJson<Obj>,
    usize_from_json_pap()
);
/// `instToJsonUSize`'s `fun v => bignumToJson v.toNat`.
#[lean_obj::lean_export("Lean.instToJsonUSize._lam_0", boxed)]
pub fn to_json_usize_lam_0(v: usize) -> Obj {
    bignum_to_json(&Nat::from_u64(v as u64)).into_obj()
}
closed_inst!(
    /// `instToJsonUSize`.
    #[lean_obj::lean_export("Lean.instToJsonUSize", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_usize: ToJson<Obj>,
    to_json_usize_lam_0_pap()
);
closed_inst!(
    /// `instFromJsonUInt64`: `⟨UInt64.fromJson?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonUInt64", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_uint64: FromJson<Obj>,
    uint64_from_json_pap()
);
/// `instToJsonUInt64`'s `fun v => bignumToJson v.toNat`.
#[lean_obj::lean_export("Lean.instToJsonUInt64._lam_0", boxed)]
pub fn to_json_uint64_lam_0(v: u64) -> Obj {
    bignum_to_json(&Nat::from_u64(v)).into_obj()
}
closed_inst!(
    /// `instToJsonUInt64`.
    #[lean_obj::lean_export("Lean.instToJsonUInt64", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_uint64: ToJson<Obj>,
    to_json_uint64_lam_0_pap()
);
/// `Float.toJson x`: a number, or `"NaN"`, `"Infinity"`, `"-Infinity"` as a string.
#[lean_obj::lean_export("Lean.Float.toJson", boxed)]
pub fn float_to_json(x: f64) -> Json {
    use lean_types::init::core::SumView;
    let r = super::json::from_float_q(x);
    match r.view() {
        SumView::Inl { val } => Json::str(val.clone()),
        SumView::Inr { val } => Json::num(val.clone()),
    }
}
closed_inst!(
    /// `instToJsonFloat`: `⟨Float.toJson⟩`.
    #[lean_obj::lean_export("Lean.instToJsonFloat", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_float: ToJson<Obj>,
    float_to_json_pap()
);
/// `Float.fromJson? j`.
#[lean_obj::lean_export("Lean.Float.fromJson?")]
pub fn float_from_json_q(j: Json) -> Ex<lean_types::Boxed<f64>> {
    use lean_types::BoxedApi;
    match j.view() {
        JsonView::Str { s } if s.as_str() == "Infinity" => {
            Except::ok(lean_types::Boxed::new(f64::INFINITY))
        }
        JsonView::Str { s } if s.as_str() == "-Infinity" => {
            Except::ok(lean_types::Boxed::new(f64::NEG_INFINITY))
        }
        // `0.0 / 0.0` as the hardware computes it (Lean's compiled division), not a constant NaN
        JsonView::Str { s } if s.as_str() == "NaN" => Except::ok(lean_types::Boxed::new(
            std::hint::black_box(0.0_f64) / std::hint::black_box(0.0_f64),
        )),
        JsonView::Num { n } => Except::ok(lean_types::Boxed::new(super::json::to_float(n.clone()))),
        _ => err("Expected a number or a string 'Infinity', '-Infinity', 'NaN'.".to_owned()),
    }
}
closed_inst!(
    /// `instFromJsonFloat`: `⟨Float.fromJson?⟩`.
    #[lean_obj::lean_export("Lean.instFromJsonFloat", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_float: FromJson<Obj>,
    float_from_json_pap()
);
closed_inst!(
    /// `Json.instFromJsonStructured`: `⟨Structured.fromJson?⟩`.
    #[lean_obj::lean_export("Lean.Json.instFromJsonStructured", module = "Lean.Data.Json.FromToJson.Basic")] inst_from_json_structured: FromJson<Obj>,
    structured_from_json_pap()
);
closed_inst!(
    /// `Json.instToJsonStructured`: `⟨Structured.toJson⟩`.
    #[lean_obj::lean_export("Lean.Json.instToJsonStructured", module = "Lean.Data.Json.FromToJson.Basic")] inst_to_json_structured: ToJson<Obj>,
    structured_to_json_pap()
);
/// `Json.toStructured? v`: `fromJson? (toJson v)` at `Structured`.
#[lean_obj::lean_export("Lean.Json.toStructured?", erased = [0], types(x1 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn to_structured_q<I: Value>(inst: I, v: Obj) -> Ex<Structured> {
    let j = Json::from_obj(Closure::from_obj(inst.into_obj()).apply1(v));
    structured_from_json_q(j)
}

/// The `_redArg` forms of the generic instances (their element instances as plain closures).
macro_rules! red_arg_inst {
    ($($(#[$doc:meta])* $name:ident = $full:ident($($a:ident),*);)*) => {$(
        $(#[$doc])*
        pub fn $name($($a: Obj),*) -> Obj {
            $full($(Value::from_obj($a)),*).into_obj()
        }
    )*};
}
red_arg_inst! {
    /// `instFromJsonArray._redArg inst`.
    #[lean_obj::lean_export("Lean.instFromJsonArray._redArg")] inst_from_json_array_red_arg = inst_from_json_array(inst);
    /// `instToJsonArray._redArg inst`.
    #[lean_obj::lean_export("Lean.instToJsonArray._redArg")] inst_to_json_array_red_arg = inst_to_json_array(inst);
    /// `instFromJsonList._redArg inst`.
    #[lean_obj::lean_export("Lean.instFromJsonList._redArg")] inst_from_json_list_red_arg = inst_from_json_list(inst);
    /// `instToJsonList._redArg inst`.
    #[lean_obj::lean_export("Lean.instToJsonList._redArg")] inst_to_json_list_red_arg = inst_to_json_list(inst);
    /// `instFromJsonOption._redArg inst`.
    #[lean_obj::lean_export("Lean.instFromJsonOption._redArg")] inst_from_json_option_red_arg = inst_from_json_option(inst);
    /// `instToJsonOption._redArg inst`.
    #[lean_obj::lean_export("Lean.instToJsonOption._redArg")] inst_to_json_option_red_arg = inst_to_json_option(inst);
    /// `instFromJsonProd._redArg ia ib`.
    #[lean_obj::lean_export("Lean.instFromJsonProd._redArg")] inst_from_json_prod_red_arg = inst_from_json_prod(ia, ib);
    /// `instToJsonProd._redArg ia ib`.
    #[lean_obj::lean_export("Lean.instToJsonProd._redArg")] inst_to_json_prod_red_arg = inst_to_json_prod(ia, ib);
    /// `instFromJsonNameMap._redArg inst`.
    #[lean_obj::lean_export("Lean.instFromJsonNameMap._redArg")] inst_from_json_name_map_red_arg = inst_from_json_name_map(inst);
    /// `instToJsonNameMap._redArg inst`.
    #[lean_obj::lean_export("Lean.instToJsonNameMap._redArg")] inst_to_json_name_map_red_arg = inst_to_json_name_map(inst);
}

// Lean/Data/Json/FromToJson/Extra.lean: `Std.TreeMap String α cmp` as a JSON object.

use lean_types::lean_std::data::d_tree_map::internal::def::{Impl, ImplApi, ImplView};

lean_obj::import! {
    pap fn tree_map_to_json_private_1_pap(alpha: Obj, inst: Obj) -> Closure =
        "l_Lean_instToJsonTreeMapStringCompare___private__1" / 3;
    pap fn tree_map_from_json_private_1_pap(alpha: Obj, cmp: Obj, inst: Obj) -> Closure =
        "l_Lean_instFromJsonTreeMapString___private__1" / 4;
}

/// `Impl.map (fun _ v => toJson v) t`: the same tree, each value through `inst`.
fn impl_map_to_json(t: &Impl<Obj, Obj>, inst: &Closure) -> Impl<Obj, Obj> {
    match t.view() {
        ImplView::Leaf => Impl::leaf(),
        ImplView::Inner { size, k, v, l, r } => Impl::inner(
            size.clone(),
            k.clone(),
            inst.apply1(v.clone()),
            impl_map_to_json(l, inst),
            impl_map_to_json(r, inst),
        ),
    }
}
/// `TreeMap.toJson map` (`_redArg`): the map's tree with its values encoded, as the object's.
fn tree_map_to_json_core(inst: Obj, map: Obj) -> Json {
    let t = Impl::<Obj, Obj>::from_obj(map);
    let mapped = impl_map_to_json(&t, &Closure::from_obj(inst));
    Json::obj_(Raw::from_obj(mapped.into_obj()))
}
/// `TreeMap.toJson`'s `fun _ => toJson`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.FromToJson.Extra.0.Lean.TreeMap.toJson._redArg._lam_0",
    boxed
)]
pub fn tree_map_to_json_lam_0(inst: Obj, _k: &Obj, v: Obj) -> Obj {
    Closure::from_obj(inst).apply1(v)
}
/// `instToJsonTreeMapStringCompare inst`: `⟨TreeMap.toJson⟩`.
fn inst_to_json_tree_map_core(inst: Obj) -> Obj {
    tree_map_to_json_private_1_pap(Obj::boxed(0), inst).into_obj()
}
/// `Ordering` as a closure returns it (its tag), for a comparator.
fn ordering_of(o: Obj) -> std::cmp::Ordering {
    match o.unbox() {
        Some(0) => std::cmp::Ordering::Less,
        Some(2) => std::cmp::Ordering::Greater,
        _ => std::cmp::Ordering::Equal,
    }
}
/// `TreeMap.fromJson?`'s fold step: `x.insert k <$> fromJson? v`, by `cmp`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.FromToJson.Extra.0.Lean.TreeMap.fromJson?._redArg._lam_0"
)]
pub fn tree_map_from_json_lam_0(inst: Obj, cmp: Obj, acc: Obj, k: Obj, v: Obj) -> Obj {
    let r: Ex<Obj> = Except::from_obj(Closure::from_obj(inst).apply1(v));
    match r.view() {
        ExceptView::Error { a0 } => Ex::<Obj>::error(a0.clone()).into_obj(),
        ExceptView::Ok { a0 } => {
            let cmp = Closure::from_obj(cmp);
            let c = |a: &Obj, b: &Obj| ordering_of(cmp.apply2(a.clone(), b.clone()));
            let t = slean_rt::containers::tree_map::raw::insert(&c, acc, k, a0.clone());
            Ex::<Obj>::ok(t).into_obj()
        }
    }
}
/// `TreeMap.fromJson? j` (`_redArg`): the object's fields decoded and inserted in key order.
fn tree_map_from_json_core(cmp: Obj, inst: Obj, j: Json) -> Ex<Obj> {
    let o = super::json::get_obj_q(j);
    let kvs = match o.view() {
        ExceptView::Error { a0 } => return Except::error(a0.clone()),
        ExceptView::Ok { a0 } => a0.clone(),
    };
    let (inst, cmp) = (Closure::from_obj(inst), Closure::from_obj(cmp));
    let c = |a: &Obj, b: &Obj| ordering_of(cmp.apply2(a.clone(), b.clone()));
    let mut acc = slean_rt::containers::tree_map::raw::empty();
    let mut fields: Vec<(Obj, Obj)> = Vec::new();
    slean_rt::containers::tree_map::raw::foldl(kvs.as_obj(), (), |(), k, v| {
        fields.push((k.clone(), v.clone()));
    });
    for (k, v) in fields {
        match from_json(&inst, Json::from_obj(v)) {
            Ok(a) => acc = slean_rt::containers::tree_map::raw::insert(&c, acc, k, a),
            Err(e) => return Except::error(LString::from_obj(e)),
        }
    }
    Except::ok(acc)
}
/// `instFromJsonTreeMapString inst`: `⟨TreeMap.fromJson?⟩`.
fn inst_from_json_tree_map_core(cmp: Obj, inst: Obj) -> Obj {
    tree_map_from_json_private_1_pap(Obj::boxed(0), cmp, inst).into_obj()
}
type StrTreeMap = TreeMap<LString, Obj>;
/// `TreeMap.toJson map`.
#[lean_obj::lean_export("_private.Lean.Data.Json.FromToJson.Extra.0.Lean.TreeMap.toJson", erased = [0])]
pub fn tree_map_to_json(inst: ToJson<Obj>, map: StrTreeMap) -> Json {
    tree_map_to_json_core(inst.into_obj(), map.into_obj())
}
/// `TreeMap.toJson._redArg inst map`.
#[lean_obj::lean_export("_private.Lean.Data.Json.FromToJson.Extra.0.Lean.TreeMap.toJson._redArg")]
pub fn tree_map_to_json_red_arg(inst: Obj, map: Obj) -> Obj {
    tree_map_to_json_core(inst, map).into_obj()
}
/// `instToJsonTreeMapStringCompare inst`.
#[lean_obj::lean_export("Lean.instToJsonTreeMapStringCompare", erased = [0])]
pub fn inst_to_json_tree_map(inst: ToJson<Obj>) -> ToJson<StrTreeMap> {
    Value::from_obj(inst_to_json_tree_map_core(inst.into_obj()))
}
/// `instToJsonTreeMapStringCompare._redArg inst`.
#[lean_obj::lean_export("Lean.instToJsonTreeMapStringCompare._redArg")]
pub fn inst_to_json_tree_map_red_arg(inst: Obj) -> Obj {
    inst_to_json_tree_map_core(inst)
}
/// `TreeMap.fromJson? j`.
#[lean_obj::lean_export("_private.Lean.Data.Json.FromToJson.Extra.0.Lean.TreeMap.fromJson?", erased = [0])]
pub fn tree_map_from_json_q(cmp: Obj, inst: FromJson<Obj>, j: Json) -> Ex<StrTreeMap> {
    Value::from_obj(tree_map_from_json_core(cmp, inst.into_obj(), j).into_obj())
}
/// `TreeMap.fromJson?._redArg cmp inst j`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Json.FromToJson.Extra.0.Lean.TreeMap.fromJson?._redArg"
)]
pub fn tree_map_from_json_q_red_arg(cmp: Obj, inst: Obj, j: Obj) -> Obj {
    tree_map_from_json_core(cmp, inst, Json::from_obj(j)).into_obj()
}
/// `instFromJsonTreeMapString inst`.
#[lean_obj::lean_export("Lean.instFromJsonTreeMapString", erased = [0])]
pub fn inst_from_json_tree_map(cmp: Obj, inst: FromJson<Obj>) -> FromJson<StrTreeMap> {
    Value::from_obj(inst_from_json_tree_map_core(cmp, inst.into_obj()))
}
/// `instFromJsonTreeMapString._redArg cmp inst`.
#[lean_obj::lean_export("Lean.instFromJsonTreeMapString._redArg")]
pub fn inst_from_json_tree_map_red_arg(cmp: Obj, inst: Obj) -> Obj {
    inst_from_json_tree_map_core(cmp, inst)
}
/// `Json.toStructured?._redArg inst v`.
#[lean_obj::lean_export("Lean.Json.toStructured?._redArg")]
pub fn to_structured_q_red_arg(inst: Obj, v: Obj) -> Obj {
    to_structured_q(inst, v).into_obj()
}
/// `instToJsonTreeMapStringCompare._private_1 map` (`TreeMap.toJson`).
#[lean_obj::lean_export("Lean.instToJsonTreeMapStringCompare._private_1", erased = [0])]
pub fn inst_to_json_tree_map_private_1(inst: ToJson<Obj>, map: StrTreeMap) -> Json {
    tree_map_to_json(inst, map)
}
/// `instToJsonTreeMapStringCompare._private_1._redArg inst map`.
#[lean_obj::lean_export("Lean.instToJsonTreeMapStringCompare._private_1._redArg")]
pub fn inst_to_json_tree_map_private_1_red_arg(inst: Obj, map: Obj) -> Obj {
    tree_map_to_json_red_arg(inst, map)
}
/// `instFromJsonTreeMapString._private_1 j` (`TreeMap.fromJson?`).
#[lean_obj::lean_export("Lean.instFromJsonTreeMapString._private_1", erased = [0])]
pub fn inst_from_json_tree_map_private_1(cmp: Obj, inst: FromJson<Obj>, j: Json) -> Ex<StrTreeMap> {
    tree_map_from_json_q(cmp, inst, j)
}
/// `instFromJsonTreeMapString._private_1._redArg cmp inst j`.
#[lean_obj::lean_export("Lean.instFromJsonTreeMapString._private_1._redArg")]
pub fn inst_from_json_tree_map_private_1_red_arg(cmp: Obj, inst: Obj, j: Obj) -> Obj {
    tree_map_from_json_q_red_arg(cmp, inst, j)
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "json_from_to/derived.rs"]
pub mod derived;
