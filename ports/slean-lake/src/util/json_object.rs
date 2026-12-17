//! Port of Lake's `Lake.Util.JsonObject` (`src/lake/Lake/Util/JsonObject.lean`): looking a
//! property up in a JSON object. Inserting (a tree map insertion) and the typed accessors are the
//! original's. Lake code is not under a heartbeat budget.
//!
//! A `JsonObject` is a `Std.TreeMap.Raw String Json compare`: an inner node is constructor 0 with
//! `size`, key, value, left and right; a leaf is boxed.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::lean::data::json::basic::Json;
use std::cmp::Ordering;

/// The value at `key` in a string-keyed tree map (`String`'s `compare` is the code point order,
/// which is the UTF-8 byte order).
pub(crate) fn tree_get<'a>(mut node: &'a Obj, key: &str) -> Option<&'a Obj> {
    while let Some(c) = node.ctor() {
        let k = LString::cast_ref(c.field(1)).as_str();
        match key.as_bytes().cmp(k.as_bytes()) {
            Ordering::Less => node = c.field(3),
            Ordering::Greater => node = c.field(4),
            Ordering::Equal => return Some(c.field(2)),
        }
    }
    None
}

/// `Lake.JsonObject.getJson? obj prop`.
#[lean_obj::lean_export("Lake.JsonObject.getJson?", boxed)]
pub fn get_json_q(
    obj: &lean_types::lean_std::data::tree_map::raw::basic::Raw<LString, Json>,
    prop: &LString,
) -> LOption<Obj> {
    LOption::from_option(tree_get(obj.obj(), prop.as_str()).cloned())
}

// ----- Building, inserting and erasing (lean-containers' tree map operations, which build the
// tree Lean's own do).

type Raw = lean_types::lean_std::data::tree_map::raw::basic::Raw<LString, Json>;
type Tree = lean_types::lean_std::data::tree_map::basic::TreeMap<LString, Obj>;

fn str_cmp(a: &LString, b: &LString) -> Ordering {
    a.as_str().as_bytes().cmp(b.as_str().as_bytes())
}

/// `Lake.JsonObject.empty`.
#[lean_obj::lean_export("Lake.JsonObject.empty", module = "Lake.Util.JsonObject")]
pub fn empty() -> Raw {
    use slean_rt::containers::TreeMapExt;
    Raw::from_obj(Tree::empty().into_obj())
}

/// `Lake.JsonObject.toJson obj`: `Json.obj` (constructor 5).
#[lean_obj::lean_export("Lake.JsonObject.toJson")]
pub fn to_json(obj: Raw) -> Json {
    Json::from_obj(Obj::new_ctor(5, [obj.into_obj()], 0).finish())
}

/// `Lake.JsonObject.fromJson? json` (`Json.getObj?`).
#[lean_obj::lean_export("Lake.JsonObject.fromJson?")]
pub fn from_json_q(json: Json) -> lean_types::init::prelude::Except<LString, Raw> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match json.as_obj().ctor() {
        Some(c) if c.tag() == 5 => Except::ok(Raw::cast_ref(c.field(0)).clone()),
        _ => Except::error(LString::new("object expected")),
    }
}

/// `Lake.JsonObject.contains obj prop`.
#[lean_obj::lean_export("Lake.JsonObject.contains", boxed)]
pub fn contains(obj: Raw, prop: LString) -> bool {
    tree_get(obj.obj(), prop.as_str()).is_some()
}

/// `Lake.JsonObject.insertJson obj prop val`.
#[lean_obj::lean_export("Lake.JsonObject.insertJson")]
pub fn insert_json(obj: Raw, prop: LString, val: Json) -> Raw {
    use slean_rt::containers::TreeMapExt;
    let t = Tree::from_obj(obj.into_obj()).insert(str_cmp, prop, val.into_obj());
    Raw::from_obj(t.into_obj())
}

/// `Lake.JsonObject.erase obj prop`.
#[lean_obj::lean_export("Lake.JsonObject.erase", boxed)]
pub fn erase(obj: Raw, prop: &LString) -> Raw {
    use slean_rt::containers::TreeMapExt;
    let t = Tree::from_obj(obj.into_obj()).erase(str_cmp, prop);
    Raw::from_obj(t.into_obj())
}

// ----- Typed lookups (`get`, `get?`: generic in `FromJson`, inlined at their callers) for Rust
// callers, the value decoded by `dec`; with the decoders of the instances they use.

/// `JsonObject.fromJson? j` (`Json.getObj?`): the object's tree.
pub(crate) fn json_object(j: &Json) -> Result<Obj, String> {
    match j.as_obj().ctor() {
        Some(c) if c.tag() == 5 => Ok(c.field(0).clone()),
        _ => Err("object expected".to_string()),
    }
}

/// `Json.getNat?`: a number with a non-negative mantissa and no exponent.
pub(crate) fn json_nat(j: &Obj) -> Result<lean_obj::Nat, String> {
    if let Some(c) = j.ctor().filter(|c| c.tag() == 2) {
        let n = c.field(0).ctor().expect("a JsonNumber is a structure");
        let (m, e) = (
            lean_obj::Int::cast_ref(n.field(0)),
            lean_obj::Nat::cast_ref(n.field(1)),
        );
        if e.is_zero() && *m >= lean_obj::Int::from_i64(0) {
            return Ok(m.to_nat());
        }
    }
    Err("Natural number expected".to_string())
}

/// `Json.getStr?`.
pub(crate) fn json_str(j: &Obj) -> Result<LString, String> {
    match j.ctor() {
        Some(c) if c.tag() == 3 => Ok(LString::cast_ref(c.field(0)).clone()),
        _ => Err("String expected".to_string()),
    }
}

/// `obj.get? prop` (through `FromJson (Option α)`: a JSON `null` is `none`); a decoding error is
/// prefixed with the property.
pub(crate) fn get_q_with<T>(
    obj: &Obj,
    prop: &str,
    dec: impl FnOnce(&Obj) -> Result<T, String>,
) -> Result<Option<T>, String> {
    match tree_get(obj, prop) {
        None => Ok(None),
        Some(v) if v.unbox() == Some(0) => Ok(None),
        Some(v) => dec(v).map(Some).map_err(|e| format!("{prop}: {e}")),
    }
}

/// `obj.get prop`.
pub(crate) fn get_with<T>(
    obj: &Obj,
    prop: &str,
    dec: impl FnOnce(&Obj) -> Result<T, String>,
) -> Result<T, String> {
    match tree_get(obj, prop) {
        None => Err(format!("property not found: {prop}")),
        Some(v) => dec(v).map_err(|e| format!("{prop}: {e}")),
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn coe_json_pap() -> lean_obj::closure::Closure = "l_Lake_JsonObject_instCoeJson___lam__0" / 1;
    pap fn from_json_pap() -> lean_obj::closure::Closure = "l_Lake_JsonObject_fromJson_x3f" / 1;
    pap fn to_json_pap() -> lean_obj::closure::Closure = "l_Lake_JsonObject_toJson" / 1;
}

/// `Lake.JsonObject.instCoeJson`: `⟨Json.obj⟩`.
#[lean_obj::lean_export("Lake.JsonObject.instCoeJson", module = "Lake.Util.JsonObject")]
pub fn json_object_inst_coe_json() -> Obj {
    coe_json_pap().into_obj()
}

/// `Lake.JsonObject.instFromJson`: `⟨JsonObject.fromJson?⟩`.
#[lean_obj::lean_export("Lake.JsonObject.instFromJson", module = "Lake.Util.JsonObject")]
pub fn json_object_inst_from_json() -> Obj {
    from_json_pap().into_obj()
}

/// `Lake.JsonObject.instToJson`: `⟨JsonObject.toJson⟩`.
#[lean_obj::lean_export("Lake.JsonObject.instToJson", module = "Lake.Util.JsonObject")]
pub fn json_object_inst_to_json() -> Obj {
    to_json_pap().into_obj()
}

// ----- The instance-parameterized accessors (`[ToJson α]`, `[FromJson α]`): the instance is
// the method's closure.

use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::lean::data::json::from_to_json::basic::{FromJson, ToJson};

fn apply1(f: &Obj, a: Obj) -> Obj {
    lean_obj::closure::Closure::cast_ref(f).apply(vec![a])
}

/// `fromJson? val |>.mapError (s!"{prop}: {·}")`, then `k` on the value.
fn decode_prop(
    inst: &FromJson<Obj>,
    prop: &LString,
    val: Obj,
    k: impl Fn(Obj) -> Obj,
) -> Except<LString, Obj> {
    let r = apply1(inst.as_obj(), val);
    let c = r.ctor().expect("an Except");
    if c.tag() == 0 {
        let e = LString::cast_ref(c.field(0));
        Except::error(LString::new(&format!("{}: {}", prop.as_str(), e.as_str())))
    } else {
        Except::ok(k(c.field(0).clone()))
    }
}

/// `Lake.JsonObject.mk val`: the tree itself.
#[lean_obj::lean_export("Lake.JsonObject.mk", boxed)]
pub fn mk(val: &Raw) -> Raw {
    val.clone()
}

/// `Lake.JsonObject.get obj prop`: the property decoded, else `property not found: prop`.
#[lean_obj::lean_export("Lake.JsonObject.get", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn get(inst: FromJson<Obj>, obj: &Raw, prop: LString) -> Except<LString, Obj> {
    match get_json_q(obj, &prop).get() {
        None => Except::error(LString::new(&format!(
            "property not found: {}",
            prop.as_str()
        ))),
        Some(val) => decode_prop(&inst, &prop, val.clone(), |v| v),
    }
}

/// `Lake.JsonObject.getAs α obj prop`: `obj.get prop`.
#[lean_obj::lean_export("Lake.JsonObject.getAs", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn get_as(inst: FromJson<Obj>, obj: &Raw, prop: LString) -> Except<LString, Obj> {
    get(inst, obj, prop)
}

/// `Lake.JsonObject.get? obj prop`: the property decoded at `Option α` if present (a `null`
/// value is `none`), errors prefixed with the property.
#[lean_obj::lean_export("Lake.JsonObject.get?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn get_q(inst: FromJson<Obj>, obj: &Raw, prop: LString) -> Except<LString, LOption<Obj>> {
    match get_json_q(obj, &prop).get() {
        None => Except::ok(LOption::none()),
        Some(val) => {
            let r = slean_lean::data::data::json_from_to::option_from_json_q(
                inst,
                Json::from_obj(val.clone()),
            );
            match r.as_obj().ctor() {
                Some(c) if c.tag() == 0 => {
                    let e = LString::cast_ref(c.field(0));
                    Except::error(LString::new(&format!("{}: {}", prop.as_str(), e.as_str())))
                }
                _ => Except::from_obj(r.into_obj()),
            }
        }
    }
}

/// `Lake.JsonObject.getAs? α obj prop`: `obj.get? prop`.
#[lean_obj::lean_export("Lake.JsonObject.getAs?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3), red_arg_boxed)]
pub fn get_as_q(inst: FromJson<Obj>, obj: &Raw, prop: LString) -> Except<LString, LOption<Obj>> {
    get_q(inst, obj, prop)
}

/// `Lake.JsonObject.insert obj prop val`: `obj.insertJson prop (toJson val)`.
#[lean_obj::lean_export("Lake.JsonObject.insert", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn insert(inst: ToJson<Obj>, obj: Raw, prop: LString, val: Obj) -> Raw {
    insert_json(obj, prop, Json::from_obj(apply1(inst.as_obj(), val)))
}

/// `Lake.JsonObject.insertSome obj prop val?`: the value inserted when there is one.
#[lean_obj::lean_export("Lake.JsonObject.insertSome", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn insert_some(inst: ToJson<Obj>, obj: Raw, prop: LString, val: LOption<Obj>) -> Raw {
    match val.get() {
        Some(v) => insert(inst, obj, prop, v.clone()),
        None => obj,
    }
}

/// `Lake.JsonObject.instCoeJson._lam_0`: `Json.obj`.
#[lean_obj::lean_export("Lake.JsonObject.instCoeJson._lam_0")]
pub fn json_object_inst_coe_json_lam_0(o: Obj) -> Obj {
    Obj::new_ctor(5, [o], 0).finish()
}

/// `Lake.JsonObject.getD obj prop default` (`@[macro_inline]`): the decoded property, or
/// `default` if it is missing or null.
pub fn get_d(inst: FromJson<Obj>, obj: &Raw, prop: LString, default: Obj) -> Obj {
    let r = get_q(inst, obj, prop).into_obj();
    let c = r.ctor().expect("an Except");
    if c.tag() == 0 {
        return r.clone();
    }
    let v = match c.field(0).ctor() {
        Some(s) => s.field(0).clone(),
        None => default,
    };
    Obj::new_ctor(1, [v], 0).finish()
}
