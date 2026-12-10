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
pub fn empty() -> Raw {
    use lean_containers::TreeMapExt;
    Raw::from_obj(Tree::empty().into_obj())
}

/// `Lake.JsonObject.toJson obj`: `Json.obj` (constructor 5).
pub fn to_json(obj: Raw) -> Json {
    Json::from_obj(Obj::new_ctor(5, [obj.into_obj()], 0).finish())
}

/// `Lake.JsonObject.fromJson? json` (`Json.getObj?`).
pub fn from_json_q(json: Json) -> lean_types::init::prelude::Except<LString, Raw> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match json.as_obj().ctor() {
        Some(c) if c.tag() == 5 => Except::ok(Raw::cast_ref(c.field(0)).clone()),
        _ => Except::error(LString::new("object expected")),
    }
}

/// `Lake.JsonObject.contains obj prop`.
pub fn contains(obj: Raw, prop: LString) -> bool {
    tree_get(obj.obj(), prop.as_str()).is_some()
}

/// `Lake.JsonObject.insertJson obj prop val`.
pub fn insert_json(obj: Raw, prop: LString, val: Json) -> Raw {
    use lean_containers::TreeMapExt;
    let t = Tree::from_obj(obj.into_obj()).insert(str_cmp, prop, val.into_obj());
    Raw::from_obj(t.into_obj())
}

/// `Lake.JsonObject.erase obj prop`.
pub fn erase(obj: Raw, prop: &LString) -> Raw {
    use lean_containers::TreeMapExt;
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
pub fn json_object_inst_coe_json() -> Obj {
    coe_json_pap().into_obj()
}

/// `Lake.JsonObject.instFromJson`: `⟨JsonObject.fromJson?⟩`.
pub fn json_object_inst_from_json() -> Obj {
    from_json_pap().into_obj()
}

/// `Lake.JsonObject.instToJson`: `⟨JsonObject.toJson⟩`.
pub fn json_object_inst_to_json() -> Obj {
    to_json_pap().into_obj()
}
