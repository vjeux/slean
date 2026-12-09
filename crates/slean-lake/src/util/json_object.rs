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
