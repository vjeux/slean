//! Port of Lake's `Lake.Build.ModuleArtifacts` (`src/lake/Lake/Build/ModuleArtifacts.lean`): a
//! module's output descriptions. Their JSON encoding and decoding are the original's. Lake code
//! is not under a heartbeat budget.
//!
//! `ModuleOutputDescrs` and `ModuleOutputArtifacts` hold `olean`, `oleanServer?`,
//! `oleanPrivate?`, `ilean`, `irSig?`, `ir?`, `c?`, `bc?`, `ltar?` (fields 0–8) and the
//! `isModule` byte; an `Artifact`'s description is its field 0.

#![forbid(unsafe_code)]

use lean_obj::{LArray, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;

fn opt(o: &Obj) -> &LOption<Obj> {
    LOption::<Obj>::cast_ref(o)
}

/// `Lake.ModuleOutputDescrs.oleanParts`: the `.olean`, then the server and private parts present.
pub fn olean_parts(d: Obj) -> LArray<Obj> {
    let d = &d;
    let c = d.ctor().expect("a ModuleOutputDescrs is a structure");
    let mut v = vec![c.field(0).clone()];
    for i in [1, 2] {
        if let Some(x) = opt(c.field(i)).get() {
            v.push(x.clone());
        }
    }
    LArray::from_vec(v)
}

/// The description of an artifact (its `toArtifactDescr`).
fn descr(a: &Obj) -> Obj {
    a.ctor()
        .expect("an Artifact is a structure")
        .field(0)
        .clone()
}

/// `Lake.ModuleOutputArtifacts.descrs`: each artifact's description, in the same structure.
pub fn descrs(arts: Obj) -> Obj {
    let arts = &arts;
    let c = arts.ctor().expect("a ModuleOutputArtifacts is a structure");
    let fields: [Obj; 9] = std::array::from_fn(|i| {
        let f = c.field(i);
        if i == 0 || i == 3 {
            descr(f)
        } else {
            LOption::from_option(opt(f).get().map(descr)).into_obj()
        }
    });
    Obj::new_ctor(0, fields, 1).u8(0, c.u8(0)).finish()
}

/// `Lake.ModuleOutputDescrs.toJson self`: `{"m": isModule, "o": oleanParts, "i": ilean}` with
/// `rs`, `r`, `c`, `b` and `l` for the IR signature, IR, C, bitcode and archive when present.
pub fn module_output_descrs_to_json(d: Obj) -> lean_types::lean::data::json::basic::Json {
    use crate::util::json_object as jo;
    use lean_types::lean::data::json::basic::Json;
    let c = d.ctor().expect("a ModuleOutputDescrs");
    let descr = |o: &Obj| crate::config::artifact::artifact_descr_to_json(o.clone());
    let mut obj = jo::empty();
    let no: [Obj; 0] = [];
    let m = Json::from_obj(Obj::new_ctor(1, no, 1).u8(0, c.u8(0)).finish());
    obj = jo::insert_json(obj, lean_obj::LString::new("m"), m);
    let parts: Vec<Obj> = olean_parts(d.clone())
        .iter()
        .map(|p| descr(p).into_obj())
        .collect();
    obj = jo::insert_json(
        obj,
        lean_obj::LString::new("o"),
        Json::from_obj(Obj::new_ctor(4, [LArray::from_vec(parts).into_obj()], 0).finish()),
    );
    obj = jo::insert_json(obj, lean_obj::LString::new("i"), descr(c.field(3)));
    for (key, i) in [("rs", 4), ("r", 5), ("c", 6), ("b", 7), ("l", 8)] {
        if let Some(x) = LOption::<Obj>::cast_ref(c.field(i)).get() {
            obj = jo::insert_json(obj, lean_obj::LString::new(key), descr(x));
        }
    }
    jo::to_json(obj)
}
