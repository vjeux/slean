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
#[lean_obj::lean_export("Lake.ModuleOutputDescrs.oleanParts")]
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
#[lean_obj::lean_export("Lake.ModuleOutputArtifacts.descrs")]
pub fn descrs(arts: Obj) -> Obj {
    let arts = &arts;
    let c = arts.ctor().expect("a ModuleOutputArtifacts is a structure");
    let fields: [Obj; 9] = std::array::from_fn(|i| {
        let f = c.field(i);
        if i == 0 || i == 3 || i == 6 {
            descr(f)
        } else {
            LOption::from_option(opt(f).get().map(descr)).into_obj()
        }
    });
    Obj::new_ctor(0, fields, 1).u8(0, c.u8(0)).finish()
}

/// `Lake.ModuleOutputDescrs.toJson self`: `{"m": isModule, "o": oleanParts, "i": ilean, "c": c}`
/// with `rs`, `r`, `b` and `l` for the IR signature, IR, bitcode and archive when present.
#[lean_obj::lean_export("Lake.ModuleOutputDescrs.toJson")]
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
    for (key, i) in [("rs", 4), ("r", 5)] {
        if let Some(x) = LOption::<Obj>::cast_ref(c.field(i)).get() {
            obj = jo::insert_json(obj, lean_obj::LString::new(key), descr(x));
        }
    }
    obj = jo::insert_json(obj, lean_obj::LString::new("c"), descr(c.field(6)));
    for (key, i) in [("b", 7), ("l", 8)] {
        if let Some(x) = LOption::<Obj>::cast_ref(c.field(i)).get() {
            obj = jo::insert_json(obj, lean_obj::LString::new(key), descr(x));
        }
    }
    jo::to_json(obj)
}

/// `Lake.ModuleOutputDescrs.fromJson? val`: the descriptions from `{"m"?, "o", "i", "rs"?, "r"?,
/// "c"?, "b"?, "l"?}` (`JsonObject.get`/`get?`, whose errors name the property), with at least
/// one `o` hash (the `.olean`, then the server and private ones). `m` defaults to whether there
/// is more than one `o` hash.
#[lean_obj::lean_export("Lake.ModuleOutputDescrs.fromJson?")]
pub fn module_output_descrs_from_json_q(
    val: lean_types::lean::data::json::basic::Json,
) -> lean_types::init::prelude::Except<lean_obj::LString, Obj> {
    use crate::util::json_object as jo;
    use lean_obj::LString;
    use lean_types::init::prelude::{Except, ExceptApi};
    use lean_types::lean::data::json::basic::Json;
    fn except<T: Value>(r: T) -> Result<Obj, LString> {
        let c = r.as_obj().ctor().expect("an Except");
        if c.tag() == 0 {
            Err(LString::cast_ref(c.field(0)).clone())
        } else {
            Ok(c.field(0).clone())
        }
    }
    fn descr(j: Json) -> Result<Obj, LString> {
        except(crate::config::artifact::artifact_descr_from_json_q(j))
    }
    fn tagged<T>(prop: &str, r: Result<T, LString>) -> Result<T, LString> {
        r.map_err(|e| LString::new(&format!("{prop}: {}", e.as_str())))
    }
    let run = || -> Result<Obj, LString> {
        let obj = match except(jo::from_json_q(val))
            .map(lean_types::lean_std::data::tree_map::raw::basic::Raw::<LString, Json>::from_obj)
        {
            Ok(o) => o,
            Err(e) => return Err(e),
        };
        let get = |prop: &str| {
            jo::get_json_q(&obj, &LString::new(prop))
                .get()
                .map(|j| Json::from_obj(j.clone()))
        };
        // `obj.get "o" : Array ArtifactDescr`.
        let o = match get("o") {
            None => return Err(LString::new("property not found: o")),
            Some(j) => tagged(
                "o",
                match j.as_obj().ctor() {
                    Some(c) if c.tag() == 4 => LArray::<Obj>::cast_ref(c.field(0))
                        .iter()
                        .map(|x| descr(Json::from_obj(x.clone())))
                        .collect::<Result<Vec<Obj>, LString>>(),
                    _ => {
                        let s = slean_lean::data::data::json::pretty(
                            j.clone(),
                            &lean_obj::Nat::from_u64(80),
                        );
                        Err(LString::new(&format!(
                            "expected JSON array, got '{}'",
                            s.as_str()
                        )))
                    }
                },
            )?,
        };
        let Some(olean) = o.first().cloned() else {
            return Err(LString::new("expected at least one 'o' (.olean) hash"));
        };
        // `obj.get? "m" : Option Bool` (a JSON `null` is `none`).
        let m = match get("m") {
            None => None,
            Some(j) => match j.as_obj().ctor() {
                None if j.as_obj().unbox() == Some(0) => None,
                Some(c) if c.tag() == 1 => Some(c.u8(0) != 0),
                _ => return Err(LString::new("m: Bool expected")),
            },
        };
        let is_module = m.unwrap_or(o.len() > 1);
        let ilean = match get("i") {
            None => return Err(LString::new("property not found: i")),
            Some(j) => tagged("i", descr(j))?,
        };
        // `obj.get? p : Option ArtifactDescr`.
        let opt = |prop: &str| -> Result<Obj, LString> {
            match get(prop) {
                None => Ok(Obj::boxed(0)),
                Some(j) if j.as_obj().unbox() == Some(0) => Ok(Obj::boxed(0)),
                Some(j) => tagged(prop, descr(j)).map(|d| Obj::new_ctor(1, [d], 0).finish()),
            }
        };
        let (rs, r) = (opt("rs")?, opt("r")?);
        let c = match get("c") {
            None => return Err(LString::new("property not found: c")),
            Some(j) => tagged("c", descr(j))?,
        };
        let (b, l) = (opt("b")?, opt("l")?);
        let some = |x: Option<&Obj>| {
            x.map_or(Obj::boxed(0), |d| Obj::new_ctor(1, [d.clone()], 0).finish())
        };
        Ok(Obj::new_ctor(
            0,
            [olean, some(o.get(1)), some(o.get(2)), ilean, rs, r, c, b, l],
            1,
        )
        .u8(0, u8::from(is_module))
        .finish())
    };
    match run() {
        Ok(d) => Except::ok(d),
        Err(e) => Except::error(e),
    }
}
