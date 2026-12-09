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
