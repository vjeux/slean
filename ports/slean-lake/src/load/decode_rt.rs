//! The runtime of Lake's generated configuration TOML decoders (`gen/decoders.rs`, spec 016
//! FR51): a table's items in order (`RBDict.foldM`), the field a key names, and
//! `decodeFieldCore`'s step over the instance objects the elaborated `ConfigTomlInfo`s name
//! (`src/lake/Lake/Load/Toml.lean`, Copyright (c) 2024 Mac Malone, Apache 2.0).

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, NameView};

/// The one-component name `` `s `` (a name literal of an elaborated instance term).
pub use crate::cli::encode_rt::name;

fn apply(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// A table's entries in insertion order (`RBDict.items`, which `RBDict.foldM` walks).
pub fn items(t: &Obj) -> Vec<(Obj, Obj)> {
    let items = t.ctor().expect("a TOML table").field(0).clone();
    LArray::<Obj>::from_obj(items)
        .iter()
        .map(|p| {
            let c = p.ctor().expect("a key and its value");
            (c.field(0).clone(), c.field(1).clone())
        })
        .collect()
}

/// The field a key names: a one-component name's string (`fieldInfos.find? key` matches only
/// those), else none.
pub fn key(k: &Obj) -> Option<String> {
    match Name::cast_ref(k).view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            Some(str.as_str().to_string())
        }
        _ => None,
    }
}

/// `decodeFieldCore`: `v` decoded with `dec` (a `DecodeToml` instance, `Value → EDecodeM α`); on
/// success the field set with `field`'s `ConfigProj.set`, on failure `cfg` kept, the errors in
/// `es` either way.
pub fn decode_set(dec: Obj, field: Obj, v: Obj, cfg: Obj, es: &mut Obj) -> Obj {
    let r = apply(&dec, vec![v, std::mem::replace(es, Obj::boxed(0))]);
    let c = r.ctor().expect("an EStateM.Result");
    *es = c.field(1).clone();
    if c.tag() == 0 {
        let set = field.ctor().expect("a ConfigProj").field(1).clone();
        apply(&set, vec![c.field(0).clone(), cfg])
    } else {
        cfg
    }
}

/// A custom `DecodeField` instance's function (`Table → Value → σ → DecodeM σ`, which cannot
/// fail: `EStateM Empty …`).
pub fn decode_custom(f: Obj, t: &Obj, v: Obj, cfg: Obj, es: &mut Obj) -> Obj {
    let r = apply(
        &f,
        vec![t.clone(), v, cfg, std::mem::replace(es, Obj::boxed(0))],
    );
    let c = r.ctor().expect("an EStateM.Result");
    *es = c.field(1).clone();
    c.field(0).clone()
}

/// `EStateM.Result.ok cfg es`.
pub fn ok(cfg: Obj, es: Obj) -> Obj {
    Obj::new_ctor(0, [cfg, es], 0).finish()
}
