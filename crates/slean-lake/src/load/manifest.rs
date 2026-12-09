//! Port of Lake's `Lake.Load.Manifest` (`src/lake/Lake/Load/Manifest.lean`): writing a
//! package's manifest and its entries as JSON. Reading them (the JSON decoders, `load`,
//! `loadEntries`) is the original's. Lake code is not under a heartbeat budget.
//!
//! A `PackageEntry` holds `name`, `scope`, `configFile`, `manifestFile?` and `src` (fields 0–4)
//! and the `inherited` byte; its `src` is 0 `path dir` (with the `copy` byte) or 1 `git url rev
//! inputRev? subDir?`. A `Manifest` holds `name`, `lakeDir`, `packagesDir?` and `packages` and
//! the `fixedToolchain` byte. `Json`: 0 `null` (boxed), 1 `bool` (a byte), 3 `str`, 4 `arr`.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::{ListApi, OptionApi, ProdApi};
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::json::basic::Json;
use lean_types::{List, Option as LOption, Prod};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn byte(o: &Obj) -> bool {
    o.ctor().expect("a structure").u8(0) != 0
}

fn json_str(s: &str) -> Obj {
    Obj::new_ctor(3, [LString::new(s).into_obj()], 0).finish()
}

fn json_bool(b: bool) -> Obj {
    Obj::new_ctor(1, [], 1).u8(0, b as u8).finish()
}

/// `toJson` of a `Name`: its escaped string.
fn json_name(n: &Obj) -> Obj {
    let s = lean_calls::init::data::to_string::name::to_string(Name::cast_ref(n).clone(), true);
    Obj::new_ctor(3, [s.into_obj()], 0).finish()
}

/// Lake's `toJson` of a `FilePath`: `mkRelPathString`.
fn json_path(p: &Obj) -> Obj {
    let s = FilePath::cast_ref(p).to_string();
    let s = if cfg!(windows) {
        s.as_str().replace('\\', "/")
    } else {
        s.as_str().to_string()
    };
    json_str(&s)
}

/// `toJson` of an `Option`: `null` or the value's.
fn json_opt(o: &Obj, f: impl Fn(&Obj) -> Obj) -> Obj {
    match LOption::<Obj>::cast_ref(o).get() {
        Some(v) => f(v),
        None => Obj::boxed(0),
    }
}

/// `Json.mkObj fields`.
fn mk_obj(fields: Vec<(&str, Obj)>) -> Obj {
    let fields: Vec<Prod<LString, Json>> = fields
        .into_iter()
        .map(|(k, v)| Prod::new(LString::new(k), Json::from_obj(v)))
        .collect();
    lean_calls::lean::data::json::basic::mk_obj(&List::from_vec(fields)).into_obj()
}

fn entry_json(e: &Obj) -> Obj {
    let mut fields = vec![
        ("name", json_name(field(e, 0))),
        ("scope", json_str(LString::cast_ref(field(e, 1)).as_str())),
        ("configFile", json_path(field(e, 2))),
        ("manifestFile", json_opt(field(e, 3), json_path)),
        ("inherited", json_bool(byte(e))),
    ];
    let src = field(e, 4);
    let c = src.ctor().expect("a PackageEntrySrc");
    if c.tag() == 0 {
        fields.insert(0, ("type", json_str("path")));
        fields.push(("dir", json_path(c.field(0))));
        fields.push(("copy", json_bool(c.u8(0) != 0)));
    } else {
        fields.insert(0, ("type", json_str("git")));
        fields.push(("url", json_str(LString::cast_ref(c.field(0)).as_str())));
        fields.push(("rev", json_str(LString::cast_ref(c.field(1)).as_str())));
        let s = |o: &Obj| json_str(LString::cast_ref(o).as_str());
        fields.push(("inputRev", json_opt(c.field(2), s)));
        fields.push(("subDir", json_opt(c.field(3), json_path)));
    }
    mk_obj(fields)
}

/// `Lake.PackageEntry.toJson`.
pub fn package_entry_to_json(e: Obj) -> Json {
    Json::from_obj(entry_json(&e))
}

/// `toJson Manifest.version`: the manifest format `1.3.0`.
fn version_json() -> Obj {
    json_str("1.3.0")
}

fn entries_json(entries: &LArray<Obj>) -> Obj {
    let v: Vec<Obj> = entries.iter().map(entry_json).collect();
    Obj::new_ctor(4, [LArray::from_vec(v).into_obj()], 0).finish()
}

fn manifest_json(m: &Obj) -> Obj {
    mk_obj(vec![
        ("version", version_json()),
        ("fixedToolchain", json_bool(byte(m))),
        ("name", json_name(field(m, 0))),
        ("lakeDir", json_path(field(m, 1))),
        ("packagesDir", json_opt(field(m, 2), json_path)),
        (
            "packages",
            entries_json(LArray::<Obj>::cast_ref(field(m, 3))),
        ),
    ])
}

/// `Lake.Manifest.toJson`.
pub fn manifest_to_json(m: Obj) -> Json {
    Json::from_obj(manifest_json(&m))
}

/// `Json.pretty j` and a final newline, written to `file`.
fn write_json(file: &FilePath, j: Obj) -> Result<(), IoError> {
    let s = lean_calls::lean::data::json::printer::pretty(Json::from_obj(j), &Nat::from_u64(80));
    let s = LString::new(&format!("{}\n", s.as_str()));
    lean_calls::init::system::io::write_file(file, &s).map(|_| ())
}

/// `Lake.Manifest.save self manifestFile`.
pub fn manifest_save(m: Obj, file: &FilePath) -> Result<(), IoError> {
    write_json(file, manifest_json(&m))
}

/// `Lake.Manifest.saveEntries file entries`: the entries under the format's `schemaVersion`.
pub fn manifest_save_entries(file: &FilePath, entries: LArray<Obj>) -> Result<(), IoError> {
    let j = mk_obj(vec![
        ("schemaVersion", version_json()),
        ("packages", entries_json(&entries)),
    ]);
    write_json(file, j)
}
