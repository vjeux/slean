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
    let s = slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::cast_ref(n).clone(),
        true,
    );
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
    slean_lean::data::data::json::mk_obj(&List::from_vec(fields)).into_obj()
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
#[lean_obj::lean_export("Lake.PackageEntry.toJson")]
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
#[lean_obj::lean_export("Lake.Manifest.toJson")]
pub fn manifest_to_json(m: Obj) -> Json {
    Json::from_obj(manifest_json(&m))
}

/// `Json.pretty j` and a final newline, written to `file`.
fn write_json(file: &FilePath, j: Obj) -> Result<(), IoError> {
    let s = slean_lean::data::data::json::pretty(Json::from_obj(j), &Nat::from_u64(80));
    let s = LString::new(&format!("{}\n", s.as_str()));
    slean_init::system::init::system::io::write_file(file, &s).map(|_| ())
}

/// `Lake.Manifest.save self manifestFile`.
#[lean_obj::lean_export("Lake.Manifest.save", io, boxed)]
pub fn manifest_save(m: Obj, file: &FilePath) -> Result<(), IoError> {
    write_json(file, manifest_json(&m))
}

/// `Lake.Manifest.saveEntries file entries`: the entries under the format's `schemaVersion`.
#[lean_obj::lean_export("Lake.Manifest.saveEntries", io, boxed)]
pub fn manifest_save_entries(file: &FilePath, entries: LArray<Obj>) -> Result<(), IoError> {
    let j = mk_obj(vec![
        ("schemaVersion", version_json()),
        ("packages", entries_json(&entries)),
    ]);
    write_json(file, j)
}

// ----- Reading a manifest (`Manifest.fromJson?`, `Manifest.getVersion`, `Manifest.getPackages`).

use crate::util::json_object::tree_get;
use lean_obj::Int;
use lean_types::init::prelude::{Except, ExceptApi, ExceptView, NameApi};
use lean_types::lean_std::data::tree_map::raw::basic::Raw;

/// `Manifest.getPackages ver obj` (private): `packages` decoded as manifest 0.6.0 entries
/// (`PackageEntryV6`, each made current by `PackageEntry.ofV6`) below version 0.7.0, else as
/// current entries (`PackageEntry.fromJson?`): `obj.getD "packages" #[]`, so a missing or `null`
/// property is no entry, and an error (an element's, or `expected JSON array, got '…'`) reads
/// `packages: …`.
fn get_packages(ver: &Obj, obj: &Obj) -> Decoded<LArray<Obj>> {
    static V0_7: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        let core = sem_ver_core(Nat::from_u64(0), Nat::from_u64(7), Nat::from_u64(0));
        Obj::new_ctor(0, [core, LString::new("").into_obj()], 0).finish()
    });
    let v6 = matches!(
        crate::util::version::std_ver_compare(ver, V0_7.get()),
        lean_types::init::data::ord::basic::Ordering::Lt
    );
    let packages = match tree_get(obj, "packages") {
        None => return Ok(LArray::new()),
        Some(j) if is_null(j) => return Ok(LArray::new()),
        Some(j) => j,
    };
    let elems = match packages.ctor() {
        Some(c) if c.tag() == 4 => LArray::<Obj>::cast_ref(c.field(0)).clone(),
        _ => {
            return Err(format!(
                "packages: expected JSON array, got '{}'",
                pretty(packages)
            ));
        }
    };
    let mut entries = Vec::with_capacity(elems.len());
    for e in elems.iter() {
        let entry = if v6 {
            let r = ::lean_types::lake::load::manifest::private_lake_load_manifest_0_lake_inst_from_json_package_entry_v6_from_json::<::slean_lean::data::derive_rt::Rt>(
                Json::from_obj(e.clone()),
            );
            match r.view() {
                ExceptView::Ok { a0 } => a0.clone(),
                ExceptView::Error { a0 } => return Err(format!("packages: {}", a0.as_str())),
            }
        } else {
            decode_entry(e).map_err(|m| format!("packages: {m}"))?
        };
        entries.push(entry);
    }
    if v6 {
        entries = entries.iter().map(package_entry_of_v6).collect();
    }
    Ok(LArray::from_vec(entries))
}

/// `Lake.Manifest.getPackages ver obj` (private).
#[lean_obj::lean_export("_private.Lake.Load.Manifest.0.Lake.Manifest.getPackages", boxed)]
pub fn manifest_get_packages(ver: &Obj, obj: &Raw<LString, Json>) -> Except<LString, LArray<Obj>> {
    match get_packages(ver, obj.obj()) {
        Ok(es) => Except::ok(es),
        Err(e) => Except::error(LString::new(&e)),
    }
}

type Decoded<T> = Result<T, String>;

/// `toString` of a `Json` (`Json.pretty` at width 80).
fn pretty(j: &Obj) -> String {
    let s = slean_lean::data::data::json::pretty(Json::from_obj(j.clone()), &Nat::from_u64(80));
    s.as_str().to_string()
}

fn is_null(j: &Obj) -> bool {
    j.is_scalar() && j.unbox() == Some(0)
}

fn str_of(j: &Obj) -> Decoded<LString> {
    let r = slean_lean::data::data::json::get_str_q(Json::from_obj(j.clone()));
    match r.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    }
}

/// `Name.fromJson?`: `[anonymous]`, else a non-anonymous `String.toName`.
fn name_of(j: &Obj) -> Decoded<Obj> {
    let s = str_of(j)?;
    if s.as_str() == "[anonymous]" {
        return Ok(Name::anonymous().into_obj());
    }
    let n = slean_init::core_data::init::meta::defs::string_to_name(s);
    if matches!(n.view(), lean_types::init::prelude::NameView::Anonymous) {
        return Err(format!("expected a `Name`, got '{}'", pretty(j)));
    }
    Ok(n.into_obj())
}

fn bool_of(j: &Obj) -> Decoded<Obj> {
    match j.ctor() {
        Some(c) if c.tag() == 1 => Ok(Obj::boxed(c.u8(0) as usize)),
        _ => Err("Bool expected".to_string()),
    }
}

fn path_of(j: &Obj) -> Decoded<Obj> {
    Ok(str_of(j)?.into_obj())
}

/// `obj.get? prop` of an optional value (`null` is none), errors prefixed by `prop: `.
fn get_opt(obj: &Obj, prop: &str, decode: fn(&Obj) -> Decoded<Obj>) -> Decoded<Option<Obj>> {
    match tree_get(obj, prop) {
        None => Ok(None),
        Some(v) if is_null(v) => Ok(None),
        Some(v) => decode(v).map(Some).map_err(|e| format!("{prop}: {e}")),
    }
}

fn sem_ver_core(major: Nat, minor: Nat, patch: Nat) -> Obj {
    Obj::new_ctor(0, [major.into_obj(), minor.into_obj(), patch.into_obj()], 0).finish()
}

/// `Manifest.getVersion`: `version` (else `schemaVersion`) as a natural number (a `0.n.0`) or
/// a version string, of major version at most 1 and at least `0.5.0`.
fn get_version(obj: &Obj) -> Decoded<Obj> {
    let Some(ver) = tree_get(obj, "version").or_else(|| tree_get(obj, "schemaVersion")) else {
        return Err("property not found: schemaVersion".to_string());
    };
    let invalid = || {
        format!(
            "invalid version '{}'; you may need to update your 'lean-toolchain'",
            pretty(ver)
        )
    };
    let core = match ver.ctor() {
        Some(c) if c.tag() == 2 => {
            let n = c.field(0).ctor().expect("a JsonNumber");
            let (mantissa, exponent) = (Int::cast_ref(n.field(0)), Nat::cast_ref(n.field(1)));
            if *mantissa != Int::of_nat(&mantissa.to_nat()) || !exponent.is_zero() {
                return Err(invalid());
            }
            sem_ver_core(Nat::from_u64(0), mantissa.to_nat(), Nat::from_u64(0))
        }
        Some(c) if c.tag() == 3 => {
            let s = LString::cast_ref(c.field(0));
            let std = crate::util::version::parse_std_ver(s.as_str())?;
            std.ctor().expect("a StdVer").field(0).clone()
        }
        _ => return Err(invalid()),
    };
    let major = Nat::cast_ref(core.ctor().expect("a SemVerCore").field(0));
    let ver_str = crate::util::version::core_string(&core);
    if major.to_u64() != Some(0) && major.to_u64() != Some(1) {
        return Err(format!(
            "schema version '{ver_str}' is of a higher major version than this Lake's '1.3.0'; \
             you may need to update your 'lean-toolchain'"
        ));
    }
    let min = sem_ver_core(Nat::from_u64(0), Nat::from_u64(5), Nat::from_u64(0));
    if crate::util::version::core_cmp(&core, &min) == std::cmp::Ordering::Less {
        return Err(format!("incompatible manifest version '{ver_str}'"));
    }
    Ok(core)
}

/// `Lake.Manifest.getVersion obj` (private).
#[lean_obj::lean_export("_private.Lake.Load.Manifest.0.Lake.Manifest.getVersion", boxed)]
pub fn manifest_get_version(obj: &Raw<LString, Json>) -> Except<LString, Obj> {
    match get_version(obj.obj()) {
        Ok(v) => Except::ok(v),
        Err(e) => Except::error(LString::new(&e)),
    }
}

fn decode_manifest(json: &Obj) -> Decoded<Obj> {
    let obj = match json.ctor() {
        Some(c) if c.tag() == 5 => c.field(0).clone(),
        _ => return Err("object expected".to_string()),
    };
    let core = get_version(&obj)?;
    let fixed = get_opt(&obj, "fixedToolchain", bool_of)?.map_or(false, |b| b.unbox() == Some(1));
    let name = get_opt(&obj, "name", name_of)?.unwrap_or_else(|| Name::anonymous().into_obj());
    let lake_dir = get_opt(&obj, "lakeDir", path_of)?
        .unwrap_or_else(|| crate::config::defaults::default_lake_dir().into_obj());
    let packages_dir = get_opt(&obj, "packagesDir", path_of)?;
    let ver = Obj::new_ctor(0, [core, LString::new("").into_obj()], 0).finish();
    let packages = get_packages(&ver, &obj)?;
    let fields = [
        name,
        lake_dir,
        LOption::from_option(packages_dir).into_obj(),
        packages.into_obj(),
    ];
    Ok(Obj::new_ctor(0, fields, 1).u8(0, fixed as u8).finish())
}

/// `Lake.Manifest.fromJson?`.
#[lean_obj::lean_export("Lake.Manifest.fromJson?")]
pub fn manifest_from_json_q(json: Json) -> Except<LString, Obj> {
    match decode_manifest(json.obj()) {
        Ok(m) => Except::ok(m),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// `obj.get prop`: the property's value decoded, `property not found: prop` when it is missing.
fn get_req(obj: &Obj, prop: &str, decode: fn(&Obj) -> Decoded<Obj>) -> Decoded<Obj> {
    match tree_get(obj, prop) {
        None => Err(format!("property not found: {prop}")),
        Some(v) => decode(v).map_err(|e| format!("{prop}: {e}")),
    }
}

fn str_obj(j: &Obj) -> Decoded<Obj> {
    Ok(str_of(j)?.into_obj())
}

/// `PackageEntry.fromJson?` past the name: the entry's fields and its source.
fn decode_entry_rest(obj: &Obj, name: Obj, scope: Obj) -> Decoded<Obj> {
    let ty = get_req(obj, "type", str_obj)?;
    let inherited = get_req(obj, "inherited", bool_of)?.unbox() == Some(1);
    let config_file =
        get_opt(obj, "configFile", path_of)?.unwrap_or_else(|| LString::new("lakefile").into_obj());
    let manifest_file = get_opt(obj, "manifestFile", path_of)?
        .unwrap_or_else(|| LString::new("lake-manifest.json").into_obj());
    let src = match LString::cast_ref(&ty).as_str() {
        "path" => {
            let dir = get_req(obj, "dir", path_of)?;
            let copy = get_opt(obj, "copy", bool_of)?.is_some_and(|b| b.unbox() == Some(1));
            Obj::new_ctor(0, [dir], 1).u8(0, copy as u8).finish()
        }
        "git" => {
            let url = get_req(obj, "url", str_obj)?;
            let rev = get_req(obj, "rev", str_obj)?;
            let input_rev = LOption::from_option(get_opt(obj, "inputRev", str_obj)?).into_obj();
            let sub_dir = LOption::from_option(get_opt(obj, "subDir", path_of)?).into_obj();
            Obj::new_ctor(1, [url, rev, input_rev, sub_dir], 0).finish()
        }
        t => return Err(format!("unknown package entry type '{t}'")),
    };
    let fields = [
        name,
        scope,
        config_file,
        LOption::some(manifest_file).into_obj(),
        src,
    ];
    Ok(Obj::new_ctor(0, fields, 1).u8(0, inherited as u8).finish())
}

fn decode_entry(json: &Obj) -> Decoded<Obj> {
    let obj = match json.ctor() {
        Some(c) if c.tag() == 5 => c.field(0).clone(),
        _ => return Err("package entry: object expected".to_string()),
    };
    let name = get_req(&obj, "name", name_of).map_err(|e| format!("package entry: {e}"))?;
    let scope = get_opt(&obj, "scope", str_obj)?.unwrap_or_else(|| LString::new("").into_obj());
    decode_entry_rest(&obj, name.clone(), scope).map_err(|e| {
        let n = slean_init::core_data::init::data::to_string::name::name_to_string(
            Name::cast_ref(&name).clone(),
            true,
        );
        format!("package entry '{}': {e}", n.as_str())
    })
}

/// `Lake.PackageEntry.fromJson?`.
#[lean_obj::lean_export("Lake.PackageEntry.fromJson?")]
pub fn package_entry_from_json_q(json: Json) -> Except<LString, Obj> {
    match decode_entry(json.obj()) {
        Ok(e) => Except::ok(e),
        Err(e) => Except::error(LString::new(&e)),
    }
}

// ----- Loading manifests and entries from files.

use lean_types::init::system::io_error::{ErrorApi, ErrorView as IoErrorView};

/// `Json.parse data`, its error as `invalid JSON: …`.
fn parse_json(data: LString) -> Decoded<Obj> {
    match slean_lean::data::data::json_parse::parse(data).view() {
        ExceptView::Ok { a0 } => Ok(a0.obj().clone()),
        ExceptView::Error { a0 } => Err(format!("invalid JSON: {}", a0.as_str())),
    }
}

fn except_entries(r: Decoded<Obj>) -> Except<LString, LArray<Obj>> {
    match r {
        Ok(v) => Except::ok(LArray::from_obj(v)),
        Err(e) => Except::error(LString::new(&e)),
    }
}

fn except(r: Decoded<Obj>) -> Except<LString, Obj> {
    match r {
        Ok(v) => Except::ok(v),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// `Lake.Manifest.parse data`.
#[lean_obj::lean_export("Lake.Manifest.parse")]
pub fn manifest_parse(data: LString) -> Except<LString, Obj> {
    except(parse_json(data).and_then(|j| decode_manifest(&j)))
}

fn entries_of(json: &Obj) -> Decoded<Obj> {
    let obj = match json.ctor() {
        Some(c) if c.tag() == 5 => c.field(0).clone(),
        _ => return Err("object expected".to_string()),
    };
    let core = get_version(&obj)?;
    let ver = Obj::new_ctor(0, [core, LString::new("").into_obj()], 0).finish();
    get_packages(&ver, &obj).map(|es| es.into_obj())
}

/// `Lake.Manifest.decodeEntries data`: the entries under the manifest version.
#[lean_obj::lean_export("Lake.Manifest.decodeEntries")]
pub fn manifest_decode_entries(data: Json) -> Except<LString, LArray<Obj>> {
    except_entries(entries_of(data.obj()))
}

/// `Lake.Manifest.parseEntries data`.
#[lean_obj::lean_export("Lake.Manifest.parseEntries")]
pub fn manifest_parse_entries(data: LString) -> Except<LString, LArray<Obj>> {
    except_entries(parse_json(data).and_then(|j| entries_of(&j)))
}

fn file_string(file: &FilePath) -> String {
    file.to_string().as_str().to_string()
}

/// Read `file` and decode it; a decoding error is the IO user error `{file}: {e}`.
fn load_with(file: &FilePath, decode: fn(&Obj) -> Decoded<Obj>) -> Result<Obj, IoError> {
    let contents = crate::util::io::read_file(file)?;
    parse_json(contents)
        .and_then(|j| decode(&j))
        .map_err(|e| IoError::user_error(LString::new(&format!("{}: {e}", file_string(file)))))
}

/// `Lake.Manifest.load file`.
#[lean_obj::lean_export("Lake.Manifest.load", io, boxed)]
pub fn manifest_load(file: FilePath) -> Result<Obj, IoError> {
    load_with(&file, decode_manifest)
}

/// `Lake.Manifest.load? file`: nothing when the file does not exist.
#[lean_obj::lean_export("Lake.Manifest.load?", io, boxed)]
pub fn manifest_load_q(file: FilePath) -> Result<LOption<Obj>, IoError> {
    match load_with(&file, decode_manifest) {
        Ok(m) => Ok(LOption::some(m)),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(LOption::none()),
        Err(e) => Err(e),
    }
}

/// `Lake.Manifest.loadEntries file`.
#[lean_obj::lean_export("Lake.Manifest.loadEntries", io, boxed)]
pub fn manifest_load_entries(file: FilePath) -> Result<LArray<Obj>, IoError> {
    load_with(&file, entries_of).map(LArray::from_obj)
}

/// `Lake.Manifest.tryLoadEntries file`: no entries when the file does not exist; another error
/// is rethrown as `{file}: {e}`.
#[lean_obj::lean_export("Lake.Manifest.tryLoadEntries", io, boxed)]
pub fn manifest_try_load_entries(file: FilePath) -> Result<LArray<Obj>, IoError> {
    let file = &file;
    match load_with(file, entries_of) {
        Ok(es) => Ok(LArray::from_obj(es)),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => {
            Ok(LArray::<Obj>::new())
        }
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            Err(IoError::user_error(LString::new(&format!(
                "{}: {}",
                file_string(file),
                msg.as_str()
            ))))
        }
    }
}

/// `PackageEntry.ofV6 e` (private): a manifest 0.6.0 entry as a current one, its options dropped
/// (an empty scope, the default configuration file, no manifest file; a path source not copied).
#[lean_obj::lean_export("_private.Lake.Load.Manifest.0.Lake.PackageEntry.ofV6", boxed)]
pub fn package_entry_of_v6(e: &Obj) -> Obj {
    let c = e.ctor().expect("a PackageEntryV6");
    let src = if c.tag() == 0 {
        // `.path name opts inherited dir`
        Obj::new_ctor(0, [c.field(2).clone()], 1).u8(0, 0).finish()
    } else {
        // `.git name opts inherited url rev inputRev? subDir?`
        let fields = [
            c.field(2).clone(),
            c.field(3).clone(),
            c.field(4).clone(),
            c.field(5).clone(),
        ];
        Obj::new_ctor(1, fields, 0).finish()
    };
    let fields = [
        c.field(0).clone(),
        LString::new("").into_obj(),
        crate::build::consts::cli_load::DEFAULT_CONFIG_FILE
            .get()
            .clone(),
        Obj::boxed(0),
        src,
    ];
    Obj::new_ctor(0, fields, 1).u8(0, c.u8(0)).finish()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "manifest/derived.rs"]
pub mod derived;
