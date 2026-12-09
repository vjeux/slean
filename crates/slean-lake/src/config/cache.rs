//! Port of Lake's `Lake.Config.Cache` (`src/lake/Lake/Config/Cache.lean`): the cache's directory
//! layout and the platform and toolchain keys. The cache maps, outputs, services and transfers
//! (JSON, files, curl) are the original's. Lake code is not under a heartbeat budget.
//!
//! A `Cache` is its directory; a `CachePlatform` and a `CacheToolchain` are their raw strings
//! (one-field structures).

#![forbid(unsafe_code)]

use crate::config::module::join;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn path(s: String) -> FilePath {
    FilePath::mk(LString::new(&s))
}

fn sub(cache: &FilePath, name: &str) -> String {
    join(cache.to_string().as_str(), name)
}

/// `Lake.Cache.artifactDir`: `dir / "artifacts"`.
pub fn artifact_dir(cache: Obj) -> FilePath {
    let cache = FilePath::from_obj(cache);
    path(sub(&cache, "artifacts"))
}

/// `Lake.Cache.outputsDir`: `dir / "outputs"`.
pub fn outputs_dir(cache: Obj) -> FilePath {
    let cache = FilePath::from_obj(cache);
    path(sub(&cache, "outputs"))
}

/// `Lake.Cache.outputsFile cache scope inputHash`: `outputsDir / scope / "{inputHash}.json"`.
pub fn outputs_file(cache: Obj, scope: LString, input_hash: u64) -> FilePath {
    let cache = FilePath::from_obj(cache);
    let dir = join(&sub(&cache, "outputs"), scope.as_str());
    let hash = crate::build::trace::hex(input_hash);
    path(join(&dir, &format!("{}.json", hash.as_str())))
}

/// `Lake.Cache.revisionDir`: `dir / "revisions"`.
pub fn revision_dir(cache: Obj) -> FilePath {
    let cache = FilePath::from_obj(cache);
    path(sub(&cache, "revisions"))
}

/// `Lake.Cache.revisionPath cache scope rev`: `revisionDir / scope / "{rev}.jsonl"`.
pub fn revision_path(cache: Obj, scope: LString, rev: LString) -> FilePath {
    let cache = FilePath::from_obj(cache);
    let dir = join(&sub(&cache, "revisions"), scope.as_str());
    path(join(&dir, &format!("{}.jsonl", rev.as_str())))
}

/// `length` of a platform or toolchain key: its characters.
fn char_count(s: &LString) -> Nat {
    Nat::from_u64(s.as_str().chars().count() as u64)
}

/// `toString` of a platform or toolchain key: `none` when empty.
fn key_string(s: LString) -> LString {
    if s.as_str().is_empty() {
        LString::new("none")
    } else {
        s
    }
}

/// `Lake.CachePlatform.length`.
pub fn platform_length(k: &Obj) -> Nat {
    char_count(LString::cast_ref(k))
}

/// `Lake.CachePlatform.toString`.
pub fn platform_to_string(k: &Obj) -> LString {
    key_string(LString::cast_ref(k).clone())
}

/// `Lake.CacheToolchain.ofString s`: the normalized toolchain (`normalizeToolchain`).
pub fn toolchain_of_string(s: LString) -> Obj {
    crate::util::version::normalize_toolchain(s).into_obj()
}

/// `Lake.CacheToolchain.length`.
pub fn toolchain_length(k: &Obj) -> Nat {
    char_count(LString::cast_ref(k))
}

/// `Lake.CacheToolchain.toString`.
pub fn toolchain_to_string(k: &Obj) -> LString {
    key_string(LString::cast_ref(k).clone())
}

// ----- Cache service names and scopes, cache outputs (`CacheServiceScope` is its
// `CacheServiceScopeImpl`: 0 `str s`, 1 `repo s`; a `CacheOutput` holds `data`, `service?`,
// `scope?`).

use lean_types::lean::data::json::basic::Json;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;

lean_obj::import! {
    /// `Lake.JsonObject.insertJson`
    fn insert_json(obj0: Raw<LString, Json>, prop1: LString, val2: Json) -> Raw<LString, Json> = "l_Lake_JsonObject_insertJson";
}

fn json_str(s: &str) -> Json {
    Json::from_obj(Obj::new_ctor(3, [LString::new(s).into_obj()], 0).finish())
}

/// `Lake.CacheServiceScope.ofString s`.
pub fn scope_of_string(s: LString) -> Obj {
    Obj::new_ctor(0, [s.into_obj()], 0).finish()
}

/// `Lake.CacheServiceScope.ofRepo fullName`.
pub fn scope_of_repo(s: LString) -> Obj {
    Obj::new_ctor(1, [s.into_obj()], 0).finish()
}

fn scope_parts(scope: &Obj) -> (bool, &LString) {
    let c = scope.ctor().expect("a CacheServiceScope");
    (c.tag() == 1, LString::cast_ref(c.field(0)))
}

/// `Lake.CacheServiceScope.isRepo`.
pub fn scope_is_repo(scope: &Obj) -> bool {
    scope_parts(scope).0
}

/// `Lake.CacheServiceScope.toString`.
pub fn scope_to_string(scope: &Obj) -> LString {
    scope_parts(scope).1.clone()
}

/// `CacheServiceScope.toJson`: its string.
pub fn scope_to_json(scope: Obj) -> Json {
    json_str(scope_parts(&scope).1.as_str())
}

/// `CacheServiceName.toJson`: its string.
pub fn service_name_to_json(name: Obj) -> Json {
    json_str(LString::cast_ref(&name).as_str())
}

/// `Lake.CacheOutput.ofData data`.
pub fn cache_output_of_data(data: Json) -> Obj {
    let none = || LOption::<Obj>::none().into_obj();
    Obj::new_ctor(0, [data.into_obj(), none(), none()], 0).finish()
}

/// `Lake.CacheOutput.toJson`: `schemaVersion`, `service`, the scope as `repo` or `scope` when
/// there is one, then `data`, inserted in that order (Lake's `JsonObject.insertJson`).
pub fn cache_output_to_json(out: Obj) -> Json {
    let out = &out;
    let c = out.ctor().expect("a CacheOutput");
    let leaf = Raw::from_obj(Obj::boxed(1));
    let obj = insert_json(leaf, LString::new("schemaVersion"), json_str("2026-02-25"));
    let service = match LOption::<LString>::cast_ref(c.field(1)).get() {
        Some(s) => json_str(s.as_str()),
        None => Json::from_obj(Obj::boxed(0)),
    };
    let mut obj = insert_json(obj, LString::new("service"), service);
    if let Some(scope) = LOption::<Obj>::cast_ref(c.field(2)).get() {
        let (repo, s) = scope_parts(scope);
        let key = if repo { "repo" } else { "scope" };
        obj = insert_json(obj, LString::new(key), json_str(s.as_str()));
    }
    let obj = insert_json(
        obj,
        LString::new("data"),
        Json::from_obj(c.field(0).clone()),
    );
    Json::from_obj(Obj::new_ctor(5, [obj.into_obj()], 0).finish())
}

type Decoded<T> = Result<T, String>;

/// `obj.get? prop` decoding an optional string (`null` is none), errors prefixed by `prop: `.
fn get_str_opt(obj: &Obj, prop: &str) -> Decoded<Option<LString>> {
    let Some(v) = crate::util::json_object::tree_get(obj, prop) else {
        return Ok(None);
    };
    if v.is_scalar() && v.unbox() == Some(0) {
        return Ok(None);
    }
    use lean_types::init::prelude::ExceptView;
    let r = lean_calls::lean::data::json::basic::get_str_q(Json::from_obj(v.clone()));
    match r.view() {
        ExceptView::Ok { a0: s } => Ok(Some(s.clone())),
        ExceptView::Error { a0: e } => Err(format!("{prop}: {}", e.as_str())),
    }
}

fn decode_output(json: &Obj) -> Decoded<Obj> {
    let c = match json.ctor() {
        Some(c) if c.tag() == 5 => c,
        _ => return Ok(cache_output_of_data(Json::from_obj(json.clone()))),
    };
    let obj = c.field(0);
    if crate::util::json_object::tree_get(obj, "schemaVersion").is_none() {
        return Ok(cache_output_of_data(Json::from_obj(json.clone())));
    }
    let Some(data) = crate::util::json_object::tree_get(obj, "data") else {
        return Err("property not found: data".to_string());
    };
    let data = data.clone();
    let service = get_str_opt(obj, "service")?;
    let repo = get_str_opt(obj, "repo")?;
    let scope = match repo {
        Some(r) => Some(scope_of_repo(r)),
        None => get_str_opt(obj, "scope")?.map(scope_of_string),
    };
    let fields = [
        data,
        LOption::from_option(service).into_obj(),
        LOption::from_option(scope).into_obj(),
    ];
    Ok(Obj::new_ctor(0, fields, 0).finish())
}

/// `Lake.CacheOutput.fromJson?`: a versioned output object, else the JSON itself as its data.
pub fn cache_output_from_json_q(json: Json) -> lean_types::init::prelude::Except<LString, Obj> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match decode_output(json.obj()) {
        Ok(o) => Except::ok(o),
        Err(e) => Except::error(LString::new(&e)),
    }
}
