//! Port of Lake's `Lake.Config.Cache` (`src/lake/Lake/Config/Cache.lean`): the cache's directory
//! layout, the platform and toolchain keys, outputs, services, the cache map files (JSON Lines)
//! and the artifact and revision transfers (curl). The functions generic in `ToJson` or in their
//! monad and the instances are the original's. Lake code is not under a heartbeat budget.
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
#[lean_obj::lean_export("Lake.Cache.artifactDir")]
pub fn artifact_dir(cache: Obj) -> FilePath {
    let cache = FilePath::from_obj(cache);
    path(sub(&cache, "artifacts"))
}

/// `Lake.Cache.outputsDir`: `dir / "outputs"`.
#[lean_obj::lean_export("Lake.Cache.outputsDir")]
pub fn outputs_dir(cache: Obj) -> FilePath {
    let cache = FilePath::from_obj(cache);
    path(sub(&cache, "outputs"))
}

/// `Lake.Cache.outputsFile cache scope inputHash`: `outputsDir / scope / "{inputHash}.json"`.
#[lean_obj::lean_export("Lake.Cache.outputsFile", boxed)]
pub fn outputs_file(cache: Obj, scope: LString, input_hash: u64) -> FilePath {
    let cache = FilePath::from_obj(cache);
    let dir = join(&sub(&cache, "outputs"), scope.as_str());
    let hash = crate::build::trace::hex(input_hash);
    path(join(&dir, &format!("{}.json", hash.as_str())))
}

/// Where this slean build records the outputs of `input_hash` (spec 031 FR128, DIFFERENCES.md:
/// Lake's artifact cache holds `.slean` files): beside Lake's file for them, under a name of the
/// build's own, `<inputHash>.slean-<build id>.json`. Stock Lake never reads it (an entry of a module
/// held as a `.slean` names files stock Lean does not find), and neither does another slean build,
/// whose compiler can give other results for the same sources.
pub(crate) fn own_outputs_file(cache: Obj, scope: LString, input_hash: u64) -> FilePath {
    let cache = FilePath::from_obj(cache);
    let dir = join(&sub(&cache, "outputs"), scope.as_str());
    let hash = crate::build::trace::hex(input_hash);
    let build = slean_ir::jit::aot::build_id();
    path(join(&dir, &format!("{}.slean-{build}.json", hash.as_str())))
}

/// The entry this build reads for `input_hash`: of stock Lake's ([`outputs_file`]) and its own
/// ([`own_outputs_file`]) the one written last, which is what the one file would hold that Lake keeps for
/// both, and whether that is its own. Its own where there is neither.
///
/// spec 017 FR73: sleans from before there was a number wrote entries under Lake's names, with a file of
/// their own beside each. Those are passed over.
pub(crate) fn last_entry(cache: &Obj, scope: &LString, input_hash: u64) -> (FilePath, bool) {
    let written = |f: &FilePath| {
        let md = crate::plan::obs::metadata(f.to_string().as_str()).ok()?;
        slean_base::file::written(&md).ok()
    };
    let lakes = outputs_file(cache.clone(), scope.clone(), input_hash);
    let own = own_outputs_file(cache.clone(), scope.clone(), input_hash);
    let slean_s =
        || written(&path(format!("{}.slean-reads", lakes.to_string().as_str()))).is_some();
    if written(&lakes).is_some_and(|l| written(&own).is_none_or(|o| l > o)) && !slean_s() {
        (lakes, false)
    } else {
        (own, true)
    }
}

/// `Lake.Cache.revisionDir`: `dir / "revisions"`.
#[lean_obj::lean_export("Lake.Cache.revisionDir")]
pub fn revision_dir(cache: Obj) -> FilePath {
    let cache = FilePath::from_obj(cache);
    path(sub(&cache, "revisions"))
}

/// `Lake.Cache.revisionPath cache scope rev`: `revisionDir / scope / "{rev}.jsonl"`.
#[lean_obj::lean_export("Lake.Cache.revisionPath")]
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
#[lean_obj::lean_export("Lake.CachePlatform.length", boxed)]
pub fn platform_length(k: &Obj) -> Nat {
    char_count(LString::cast_ref(k))
}

/// `Lake.CachePlatform.toString`.
#[lean_obj::lean_export("Lake.CachePlatform.toString", boxed)]
pub fn platform_to_string(k: &Obj) -> LString {
    key_string(LString::cast_ref(k).clone())
}

/// `Lake.CacheToolchain.ofString s`: the normalized toolchain (`normalizeToolchain`).
#[lean_obj::lean_export("Lake.CacheToolchain.ofString")]
pub fn toolchain_of_string(s: LString) -> Obj {
    crate::util::version::normalize_toolchain(s).into_obj()
}

/// `Lake.CacheToolchain.length`.
#[lean_obj::lean_export("Lake.CacheToolchain.length", boxed)]
pub fn toolchain_length(k: &Obj) -> Nat {
    char_count(LString::cast_ref(k))
}

/// `Lake.CacheToolchain.toString`.
#[lean_obj::lean_export("Lake.CacheToolchain.toString", boxed)]
pub fn toolchain_to_string(k: &Obj) -> LString {
    key_string(LString::cast_ref(k).clone())
}

// ----- Cache service names and scopes, cache outputs (`CacheServiceScope` is its
// `CacheServiceScopeImpl`: `none` (a scalar), 1 `str s`, 2 `repo s`; a `CacheOutput` holds `data`,
// `service?`, `scope?`).

use lean_types::lake::config::cache::{CacheServiceScopeImpl, CacheServiceScopeImplView};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;
use slean_lean::data::data::json::jstr;

lean_obj::import! {
    /// `Lake.JsonObject.insertJson`
    pub(crate) fn insert_json(obj0: Raw<LString, Json>, prop1: LString, val2: Json) -> Raw<LString, Json> = "l_Lake_JsonObject_insertJson";
}

/// `Json.bool b`: constructor 1, its byte.
fn json_bool(b: bool) -> Json {
    Json::from_obj(
        Obj::new_ctor(1, [] as [Obj; 0], 1)
            .u8(0, u8::from(b))
            .finish(),
    )
}

/// `Lake.CacheServiceScope.none` (`⟨.none⟩`, v4.37): `CacheServiceScopeImpl.none`, a scalar.
#[lean_obj::lean_export("Lake.CacheServiceScope.none", module = "Lake.Config.Cache")]
pub fn scope_none() -> Obj {
    Obj::boxed(0)
}

/// `Lake.CacheServiceScope.ofString s` (`⟨.str s⟩`).
#[lean_obj::lean_export("Lake.CacheServiceScope.ofString")]
pub fn scope_of_string(s: LString) -> Obj {
    Obj::new_ctor(1, [s.into_obj()], 0).finish()
}

/// `Lake.CacheServiceScope.ofRepo fullName` (`⟨.repo fullName⟩`).
#[lean_obj::lean_export("Lake.CacheServiceScope.ofRepo")]
pub fn scope_of_repo(s: LString) -> Obj {
    Obj::new_ctor(2, [s.into_obj()], 0).finish()
}

/// A scope's `impl` (`CacheServiceScope` is a one-field structure: its object is the impl's).
fn scope_view(scope: &Obj) -> CacheServiceScopeImplView<'_> {
    CacheServiceScopeImpl::cast_ref(scope).view()
}

/// `Lake.CacheServiceScope.isNone` (v4.37).
#[lean_obj::lean_export("Lake.CacheServiceScope.isNone", boxed)]
pub fn scope_is_none(scope: &Obj) -> bool {
    matches!(scope_view(scope), CacheServiceScopeImplView::None)
}

/// `Lake.CacheServiceScope.isRepo`.
#[lean_obj::lean_export("Lake.CacheServiceScope.isRepo", boxed)]
pub fn scope_is_repo(scope: &Obj) -> bool {
    matches!(scope_view(scope), CacheServiceScopeImplView::Repo { .. })
}

/// `CacheServiceScope.toString` as a `&str`: `""` for `none`, else the string.
fn scope_str(scope: &Obj) -> &str {
    match scope_view(scope) {
        CacheServiceScopeImplView::None => "",
        CacheServiceScopeImplView::Str { s } | CacheServiceScopeImplView::Repo { s } => s.as_str(),
    }
}

/// `Lake.CacheServiceScope.toString`: `""` for `none` (v4.37), else the string.
#[lean_obj::lean_export("Lake.CacheServiceScope.toString", boxed)]
pub fn scope_to_string(scope: &Obj) -> LString {
    LString::new(scope_str(scope))
}

/// `CacheServiceScope.toJson`: `false` for `none` (v4.37), else its string.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheServiceScope.toJson")]
pub fn scope_to_json(scope: Obj) -> Json {
    match scope_view(&scope) {
        CacheServiceScopeImplView::None => json_bool(false),
        CacheServiceScopeImplView::Str { s } | CacheServiceScopeImplView::Repo { s } => {
            jstr(s.as_str())
        }
    }
}

/// `CacheServiceName.toJson`: its string.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheServiceName.toJson")]
pub fn service_name_to_json(name: Obj) -> Json {
    jstr(LString::cast_ref(&name).as_str())
}

/// `Lake.CacheOutput.ofData data`.
#[lean_obj::lean_export("Lake.CacheOutput.ofData")]
pub fn cache_output_of_data(data: Json) -> Obj {
    let none = || LOption::<Obj>::none().into_obj();
    Obj::new_ctor(0, [data.into_obj(), none(), none()], 0).finish()
}

/// `Lake.CacheOutput.toJson`: `schemaVersion`, `service`, the scope as `repo` (a repository) or
/// `scope` (else; `false` for `none`) when there is one, then `data`, inserted in that order
/// (Lake's `JsonObject.insertJson`).
#[lean_obj::lean_export("Lake.CacheOutput.toJson")]
pub fn cache_output_to_json(out: Obj) -> Json {
    let out = &out;
    let c = out.ctor().expect("a CacheOutput");
    let leaf = Raw::from_obj(Obj::boxed(1));
    let obj = insert_json(leaf, LString::new("schemaVersion"), jstr("2026-02-25"));
    let service = match LOption::<LString>::cast_ref(c.field(1)).get() {
        Some(s) => jstr(s.as_str()),
        None => Json::from_obj(Obj::boxed(0)),
    };
    let mut obj = insert_json(obj, LString::new("service"), service);
    if let Some(scope) = LOption::<Obj>::cast_ref(c.field(2)).get() {
        let key = if scope_is_repo(scope) {
            "repo"
        } else {
            "scope"
        };
        obj = insert_json(obj, LString::new(key), scope_to_json(scope.clone()));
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
    let r = slean_lean::data::data::json::get_str_q(Json::from_obj(v.clone()));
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
        // `obj.getJson? "scope"` (v4.37): `false` is the `none` scope, a string a scope, anything
        // else (`null` too) an error.
        None => match crate::util::json_object::tree_get(obj, "scope") {
            None => None,
            Some(v) => match v.ctor() {
                Some(c) if c.tag() == 1 && c.u8(0) == 0 => Some(scope_none()),
                Some(c) if c.tag() == 3 => {
                    Some(scope_of_string(LString::cast_ref(c.field(0)).clone()))
                }
                _ => return Err("scope: expected string or false".to_string()),
            },
        },
    };
    let fields = [
        data,
        LOption::from_option(service).into_obj(),
        LOption::from_option(scope).into_obj(),
    ];
    Ok(Obj::new_ctor(0, fields, 0).finish())
}

/// `Lake.CacheOutput.fromJson?`: a versioned output object, else the JSON itself as its data.
#[lean_obj::lean_export("Lake.CacheOutput.fromJson?")]
pub fn cache_output_from_json_q(json: Json) -> lean_types::init::prelude::Except<LString, Obj> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match decode_output(json.obj()) {
        Ok(o) => Except::ok(o),
        Err(e) => Except::error(LString::new(&e)),
    }
}

// ----- The rest of `Lake.Config.Cache` that is not `CacheMap` (a `Std.HashMap`) or a
// `LoggerIO` transfer: artifacts in the cache, written and read outputs, platforms,
// toolchains, service names, services and their URLs, and checked artifact downloads.
//
// `CachePlatform`, `CacheToolchain` and `CacheServiceName` are their raw string (one-field
// structures); a `CacheService` is its `CacheServiceImpl`: `name?`, `key`, `artifactEndpoint`,
// `revisionEndpoint`, `apiEndpoint` (fields 0–4) and the `hasPackageScopes` (byte 0, v4.37) and
// `isReservoir` (byte 1) bytes.

use crate::util::elog::{Failed as LogFailed, Log as ELog};
use lean_types::init::system::io_error::{Error as IoError, ErrorView as IoErrorView};

fn lstr(o: &Obj) -> &LString {
    LString::cast_ref(o)
}

/// `Lake.Cache.artifactPath cache contentHash ext`: `artifacts/<hash>.<ext>` in the cache.
#[lean_obj::lean_export("Lake.Cache.artifactPath", boxed)]
pub fn artifact_path(cache: Obj, content_hash: u64, ext: &LString) -> FilePath {
    let dir = artifact_dir(cache);
    let rel = crate::config::artifact::artifact_path(content_hash, ext);
    path(join(dir.to_string().as_str(), rel.to_string().as_str()))
}

fn artifact_in(
    cache: Obj,
    descr: Obj,
) -> (
    FilePath,
    Result<lean_types::init::system::io::SystemTime, IoError>,
) {
    let rel = crate::config::artifact::rel_path(&descr);
    let dir = artifact_dir(cache);
    let p = path(join(dir.to_string().as_str(), rel.to_string().as_str()));
    let m = cached_m_time(&p);
    (p, m)
}

/// `getMTime` of the file `p` of the artifact cache: the error that there is none unless it is on
/// disk ([`crate::util::io::on_disk`]).
pub(crate) fn cached_m_time(
    p: &FilePath,
) -> Result<lean_types::init::system::io::SystemTime, IoError> {
    use lean_types::init::system::io_error::ErrorApi as _;
    let mtime = crate::build::trace::get_file_m_time(p)?;
    if crate::util::io::on_disk(p) {
        Ok(mtime)
    } else {
        let name = p.to_string().clone();
        Err(IoError::no_file_or_directory(name, 0, LString::new("")))
    }
}

fn artifact_of(descr: Obj, p: FilePath, mtime: Obj) -> Obj {
    let name = p.to_string().clone();
    Obj::new_ctor(0, [descr, p.into_obj(), name.into_obj(), mtime], 0).finish()
}

/// `Lake.Cache.getArtifact? cache descr`: the cached artifact, if its file exists.
#[lean_obj::lean_export("Lake.Cache.getArtifact?", world, boxed)]
pub fn get_artifact_q(cache: Obj, descr: Obj) -> LOption<Obj> {
    let (p, m) = artifact_in(cache, descr.clone());
    // not a Lean exception: the artifact's `IO` error.
    match m {
        Ok(mtime) => LOption::some(artifact_of(descr, p, mtime.into_obj())),
        Err(_) => LOption::none(),
    }
}

/// `Lake.Cache.getArtifact cache descr` (`EIO String`).
#[lean_obj::lean_export("Lake.Cache.getArtifact", io, boxed)]
pub fn get_artifact(cache: Obj, descr: Obj) -> Result<Obj, LString> {
    let (p, m) = artifact_in(cache, descr.clone());
    let ps = p.to_string().as_str().to_string();
    // not a Lean exception: the artifact's `IO` error.
    match m {
        Ok(mtime) => Ok(artifact_of(descr, p, mtime.into_obj())),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => {
            Err(LString::new(&format!("artifact not found in cache: {ps}")))
        }
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            Err(LString::new(&format!(
                "failed to retrieve artifact from cache: {}",
                msg.as_str()
            )))
        }
    }
}

/// `Lake.CacheOutput.schemaVersion`.
#[lean_obj::lean_export("Lake.CacheOutput.schemaVersion", module = "Lake.Config.Cache")]
pub fn cache_output_schema_version() -> LString {
    LString::new("2026-02-25")
}

/// `Lake.Cache.writeOutputsCore cache scope inputHash out service? remoteScope? overwrite`, in this
/// build's own entry ([`own_outputs_file`]). Without `overwrite`, an entry of stock Lake's stays the
/// one this build reads, as its own does.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.Cache.writeOutputsCore", io, boxed)]
pub fn write_outputs_core(
    cache: Obj,
    scope: LString,
    input_hash: u64,
    out: Json,
    service: LOption<Obj>,
    remote_scope: LOption<Obj>,
    overwrite: bool,
) -> Result<(), IoError> {
    let out = (out, service, remote_scope);
    write_entry(cache, scope, input_hash, out, overwrite, None)
}

/// The key in an entry of this build's own that says that its module had stayed as it was when it came there, with the last find that its run knew of (spec 043 FR34,
/// [`crate::build::finds`]).
const STAYED: &str = "stayed";

/// What the entry `entry` says of that.
pub(crate) fn had_stayed(entry: &Json) -> Option<u64> {
    use slean_lean::data::data::json::{as_text, field};
    let said = field(entry, STAYED)?;
    // (what nobody can read is of no find that anybody knew of)
    Some(as_text(&said).and_then(|n| n.parse().ok()).unwrap_or(0))
}

/// [`write_outputs_core`], for a module that `stayed` as it was or not.
pub(crate) fn write_entry(
    cache: Obj,
    scope: LString,
    input_hash: u64,
    (out, service, remote_scope): (Json, LOption<Obj>, LOption<Obj>),
    overwrite: bool,
    stayed: Option<u64>,
) -> Result<(), IoError> {
    let lakes = outputs_file(cache.clone(), scope.clone(), input_hash);
    if !overwrite && slean_init::system::init::system::io::path_exists(&lakes) {
        return Ok(());
    }
    let file = own_outputs_file(cache, scope, input_hash);
    let _again = slean_rt::runs::repeatable();
    crate::util::io::create_parent_dirs(file.clone())?;
    let output = Obj::new_ctor(
        0,
        [out.into_obj(), service.into_obj(), remote_scope.into_obj()],
        0,
    )
    .finish();
    let mut j = cache_output_to_json(output);
    if let Some(finds) = stayed {
        let finds = jstr(&finds.to_string());
        j = slean_lean::data::data::json::set_obj_val_bang(j, LString::new(STAYED), finds);
    }
    let contents = slean_lean::data::data::json::pretty(j, &Nat::from_u64(80));
    if overwrite {
        slean_init::system::init::system::io::write_file(&file, &contents).map(|_| ())
    } else {
        crate::util::io::write_file_if_new(&file, &contents)
    }
}

/// `Lake.Cache.readOutputs? cache scope inputHash`: the saved output ([`last_entry`]), nothing without a
/// file.
#[lean_obj::lean_export("Lake.Cache.readOutputs?", world, boxed)]
pub fn read_outputs_q(cache: Obj, scope: LString, input_hash: u64, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let (file, _) = last_entry(&cache, &scope, input_hash);
    let ps = file.to_string().as_str().to_string();
    let r: Result<Obj, LogFailed> = match slean_init::system::init::system::io::read_file(&file) {
        Ok(contents) => {
            let parsed = match slean_lean::data::data::json_parse::parse(contents).view() {
                lean_types::init::prelude::ExceptView::Ok { a0 } => decode_output(a0.obj()),
                lean_types::init::prelude::ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
            };
            match parsed {
                Ok(out) => Ok(LOption::some(out).into_obj()),
                Err(e) => Err(log.error(&format!("{ps}: invalid JSON: {e}"))),
            }
        }
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => {
            Ok(LOption::<Obj>::none().into_obj())
        }
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            Err(log.error(&format!("{ps}: read failed: {}", msg.as_str())))
        }
    };
    log.finish(r)
}

/// `Lake.CachePlatform.none`.
#[lean_obj::lean_export("Lake.CachePlatform.none", module = "Lake.Config.Cache")]
pub fn cache_platform_none() -> Obj {
    LString::new("").into_obj()
}

/// `Lake.CachePlatform.isNone`.
#[lean_obj::lean_export("Lake.CachePlatform.isNone", boxed)]
pub fn cache_platform_is_none(p: &Obj) -> bool {
    lstr(p).as_str().is_empty()
}

/// `Lake.CachePlatform.system`: the platform's target triple.
#[lean_obj::lean_export("Lake.CachePlatform.system", module = "Lake.Config.Cache")]
pub fn cache_platform_system() -> Obj {
    crate::build::common::PLATFORM_TARGET
        .get()
        .clone()
        .into_obj()
}

/// `Lake.CachePlatform.ofString`.
#[lean_obj::lean_export("Lake.CachePlatform.ofString", boxed)]
pub fn cache_platform_of_string(s: &LString) -> Obj {
    s.clone().into_obj()
}

/// `Lake.CacheToolchain.none`.
#[lean_obj::lean_export("Lake.CacheToolchain.none", module = "Lake.Config.Cache")]
pub fn cache_toolchain_none() -> Obj {
    LString::new("").into_obj()
}

/// `Lake.CacheToolchain.isNone`.
#[lean_obj::lean_export("Lake.CacheToolchain.isNone", boxed)]
pub fn cache_toolchain_is_none(t: &Obj) -> bool {
    lstr(t).as_str().is_empty()
}

/// `Lake.CacheToolchain.ofElanToolchain`: the name as is.
#[lean_obj::lean_export("Lake.CacheToolchain.ofElanToolchain", boxed)]
pub fn cache_toolchain_of_elan_toolchain(s: &LString) -> Obj {
    s.clone().into_obj()
}

/// `Lake.CacheServiceName.reservoir`.
#[lean_obj::lean_export("Lake.CacheServiceName.reservoir", module = "Lake.Config.Cache")]
pub fn cache_service_name_reservoir() -> Obj {
    LString::new("reservoir").into_obj()
}

/// `Lake.CacheServiceName.ofString`.
#[lean_obj::lean_export("Lake.CacheServiceName.ofString", boxed)]
pub fn cache_service_name_of_string(s: &LString) -> Obj {
    s.clone().into_obj()
}

/// `Lake.CacheServiceName.toString`.
#[lean_obj::lean_export("Lake.CacheServiceName.toString", boxed)]
pub fn cache_service_name_to_string(n: &Obj) -> LString {
    lstr(n).clone()
}

/// `Lake.CacheServiceName.fromJson?`: a string.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheServiceName.fromJson?")]
pub fn cache_service_name_from_json_q(j: Json) -> lean_types::init::prelude::Except<LString, Obj> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match j.obj().ctor() {
        Some(c) if c.tag() == 3 => Except::ok(c.field(0).clone()),
        _ => Except::error(LString::new("String expected")),
    }
}

// ----- Cache service kinds (`Lake.CacheServiceKind`, v4.37: moved here from
// `Lake.Config.LakeConfig`, its `undef` kind gone): 0 `reservoir`, 1 `s3`.

/// `Lake.CacheServiceKind.ofString? s` (v4.37): `reservoir` or `s3`.
#[lean_obj::lean_export("Lake.CacheServiceKind.ofString?", boxed)]
pub fn cache_service_kind_of_string_q(s: &LString) -> LOption<Obj> {
    match s.as_str() {
        "reservoir" => LOption::some(Obj::boxed(0)),
        "s3" => LOption::some(Obj::boxed(1)),
        _ => LOption::none(),
    }
}

/// `Lake.CacheServiceKind.toString` (v4.37): `reservoir` or `s3`.
#[lean_obj::lean_export("Lake.CacheServiceKind.toString", boxed)]
pub fn cache_service_kind_to_string(kind: u8) -> LString {
    LString::new(match kind {
        0 => "reservoir",
        _ => "s3",
    })
}

// ----- Remote cache services.

/// `Lake.downloadTmpPath path` (private, v4.37; it replaces `CacheService.tmpPath`): `path.tmp`,
/// where a download lands before its hash is checked.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.downloadTmpPath")]
pub fn download_tmp_path(p: FilePath) -> FilePath {
    path(crate::config::module::add_extension(
        p.to_string().as_str(),
        "tmp",
    ))
}

/// `artifactHashMismatch badPath actualHash` as a Rust string.
fn hash_mismatch(bad_path: &FilePath, actual: u64) -> String {
    format!(
        "{}: downloaded artifact hash mismatch, got {}",
        bad_path.to_string().as_str(),
        hash_str(actual)
    )
}

/// `Lake.artifactHashMismatch badPath actualHash` (private, v4.37).
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.artifactHashMismatch", boxed)]
pub fn artifact_hash_mismatch(bad_path: FilePath, actual: u64) -> LString {
    LString::new(&hash_mismatch(&bad_path, actual))
}

/// `artifactWriteFailed artPath err` as a Rust string.
fn write_failed(art_path: &FilePath, err: IoError) -> String {
    let e = slean_init::system::init::system::io_error::to_string(err);
    format!(
        "{}: failed to write artifact: {}",
        art_path.to_string().as_str(),
        e.as_str()
    )
}

/// `Lake.artifactWriteFailed artPath err` (private, v4.37).
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.artifactWriteFailed")]
pub fn artifact_write_failed(art_path: FilePath, err: IoError) -> LString {
    LString::new(&write_failed(&art_path, err))
}

/// `artifactReadFailed path err` as a Rust string.
fn read_failed(p: &FilePath, err: IoError) -> String {
    let e = slean_init::system::init::system::io_error::to_string(err);
    format!(
        "{}: failed to read downloaded artifact: {}",
        p.to_string().as_str(),
        e.as_str()
    )
}

/// `Lake.artifactReadFailed path err` (private, v4.37).
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.artifactReadFailed")]
pub fn artifact_read_failed(p: FilePath, err: IoError) -> LString {
    LString::new(&read_failed(&p, err))
}

/// `Lake.downloadArtifactCore hash url path` (v4.37): the artifact downloaded to `path.tmp`; when
/// its content hash matches, written atomically to `path` (`writeBinFileAtomicIfNew`: an existing
/// file is left as is) and the temporary file removed. A mismatch fails and keeps the temporary
/// file (it could be a racing download's); a missing temporary file is no error once `path`
/// exists (a racing download made it).
#[lean_obj::lean_export("Lake.downloadArtifactCore", world, boxed)]
pub fn download_artifact_core(hash: u64, url: LString, p: FilePath, log: Obj) -> Obj {
    let tmp = download_tmp_path(p.clone());
    let r = crate::build::actions::download(url, tmp.clone(), &lean_obj::LArray::new(), log);
    let c = r.ctor().expect("an EResult");
    if c.tag() != 0 {
        return r;
    }
    let mut log = ELog::of(c.field(1).clone());
    let res = match slean_init::system::init::system::io::read_bin_file(&tmp) {
        Ok(contents) => {
            let actual = hash_of_byte_array(&contents);
            if actual == hash {
                match crate::util::io::write_bin_file_atomic_if_new(p.clone(), &contents) {
                    Err(e) => Err(log.error(&write_failed(&p, e))),
                    Ok(()) => {
                        // `try IO.FS.removeFile tmpPath catch _ => pure ()`
                        drop(lean_types::externs::init::system::io::remove_file(&tmp));
                        Ok(Obj::boxed(0))
                    }
                }
            } else {
                Err(log.error(&hash_mismatch(&tmp, actual)))
            }
        }
        Err(e) => {
            // `e matches .noFileOrDirectory .. && (← path.pathExists)` (the existence check runs
            // either way, hoisted before the condition)
            let exists = slean_init::system::init::system::io::path_exists(&p);
            if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) && exists {
                Ok(Obj::boxed(0))
            } else {
                Err(log.error(&read_failed(&tmp, e)))
            }
        }
    };
    log.finish(res)
}

fn service_field(s: &Obj, i: usize) -> &Obj {
    s.ctor().expect("a CacheService").field(i)
}

/// A `CacheServiceImpl`: its five strings, then the `hasPackageScopes` and `isReservoir` bytes.
fn service(
    name: LOption<Obj>,
    key: &str,
    art: &str,
    rev: &str,
    has_package_scopes: bool,
    reservoir: bool,
    api: &str,
) -> Obj {
    let fields = [
        name.into_obj(),
        LString::new(key).into_obj(),
        LString::new(art).into_obj(),
        LString::new(rev).into_obj(),
        LString::new(api).into_obj(),
    ];
    Obj::new_ctor(0, fields, 2)
        .u8(0, u8::from(has_package_scopes))
        .u8(1, u8::from(reservoir))
        .finish()
}

/// The service with some of its object fields replaced (`{service.impl with ..}`).
fn with_fields(s: Obj, set: impl FnOnce(&mut [Obj; 5])) -> Obj {
    let c = s.ctor().expect("a CacheService");
    let mut fields = [
        c.field(0).clone(),
        c.field(1).clone(),
        c.field(2).clone(),
        c.field(3).clone(),
        c.field(4).clone(),
    ];
    let (scopes, reservoir) = (c.u8(0), c.u8(1));
    set(&mut fields);
    Obj::new_ctor(0, fields, 2)
        .u8(0, scopes)
        .u8(1, reservoir)
        .finish()
}

/// `Lake.CacheService.name?`.
#[lean_obj::lean_export("Lake.CacheService.name?", boxed)]
pub fn cache_service_name_q(s: &Obj) -> LOption<Obj> {
    LOption::cast_ref(service_field(s, 0)).clone()
}

/// `Lake.CacheService.kind` (v4.37): `reservoir` (0) for a Reservoir service, else `s3` (1).
#[lean_obj::lean_export("Lake.CacheService.kind", boxed)]
pub fn cache_service_kind(s: &Obj) -> u8 {
    if cache_service_is_reservoir(s) { 0 } else { 1 }
}

/// `Lake.CacheService.isReservoir`.
#[lean_obj::lean_export("Lake.CacheService.isReservoir", boxed)]
pub fn cache_service_is_reservoir(s: &Obj) -> bool {
    s.ctor().expect("a CacheService").u8(1) != 0
}

/// `Lake.CacheService.isS3` (v4.37): not a Reservoir service.
#[lean_obj::lean_export("Lake.CacheService.isS3", boxed)]
pub fn cache_service_is_s3(s: &Obj) -> bool {
    !cache_service_is_reservoir(s)
}

/// `Lake.CacheService.apiEndpoint service h` (v4.37; `h : service.isReservoir` erased).
#[lean_obj::lean_export(
    "Lake.CacheService.apiEndpoint",
    erased = [1],
    boxed,
    red_arg(x0 borrowed),
    red_arg_boxed
)]
pub fn cache_service_api_endpoint(s: &Obj) -> LString {
    lstr(service_field(s, 4)).clone()
}

/// `Lake.CacheService.artifactEndpoint service h` (v4.37; `h : service.isS3` erased).
#[lean_obj::lean_export(
    "Lake.CacheService.artifactEndpoint",
    erased = [1],
    boxed,
    red_arg(x0 borrowed),
    red_arg_boxed
)]
pub fn cache_service_artifact_endpoint(s: &Obj) -> LString {
    lstr(service_field(s, 2)).clone()
}

/// `Lake.CacheService.revisionEndpoint service h` (v4.37; `h : service.isS3` erased).
#[lean_obj::lean_export(
    "Lake.CacheService.revisionEndpoint",
    erased = [1],
    boxed,
    red_arg(x0 borrowed),
    red_arg_boxed
)]
pub fn cache_service_revision_endpoint(s: &Obj) -> LString {
    lstr(service_field(s, 3)).clone()
}

/// `Lake.CacheService.hasPackageScopes` (v4.37): whether the service scopes artifacts and
/// revisions under per-package scopes.
#[lean_obj::lean_export("Lake.CacheService.hasPackageScopes", boxed)]
pub fn cache_service_has_package_scopes(s: &Obj) -> bool {
    s.ctor().expect("a CacheService").u8(0) != 0
}

/// `Lake.CacheService.reservoirService apiEndpoint name?` (`name?` defaults to `none` in v4.37;
/// `hasPackageScopes` keeps its default, `true`).
#[lean_obj::lean_export("Lake.CacheService.reservoirService")]
pub fn reservoir_service(api: LString, name: LOption<Obj>) -> Obj {
    service(name, "", "", "", true, true, api.as_str())
}

/// `Lake.CacheService.uploadService key artifactEndpoint revisionEndpoint hasPackageScopes`.
#[lean_obj::lean_export("Lake.CacheService.uploadService", boxed)]
pub fn upload_service(key: LString, art: LString, rev: LString, has_package_scopes: bool) -> Obj {
    service(
        LOption::none(),
        key.as_str(),
        art.as_str(),
        rev.as_str(),
        has_package_scopes,
        false,
        "",
    )
}

/// `Lake.CacheService.downloadService artifactEndpoint revisionEndpoint name?
/// hasPackageScopes`.
#[lean_obj::lean_export("Lake.CacheService.downloadService", boxed)]
pub fn download_service(
    art: LString,
    rev: LString,
    name: LOption<Obj>,
    has_package_scopes: bool,
) -> Obj {
    service(
        name,
        "",
        art.as_str(),
        rev.as_str(),
        has_package_scopes,
        false,
        "",
    )
}

/// `Lake.CacheService.downloadArtsService artifactEndpoint name? hasPackageScopes`.
#[lean_obj::lean_export("Lake.CacheService.downloadArtsService", boxed)]
pub fn download_arts_service(art: LString, name: LOption<Obj>, has_package_scopes: bool) -> Obj {
    service(name, "", art.as_str(), "", has_package_scopes, false, "")
}

/// `Lake.CacheService.withKey service key`.
#[lean_obj::lean_export("Lake.CacheService.withKey")]
pub fn with_key(s: Obj, key: LString) -> Obj {
    with_fields(s, |f| f[1] = key.into_obj())
}

/// `Lake.CacheService.withName service name` (v4.37): the service under the new name.
#[lean_obj::lean_export("Lake.CacheService.withName")]
pub fn with_name(s: Obj, name: Obj) -> Obj {
    with_fields(s, |f| f[0] = LOption::some(name).into_obj())
}

/// `Lake.CacheService.withNameD service name` (v4.37): the service named `name` unless it has a
/// name.
#[lean_obj::lean_export("Lake.CacheService.withNameD")]
pub fn with_name_d(s: Obj, name: Obj) -> Obj {
    with_fields(s, |f| {
        if LOption::<Obj>::cast_ref(&f[0]).get().is_none() {
            f[0] = LOption::some(name).into_obj();
        }
    })
}

/// `Lake.CacheService.artifactContentType`.
#[lean_obj::lean_export("Lake.CacheService.artifactContentType", module = "Lake.Config.Cache")]
pub fn artifact_content_type() -> LString {
    LString::new("application/vnd.reservoir.artifact")
}

/// `Lake.CacheService.mapContentType`.
#[lean_obj::lean_export("Lake.CacheService.mapContentType", module = "Lake.Config.Cache")]
pub fn map_content_type() -> LString {
    LString::new("application/vnd.reservoir.outputs+json-lines")
}

/// `appendScope endpoint scope`: each `/`-separated component URI-encoded after a `/`.
fn append(endpoint: &str, scope: &str) -> String {
    let mut s = endpoint.to_string();
    for component in scope.split('/') {
        s.push('/');
        s = crate::util::url::uri_encode(&LString::new(component), LString::new(&s))
            .as_str()
            .to_string();
    }
    s
}

/// `Lake.CacheService.appendScope endpoint scope`.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheService.appendScope")]
pub fn append_scope(endpoint: LString, scope: LString) -> LString {
    LString::new(&append(endpoint.as_str(), scope.as_str()))
}

/// The scope's `impl` as a [`ScopeKind`].
fn scope_kind(scope: &Obj) -> ScopeKind<'_> {
    match scope_view(scope) {
        CacheServiceScopeImplView::None => ScopeKind::None,
        CacheServiceScopeImplView::Str { s } => ScopeKind::Str(s.as_str()),
        CacheServiceScopeImplView::Repo { s } => ScopeKind::Repo(s.as_str()),
    }
}

/// A `CacheServiceScopeImpl` as Rust: `none`, `str s` or `repo s`.
enum ScopeKind<'a> {
    None,
    Str(&'a str),
    Repo(&'a str),
}

fn s3_artifact(hash: u64, s: &Obj, scope: &Obj) -> String {
    let endpoint = lstr(service_field(s, 2)).as_str();
    let endpoint = match scope_kind(scope) {
        ScopeKind::None => endpoint.to_string(),
        ScopeKind::Repo(sc) | ScopeKind::Str(sc) => append(endpoint, sc),
    };
    format!("{endpoint}/{}.art", crate::build::trace::hex(hash).as_str())
}

/// `Lake.CacheService.s3ArtifactUrl contentHash service scope` (an unscoped service's artifacts
/// sit at the endpoint itself, v4.37).
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheService.s3ArtifactUrl", boxed)]
pub fn s3_artifact_url(hash: u64, s: Obj, scope: Obj) -> LString {
    LString::new(&s3_artifact(hash, &s, &scope))
}

/// A Reservoir service's API endpoint under the scope: `repositories/<repo>` or
/// `packages/<scope>`, the endpoint itself for `none` (v4.37).
fn reservoir_scope(s: &Obj, scope: &Obj) -> String {
    let api = lstr(service_field(s, 4)).as_str();
    match scope_kind(scope) {
        ScopeKind::None => api.to_string(),
        ScopeKind::Repo(sc) => append(&format!("{api}/repositories"), sc),
        ScopeKind::Str(sc) => append(&format!("{api}/packages"), sc),
    }
}

/// `Lake.CacheService.artifactUrl contentHash service scope`.
#[lean_obj::lean_export("Lake.CacheService.artifactUrl", boxed)]
pub fn artifact_url(hash: u64, s: Obj, scope: Obj) -> LString {
    if cache_service_is_reservoir(&s) {
        let endpoint = reservoir_scope(&s, &scope);
        LString::new(&format!(
            "{endpoint}/artifacts/{}.art",
            crate::build::trace::hex(hash).as_str()
        ))
    } else {
        LString::new(&s3_artifact(hash, &s, &scope))
    }
}

/// `Lake.CacheService.reservoirArtifactsUrl service scope`.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheService.reservoirArtifactsUrl")]
pub fn reservoir_artifacts_url(s: Obj, scope: Obj) -> LString {
    LString::new(&format!("{}/artifacts", reservoir_scope(&s, &scope)))
}

fn encode(s: &str, init: String) -> String {
    crate::util::url::uri_encode(&LString::new(s), LString::new(&init))
        .as_str()
        .to_string()
}

/// `s3RevisionUrl.appendBuildScopes url platform toolchain`: `/pt/<platform>` and
/// `/tc/<toolchain2Dir toolchain>` appended, each unless it is none.
fn append_build_scopes(url: String, platform: &Obj, toolchain: &Obj) -> String {
    let mut url = url;
    if !cache_platform_is_none(platform) {
        url = encode(lstr(platform).as_str(), format!("{url}/pt/"));
    }
    if !cache_toolchain_is_none(toolchain) {
        let dir = crate::config::install_path::toolchain2_dir(lstr(toolchain));
        url = encode(dir.to_string().as_str(), format!("{url}/tc/"));
    }
    url
}

/// `Lake.CacheService.s3RevisionUrl.appendBuildScopes url platform toolchain` (private, v4.37).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.s3RevisionUrl.appendBuildScopes",
    boxed
)]
pub fn s3_revision_url_append_build_scopes(
    url: LString,
    platform: &Obj,
    toolchain: &Obj,
) -> LString {
    LString::new(&append_build_scopes(
        url.as_str().to_string(),
        platform,
        toolchain,
    ))
}

/// `s3RevisionUrl`: the revision endpoint under the scope (the build scopes too, except under a
/// plain `str` scope; v4.37 puts them after the endpoint itself for `none`), then
/// `/<rev>.jsonl`.
fn s3_revision(rev: &str, s: &Obj, scope: &Obj, platform: &Obj, toolchain: &Obj) -> String {
    let endpoint = lstr(service_field(s, 3)).as_str();
    let endpoint = match scope_kind(scope) {
        ScopeKind::None => append_build_scopes(endpoint.to_string(), platform, toolchain),
        ScopeKind::Str(sc) => append(endpoint, sc),
        ScopeKind::Repo(sc) => append_build_scopes(append(endpoint, sc), platform, toolchain),
    };
    format!("{endpoint}/{rev}.jsonl")
}

/// `Lake.CacheService.s3RevisionUrl rev service scope platform toolchain`.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheService.s3RevisionUrl", boxed)]
pub fn s3_revision_url(
    rev: &LString,
    s: Obj,
    scope: Obj,
    platform: &Obj,
    toolchain: &Obj,
) -> LString {
    LString::new(&s3_revision(rev.as_str(), &s, &scope, platform, toolchain))
}

/// `Lake.CacheService.revisionUrl rev service scope platform toolchain`.
#[lean_obj::lean_export("Lake.CacheService.revisionUrl", boxed)]
pub fn revision_url(rev: &LString, s: Obj, scope: Obj, platform: &Obj, toolchain: &Obj) -> LString {
    if !cache_service_is_reservoir(&s) {
        return LString::new(&s3_revision(rev.as_str(), &s, &scope, platform, toolchain));
    }
    let mut url = format!(
        "{}/build-outputs?rev={}",
        reservoir_scope(&s, &scope),
        rev.as_str()
    );
    if !cache_platform_is_none(platform) {
        url = encode(lstr(platform).as_str(), format!("{url}&platform="));
    }
    if !cache_toolchain_is_none(toolchain) {
        url = encode(lstr(toolchain).as_str(), format!("{url}&toolchain="));
    }
    LString::new(&url)
}

/// `Lake.Internal.remoteCaption service scope` (private, v4.37): the scope (a `none` scope: the
/// service's name, if any) and `": "`, the prefix of a transfer's messages.
fn remote_caption(s: &Obj, scope: &Obj) -> String {
    if scope_is_none(scope) {
        match LOption::<Obj>::cast_ref(service_field(s, 0)).get() {
            Some(name) => format!("{}: ", lstr(name).as_str()),
            None => String::new(),
        }
    } else {
        format!("{}: ", scope_str(scope))
    }
}

/// `Lake.Internal.remoteCaption service scope` (private, v4.37).
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.Internal.remoteCaption", boxed)]
pub fn internal_remote_caption(s: Obj, scope: &Obj) -> LString {
    LString::new(&remote_caption(&s, scope))
}

// ----- Cache maps (`Std.HashMap Hash CacheMap.Entry`, updated with lean-containers into the
// structure Lean's insertion builds) and cache references. An entry holds its output data and
// a byte, `platformIndependent`.

pub(crate) type CacheMap =
    lean_types::lean_std::data::hash_map::basic::HashMap<lean_types::Boxed<u64>, Obj>;

fn hash_key(h: u64) -> lean_types::Boxed<u64> {
    use lean_types::containers::BoxedApi;
    lean_types::Boxed::new(h)
}

/// `Lake.CacheMap.get? inputHash cache`: the output data of the input hash.
#[lean_obj::lean_export("Lake.CacheMap.get?", boxed)]
pub fn cache_map_get_q(h: u64, cache: &CacheMap) -> LOption<Json> {
    use slean_rt::containers::HashMapExt;
    LOption::from_option(
        cache
            .get(&hash_key(h))
            .map(|e| Json::cast_ref(e.ctor().expect("a CacheMap.Entry").field(0)).clone()),
    )
}

/// `_private.Lake.Config.Cache.0.Lake.CacheMap.insertCore inputHash out cache
/// platformIndependent`.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheMap.insertCore", boxed)]
pub fn cache_map_insert_core(
    h: u64,
    out: Json,
    cache: CacheMap,
    platform_independent: bool,
) -> CacheMap {
    use slean_rt::containers::HashMapExt;
    let e = Obj::new_ctor(0, [out.into_obj()], 1)
        .u8(0, u8::from(platform_independent))
        .finish();
    cache.insert(hash_key(h), e)
}

lean_obj::import! {
    /// `ST.Prim.Ref.get`.
    fn st_ref_get(r: &Obj) -> Obj = "lean_st_ref_get";
}

/// `Lake.CacheRef.get? inputHash cache`: the map's output data of the input hash.
#[lean_obj::lean_export("Lake.CacheRef.get?", world, boxed)]
pub fn cache_ref_get_q(h: u64, cache: &Obj) -> LOption<Json> {
    let m = st_ref_get(cache);
    cache_map_get_q(h, CacheMap::cast_ref(&m))
}

// ----- Cache map files, artifact transfers and revision outputs: `LogIO` (a function of the log,
// `crate::util::elog`) and `LoggerIO` (a function of the logger, `crate::load::resolve::Logger`)
// over JSON Lines files and curl. The monad-generic `parseCacheEntry` is the original's; the
// Rust callers use plain helpers.
//
// A `TransferInfo` holds `url`, `path`, `extraPaths` and the `hash` scalar; a `TransferDict`
// `infos`, `indices` (a `Std.HashMap Hash Nat`); a `TransferConfig` (v4.37) `remoteCaption`,
// `infos`, `key` and the `kind` (0 `get`, 1 `put`) and `finalAttempt` bytes; a `TransferState`
// `numSuccesses`, `settled` (a `Std.HashSet Nat`, v4.37) and the `didError` byte.

use crate::load::resolve::{Lio, Logger, join_rel};
use lean_obj::LArray;
use lean_types::Prod;
use lean_types::containers::BoxedApi;
use lean_types::containers::ProdApi;
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::init::system::io::{
    Child, ChildApi, OutputApi, SpawnArgs, Stdio, StdioConfig, StdioConfigApi,
};

const WARNING: u8 = 2;

lean_obj::import! {
    /// `Lake.Hash.ofByteArray`.
    fn hash_of_byte_array(bytes: &lean_types::ByteArray) -> u64 = "l_Lake_Hash_ofByteArray";
}

/// A `Nat` object.
fn nat_obj(n: u64) -> Obj {
    Nat::from_u64(n).into_obj()
}

/// `Lake.CacheMap.schemaVersion`: 2026-03-17.
#[lean_obj::lean_export("Lake.CacheMap.schemaVersion", module = "Lake.Config.Cache")]
pub fn cache_map_schema_version() -> Obj {
    Obj::new_ctor(0, [nat_obj(2026), nat_obj(3), nat_obj(17)], 0).finish()
}

/// A date's year, month and day (`Date`'s derived `Ord` compares them in this order).
fn date_key(d: &Obj) -> (Nat, Nat, Nat) {
    let c = d.ctor().expect("a Date is a structure");
    let n = |i| Nat::cast_ref(c.field(i)).clone();
    (n(0), n(1), n(2))
}

/// `Json.parse s`.
pub(crate) fn json_parse(s: &str) -> Result<Json, String> {
    match slean_lean::data::data::json_parse::parse(LString::new(s)).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    }
}

use crate::util::json_object::{
    get_q_with as obj_get_q, get_with as obj_get, json_nat, json_object, json_str as json_get_str,
};

/// `data.get? "response_code" <|> data.get? "http_code"` (`Except`'s `<|>`: the second only after
/// an error).
pub(crate) fn curl_response_code(data: &Obj) -> Result<Option<Nat>, String> {
    match obj_get_q(data, "response_code", json_nat) {
        Ok(c) => Ok(c),
        Err(_) => obj_get_q(data, "http_code", json_nat),
    }
}

/// `checkSchemaVersion` within a running `LogIO` port.
fn check_schema(log: &mut ELog, input_name: &str, line: &str) -> Result<(), LogFailed> {
    if line.is_empty() {
        return Err(log.error(&format!("{input_name}: expected schema version on line 1")));
    }
    let ver = json_parse(line).and_then(|j| match crate::util::date::from_json_q(j).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    });
    match ver {
        Ok(ver) => {
            if date_key(&ver) < date_key(&cache_map_schema_version()) {
                let ver = crate::util::date::to_string_port(ver);
                log.push(
                    WARNING,
                    &format!(
                        "{input_name}: unknown schema version '{}'; may not parse correctly",
                        ver.as_str()
                    ),
                );
            }
        }
        Err(e) => log.push(
            WARNING,
            &format!("{input_name}: invalid header on line 1: {e}"),
        ),
    }
    Ok(())
}

/// `_private.Lake.Config.Cache.0.Lake.CacheMap.checkSchemaVersion inputName line`: warns about an
/// older or invalid schema version on the first line, fails without one.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheMap.checkSchemaVersion",
    world,
    boxed
)]
pub fn check_schema_version(input_name: LString, line: LString, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let r = check_schema(&mut log, input_name.as_str(), line.as_str()).map(|()| Obj::boxed(0));
    log.finish(r)
}

/// `parseCacheEntry.go`'s checks: the input hash and output data of a `[hash, out]` line.
fn parse_entry(line: &str) -> Result<(u64, Json), String> {
    let json = json_parse(line)?;
    let a = match json.as_obj().ctor() {
        Some(c) if c.tag() == 4 => LArray::<Json>::cast_ref(c.field(0)).clone(),
        _ => {
            let j = slean_lean::data::data::json::pretty(json, &Nat::from_u64(80));
            return Err(format!("expected JSON array, got '{}'", j.as_str()));
        }
    };
    let hash = match a.get(0) {
        None => return Err("expected array of size > 0".to_string()),
        Some(j) => match crate::build::trace::from_json_q(j.clone()).view() {
            ExceptView::Ok { a0 } => a0.get(),
            ExceptView::Error { a0 } => return Err(a0.as_str().to_string()),
        },
    };
    let out = match a.get(1) {
        None => return Err("expected array of size > 1".to_string()),
        Some(j) => j.clone(),
    };
    Ok((hash, out))
}

/// `parseCacheEntry.go` (private): the cache with the line's mapping.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheMap.parseCacheEntry.go", boxed)]
pub fn parse_cache_entry_go(
    cache: CacheMap,
    line: LString,
    platform_independent: bool,
) -> Except<LString, CacheMap> {
    match parse_entry(line.as_str()) {
        Ok((h, out)) => Except::ok(cache_map_insert_core(h, out, cache, platform_independent)),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// `parseCacheEntry inputName lineNo cache line platformIndependent` in a Rust caller's monad: an
/// invalid line is a warning (through `warn`) and leaves the cache as it was.
fn parse_cache_entry(
    warn: &mut dyn FnMut(&str),
    input_name: &str,
    line_no: &Nat,
    cache: CacheMap,
    line: &str,
    platform_independent: bool,
) -> CacheMap {
    match parse_entry(line) {
        Ok((h, out)) => cache_map_insert_core(h, out, cache, platform_independent),
        Err(e) => {
            warn(&format!(
                "{input_name}: invalid JSON on line {line_no}: {e}"
            ));
            cache
        }
    }
}

/// `{}` for a `CacheMap`.
fn empty_cache_map() -> CacheMap {
    use slean_rt::containers::HashMapExt;
    CacheMap::empty()
}

/// A `LogIO` computation lifted into `LoggerIO` (`ELogT.replayLog`): run from an empty log, its
/// entries replayed to the logger, a failure the logger's.
fn lift_log<T>(lg: &Logger<'_>, f: impl FnOnce(&mut ELog) -> Result<T, LogFailed>) -> Lio<T> {
    let mut log = ELog::of(LArray::<Obj>::new().into_obj());
    let r = f(&mut log);
    for e in LArray::<Obj>::from_obj(log.take()).iter() {
        lg.entry(e.clone());
    }
    r.map_err(|_| ())
}

/// A `LoggerIO` port's result: failures are `()`, already logged.
fn lio_ret<T>(r: Lio<T>) -> Result<T, Obj> {
    r.map_err(|()| Obj::boxed(0))
}

/// The byte position of the next `\n` from `pos`, or the end (`pos.find '\n'`).
fn find_lf(s: &str, pos: usize) -> usize {
    s.as_bytes()[pos..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(s.len(), |i| pos + i)
}

/// `parse.loop`'s lines, from line `i` at byte `pos`.
fn parse_lines(
    lg: &Logger<'_>,
    input_name: &str,
    platform_independent: bool,
    mut i: Nat,
    mut cache: CacheMap,
    contents: &str,
    mut pos: usize,
) -> CacheMap {
    loop {
        let lf = find_lf(contents, pos);
        let line = &contents[pos..lf];
        if slean_base::chars::trim_ascii(line).is_empty() {
            return cache;
        }
        cache = parse_cache_entry(
            &mut |m| lg.warning(m),
            input_name,
            &i,
            cache,
            line,
            platform_independent,
        );
        if lf >= contents.len() {
            return cache;
        }
        i = i.add(&Nat::from_u64(1));
        pos = lf + 1;
    }
}

/// `parse.loop inputName platformIndependent i cache pos` (private): the mappings from line `i`,
/// up to a blank line or the end.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheMap.parse.loop", io, boxed)]
pub fn cache_map_parse_loop(
    input_name: LString,
    platform_independent: bool,
    i: Nat,
    cache: CacheMap,
    contents: LString,
    pos: lean_types::init::data::string::defs::StringPos,
    logger: &Obj,
) -> Result<CacheMap, Obj> {
    // A `String.Pos` is its byte offset (`Pos.Raw`, a one-field structure).
    let pos = Nat::cast_ref(pos.as_obj())
        .to_u64()
        .map_or(usize::MAX, |p| p as usize);
    let pos = pos.min(contents.as_bytes().len());
    let lg = Logger(logger);
    Ok(parse_lines(
        &lg,
        input_name.as_str(),
        platform_independent,
        i,
        cache,
        contents.as_str(),
        pos,
    ))
}

/// `Lake.CacheMap.parse inputName contents platformIndependent`: a cache map from JSON Lines (the
/// schema version first; invalid lines are warnings).
#[lean_obj::lean_export("Lake.CacheMap.parse", io, boxed)]
pub fn cache_map_parse(
    input_name: LString,
    contents: LString,
    platform_independent: bool,
    logger: &Obj,
) -> Result<CacheMap, Obj> {
    let lg = Logger(logger);
    let (name, s) = (input_name.as_str(), contents.as_str());
    let lf = find_lf(s, 0);
    let first = slean_base::chars::trim_ascii(&s[..lf]);
    lio_ret(lift_log(&lg, |log| check_schema(log, name, first)))?;
    if lf >= s.len() {
        return Ok(empty_cache_map());
    }
    let two = Nat::from_u64(2);
    Ok(parse_lines(
        &lg,
        name,
        platform_independent,
        two,
        empty_cache_map(),
        s,
        lf + 1,
    ))
}

/// `loadCore.loop`'s lines (`h.getLine` until it is empty).
fn load_lines(
    log: &mut ELog,
    h: &Obj,
    file_name: &str,
    platform_independent: bool,
    mut i: Nat,
    mut cache: CacheMap,
) -> Result<CacheMap, LogFailed> {
    loop {
        let line = log.io(lean_types::externs::init::system::io::get_line(h))?;
        if line.as_str().is_empty() {
            return Ok(cache);
        }
        cache = parse_cache_entry(
            &mut |m| log.push(WARNING, m),
            file_name,
            &i,
            cache,
            line.as_str(),
            platform_independent,
        );
        i = i.add(&Nat::from_u64(1));
    }
}

/// `loadCore.loop h fileName platformIndependent i cache` (private).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheMap.loadCore.loop",
    world,
    boxed
)]
pub fn load_core_loop(
    h: &Obj,
    file_name: LString,
    platform_independent: bool,
    i: Nat,
    cache: CacheMap,
    log: Obj,
) -> Obj {
    let mut log = ELog::of(log);
    let r = load_lines(
        &mut log,
        h,
        file_name.as_str(),
        platform_independent,
        i,
        cache,
    )
    .map(CacheMap::into_obj);
    log.finish(r)
}

/// `loadCore` within a running `LogIO` port.
fn load_core_in(
    log: &mut ELog,
    h: &Obj,
    file_name: &str,
    platform_independent: bool,
) -> Result<CacheMap, LogFailed> {
    let line = log.io(lean_types::externs::init::system::io::get_line(h))?;
    check_schema(log, file_name, line.as_str())?;
    load_lines(
        log,
        h,
        file_name,
        platform_independent,
        Nat::from_u64(2),
        empty_cache_map(),
    )
}

/// `loadCore h fileName platformIndependent` (private): a cache map from an open file.
#[lean_obj::lean_export("_private.Lake.Config.Cache.0.Lake.CacheMap.loadCore", world, boxed)]
pub fn load_core(h: &Obj, file_name: LString, platform_independent: bool, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let r =
        load_core_in(&mut log, h, file_name.as_str(), platform_independent).map(CacheMap::into_obj);
    log.finish(r)
}

/// `IO.FS.Mode`: 0 `read`, 1 `write`, 2 `writeNew`, 3 `readWrite`, 4 `append`.
const MODE_READ: u8 = 0;
const MODE_READ_WRITE: u8 = 3;
const MODE_APPEND: u8 = 4;

/// `load` and `load?` within a running `LogIO` port: `None` for a missing file when `optional`.
fn load_in(
    log: &mut ELog,
    file: &FilePath,
    platform_independent: bool,
    optional: bool,
) -> Result<Option<CacheMap>, LogFailed> {
    match lean_types::externs::init::system::io::mk(file, MODE_READ) {
        Ok(h) => {
            log.io(crate::util::lock::lock(&h, false))?;
            let name = file.to_string();
            load_core_in(log, &h, name.as_str(), platform_independent).map(Some)
        }
        Err(e) if optional && matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(None),
        Err(e) => {
            let e = slean_init::system::init::system::io_error::to_string(e);
            Err(log.error(&format!(
                "{}: failed to open file: {}",
                file.to_string().as_str(),
                e.as_str()
            )))
        }
    }
}

/// `Lake.CacheMap.load file platformIndependent`: the cache map of a JSON Lines file, read under a
/// shared lock.
#[lean_obj::lean_export("Lake.CacheMap.load", world, boxed)]
pub fn cache_map_load(file: FilePath, platform_independent: bool, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let r = load_in(&mut log, &file, platform_independent, false)
        .map(|m| m.expect("a cache map").into_obj());
    log.finish(r)
}

/// `Lake.CacheMap.load? file platformIndependent`: as `load`, nothing for a missing file.
#[lean_obj::lean_export("Lake.CacheMap.load?", world, boxed)]
pub fn cache_map_load_q(file: FilePath, platform_independent: bool, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let r = load_in(&mut log, &file, platform_independent, true)
        .map(|m| LOption::from_option(m).into_obj());
    log.finish(r)
}

/// `(Json.arr #[toJson k, toJson v]).compress`.
fn entry_line(k: u64, v: &Json) -> LString {
    let arr = LArray::from_vec(vec![crate::build::trace::to_json(k), v.clone()]);
    let j = Json::from_obj(Obj::new_ctor(4, [arr.into_obj()], 0).finish());
    slean_lean::data::data::json::compress(j)
}

/// `writeCacheEntries` within a running `LogIO` port.
fn write_entries(
    log: &mut ELog,
    h: &Obj,
    cache: &CacheMap,
    platform_independent: bool,
) -> Result<(), LogFailed> {
    use lean_types::containers::BoxedApi;
    use slean_rt::containers::HashMapExt;
    cache.fold(Ok(()), |r: Result<(), LogFailed>, k, e| {
        r?;
        let c = e.ctor().expect("a CacheMap.Entry");
        // A platform-independent map skips the platform-dependent outputs.
        if platform_independent && c.u8(0) == 0 {
            return Ok(());
        }
        let line = entry_line(k.get(), Json::cast_ref(c.field(0)));
        log.io(slean_init::system::init::system::io::handle_put_str_ln(
            h, line,
        ))
        .map(drop)
    })
}

/// `writeCacheEntries h cache platformIndependent` (private).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheMap.writeCacheEntries",
    world,
    boxed
)]
pub fn write_cache_entries(h: &Obj, cache: CacheMap, platform_independent: bool, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let r = write_entries(&mut log, h, &cache, platform_independent).map(|()| Obj::boxed(0));
    log.finish(r)
}

/// The message of a failed open.
fn open_failed(log: &mut ELog, file: &FilePath, e: IoError) -> LogFailed {
    let e = slean_init::system::init::system::io_error::to_string(e);
    log.error(&format!(
        "{}: failed to open file: {}",
        file.to_string().as_str(),
        e.as_str()
    ))
}

/// `Lake.CacheMap.updateFile file cache`: the file's mappings updated with the map's, under an
/// exclusive lock (entries only in the file are kept).
#[lean_obj::lean_export("Lake.CacheMap.updateFile", world, boxed)]
pub fn cache_map_update_file(file: FilePath, cache: &CacheMap, log: Obj) -> Obj {
    use slean_rt::containers::HashMapExt;
    let mut log = ELog::of(log);
    let r = (|| {
        log.io(crate::util::io::create_parent_dirs(file.clone()))?;
        // Ensure the file exists.
        drop(log.io(lean_types::externs::init::system::io::mk(
            &file,
            MODE_APPEND,
        ))?);
        let h = match lean_types::externs::init::system::io::mk(&file, MODE_READ_WRITE) {
            Ok(h) => h,
            Err(e) => return Err(open_failed(&mut log, &file, e)),
        };
        log.io(crate::util::lock::lock(&h, true))?;
        let name = file.to_string();
        let curr = load_core_in(&mut log, &h, name.as_str(), false)?;
        let merged = cache.fold(curr, |m, k, v| m.insert(k.clone(), v.clone()));
        log.io(lean_types::externs::init::system::io::rewind(&h))?;
        write_entries(&mut log, &h, &merged, false)?;
        Ok(Obj::boxed(0))
    })();
    log.finish(r)
}

/// `Lake.CacheMap.writeFile file cache platformIndependent`: the schema version, then the map's
/// mappings (only the platform-independent ones when `platformIndependent`). v4.37 opens the file
/// to append (so nothing is truncated outside the lock), then, under an exclusive lock, rewinds
/// and truncates it.
#[lean_obj::lean_export("Lake.CacheMap.writeFile", world, boxed)]
pub fn cache_map_write_file(
    file: FilePath,
    cache: CacheMap,
    platform_independent: bool,
    log: Obj,
) -> Obj {
    let mut log = ELog::of(log);
    let r = (|| {
        log.io(crate::util::io::create_parent_dirs(file.clone()))?;
        let h = match lean_types::externs::init::system::io::mk(&file, MODE_APPEND) {
            Ok(h) => h,
            Err(e) => return Err(open_failed(&mut log, &file, e)),
        };
        log.io(crate::util::lock::lock(&h, true))?;
        log.io(lean_types::externs::init::system::io::rewind(&h))?;
        log.io(lean_types::externs::init::system::io::truncate(&h))?;
        let version = crate::util::date::to_json(cache_map_schema_version());
        let line = slean_lean::data::data::json::compress(version);
        log.io(slean_init::system::init::system::io::handle_put_str_ln(
            &h, line,
        ))?;
        write_entries(&mut log, &h, &cache, platform_independent)?;
        Ok(Obj::boxed(0))
    })();
    log.finish(r)
}

/// `{hash}`: an `ArtifactDescr` with the default extension `art`.
fn artifact_descr(hash: u64) -> Obj {
    crate::config::artifact::artifact_with_ext(hash, LString::new("art"))
}

/// `collectOutputDescrs.go` within a running `LogIO` port.
fn collect_go(log: &mut ELog, mut acc: LArray<Obj>, o: &Obj) -> LArray<Obj> {
    let Some(c) = o.ctor() else {
        // `null`
        return acc;
    };
    match c.tag() {
        // `bool`: boolean metadata is allowed.
        1 => acc,
        2 => {
            let n = lean_types::lean::data::json::basic::JsonNumber::cast_ref(c.field(0));
            match crate::build::trace::of_json_number_q(n).view() {
                ExceptView::Ok { a0 } => acc.push(artifact_descr(a0.get())),
                ExceptView::Error { a0 } => {
                    let n = slean_lean::data::data::json::to_string(n.clone());
                    log.push(
                        crate::util::elog::ERROR,
                        &format!("unsupported output; {}: {}", a0.as_str(), n.as_str()),
                    );
                    acc
                }
            }
        }
        3 => {
            let p = FilePath::mk(LString::cast_ref(c.field(0)).clone());
            match crate::config::artifact::of_file_path_q(&p).view() {
                ExceptView::Ok { a0 } => acc.push(a0.clone()),
                ExceptView::Error { a0 } => {
                    log.push(
                        crate::util::elog::ERROR,
                        &format!("unsupported output: {}", a0.as_str()),
                    );
                    acc
                }
            }
        }
        4 => {
            for x in LArray::<Obj>::cast_ref(c.field(0)).iter() {
                acc = collect_go(log, acc, x);
            }
            acc
        }
        _ => {
            use slean_rt::containers::TreeMapExt;
            type Obj2 = lean_types::lean_std::data::tree_map::basic::TreeMap<LString, Obj>;
            let t = Obj2::cast_ref(c.field(0));
            t.foldl(acc, |acc, _, x| collect_go(log, acc, x))
        }
    }
}

/// `collectOutputDescrs.go as o` (private): the artifact descriptions of an output's data.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheMap.collectOutputDescrs.go",
    world,
    boxed
)]
pub fn collect_output_descrs_go(acc: LArray<Obj>, o: Json, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let r = collect_go(&mut log, acc, o.as_obj());
    log.finish(Ok(r.into_obj()))
}

/// `collectOutputDescrs` within a running `LogIO` port.
fn collect_in(log: &mut ELog, map: &CacheMap) -> Result<LArray<Obj>, LogFailed> {
    use slean_rt::containers::HashMapExt;
    // `throwIfLogs`: an entry logged fails at the position before them.
    let ini = log.pos();
    let r = map.fold(LArray::new(), |acc, _, e| {
        let out = e.ctor().expect("a CacheMap.Entry").field(0);
        collect_go(log, acc, out)
    });
    if log.pos() != ini {
        Err(LogFailed(ini))
    } else {
        Ok(r)
    }
}

/// `Lake.CacheMap.collectOutputDescrs map`: the artifact descriptions of every output, failing
/// with the unsupported ones logged.
#[lean_obj::lean_export("Lake.CacheMap.collectOutputDescrs", world, boxed)]
pub fn collect_output_descrs(map: CacheMap, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let r = collect_in(&mut log, &map).map(LArray::into_obj);
    log.finish(r)
}

/// `Lake.CacheRef.mk init`.
#[lean_obj::lean_export("Lake.CacheRef.mk", world, boxed)]
pub fn cache_ref_mk(init: CacheMap) -> Obj {
    slean_init::system::init::system::io::mk_ref(::lean_obj::retype(init))
}

/// `writeMap` (each mapping's outputs written to the cache).
fn write_map_in(
    cache: &Obj,
    scope: &LString,
    map: &CacheMap,
    service: &LOption<Obj>,
    remote_scope: &LOption<Obj>,
    overwrite: bool,
) -> Result<(), IoError> {
    use lean_types::containers::BoxedApi;
    use slean_rt::containers::HashMapExt;
    map.fold(Ok(()), |r, i, e| {
        r?;
        let out = Json::cast_ref(e.ctor().expect("a CacheMap.Entry").field(0)).clone();
        write_outputs_core(
            cache.clone(),
            scope.clone(),
            i.get(),
            out,
            service.clone(),
            remote_scope.clone(),
            overwrite,
        )
    })
}

/// `Lake.Cache.writeMap cache scope map service? remoteScope? overwrite`.
#[lean_obj::lean_export("Lake.Cache.writeMap", io, boxed, types(ret = "()"))]
pub fn write_map(
    cache: Obj,
    scope: LString,
    map: &CacheMap,
    service: LOption<Obj>,
    remote_scope: LOption<Obj>,
    overwrite: bool,
) -> Result<Obj, IoError> {
    write_map_in(&cache, &scope, map, &service, &remote_scope, overwrite).map(|()| Obj::boxed(0))
}

/// Spawn arguments of curl with piped standard output and error.
fn curl_piped(args: Vec<String>) -> SpawnArgs {
    use lean_types::init::system::io::SpawnArgsApi;
    let curl = crate::util::url::get_curl();
    let s = crate::util::proc::spawn_args(curl.as_str(), &args, None, vec![]);
    s.with_to_stdio_config(StdioConfig::mk(Stdio::Inherit, Stdio::Piped, Stdio::Piped))
}

/// `uploadS3` in a running `LoggerIO` port.
fn upload_s3_in(
    lg: &Logger<'_>,
    file: &FilePath,
    content_type: &str,
    url: &str,
    key: &str,
) -> Lio<()> {
    let args: Vec<String> = [
        "-s",
        "-w",
        "%{stderr}%{json}\n",
        "--aws-sigv4",
        "aws:amz:auto:s3",
        "--user",
        key,
        "-X",
        "PUT",
        "-T",
        file.to_string().as_str(),
        url,
        "-H",
        &format!("Content-Type: {content_type}"),
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    let curl = crate::util::url::get_curl();
    let spawn = crate::util::proc::spawn_args(curl.as_str(), &args, None, vec![]);
    let out = lift_log(lg, |log| {
        crate::util::proc::capture_proc_prime_in(log, &spawn)
    })?;
    let (stdout, stderr) = (out.stdout().as_str(), out.stderr().as_str());
    match json_parse(stderr).and_then(|j| json_object(&j)) {
        Ok(data) => {
            let code = match curl_response_code(&data) {
                Ok(Some(code)) => code,
                Ok(None) => {
                    return lg.error(&format!(
                        "curl's JSON output did not contain a response code; JSON received:\n{stderr}"
                    ));
                }
                Err(e) => {
                    return lg.error(&format!(
                        "curl's JSON output contained an invalid JSON response code: {e}; JSON received:\n{stderr}"
                    ));
                }
            };
            if code != Nat::from_u64(200) {
                return lg.error(&format!(
                    "failed to upload artifact, error {code}; received:\n{stdout}"
                ));
            }
            Ok(())
        }
        Err(e) => lg.error(&format!(
            "curl produced invalid JSON output: {e}; received:\n{stderr}"
        )),
    }
}

/// `uploadS3 file contentType url key` (private): an upload with the Amazon S3 protocol.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.uploadS3",
    io,
    boxed,
    types(ret = "()")
)]
pub fn upload_s3(
    file: FilePath,
    content_type: &LString,
    url: LString,
    key: LString,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    lio_ret(upload_s3_in(
        &lg,
        &file,
        content_type.as_str(),
        url.as_str(),
        key.as_str(),
    ))
    .map(|()| Obj::boxed(0))
}

/// `cache.artifactDir / descr.relPath`.
fn cached_artifact_path(cache: &Obj, descr: &Obj) -> FilePath {
    let dir = artifact_dir(cache.clone());
    let rel = crate::config::artifact::rel_path(descr);
    path(join_rel(dir.to_string().as_str(), rel.to_string().as_str()))
}

/// An artifact description's hash.
fn descr_hash(descr: &Obj) -> u64 {
    descr.ctor().expect("an ArtifactDescr").u64(0)
}

fn hash_str(h: u64) -> String {
    crate::build::trace::to_string_port(h).as_str().to_string()
}

/// `Lake.CacheService.downloadArtifact descr cache service scope force`: the artifact, unless it is
/// in the cache already (with `force`, v4.37 removes the cached file first).
#[lean_obj::lean_export("Lake.CacheService.downloadArtifact", io, boxed, types(ret = "()"))]
pub fn download_artifact(
    descr: &Obj,
    cache: Obj,
    service: Obj,
    scope: Obj,
    force: bool,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let hash = descr_hash(descr);
    let url = artifact_url(hash, service.clone(), scope.clone());
    let p = cached_artifact_path(&cache, descr);
    if force {
        lio_ret(lg.io(crate::util::io::remove_file_if_exists(&p)))?;
    } else if crate::util::io::on_disk(&p) {
        return Ok(Obj::boxed(0));
    }
    lg.info(&format!(
        "{}downloading artifact {}\n  local path: {}\n  remote URL: {}",
        remote_caption(&service, &scope),
        hash_str(hash),
        p.to_string().as_str(),
        url.as_str()
    ));
    let r = download_artifact_core(hash, url, p, LArray::<Obj>::new().into_obj());
    lio_ret(lg.replay(r)).map(|_| Obj::boxed(0))
}

/// `Lake.CacheService.uploadArtifact contentHash art service scope`.
#[lean_obj::lean_export("Lake.CacheService.uploadArtifact", io, boxed, types(ret = "()"))]
pub fn upload_artifact(
    content_hash: u64,
    art: FilePath,
    service: Obj,
    scope: Obj,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let url = s3_artifact_url(content_hash, service.clone(), scope.clone());
    lg.info(&format!(
        "{}uploading artifact {}\n  local path: {}\n  remote URL: {}",
        remote_caption(&service, &scope),
        hash_str(content_hash),
        art.to_string().as_str(),
        url.as_str()
    ));
    let key = lstr(service_field(&service, 1)).clone();
    let r = upload_s3_in(
        &lg,
        &art,
        artifact_content_type().as_str(),
        url.as_str(),
        key.as_str(),
    );
    lio_ret(r).map(|()| Obj::boxed(0))
}

/// A `TransferInfo`.
fn transfer_info(url: Obj, hash: u64, path: Obj, extra_paths: Obj) -> Obj {
    Obj::new_ctor(0, [url, path, extra_paths], 8)
        .u64(0, hash)
        .finish()
}

/// A transfer's `url`, `hash`, `path` and `extraPaths`.
fn info_parts(info: &Obj) -> (&LString, u64, &FilePath, &LArray<FilePath>) {
    let c = info.ctor().expect("a TransferInfo");
    (
        LString::cast_ref(c.field(0)),
        c.u64(0),
        FilePath::cast_ref(c.field(1)),
        LArray::cast_ref(c.field(2)),
    )
}

/// `TransferInfo.addPath self path extra` (private): another path for a downloaded artifact (an
/// extra copy, or the preferred path, the old one becoming a copy).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.TransferInfo.addPath",
    boxed
)]
pub fn transfer_info_add_path(info: Obj, p: FilePath, extra: bool) -> Obj {
    let (url, hash, old, extras) = info_parts(&info);
    let (url, old, extras) = (url.clone(), old.clone(), extras.clone());
    if extra {
        transfer_info(
            url.into_obj(),
            hash,
            old.into_obj(),
            extras.push(p).into_obj(),
        )
    } else {
        transfer_info(
            url.into_obj(),
            hash,
            p.into_obj(),
            extras.push(old).into_obj(),
        )
    }
}

/// `TransferDict`'s infos and indices.
type Indices = lean_types::lean_std::data::hash_map::basic::HashMap<lean_types::Boxed<u64>, Nat>;

fn dict_parts(d: &Obj) -> (&LArray<Obj>, &Indices) {
    let c = d.ctor().expect("a TransferDict");
    (LArray::cast_ref(c.field(0)), Indices::cast_ref(c.field(1)))
}

fn dict(infos: LArray<Obj>, indices: Indices) -> Obj {
    Obj::new_ctor(0, [infos.into_obj(), indices.into_obj()], 0).finish()
}

/// `TransferDict.empty` (private).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.TransferDict.empty",
    module = "Lake.Config.Cache"
)]
pub fn transfer_dict_empty() -> Obj {
    use slean_rt::containers::HashMapExt;
    dict(LArray::new(), Indices::empty())
}

/// `TransferDict.push self url hash path` (private).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.TransferDict.push",
    boxed
)]
pub fn transfer_dict_push(d: Obj, url: LString, hash: u64, p: FilePath) -> Obj {
    use slean_rt::containers::HashMapExt;
    let (infos, indices) = dict_parts(&d);
    let (infos, indices) = (infos.clone(), indices.clone());
    drop(d);
    let n = Nat::from_u64(infos.len() as u64);
    let info = transfer_info(
        url.into_obj(),
        hash,
        p.into_obj(),
        LArray::<Obj>::new().into_obj(),
    );
    dict(infos.push(info), indices.insert(hash_key(hash), n))
}

/// `TransferDict.addIfNew self url hash path` (private).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.TransferDict.addIfNew",
    boxed
)]
pub fn transfer_dict_add_if_new(d: Obj, url: LString, hash: u64, p: FilePath) -> Obj {
    use slean_rt::containers::HashMapExt;
    if dict_parts(&d).1.contains(&hash_key(hash)) {
        d
    } else {
        transfer_dict_push(d, url, hash, p)
    }
}

/// `TransferDict.add self url hash path extra` (private): another path of a known artifact, or a
/// new transfer.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.TransferDict.add",
    boxed
)]
pub fn transfer_dict_add(d: Obj, url: LString, hash: u64, p: FilePath, extra: bool) -> Obj {
    use slean_rt::containers::HashMapExt;
    let j = dict_parts(&d)
        .1
        .get(&hash_key(hash))
        .map(|j| j.to_u64().unwrap_or(u64::MAX) as usize);
    match j {
        Some(j) => {
            let (infos, indices) = dict_parts(&d);
            let (mut infos, indices) = (infos.clone(), indices.clone());
            drop(d);
            if j < infos.len() {
                let info = infos.make_mut().take(j);
                infos = infos.set(j, transfer_info_add_path(info, p, extra));
            }
            dict(infos, indices)
        }
        None => transfer_dict_push(d, url, hash, p),
    }
}

/// A `TransferConfig` (v4.37): its `kind` (0 `get`, 1 `put`), `remoteCaption`, `infos`, `key` and
/// `finalAttempt`.
struct TransferCfg<'a> {
    kind: u8,
    remote_caption: &'a str,
    infos: &'a LArray<Obj>,
    key: &'a LString,
    final_attempt: bool,
}

fn config_parts(cfg: &Obj) -> TransferCfg<'_> {
    let c = cfg.ctor().expect("a TransferConfig");
    TransferCfg {
        kind: c.u8(0),
        remote_caption: LString::cast_ref(c.field(0)).as_str(),
        infos: LArray::cast_ref(c.field(1)),
        key: LString::cast_ref(c.field(2)),
        final_attempt: c.u8(1) != 0,
    }
}

fn transfer_config(
    kind: u8,
    remote_caption: LString,
    infos: LArray<Obj>,
    key: LString,
    final_attempt: bool,
) -> Obj {
    let fields = [remote_caption.into_obj(), infos.into_obj(), key.into_obj()];
    Obj::new_ctor(0, fields, 2)
        .u8(0, kind)
        .u8(1, u8::from(final_attempt))
        .finish()
}

/// `{cfg with infos, finalAttempt}`.
fn with_attempt(cfg: &Obj, infos: LArray<Obj>, final_attempt: bool) -> Obj {
    let c = config_parts(cfg);
    transfer_config(
        c.kind,
        LString::new(c.remote_caption),
        infos,
        c.key.clone(),
        final_attempt,
    )
}

type Settled = lean_types::lean_std::data::hash_set::basic::HashSet<Nat>;

/// A `TransferState`'s `didError`, `numSuccesses` and `settled` (v4.37: the transfers with an
/// outcome a retry cannot change).
#[derive(Clone)]
struct TransferState {
    did_error: bool,
    num_successes: Nat,
    settled: Settled,
}

impl TransferState {
    /// `{}`.
    fn new() -> Self {
        use slean_rt::containers::HashSetExt;
        TransferState {
            did_error: false,
            num_successes: Nat::from_u64(0),
            settled: Settled::empty(),
        }
    }

    fn of(s: &Obj) -> Self {
        let c = s.ctor().expect("a TransferState");
        TransferState {
            did_error: c.u8(0) != 0,
            num_successes: Nat::cast_ref(c.field(0)).clone(),
            settled: Settled::cast_ref(c.field(1)).clone(),
        }
    }

    fn into_obj(self) -> Obj {
        let fields = [self.num_successes.into_obj(), self.settled.into_obj()];
        Obj::new_ctor(0, fields, 1)
            .u8(0, u8::from(self.did_error))
            .finish()
    }

    /// `settled.insert i`.
    fn settle(&mut self, i: Nat) {
        use slean_rt::containers::HashSetExt;
        let settled = std::mem::replace(&mut self.settled, Settled::empty());
        self.settled = settled.insert(i);
    }

    /// `monitorTransfer.recordSuccess i`: the transfer settled and successful.
    fn record_success(&mut self, i: Nat) {
        self.settle(i);
        self.num_successes = self.num_successes.add(&Nat::from_u64(1));
    }
}

/// `monitorTransfer.getInfo? out` (private): the index and transfer a curl report's `urlnum`
/// names (v4.37: with its index).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.monitorTransfer.getInfo?",
    boxed
)]
pub fn monitor_transfer_get_info_q(cfg: &Obj, out: &Raw<LString, Json>) -> LOption<Obj> {
    LOption::from_option(get_info(cfg, out.as_obj()).map(|(i, info)| Prod::new(i, info).into_obj()))
}

fn get_info(cfg: &Obj, out: &Obj) -> Option<(Nat, Obj)> {
    let i = obj_get(out, "urlnum", json_nat).ok()?;
    let info = i
        .to_u64()
        .and_then(|j| config_parts(cfg).infos.get(j as usize).cloned())?;
    Some((i, info))
}

/// `monitorTransfer.logStray msg` in a running port (v4.37): a report tied to no transfer. Its
/// transfer stays unsettled, for the next attempt to retry; on the final attempt, the report is
/// an error.
fn log_stray_in(lg: &Logger<'_>, cfg: &Obj, msg: &str, s: &mut TransferState) {
    if config_parts(cfg).final_attempt {
        lg.log(crate::util::elog::ERROR, msg);
        s.did_error = true;
    } else {
        lg.warning(msg);
    }
}

/// `monitorTransfer.logStray msg` (private, v4.37, `StateT TransferState LoggerIO`).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.monitorTransfer.logStray",
    io,
    boxed
)]
pub fn monitor_transfer_log_stray(
    cfg: &Obj,
    msg: LString,
    s: Obj,
    logger: &Obj,
) -> Result<Prod<Obj, Obj>, Obj> {
    let lg = Logger(logger);
    let mut st = TransferState::of(&s);
    drop(s);
    log_stray_in(&lg, cfg, msg.as_str(), &mut st);
    Ok(Prod::new(Obj::boxed(0), st.into_obj()))
}

/// `monitorTransfer.recordSuccess i` (private, v4.37, `StateT TransferState LoggerIO`).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.monitorTransfer.recordSuccess",
    io,
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn monitor_transfer_record_success(
    i: Nat,
    s: Obj,
    _logger: &Obj,
) -> Result<Prod<Obj, Obj>, Obj> {
    let mut st = TransferState::of(&s);
    drop(s);
    st.record_success(i);
    Ok(Prod::new(Obj::boxed(0), st.into_obj()))
}

/// `monitorTransfer.recordFailure i retryable msg` in a running port (v4.37): a retryable failure
/// on a non-final attempt is a warning and leaves the transfer unsettled, for the next attempt to
/// retry; any other is an error and settles it.
fn record_failure_in(
    lg: &Logger<'_>,
    cfg: &Obj,
    i: Nat,
    retryable: bool,
    msg: &str,
    s: &mut TransferState,
) {
    if retryable && !config_parts(cfg).final_attempt {
        lg.warning(msg);
    } else {
        lg.log(crate::util::elog::ERROR, msg);
        s.settle(i);
        s.did_error = true;
    }
}

/// `monitorTransfer.recordFailure i retryable msg` (private, v4.37, `StateT TransferState
/// LoggerIO`).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.monitorTransfer.recordFailure",
    io,
    boxed
)]
pub fn monitor_transfer_record_failure(
    cfg: &Obj,
    i: Nat,
    retryable: bool,
    msg: LString,
    s: Obj,
    logger: &Obj,
) -> Result<Prod<Obj, Obj>, Obj> {
    let lg = Logger(logger);
    let mut st = TransferState::of(&s);
    drop(s);
    record_failure_in(&lg, cfg, i, retryable, msg.as_str(), &mut st);
    Ok(Prod::new(Obj::boxed(0), st.into_obj()))
}

/// The HTTP statuses `curl --retry` deems transient, and status 0 (no response arrived).
fn retryable(code: &Result<Nat, String>) -> bool {
    match code {
        Ok(c) => matches!(c.to_u64(), Some(0 | 408 | 429 | 500 | 502 | 503 | 504)),
        Err(_) => true,
    }
}

/// `Lake.CacheService.retryableStatus code?` (private, v4.37): whether a transfer failing with
/// this status may succeed if retried (an unreadable status is retried too).
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.retryableStatus",
    boxed
)]
pub fn retryable_status(code: &Except<LString, Nat>) -> bool {
    retryable(&except_code(code))
}

/// An `Except String Nat` status as a Rust result.
fn except_code(code: &Except<LString, Nat>) -> Result<Nat, String> {
    match code.view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    }
}

/// The number of attempts of a batch transfer: one, then retries of the transfers whose failure a
/// retry may fix.
const TRANSFER_ATTEMPTS: usize = 3;

/// `Lake.CacheService.transferAttempts` (private, v4.37): 3.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.transferAttempts",
    module = "Lake.Config.Cache"
)]
pub fn transfer_attempts() -> Nat {
    Nat::from_u64(TRANSFER_ATTEMPTS as u64)
}

/// `monitorTransfer.handleFailure` in a running `LoggerIO` port, on the state `s`.
#[allow(clippy::too_many_arguments)]
fn handle_failure_in(
    lg: &Logger<'_>,
    cfg: &Obj,
    h_out: &Obj,
    i: Nat,
    info: &Obj,
    retryable: bool,
    code: &Result<Nat, String>,
    out: &Obj,
    line: &str,
    s: &mut TransferState,
) -> Lio<()> {
    let c = config_parts(cfg);
    let (url, hash, p, _) = info_parts(info);
    let action = if c.kind == 0 { "download" } else { "upload" };
    let mut msg = format!(
        "{}failed to {action} artifact {}",
        c.remote_caption,
        hash_str(hash)
    );
    if let Ok(code) = code {
        msg = format!("{msg} (status code: {code})");
    }
    if let Ok(err) = obj_get(out, "errormsg", json_get_str) {
        msg = format!("{msg}\n  curl error: {}", err.as_str());
    }
    msg = format!(
        "{msg}\n  local path: {}\n  remote URL: {}",
        p.to_string().as_str(),
        url.as_str()
    );
    if c.kind == 0 {
        let tmp = download_tmp_path(p.clone());
        // Response bodies of 404s are ignored.
        if !matches!(code, Ok(c) if *c == Nat::from_u64(404)) {
            if let Ok(size) = obj_get(out, "size_download", json_nat) {
                if size > Nat::from_u64(0) {
                    if let Ok(ty) = obj_get(out, "content_type", json_get_str) {
                        if ty.as_bytes() != artifact_content_type().as_bytes() {
                            if let Ok(resp) = slean_init::system::init::system::io::read_file(&tmp)
                            {
                                msg = format!("{msg}\nunexpected response:\n{}", resp.as_str());
                            }
                        }
                    }
                }
            }
        }
    } else if let Ok(size) = obj_get(out, "size_download", json_nat) {
        if size > Nat::from_u64(0) {
            // `size.toUSize`: wraps past the word size.
            let n = size.to_u64().unwrap_or(0) as usize;
            let bytes = lg.io(lean_types::externs::init::system::io::handle_read(h_out, n))?;
            if let Ok(resp) =
                std::str::from_utf8(lean_obj::LByteArray::cast_ref(bytes.obj()).as_slice())
            {
                msg = format!("{msg}\nunexpected response:\n{resp}");
            }
        }
    }
    record_failure_in(lg, cfg, i, retryable, &msg, s);
    let line = slean_base::chars::trim_ascii_end(line);
    lg.verbose(&format!("curl JSON: {line}"));
    Ok(())
}

/// `monitorTransfer.handleFailure i info retryable code? out line` (private, `StateT
/// TransferState LoggerIO` in v4.37): the failed transfer's message, with the response when it is
/// not an artifact, recorded as a failure (retryable or not).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.monitorTransfer.handleFailure",
    io,
    boxed
)]
pub fn monitor_transfer_handle_failure(
    cfg: Obj,
    h_out: &Obj,
    i: Nat,
    info: Obj,
    retryable: bool,
    code: Except<LString, Nat>,
    out: &Raw<LString, Json>,
    line: LString,
    s: Obj,
    logger: &Obj,
) -> Result<Prod<Obj, Obj>, Obj> {
    let lg = Logger(logger);
    let code = except_code(&code);
    let mut st = TransferState::of(&s);
    drop(s);
    let r = handle_failure_in(
        &lg,
        &cfg,
        h_out,
        i,
        &info,
        retryable,
        &code,
        out.as_obj(),
        line.as_str(),
        &mut st,
    );
    lio_ret(r).map(|()| Prod::new(Obj::boxed(0), st.into_obj()))
}

/// `monitorTransfer.handleTransfer` in a running `LoggerIO` port, on the state `s`.
#[allow(clippy::too_many_arguments)]
fn handle_transfer_in(
    lg: &Logger<'_>,
    cfg: &Obj,
    h_out: &Obj,
    i: Nat,
    info: &Obj,
    code: &Nat,
    out: &Obj,
    line: &str,
    s: &mut TransferState,
) -> Lio<()> {
    let c = config_parts(cfg);
    let (url, hash, p, extra_paths) = info_parts(info);
    if c.kind != 0 {
        lg.info(&format!(
            "{}uploaded artifact {}\n  local path: {}\n  remote URL: {}",
            c.remote_caption,
            hash_str(hash),
            p.to_string().as_str(),
            url.as_str()
        ));
        s.record_success(i);
        return Ok(());
    }
    let log_download = || {
        lg.info(&format!(
            "{}downloaded artifact {}\n  local path: {}\n  remote URL: {}",
            c.remote_caption,
            hash_str(hash),
            p.to_string().as_str(),
            url.as_str()
        ))
    };
    let tmp = download_tmp_path(p.clone());
    match slean_init::system::init::system::io::read_bin_file(&tmp) {
        Ok(contents) => {
            log_download();
            let actual = hash_of_byte_array(&contents);
            if actual != hash {
                record_failure_in(lg, cfg, i, true, &hash_mismatch(&tmp, actual), s);
            } else if let Err(e) =
                crate::util::io::write_bin_file_atomic_if_new(p.clone(), &contents)
            {
                record_failure_in(lg, cfg, i, false, &write_failed(p, e), s);
            } else {
                // `try IO.FS.removeFile tmpPath catch _ => pure ()`
                drop(lean_types::externs::init::system::io::remove_file(&tmp));
                // No intra-cache hard links (they break permissions and pruning): copies.
                for extra in extra_paths.iter() {
                    if let Err(e) =
                        crate::util::io::write_bin_file_atomic_if_new(extra.clone(), &contents)
                    {
                        lg.log(crate::util::elog::ERROR, &write_failed(extra, e));
                        s.did_error = true;
                    }
                }
                s.record_success(i);
            }
            Ok(())
        }
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => handle_failure_in(
            lg,
            cfg,
            h_out,
            i,
            info,
            true,
            &Ok(code.clone()),
            out,
            line,
            s,
        ),
        Err(e) => {
            log_download();
            record_failure_in(lg, cfg, i, false, &read_failed(&tmp, e), s);
            Ok(())
        }
    }
}

/// `monitorTransfer.handleTransfer i info code out line` (private, `StateT TransferState
/// LoggerIO`): a completed transfer (v4.37: a download checked against its hash and written
/// atomically into place, unless there; a mismatch is a retryable failure).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.monitorTransfer.handleTransfer",
    io,
    boxed
)]
pub fn monitor_transfer_handle_transfer(
    cfg: Obj,
    h_out: &Obj,
    i: Nat,
    info: Obj,
    code: Nat,
    out: &Raw<LString, Json>,
    line: LString,
    s: Obj,
    logger: &Obj,
) -> Result<Prod<Obj, Obj>, Obj> {
    let lg = Logger(logger);
    let mut st = TransferState::of(&s);
    drop(s);
    let r = handle_transfer_in(
        &lg,
        &cfg,
        h_out,
        i,
        &info,
        &code,
        out.as_obj(),
        line.as_str(),
        &mut st,
    );
    lio_ret(r).map(|()| Prod::new(Obj::boxed(0), st.into_obj()))
}

/// `monitorTransfer` in a running `LoggerIO` port: each curl report line until a blank one.
fn monitor_in(
    lg: &Logger<'_>,
    cfg: &Obj,
    h: &Obj,
    h_out: &Obj,
    mut s: TransferState,
) -> Lio<TransferState> {
    let caption = config_parts(cfg).remote_caption;
    loop {
        let line = lg.io(lean_types::externs::init::system::io::get_line(h))?;
        let line = line.as_str();
        let trimmed = slean_base::chars::trim_ascii(line);
        if trimmed.is_empty() {
            return Ok(s);
        }
        match json_parse(line).and_then(|j| json_object(&j)) {
            Ok(out) => {
                let Some((i, info)) = get_info(cfg, &out) else {
                    let msg = format!("{caption}unidentifiable transfer completed: {trimmed}");
                    log_stray_in(lg, cfg, &msg, &mut s);
                    continue;
                };
                {
                    use slean_rt::containers::HashSetExt;
                    if s.settled.contains(&i) {
                        lg.warning(&format!(
                            "{caption}duplicate report for a transfer: {trimmed}"
                        ));
                        continue;
                    }
                }
                // `.ok none` or `.ok (some 0)`.
                let exit_ok = obj_get_q(&out, "exitcode", json_nat)
                    .is_ok_and(|c| c.is_none_or(|c| c.is_zero()));
                if exit_ok {
                    match obj_get(&out, "http_code", json_nat) {
                        Ok(code) if code == Nat::from_u64(200) || code == Nat::from_u64(201) => {
                            handle_transfer_in(
                                lg, cfg, h_out, i, &info, &code, &out, line, &mut s,
                            )?;
                        }
                        code => {
                            let r = retryable(&code);
                            handle_failure_in(
                                lg, cfg, h_out, i, &info, r, &code, &out, line, &mut s,
                            )?;
                        }
                    }
                } else {
                    // curl failed the transfer itself (e.g., a dropped connection), whatever the
                    // HTTP status: usually transient.
                    let code = obj_get(&out, "http_code", json_nat);
                    handle_failure_in(lg, cfg, h_out, i, &info, true, &code, &out, line, &mut s)?;
                }
            }
            Err(e) => {
                let msg = format!("curl produced invalid JSON: {e}; received: {trimmed}");
                log_stray_in(lg, cfg, &msg, &mut s);
            }
        }
    }
}

/// `monitorTransfer cfg h hOut s` (private): the transfers curl reports on `h`, one JSON object a
/// line.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.monitorTransfer",
    io,
    boxed
)]
pub fn monitor_transfer(cfg: Obj, h: &Obj, h_out: Obj, s: Obj, logger: &Obj) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let st = TransferState::of(&s);
    drop(s);
    let r = monitor_in(&lg, &cfg, h, &h_out, st);
    lio_ret(r).map(TransferState::into_obj)
}

/// `IO.FS.withTempFile f` in `LoggerIO`: `f` on a new temporary file, removed afterwards (its
/// removal failing fails the whole).
fn with_temp_file<T>(lg: &Logger<'_>, f: impl FnOnce(&Obj, &FilePath) -> Lio<T>) -> Lio<T> {
    let hp = lg.io(lean_types::externs::init::system::io::create_temp_file())?;
    let (h, p) = (hp.fst().clone(), hp.snd().clone());
    drop(hp);
    let r = f(&h, &p);
    lg.io(lean_types::externs::init::system::io::remove_file(&p))?;
    r
}

/// `runTransferAttempt` in a running `LoggerIO` port (v4.37): one curl process (`-Z`) for the
/// transfers, monitored through its JSON reports (no `--retry`: `transferArtifacts` retries).
fn run_transfer_attempt_in(lg: &Logger<'_>, cfg: &Obj) -> Lio<TransferState> {
    let c = config_parts(cfg);
    with_temp_file(lg, |h, cfg_path| {
        let q = |s: &str| {
            slean_init::core_data::init::data::repr::string_quote(LString::new(s))
                .as_str()
                .to_string()
        };
        let put = |s: String| -> Lio<()> {
            lg.io(slean_init::system::init::system::io::handle_put_str_ln(
                h,
                LString::new(&s),
            ))
            .map(drop)
        };
        let config = cfg_path.to_string().as_str().to_string();
        let strs = |xs: &[&str]| xs.iter().map(|s| s.to_string()).collect::<Vec<String>>();
        let args: Vec<String> = if c.kind == 0 {
            for info in c.infos.iter() {
                let (url, _, p, _) = info_parts(info);
                let tmp = download_tmp_path(p.clone());
                lg.io(crate::util::io::remove_file_if_exists(&tmp))?;
                put(format!("url = {}", q(url.as_str())))?;
                put(format!("-o {}", q(tmp.to_string().as_str())))?;
            }
            lg.io(lean_types::externs::init::system::io::flush(h))?;
            strs(&[
                "-Z",
                "-X",
                "GET",
                "-L",
                "-s",
                "-w",
                "%{stderr}%{json}\n",
                "--config",
                &config,
            ])
        } else {
            for info in c.infos.iter() {
                let (url, _, p, _) = info_parts(info);
                put(format!("-T {}", q(p.to_string().as_str())))?;
                put(format!("url = {}", q(url.as_str())))?;
            }
            lg.io(lean_types::externs::init::system::io::flush(h))?;
            let ct = format!("Content-Type: {}", artifact_content_type().as_str());
            strs(&[
                "-Z",
                "-X",
                "PUT",
                "-L",
                "-H",
                &ct,
                "--aws-sigv4",
                "aws:amz:auto:s3",
                "--user",
                c.key.as_str(),
                "-s",
                "-w",
                "%{stderr}%{json}\n",
                "--config",
                &config,
            ])
        };
        let spawn = curl_piped(args);
        let cfg_stdio = StdioConfig::mk(Stdio::Inherit, Stdio::Piped, Stdio::Piped);
        let child: Child = lg.io(lean_types::externs::init::system::io::spawn(spawn))?;
        let mut s = monitor_in(
            lg,
            cfg,
            child.stderr(),
            child.stdout(),
            TransferState::new(),
        )?;
        let rc = lg.io(lean_types::externs::init::system::io::child_wait(
            &cfg_stdio, &child,
        ))?;
        let stdout = lg.io(slean_init::system::init::system::io::handle_read_to_end(
            child.stdout(),
        ))?;
        if !stdout.as_str().is_empty() {
            lg.warning(&format!(
                "{}curl produced unexpected output:\n{}",
                c.remote_caption,
                slean_base::chars::trim_ascii_end(stdout.as_str())
            ));
        }
        if rc != 0 {
            // Per-transfer failures are reported above; curl's own exit code matters only when no
            // attempt remains (e.g., curl failed before reporting any).
            let msg = format!("{}curl exited with code {rc}", c.remote_caption);
            if c.final_attempt {
                lg.log(crate::util::elog::ERROR, &msg);
                s.did_error = true;
                return Ok(s);
            }
            lg.verbose(&msg);
        }
        Ok(s)
    })
}

/// `runTransferAttempt cfg` (private, v4.37): one attempt of a batch transfer.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.runTransferAttempt",
    io,
    boxed
)]
pub fn run_transfer_attempt(cfg: Obj, logger: &Obj) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    lio_ret(run_transfer_attempt_in(&lg, &cfg)).map(TransferState::into_obj)
}

/// `transferArtifacts` in a running `LoggerIO` port (v4.37): up to `transferAttempts` attempts,
/// each retrying the previous one's unsettled transfers after a back-off of `attempt` seconds.
fn transfer_in(lg: &Logger<'_>, cfg: &Obj) -> Lio<()> {
    use slean_rt::containers::HashSetExt;
    let c = config_parts(cfg);
    let action = if c.kind == 0 { "download" } else { "upload" };
    let mut did_error = false;
    let mut num_successes = Nat::from_u64(0);
    let mut infos = c.infos.clone();
    for attempt in 1..=TRANSFER_ATTEMPTS {
        let final_attempt = attempt == TRANSFER_ATTEMPTS;
        let s = run_transfer_attempt_in(lg, &with_attempt(cfg, infos.clone(), final_attempt))?;
        did_error = did_error || s.did_error;
        num_successes = num_successes.add(&s.num_successes);
        let retry: Vec<Obj> = infos
            .iter()
            .enumerate()
            .filter(|(i, _)| !s.settled.contains(&Nat::from_u64(*i as u64)))
            .map(|(_, info)| info.clone())
            .collect();
        if retry.is_empty() {
            break;
        }
        let n = retry.len();
        infos = LArray::from_vec(retry);
        if !final_attempt {
            lg.warning(&format!(
                "{}retrying {n} failed {action}(s) (attempt {} of {TRANSFER_ATTEMPTS})",
                c.remote_caption,
                attempt + 1
            ));
            // Back off before retrying, as `curl --retry` did.
            slean_init::system::init::system::io::sleep((1000 * attempt) as u32);
        }
    }
    if num_successes < Nat::from_u64(c.infos.len() as u64) {
        lg.log(
            crate::util::elog::ERROR,
            &format!("{}failed to {action} some artifacts", c.remote_caption),
        );
        did_error = true;
    }
    if did_error { Err(()) } else { Ok(()) }
}

/// `transferArtifacts cfg` (private): the transfers, retried as `transfer_in` says.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.transferArtifacts",
    io,
    boxed,
    types(ret = "()")
)]
pub fn transfer_artifacts(cfg: Obj, logger: &Obj) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    lio_ret(transfer_in(&lg, &cfg)).map(|()| Obj::boxed(0))
}

/// `downloadArtifacts.createExtraPaths path extraPaths` (private): copies of the artifact.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.downloadArtifacts.createExtraPaths",
    io,
    boxed,
    types(ret = "()")
)]
pub fn download_artifacts_create_extra_paths(
    p: &FilePath,
    extra_paths: &LArray<FilePath>,
) -> Result<Obj, IoError> {
    let contents = slean_init::system::init::system::io::read_bin_file(p)?;
    for extra in extra_paths.iter() {
        crate::util::io::write_whole(extra, &contents, |_| Ok(()))?;
    }
    Ok(Obj::boxed(0))
}

/// `ReservoirResp (Array String)`'s `fromJson?`: the URLs, or Reservoir's status and message.
fn reservoir_urls(val: &Json) -> Result<Result<Vec<LString>, (Nat, LString)>, String> {
    crate::util::reservoir::from_json_with(val, |j| match j.as_obj().ctor() {
        Some(c) if c.tag() == 4 => LArray::<Obj>::cast_ref(c.field(0))
            .iter()
            .map(json_get_str)
            .collect(),
        _ => Err("expected JSON array".to_string()),
    })
}

/// `downloadArtifacts.fetchUrls` in a running `LoggerIO` port.
fn fetch_urls_in(lg: &Logger<'_>, url: &str, infos: LArray<Obj>) -> Lio<LArray<Obj>> {
    with_temp_file(lg, |h, p| {
        let hashes = infos
            .iter()
            .map(|i| crate::build::trace::to_json(info_parts(i).1))
            .collect::<Vec<_>>();
        let body =
            Json::from_obj(Obj::new_ctor(4, [LArray::from_vec(hashes).into_obj()], 0).finish());
        let body = slean_lean::data::data::json::compress(body);
        lg.io(lean_types::externs::init::system::io::put_str(h, &body))?;
        lg.io(lean_types::externs::init::system::io::flush(h))?;
        let mut args: Vec<String> = [
            "-X",
            "POST",
            "-L",
            "-d",
            &format!("@{}", p.to_string().as_str()),
            "--retry",
            "3",
            "-s",
            "-w",
            "%{stderr}%{json}\n",
            "-H",
            "Content-Type: application/json",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        for header in crate::util::reservoir::lake_headers().iter() {
            args.push("-H".to_string());
            args.push(header.as_str().to_string());
        }
        args.push(url.to_string());
        let spawn = curl_piped(args);
        lg.verbose(crate::util::proc::mk_cmd_log(spawn.clone()).as_str());
        let out = lg.io(slean_init::system::init::system::io::output(
            spawn,
            LOption::none(),
        ))?;
        let (stdout, stderr) = (out.stdout().as_str(), out.stderr().as_str());
        match json_parse(stdout).and_then(|j| reservoir_urls(&j)) {
            Ok(Ok(urls)) => {
                if infos.len() == urls.len() {
                    let mut infos = infos;
                    for (i, u) in urls.into_iter().enumerate() {
                        let info = infos.make_mut().take(i);
                        let (_, hash, p, extras) = info_parts(&info);
                        let info2 = transfer_info(
                            u.into_obj(),
                            hash,
                            p.clone().into_obj(),
                            extras.clone().into_obj(),
                        );
                        infos = infos.set(i, info2);
                    }
                    Ok(infos)
                } else {
                    lg.error(&format!(
                        "failed to fetch artifact URLs\n  POST {url}\nIncorrect number of results: expected {}, got {}",
                        infos.len(),
                        urls.len()
                    ))
                }
            }
            Ok(Err((status, message))) => lg.error(&format!(
                "failed to fetch artifact URLs (status code: {status})\n  POST {url}\nReservoir error: {}", message.as_str()
            )),
            Err(_) => {
                match json_parse(stderr).and_then(|j| json_object(&j)) {
                    Ok(out) => {
                        let mut msg = "failed to fetch artifact URLs".to_string();
                        if let Ok(code) = obj_get(&out, "http_code", json_nat) {
                            msg = format!("{msg} (status code: {code})");
                        }
                        msg = format!("{msg}\n  POST {url}");
                        if let Ok(err) = obj_get(&out, "errormsg", json_get_str) {
                            msg = format!("{msg}\n  Transfer error: {}", err.as_str());
                        }
                        if !stdout.is_empty() {
                            msg = format!(
                                "{msg}\nstdout:\n{}",
                                slean_base::chars::trim_ascii_end(&stdout)
                            );
                        }
                        lg.log(crate::util::elog::ERROR, &msg);
                        lg.verbose(&format!(
                            "curl JSON:\n{}",
                            slean_base::chars::trim_ascii_end(&stderr)
                        ));
                    }
                    Err(e) => {
                        // The source's second line has no string gap: its newline and indentation
                        // are part of the message.
                        lg.log(
                            crate::util::elog::ERROR,
                            &format!(
                                "failed to fetch artifact URLs\n  POST {url}\n          \nInvalid curl JSON: {e}; received: {}",
                                slean_base::chars::trim_ascii(stderr)
                            ),
                        );
                        if !stdout.is_empty() {
                            lg.warning(&format!(
                                "curl produced unexpected output:\n{}",
                                slean_base::chars::trim_ascii_end(&stdout)
                            ));
                        }
                    }
                }
                lg.error(&format!("curl exited with code {}", out.exit_code()))
            }
        }
    })
}

/// `downloadArtifacts.fetchUrls url infos` (private): the artifacts' cloud storage URLs, from one
/// Reservoir request.
#[lean_obj::lean_export(
    "_private.Lake.Config.Cache.0.Lake.CacheService.downloadArtifacts.fetchUrls",
    io,
    boxed
)]
pub fn download_artifacts_fetch_urls(
    url: LString,
    infos: LArray<Obj>,
    logger: &Obj,
) -> Result<LArray<Obj>, Obj> {
    let lg = Logger(logger);
    lio_ret(fetch_urls_in(&lg, url.as_str(), infos))
}

/// `downloadArtifacts` in a running `LoggerIO` port.
fn download_artifacts_in(
    lg: &Logger<'_>,
    descrs: &LArray<Obj>,
    cache: &Obj,
    service: &Obj,
    scope: &Obj,
    force: bool,
) -> Lio<()> {
    if descrs.is_empty() {
        lg.warning("no artifacts to download");
        return Ok(());
    }
    let mut d = transfer_dict_empty();
    for descr in descrs.iter() {
        let hash = descr_hash(descr);
        let url = artifact_url(hash, service.clone(), scope.clone());
        let p = cached_artifact_path(cache, descr);
        d = if force {
            lg.io(crate::util::io::remove_file_if_exists(&p))?;
            transfer_dict_add(d, url, hash, p, true)
        } else if crate::util::io::on_disk(&p) {
            transfer_dict_add(d, url, hash, p, false)
        } else {
            transfer_dict_add(d, url, hash, p, true)
        };
    }
    let all = dict_parts(&d).0.clone();
    let mut infos = Vec::new();
    for info in all.iter() {
        let (_, _, p, extras) = info_parts(info);
        let keep = if extras.is_empty() {
            !crate::util::io::on_disk(p)
        } else {
            match download_artifacts_create_extra_paths(p, extras) {
                Ok(_) => false,
                Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => true,
                Err(e) => {
                    let e = slean_init::system::init::system::io_error::to_string(e);
                    return lg.error(&format!("failed to copy artifact: {}", e.as_str()));
                }
            }
        };
        if keep {
            infos.push(info.clone());
        }
    }
    if infos.is_empty() {
        return Ok(());
    }
    let mut infos = LArray::from_vec(infos);
    if cache_service_is_reservoir(service) {
        // One request for the cloud storage URLs, not to hammer Reservoir's web host.
        let url = reservoir_artifacts_url(service.clone(), scope.clone());
        infos = fetch_urls_in(lg, url.as_str(), infos)?;
    }
    lg.io(slean_init::system::init::system::io::create_dir_all(
        artifact_dir(cache.clone()),
    ))?;
    let caption = LString::new(&remote_caption(service, scope));
    let cfg = transfer_config(0, caption, infos, LString::new(""), true);
    transfer_in(lg, &cfg)
}

/// `Lake.CacheService.downloadArtifacts descrs cache service scope force`: the artifacts not in the
/// cache yet (copies of the ones it has), with one curl process.
#[lean_obj::lean_export("Lake.CacheService.downloadArtifacts", io, boxed, types(ret = "()"))]
pub fn download_artifacts(
    descrs: &LArray<Obj>,
    cache: Obj,
    service: Obj,
    scope: Obj,
    force: bool,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let r = download_artifacts_in(&lg, descrs, &cache, &service, &scope, force);
    lio_ret(r).map(|()| Obj::boxed(0))
}

/// `Lake.CacheService.downloadOutputArtifacts map cache service localScope remoteScope force`
/// (deprecated): the map's outputs written to the cache, then their artifacts downloaded.
#[lean_obj::lean_export(
    "Lake.CacheService.downloadOutputArtifacts",
    io,
    boxed,
    types(ret = "()")
)]
pub fn download_output_artifacts(
    map: CacheMap,
    cache: Obj,
    service: Obj,
    local_scope: LString,
    remote_scope: Obj,
    force: bool,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let r = (|| {
        let name = LOption::<Obj>::cast_ref(service_field(&service, 0)).clone();
        lg.io(write_map_in(
            &cache,
            &local_scope,
            &map,
            &name,
            &LOption::some(remote_scope.clone()),
            true,
        ))?;
        let descrs = lift_log(&lg, |log| collect_in(log, &map))?;
        download_artifacts_in(&lg, &descrs, &cache, &service, &remote_scope, force)
    })();
    lio_ret(r).map(|()| Obj::boxed(0))
}

/// `Lake.CacheService.uploadArtifacts descrs paths service scope`: the artifacts, once each, with
/// one curl process.
#[lean_obj::lean_export("Lake.CacheService.uploadArtifacts", io, boxed, types(ret = "()"))]
pub fn upload_artifacts(
    n: Nat,
    descrs: &lean_types::init::data::vector::basic::Vector<Obj>,
    paths: &lean_types::init::data::vector::basic::Vector<FilePath>,
    service: Obj,
    scope: Obj,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    if n.is_zero() {
        lg.warning("no artifacts to upload");
        return Ok(Obj::boxed(0));
    }
    let n = n.to_u64().map_or(usize::MAX, |n| n as usize);
    // A `Vector` is its array.
    let descrs = LArray::<Obj>::cast_ref(descrs.as_obj());
    let paths = LArray::<FilePath>::cast_ref(paths.as_obj());
    let mut d = transfer_dict_empty();
    for (descr, p) in descrs.iter().zip(paths.iter()).take(n) {
        let hash = descr_hash(descr);
        let url = artifact_url(hash, service.clone(), scope.clone());
        d = transfer_dict_add_if_new(d, url, hash, p.clone());
    }
    let infos = dict_parts(&d).0.clone();
    let key = lstr(service_field(&service, 1)).clone();
    let caption = LString::new(&remote_caption(&service, &scope));
    let cfg = transfer_config(1, caption, infos, key, true);
    lio_ret(transfer_in(&lg, &cfg)).map(|()| Obj::boxed(0))
}

/// `Lake.CacheService.downloadRevisionOutputs? rev cache service localScope remoteScope platform
/// toolchain force`: the revision's input-to-output mappings, downloaded unless they are in the
/// cache (nothing when the service has none).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.CacheService.downloadRevisionOutputs?", io, boxed)]
pub fn download_revision_outputs_q(
    rev: LString,
    cache: Obj,
    service: Obj,
    local_scope: LString,
    remote_scope: Obj,
    platform: &Obj,
    toolchain: &Obj,
    force: bool,
    logger: &Obj,
) -> Result<LOption<CacheMap>, Obj> {
    let lg = Logger(logger);
    let pi = cache_platform_is_none(platform);
    let r = (|| {
        let p = revision_path(cache.clone(), local_scope.clone(), rev.clone());
        let load = |lg: &Logger<'_>, p: &FilePath| {
            lift_log(lg, |log| load_in(log, p, pi, false))
                .map(|m| LOption::some(m.expect("a cache map")))
        };
        if slean_init::system::init::system::io::path_exists(&p) && !force {
            return load(&lg, &p);
        }
        let url = revision_url(
            &rev,
            service.clone(),
            remote_scope.clone(),
            platform,
            toolchain,
        );
        lg.info(&format!(
            "{}: downloading build outputs for revision {}\n  local path: {}\n  remote URL: {}",
            local_scope.as_str(),
            rev.as_str(),
            p.to_string().as_str(),
            url.as_str()
        ));
        let headers = if cache_service_is_reservoir(&service) {
            crate::util::reservoir::lake_headers()
        } else {
            LArray::new()
        };
        let contents = lift_log(&lg, |log| {
            crate::util::url::get_url_q_in(log, url.as_str(), &headers)
        });
        let contents = match contents {
            Ok(c) => c,
            Err(()) => {
                lg.log(
                    crate::util::elog::ERROR,
                    &format!(
                        "{}output lookup failed",
                        remote_caption(&service, &remote_scope)
                    ),
                );
                return Err(());
            }
        };
        let Some(contents) = contents else {
            return Ok(LOption::none());
        };
        lg.io(crate::util::io::create_parent_dirs(p.clone()))?;
        lg.io(slean_init::system::init::system::io::write_file(
            &p,
            &LString::new(&contents),
        ))?;
        load(&lg, &p)
    })();
    lio_ret(r)
}

/// `Lake.CacheService.uploadRevisionOutputs rev outputs service scope platform toolchain`.
#[lean_obj::lean_export(
    "Lake.CacheService.uploadRevisionOutputs",
    io,
    boxed,
    types(ret = "()")
)]
pub fn upload_revision_outputs(
    rev: &LString,
    outputs: FilePath,
    service: Obj,
    scope: Obj,
    platform: &Obj,
    toolchain: &Obj,
    logger: &Obj,
) -> Result<Obj, Obj> {
    let lg = Logger(logger);
    let url = s3_revision_url(rev, service.clone(), scope.clone(), platform, toolchain);
    lg.info(&format!(
        "{}uploading build outputs for revision {}\n  local path: {}\n  remote URL: {}",
        remote_caption(&service, &scope),
        rev.as_str(),
        outputs.to_string().as_str(),
        url.as_str()
    ));
    let key = lstr(service_field(&service, 1)).clone();
    let r = upload_s3_in(
        &lg,
        &outputs,
        map_content_type().as_str(),
        url.as_str(),
        key.as_str(),
    );
    lio_ret(r).map(|()| Obj::boxed(0))
}

// ----- Cache diagnostics (v4.37, "for internal use only"): messages `lake cache` and the build's
// cache fetch share.

/// `Lake.Internal.packageHasChanges pkg`.
#[lean_obj::lean_export("Lake.Internal.packageHasChanges")]
pub fn internal_package_has_changes(pkg: LString) -> LString {
    LString::new(&format!(
        "{}: package has changes; only artifacts for committed code will be downloaded",
        pkg.as_str()
    ))
}

/// `Lake.Internal.packageServiceRequiresScope pkg service`.
#[lean_obj::lean_export("Lake.Internal.packageServiceRequiresScope", boxed)]
pub fn internal_package_service_requires_scope(pkg: LString, service: &LString) -> LString {
    LString::new(&format!(
        "{}: package's configured download service `{}` requires a scope; only unscoped \
         services are supported for `downloadCacheService`; ensure the service is configured \
         with `hasPackageScopes = false`",
        pkg.as_str(),
        service.as_str()
    ))
}

/// `Lake.Internal.packageNotReservoir pkg`.
#[lean_obj::lean_export("Lake.Internal.packageNotReservoir")]
pub fn internal_package_not_reservoir(pkg: LString) -> LString {
    LString::new(&format!(
        "{}: a Reservoir service is configured, but the package is not a Reservoir dependency",
        pkg.as_str()
    ))
}

/// `Lake.Internal.noOutputsForRev service remoteScope rev`.
#[lean_obj::lean_export("Lake.Internal.noOutputsForRev", boxed)]
pub fn internal_no_outputs_for_rev(service: Obj, remote_scope: &Obj, rev: &LString) -> LString {
    LString::new(&format!(
        "{}outputs not found for revision {}",
        remote_caption(&service, remote_scope),
        rev.as_str()
    ))
}

/// `Lake.Internal.noOutputs service remoteScope maxRevs revs`: none `for any revision` when the
/// search was unbounded (`maxRevs = 0`) or ran out of revisions, else none `in {maxRevs}
/// revisions from HEAD`.
#[lean_obj::lean_export("Lake.Internal.noOutputs", boxed)]
pub fn internal_no_outputs(
    service: Obj,
    remote_scope: &Obj,
    max_revs: Nat,
    revs: &LArray<LString>,
) -> LString {
    let revisions = if max_revs.is_zero() || Nat::from_u64(revs.len() as u64) < max_revs {
        "for any revision".to_string()
    } else {
        format!("in {max_revs} revisions from HEAD")
    };
    LString::new(&format!(
        "{}no outputs found {revisions}",
        remote_caption(&service, remote_scope)
    ))
}

// ----- The module's instances, built in Rust (spec 002 FR16): each class instance of a method
// is the closure over the method's exported symbol (the shape compiled code builds).

lean_obj::import! {
    pap fn cache_output_from_json_pap() -> lean_obj::closure::Closure = "l_Lake_CacheOutput_fromJson_x3f" / 1;
    pap fn cache_output_to_json_pap() -> lean_obj::closure::Closure = "l_Lake_CacheOutput_toJson" / 1;
    pap fn service_name_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_CacheServiceName_toString___boxed" / 1;
    pap fn service_scope_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_CacheServiceScope_toString___boxed" / 1;
    pap fn service_kind_to_string_pap() -> lean_obj::closure::Closure = "l_Lake_CacheServiceKind_toString___boxed" / 1;
}

/// `Lake.CacheServiceKind.instToString` (v4.37): `⟨CacheServiceKind.toString⟩`.
#[lean_obj::lean_export("Lake.CacheServiceKind.instToString", module = "Lake.Config.Cache")]
pub fn cache_service_kind_inst_to_string() -> Obj {
    service_kind_to_string_pap().into_obj()
}

/// `Lake.instTypeNameCacheService` (v4.37, `deriving TypeName`, and its hygienic `instImpl`):
/// the name `Lake.CacheService`.
#[lean_obj::lean_export(
    "Lake.instImpl._@.Lake.Config.Cache.3424128028._hygCtx._hyg.18",
    module = "Lake.Config.Cache"
)]
#[lean_obj::lean_export("Lake.instTypeNameCacheService", module = "Lake.Config.Cache")]
pub fn inst_type_name_cache_service() -> Obj {
    lean_name!("Lake.CacheService").into_obj()
}

/// `Lake.CacheOutput.instFromJson`: `⟨CacheOutput.fromJson?⟩`.
#[lean_obj::lean_export("Lake.CacheOutput.instFromJson", module = "Lake.Config.Cache")]
pub fn cache_output_inst_from_json() -> Obj {
    cache_output_from_json_pap().into_obj()
}

/// `Lake.CacheOutput.instToJson`: `⟨CacheOutput.toJson⟩`.
#[lean_obj::lean_export("Lake.CacheOutput.instToJson", module = "Lake.Config.Cache")]
pub fn cache_output_inst_to_json() -> Obj {
    cache_output_to_json_pap().into_obj()
}

/// `Lake.CacheServiceName.instToString`: `⟨CacheServiceName.toString⟩`.
#[lean_obj::lean_export("Lake.CacheServiceName.instToString", module = "Lake.Config.Cache")]
pub fn cache_service_name_inst_to_string() -> Obj {
    service_name_to_string_pap().into_obj()
}

/// `Lake.CacheServiceScope.instToString`: `⟨CacheServiceScope.toString⟩`.
#[lean_obj::lean_export("Lake.CacheServiceScope.instToString", module = "Lake.Config.Cache")]
pub fn cache_service_scope_inst_to_string() -> Obj {
    service_scope_to_string_pap().into_obj()
}

/// `Lake.instInhabitedCache.default` and `Lake.instInhabitedCache`: the derived `⟨""⟩` (a
/// cache is its directory).
pub fn inst_inhabited_cache() -> Obj {
    LString::new("").into_obj()
}

/// `Lake.instInhabitedCacheOutput.default` and `Lake.instInhabitedCacheOutput`: the derived
/// `⟨Json.null, none, none⟩`.
pub fn inst_inhabited_cache_output() -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0), Obj::boxed(0), Obj::boxed(0)], 0).finish()
}

// ----- The instance-parameterized wrappers (`[ToJson α]`: the instance is the method's
// closure).

lean_obj::import! {
    /// `ST.Prim.Ref.take`.
    fn st_ref_take(r: &Obj) -> Obj = "lean_st_ref_take";
    /// `ST.Prim.Ref.put`.
    fn st_ref_put(r: &Obj, a: Obj) -> Obj = "lean_st_ref_put";
}

use lean_types::lean::data::json::from_to_json::basic::ToJson;

fn to_json_with(inst: &Obj, v: Obj) -> Json {
    Json::from_obj(lean_obj::closure::Closure::cast_ref(inst).apply(vec![v]))
}

/// `Lake.CacheMap.insert inputHash val cache platformIndependent`: `cache.insertCore inputHash
/// (toJson val) platformIndependent`.
#[lean_obj::lean_export("Lake.CacheMap.insert", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5), red_arg_boxed)]
pub fn cache_map_insert(
    inst: ToJson<Obj>,
    h: u64,
    val: Obj,
    cache: CacheMap,
    platform_independent: bool,
) -> CacheMap {
    cache_map_insert_core(
        h,
        to_json_with(inst.as_obj(), val),
        cache,
        platform_independent,
    )
}

/// `Lake.CacheRef.insert inputHash val cache platformIndependent`: the reference's map updated
/// with `CacheMap.insert`.
#[lean_obj::lean_export("Lake.CacheRef.insert", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5, void), red_arg_boxed)]
pub fn cache_ref_insert(
    inst: ToJson<Obj>,
    h: u64,
    val: Obj,
    cache: &Obj,
    platform_independent: bool,
) {
    let m = CacheMap::from_obj(st_ref_take(cache));
    let m = cache_map_insert(inst, h, val, m, platform_independent);
    drop(st_ref_put(cache, m.into_obj()));
}

/// `Lake.Cache.writeOutputs cache scope inputHash outputs service? remoteScope? overwrite`:
/// `cache.writeOutputsCore scope inputHash (toJson outputs) service? remoteScope? overwrite`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Cache.writeOutputs", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8, void), red_arg_boxed)]
pub fn cache_write_outputs(
    inst: ToJson<Obj>,
    cache: Obj,
    scope: LString,
    h: u64,
    outputs: Obj,
    service: LOption<Obj>,
    remote_scope: LOption<Obj>,
    overwrite: bool,
) -> Result<(), IoError> {
    write_outputs_core(
        cache,
        scope,
        h,
        to_json_with(inst.as_obj(), outputs),
        service,
        remote_scope,
        overwrite,
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "cache/derived.rs"]
pub mod derived;
