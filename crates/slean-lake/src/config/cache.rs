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
    pub(crate) fn insert_json(obj0: Raw<LString, Json>, prop1: LString, val2: Json) -> Raw<LString, Json> = "l_Lake_JsonObject_insertJson";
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

// ----- The rest of `Lake.Config.Cache` that is not `CacheMap` (a `Std.HashMap`) or a
// `LoggerIO` transfer: artifacts in the cache, written and read outputs, platforms,
// toolchains, service names, services and their URLs, and checked artifact downloads.
//
// `CachePlatform`, `CacheToolchain` and `CacheServiceName` are their raw string (one-field
// structures); a `CacheService` is its `CacheServiceImpl`: `name?`, `key`, `artifactEndpoint`,
// `revisionEndpoint`, `apiEndpoint` (fields 0–4) and the `isReservoir` byte.

use crate::util::elog::{Failed as LogFailed, Log as ELog};
use lean_types::init::system::io_error::{Error as IoError, ErrorView as IoErrorView};

fn lstr(o: &Obj) -> &LString {
    LString::cast_ref(o)
}

/// `Lake.Cache.artifactPath cache contentHash ext`: `artifacts/<hash>.<ext>` in the cache.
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
    let m = crate::build::trace::get_file_m_time(&p);
    (p, m)
}

fn artifact_of(descr: Obj, p: FilePath, mtime: Obj) -> Obj {
    let name = p.to_string().clone();
    Obj::new_ctor(0, [descr, p.into_obj(), name.into_obj(), mtime], 0).finish()
}

/// `Lake.Cache.getArtifact? cache descr`: the cached artifact, if its file exists.
pub fn get_artifact_q(cache: Obj, descr: Obj) -> LOption<Obj> {
    let (p, m) = artifact_in(cache, descr.clone());
    match m {
        Ok(mtime) => LOption::some(artifact_of(descr, p, mtime.into_obj())),
        Err(_) => LOption::none(),
    }
}

/// `Lake.Cache.getArtifact cache descr` (`EIO String`).
pub fn get_artifact(cache: Obj, descr: Obj) -> Result<Obj, LString> {
    let (p, m) = artifact_in(cache, descr.clone());
    let ps = p.to_string().as_str().to_string();
    match m {
        Ok(mtime) => Ok(artifact_of(descr, p, mtime.into_obj())),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => {
            Err(LString::new(&format!("artifact not found in cache: {ps}")))
        }
        Err(e) => {
            let msg = lean_calls::init::system::io_error::to_string(e);
            Err(LString::new(&format!(
                "failed to retrieve artifact from cache: {}",
                msg.as_str()
            )))
        }
    }
}

/// `Lake.CacheOutput.schemaVersion`.
pub fn cache_output_schema_version() -> LString {
    LString::new("2026-02-25")
}

/// `Lake.Cache.writeOutputsCore cache scope inputHash out service? remoteScope? overwrite`.
#[allow(clippy::too_many_arguments)]
pub fn write_outputs_core(
    cache: Obj,
    scope: LString,
    input_hash: u64,
    out: Json,
    service: LOption<Obj>,
    remote_scope: LOption<Obj>,
    overwrite: bool,
) -> Result<(), IoError> {
    let file = outputs_file(cache, scope, input_hash);
    crate::util::io::create_parent_dirs(file.clone())?;
    let output = Obj::new_ctor(
        0,
        [out.into_obj(), service.into_obj(), remote_scope.into_obj()],
        0,
    )
    .finish();
    let j = cache_output_to_json(output);
    let contents = lean_calls::lean::data::json::printer::pretty(j, &Nat::from_u64(80));
    if overwrite {
        lean_calls::init::system::io::write_file(&file, &contents).map(|_| ())
    } else {
        crate::util::io::write_file_if_new(&file, &contents)
    }
}

/// `Lake.Cache.readOutputs? cache scope inputHash`: the saved output, nothing without a file.
pub fn read_outputs_q(cache: Obj, scope: LString, input_hash: u64, log: Obj) -> Obj {
    let mut log = ELog::of(log);
    let file = outputs_file(cache, scope, input_hash);
    let ps = file.to_string().as_str().to_string();
    let r: Result<Obj, LogFailed> = match lean_calls::init::system::io::read_file(&file) {
        Ok(contents) => {
            let parsed = match lean_calls::lean::data::json::parser::parse(contents).view() {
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
            let msg = lean_calls::init::system::io_error::to_string(e);
            Err(log.error(&format!("{ps}: read failed: {}", msg.as_str())))
        }
    };
    log.finish(r)
}

/// `Lake.CachePlatform.none`.
pub fn cache_platform_none() -> Obj {
    LString::new("").into_obj()
}

/// `Lake.CachePlatform.isNone`.
pub fn cache_platform_is_none(p: &Obj) -> bool {
    lstr(p).as_str().is_empty()
}

/// `Lake.CachePlatform.system`: the platform's target triple.
pub fn cache_platform_system() -> Obj {
    crate::build::common::PLATFORM_TARGET
        .get()
        .clone()
        .into_obj()
}

/// `Lake.CachePlatform.ofString`.
pub fn cache_platform_of_string(s: &LString) -> Obj {
    s.clone().into_obj()
}

/// `Lake.CacheToolchain.none`.
pub fn cache_toolchain_none() -> Obj {
    LString::new("").into_obj()
}

/// `Lake.CacheToolchain.isNone`.
pub fn cache_toolchain_is_none(t: &Obj) -> bool {
    lstr(t).as_str().is_empty()
}

/// `Lake.CacheToolchain.ofElanToolchain`: the name as is.
pub fn cache_toolchain_of_elan_toolchain(s: &LString) -> Obj {
    s.clone().into_obj()
}

/// `Lake.CacheServiceName.reservoir`.
pub fn cache_service_name_reservoir() -> Obj {
    LString::new("reservoir").into_obj()
}

/// `Lake.CacheServiceName.ofString`.
pub fn cache_service_name_of_string(s: &LString) -> Obj {
    s.clone().into_obj()
}

/// `Lake.CacheServiceName.toString`.
pub fn cache_service_name_to_string(n: &Obj) -> LString {
    lstr(n).clone()
}

/// `Lake.CacheServiceName.fromJson?`: a string.
pub fn cache_service_name_from_json_q(j: Json) -> lean_types::init::prelude::Except<LString, Obj> {
    use lean_types::init::prelude::{Except, ExceptApi};
    match j.obj().ctor() {
        Some(c) if c.tag() == 3 => Except::ok(c.field(0).clone()),
        _ => Except::error(LString::new("String expected")),
    }
}

/// `Lake.downloadArtifactCore hash url path`: download, then check the content hash (a mismatch
/// removes the file and fails).
pub fn download_artifact_core(hash: u64, url: LString, p: FilePath, log: Obj) -> Obj {
    let r = crate::build::actions::download(url, p.clone(), &lean_obj::LArray::new(), log);
    let c = r.ctor().expect("an EResult");
    if c.tag() != 0 {
        return r;
    }
    let mut log = ELog::of(c.field(1).clone());
    let res = (|| {
        let actual = log.io(crate::build::trace::compute_file_hash(&p, false))?;
        if actual != hash {
            let pos = log.pos();
            log.push(
                crate::util::elog::ERROR,
                &format!(
                    "{}: downloaded artifact hash mismatch, got {}",
                    p.to_string().as_str(),
                    crate::build::trace::to_string_port(actual).as_str()
                ),
            );
            log.io(lean_calls::init::system::io::remove_file(&p))?;
            return Err(LogFailed(pos));
        }
        Ok(Obj::boxed(0))
    })();
    log.finish(res)
}

fn service_field(s: &Obj, i: usize) -> &Obj {
    s.ctor().expect("a CacheService").field(i)
}

fn service(name: LOption<Obj>, key: &str, art: &str, rev: &str, reservoir: bool, api: &str) -> Obj {
    let fields = [
        name.into_obj(),
        LString::new(key).into_obj(),
        LString::new(art).into_obj(),
        LString::new(rev).into_obj(),
        LString::new(api).into_obj(),
    ];
    Obj::new_ctor(0, fields, 1).u8(0, reservoir as u8).finish()
}

/// `Lake.CacheService.name?`.
pub fn cache_service_name_q(s: &Obj) -> LOption<Obj> {
    LOption::cast_ref(service_field(s, 0)).clone()
}

/// `Lake.CacheService.isReservoir`.
pub fn cache_service_is_reservoir(s: &Obj) -> bool {
    s.ctor().expect("a CacheService").u8(0) != 0
}

/// `Lake.CacheService.reservoirService apiEndpoint name?`.
pub fn reservoir_service(api: LString, name: LOption<Obj>) -> Obj {
    service(name, "", "", "", true, api.as_str())
}

/// `Lake.CacheService.uploadService key artifactEndpoint revisionEndpoint`.
pub fn upload_service(key: LString, art: LString, rev: LString) -> Obj {
    service(
        LOption::none(),
        key.as_str(),
        art.as_str(),
        rev.as_str(),
        false,
        "",
    )
}

/// `Lake.CacheService.downloadService artifactEndpoint revisionEndpoint name?`.
pub fn download_service(art: LString, rev: LString, name: LOption<Obj>) -> Obj {
    service(name, "", art.as_str(), rev.as_str(), false, "")
}

/// `Lake.CacheService.downloadArtsService artifactEndpoint name?`.
pub fn download_arts_service(art: LString, name: LOption<Obj>) -> Obj {
    service(name, "", art.as_str(), "", false, "")
}

/// `Lake.CacheService.withKey service key`.
pub fn with_key(s: Obj, key: LString) -> Obj {
    let c = s.ctor().expect("a CacheService");
    let fields = [
        c.field(0).clone(),
        key.into_obj(),
        c.field(2).clone(),
        c.field(3).clone(),
        c.field(4).clone(),
    ];
    Obj::new_ctor(0, fields, 1).u8(0, c.u8(0)).finish()
}

/// `Lake.CacheService.artifactContentType`.
pub fn artifact_content_type() -> LString {
    LString::new("application/vnd.reservoir.artifact")
}

/// `Lake.CacheService.mapContentType`.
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
pub fn append_scope(endpoint: LString, scope: LString) -> LString {
    LString::new(&append(endpoint.as_str(), scope.as_str()))
}

/// The scope's string and whether it is a repository.
fn scope_str(scope: &Obj) -> (bool, &str) {
    let (repo, s) = scope_parts(scope);
    (repo, s.as_str())
}

fn s3_artifact(hash: u64, s: &Obj, scope: &Obj) -> String {
    let endpoint = append(lstr(service_field(s, 2)).as_str(), scope_str(scope).1);
    format!("{endpoint}/{}.art", crate::build::trace::hex(hash).as_str())
}

/// `Lake.CacheService.s3ArtifactUrl contentHash service scope`.
pub fn s3_artifact_url(hash: u64, s: Obj, scope: Obj) -> LString {
    LString::new(&s3_artifact(hash, &s, &scope))
}

fn reservoir_scope(s: &Obj, scope: &Obj) -> String {
    let api = lstr(service_field(s, 4)).as_str();
    match scope_str(scope) {
        (true, sc) => append(&format!("{api}/repositories"), sc),
        (false, sc) => append(&format!("{api}/packages"), sc),
    }
}

/// `Lake.CacheService.artifactUrl contentHash service scope`.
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
pub fn reservoir_artifacts_url(s: Obj, scope: Obj) -> LString {
    LString::new(&format!("{}/artifacts", reservoir_scope(&s, &scope)))
}

fn encode(s: &str, init: String) -> String {
    crate::util::url::uri_encode(&LString::new(s), LString::new(&init))
        .as_str()
        .to_string()
}

fn s3_revision(rev: &str, s: &Obj, scope: &Obj, platform: &Obj, toolchain: &Obj) -> String {
    let endpoint = lstr(service_field(s, 3)).as_str();
    match scope_str(scope) {
        (false, sc) => format!("{}/{rev}.jsonl", append(endpoint, sc)),
        (true, sc) => {
            let mut url = append(endpoint, sc);
            if !cache_platform_is_none(platform) {
                url = encode(lstr(platform).as_str(), format!("{url}/pt/"));
            }
            if !cache_toolchain_is_none(toolchain) {
                let dir = crate::config::install_path::toolchain2_dir(lstr(toolchain));
                url = encode(dir.to_string().as_str(), format!("{url}/tc/"));
            }
            format!("{url}/{rev}.jsonl")
        }
    }
}

/// `Lake.CacheService.s3RevisionUrl rev service scope platform toolchain`.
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

/// `Lake.CacheService.tmpPath path`: `path.tmp`.
pub fn tmp_path(p: FilePath) -> FilePath {
    path(crate::config::module::add_extension(
        p.to_string().as_str(),
        "tmp",
    ))
}

// ----- Cache maps (`Std.HashMap Hash CacheMap.Entry`, updated with lean-containers into the
// structure Lean's insertion builds) and cache references. An entry holds its output data and
// a byte, `platformIndependent`.

type CacheMap = lean_types::lean_std::data::hash_map::basic::HashMap<lean_types::Boxed<u64>, Obj>;

fn hash_key(h: u64) -> lean_types::Boxed<u64> {
    use lean_types::containers::BoxedApi;
    lean_types::Boxed::new(h)
}

/// `Lake.CacheMap.get? inputHash cache`: the output data of the input hash.
pub fn cache_map_get_q(h: u64, cache: &CacheMap) -> LOption<Json> {
    use lean_containers::HashMapExt;
    LOption::from_option(
        cache
            .get(&hash_key(h))
            .map(|e| Json::cast_ref(e.ctor().expect("a CacheMap.Entry").field(0)).clone()),
    )
}

/// `_private.Lake.Config.Cache.0.Lake.CacheMap.insertCore inputHash out cache
/// platformIndependent`.
pub fn cache_map_insert_core(
    h: u64,
    out: Json,
    cache: CacheMap,
    platform_independent: bool,
) -> CacheMap {
    use lean_containers::HashMapExt;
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
pub fn cache_ref_get_q(h: u64, cache: &Obj) -> LOption<Json> {
    let m = st_ref_get(cache);
    cache_map_get_q(h, CacheMap::cast_ref(&m))
}
