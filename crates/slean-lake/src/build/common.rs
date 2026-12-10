//! Port of Lake's `Lake.Build.Common` (`src/lake/Lake/Build/Common.lean`): build metadata (trace
//! files), output statuses, file hashes, saving and restoring cached artifacts, and the `JobM`
//! steps that hash files and replay cached traces. The generic build combinators
//! (`buildAction`, `buildUnlessUpToDate`, the artifact-cache lookups, the compile and link
//! targets) are the original's. Lake code is not under a heartbeat budget.
//!
//! A `BuildMetadata` holds `inputs`, `outputs?` and `log` (fields 0–2), the scalar `depHash` and
//! the `synthetic` byte after it. A `SavedTrace` is `missing` (boxed 0), `invalid` (boxed 1) or
//! `ok data` (constructor 2). `OutputStatus`: 0 `outOfDate`, 1 `mtimeUpToDate`,
//! 2 `hashUpToDate`.

#![forbid(unsafe_code)]

use crate::build::job_m::{BUILD, JobM, REPLAY, REUSE, Store};
use crate::build::trace;
use crate::util::elog::{Failed, Log, TRACE};
use crate::util::io::{
    copy_file, create_parent_dirs, remove_file_if_exists, write_bin_file_if_new, write_file_if_new,
};
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::containers::{BoxedApi, OptionApi, ProdApi};
use lean_types::init::prelude::{Except, ExceptApi, ExceptView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi, ErrorView as IoErrorView};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean_std::data::tree_map::raw::basic::Raw;
use lean_types::{Boxed, Option as LOption, Prod};

lean_obj::import! {
    /// `Lake.JsonObject.insertJson`
    fn insert_json(obj0: Raw<LString, Json>, prop1: LString, val2: Json) -> Raw<LString, Json> = "l_Lake_JsonObject_insertJson";
    /// `IO.Prim.setAccessRights`
    fn chmod(filename0: &FilePath, mode1: u32) -> Result<Obj, IoError> = "lean_chmod";
}

lean_obj::global! {
    /// `System.Platform.target`
    pub static PLATFORM_TARGET: LString = "l_System_Platform_target";
    /// `Lake.instToJsonLog`
    pub static INST_TO_JSON_LOG: Obj = "l_Lake_instToJsonLog";
    /// `Lake.instFromJsonLog`
    pub static INST_FROM_JSON_LOG: Obj = "l_Lake_instFromJsonLog";
}

type Decoded<T> = Result<T, String>;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn path_string(p: &FilePath) -> String {
    p.to_string().as_str().to_string()
}

fn path(s: &str) -> FilePath {
    FilePath::mk(LString::new(s))
}

fn except<T: Value>(r: Decoded<T>) -> Except<LString, T> {
    match r {
        Ok(v) => Except::ok(v),
        Err(e) => Except::error(LString::new(&e)),
    }
}

// ----- JSON values (`Json`: null boxed 0, bool 1, num 2, str 3, arr 4, obj 5).

fn json(o: Obj) -> Json {
    Json::from_obj(o)
}

fn jstr(s: &str) -> Json {
    json(Obj::new_ctor(3, [LString::new(s).into_obj()], 0).finish())
}

fn jbool(b: bool) -> Json {
    json(Obj::new_ctor(1, [], 1).u8(0, b as u8).finish())
}

fn jarr(v: Vec<Json>) -> Json {
    json(Obj::new_ctor(4, [LArray::from_vec(v).into_obj()], 0).finish())
}

fn pretty(j: &Json) -> String {
    lean_calls::lean::data::json::printer::pretty(j.clone(), &Nat::from_u64(80))
        .as_str()
        .to_string()
}

fn tag(j: &Obj) -> Option<u8> {
    j.ctor().map(|c| c.tag())
}

/// The property's JSON value in a `JsonObject`.
fn get_json<'a>(obj: &'a Obj, prop: &str) -> Option<&'a Obj> {
    crate::util::json_object::tree_get(obj, prop)
}

/// `obj.get? prop` with a decoder: nothing when missing, a decoding error under `prop: …`.
fn get_opt<T>(obj: &Obj, prop: &str, decode: impl Fn(&Obj) -> Decoded<T>) -> Decoded<Option<T>> {
    match get_json(obj, prop) {
        None => Ok(None),
        Some(v) => decode(v).map(Some).map_err(|e| format!("{prop}: {e}")),
    }
}

fn get_str(j: &Obj) -> Decoded<String> {
    match j.ctor() {
        Some(c) if c.tag() == 3 => Ok(LString::cast_ref(c.field(0)).as_str().to_string()),
        _ => Err("String expected".to_string()),
    }
}

fn get_bool(j: &Obj) -> Decoded<bool> {
    match j.ctor() {
        Some(c) if c.tag() == 1 => Ok(c.u8(0) != 0),
        _ => Err("Bool expected".to_string()),
    }
}

fn hash_of_json(j: &Obj) -> Decoded<u64> {
    match trace::from_json_q(json(j.clone())).view() {
        ExceptView::Ok { a0 } => Ok(a0.get()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    }
}

/// `fromJson? : Array (String × Json)`.
fn decode_inputs(j: &Obj) -> Decoded<Obj> {
    let Some(c) = j.ctor().filter(|c| c.tag() == 4) else {
        return Err(format!(
            "expected JSON array, got '{}'",
            pretty(&json(j.clone()))
        ));
    };
    let mut out = Vec::new();
    for el in LArray::<Obj>::cast_ref(c.field(0)).iter() {
        let pair = el
            .ctor()
            .filter(|p| p.tag() == 4)
            .map(|p| LArray::<Obj>::cast_ref(p.field(0)).clone())
            .filter(|a| a.len() == 2);
        let Some(pair) = pair else {
            return Err(format!(
                "expected pair, got '{}'",
                pretty(&json(el.clone()))
            ));
        };
        let k = get_str(pair.get(0).expect("a pair"))?;
        let v = json(pair.get(1).expect("a pair").clone());
        out.push(Prod::new(LString::new(&k), v));
    }
    Ok(LArray::from_vec(out).into_obj())
}

/// `fromJson? : Log`, through the original's derived instance.
fn decode_log(j: &Obj) -> Decoded<Obj> {
    let r = Closure::cast_ref(INST_FROM_JSON_LOG.get()).apply1(j.clone());
    match Except::<LString, Obj>::cast_ref(&r).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    }
}

// ----- `platformTrace` and the trace steps.

/// `Lake.platformTrace`: the hash of the platform's target triple, captioned by it.
pub fn platform_trace() -> Obj {
    let t = PLATFORM_TARGET.get().clone();
    trace::of_hash(trace::of_string(&t), t)
}

/// `Lake.addPlatformTrace`.
pub fn add_platform_trace(
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    m.add_trace(platform_trace());
    m.finish(Ok(Obj::boxed(0)))
}

/// `Lake.addLeanTrace`.
pub fn add_lean_trace(
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let t = m.lean_trace();
    m.add_trace(t);
    m.finish(Ok(Obj::boxed(0)))
}

// ----- `BuildMetadata`.

const SCHEMA_VERSION: &str = "2025-09-10";

fn metadata(inputs: Obj, outputs: LOption<Json>, log: Obj, dep_hash: u64, synthetic: bool) -> Obj {
    Obj::new_ctor(0, [inputs, outputs.into_obj(), log], 9)
        .u64(0, dep_hash)
        .u8(8, synthetic as u8)
        .finish()
}

fn empty_array() -> Obj {
    LArray::<Obj>::new().into_obj()
}

/// `Lake.BuildMetadata.schemaVersion`.
pub fn schema_version() -> LString {
    LString::new(SCHEMA_VERSION)
}

/// `Lake.BuildMetadata.toJson`: the schema version, `depHash`, `inputs`, `outputs`, `log` and
/// `synthetic`.
pub fn metadata_to_json(m: Obj) -> Json {
    let c = m.ctor().expect("a BuildMetadata");
    let inputs: Vec<Json> = LArray::<Prod<LString, Json>>::cast_ref(c.field(0))
        .iter()
        .map(|p| jarr(vec![jstr(p.fst().as_str()), p.snd().clone()]))
        .collect();
    let outputs = match LOption::<Json>::cast_ref(c.field(1)).get() {
        Some(j) => j.clone(),
        None => json(Obj::boxed(0)),
    };
    let log = json(Closure::cast_ref(INST_TO_JSON_LOG.get()).apply1(c.field(2).clone()));
    let mut obj = Raw::<LString, Json>::from_obj(Obj::boxed(1));
    let entries = [
        ("schemaVersion", jstr(SCHEMA_VERSION)),
        ("depHash", trace::to_json(c.u64(0))),
        ("inputs", jarr(inputs)),
        ("outputs", outputs),
        ("log", log),
        ("synthetic", jbool(c.u8(8) != 0)),
    ];
    for (k, v) in entries {
        obj = insert_json(obj, LString::new(k), v);
    }
    json(Obj::new_ctor(5, [obj.into_obj()], 0).finish())
}

/// `Lake.BuildMetadata.ofStub hash`.
pub fn of_stub(hash: u64) -> Obj {
    metadata(empty_array(), LOption::none(), empty_array(), hash, false)
}

/// `Lake.BuildMetadata.ofFetch inputHash outputs`: a synthetic trace.
pub fn of_fetch(input_hash: u64, outputs: Json) -> Obj {
    metadata(
        empty_array(),
        LOption::some(outputs),
        empty_array(),
        input_hash,
        true,
    )
}

fn serialize(inputs: &LArray<Obj>) -> LArray<Prod<LString, Json>> {
    let v = inputs
        .iter()
        .map(|t| {
            let (caption, sub, _, hash) = trace::fields(t);
            let sub = LArray::<Obj>::cast_ref(sub);
            let val = if sub.is_empty() {
                trace::to_json(hash)
            } else {
                let pairs = serialize(sub)
                    .iter()
                    .map(|p| jarr(vec![jstr(p.fst().as_str()), p.snd().clone()]))
                    .collect();
                jarr(pairs)
            };
            Prod::new(LString::cast_ref(caption).clone(), val)
        })
        .collect();
    LArray::from_vec(v)
}

/// `Lake.serializeInputs inputs`: each input's caption with its hash, or its own inputs.
pub fn serialize_inputs(inputs: &LArray<Obj>) -> LArray<Prod<LString, Json>> {
    serialize(inputs)
}

/// `Lake.BuildMetadata.ofBuildCore depTrace outputs log`.
pub fn of_build_core(dep_trace: &Obj, outputs: Json, log: Obj) -> Obj {
    let (_, inputs, _, hash) = trace::fields(dep_trace);
    let inputs = serialize(LArray::cast_ref(inputs)).into_obj();
    metadata(inputs, LOption::some(outputs), log, hash, false)
}

fn from_json_object(obj: &Obj) -> Decoded<Obj> {
    let dep_hash = if get_json(obj, "schemaVersion").is_none() {
        let s = match get_json(obj, "depHash") {
            None => return Err("property not found: depHash".to_string()),
            Some(v) => get_str(v).map_err(|e| format!("depHash: {e}"))?,
        };
        let h = trace::of_decimal_q(LString::new(&s));
        match h.get() {
            Some(h) => h.get(),
            None => {
                return Err(
                    "invalid trace: expected string 'depHash' of decimal digits".to_string()
                );
            }
        }
    } else {
        match get_json(obj, "depHash") {
            None => return Err("property not found: depHash".to_string()),
            Some(v) => hash_of_json(v).map_err(|e| format!("depHash: {e}"))?,
        }
    };
    let inputs = get_opt(obj, "inputs", decode_inputs)?.unwrap_or_else(empty_array);
    let outputs = get_opt(obj, "outputs", |j| {
        Ok(if j.unbox() == Some(0) {
            None
        } else {
            Some(json(j.clone()))
        })
    })?
    .flatten();
    let log = get_opt(obj, "log", decode_log)?.unwrap_or_else(empty_array);
    let synthetic = get_opt(obj, "synthetic", get_bool)?.unwrap_or(false);
    Ok(metadata(
        inputs,
        LOption::from_option(outputs),
        log,
        dep_hash,
        synthetic,
    ))
}

/// `Lake.BuildMetadata.fromJsonObject? obj`.
pub fn from_json_object_q(obj: &Raw<LString, Json>) -> Except<LString, Obj> {
    except(from_json_object(obj.as_obj()))
}

fn from_json(j: &Obj) -> Decoded<Obj> {
    match tag(j) {
        Some(2) => match trace::of_json_number_q(
            lean_types::lean::data::json::basic::JsonNumber::cast_ref(field(j, 0)),
        )
        .view()
        {
            ExceptView::Ok { a0 } => Ok(of_stub(a0.get())),
            ExceptView::Error { a0 } => Err(format!("invalid trace stub: {}", a0.as_str())),
        },
        Some(5) => {
            let o = field(j, 0);
            from_json_object(o).map_err(|e| {
                let current = get_json(o, "schemaVersion")
                    .and_then(|v| get_str(v).ok())
                    .is_some_and(|v| v == SCHEMA_VERSION);
                if current {
                    format!("invalid trace: {e}")
                } else {
                    format!("unknown trace format: {e}")
                }
            })
        }
        _ => Err("unknown trace format: expected JSON number or object".to_string()),
    }
}

/// `Lake.BuildMetadata.fromJson? json`: a hash stub or a metadata object.
pub fn from_json_q(j: &Json) -> Except<LString, Obj> {
    except(from_json(j.obj()))
}

fn parse_metadata(contents: LString) -> Decoded<Obj> {
    match lean_calls::lean::data::json::parser::parse(contents).view() {
        ExceptView::Ok { a0 } => from_json(a0.obj()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    }
}

/// `Lake.BuildMetadata.parse contents`.
pub fn parse(contents: LString) -> Except<LString, Obj> {
    except(parse_metadata(contents))
}

/// `Lake.readTraceFile path`: the saved trace, `missing` without a file, `invalid` (with a
/// warning) when it does not decode.
pub fn read_trace_file(p: FilePath, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = match lean_calls::init::system::io::read_file(&p) {
        Ok(contents) => match parse_metadata(contents) {
            Ok(data) => Ok(Obj::new_ctor(2, [data], 0).finish()),
            Err(e) => {
                log.push(2, &format!("{}: {e}", path_string(&p)));
                Ok(Obj::boxed(1))
            }
        },
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(Obj::boxed(0)),
        Err(e) => {
            let msg = lean_calls::init::system::io_error::to_string(e);
            Err(log.error(&format!(
                "{}: read failed: {}",
                path_string(&p),
                msg.as_str()
            )))
        }
    };
    log.finish(r)
}

/// `Lake.BuildMetadata.writeFile path data`: the metadata's JSON, pretty-printed.
pub fn write_metadata(p: FilePath, data: Obj) -> Result<(), IoError> {
    create_parent_dirs(p.clone())?;
    let text = pretty(&metadata_to_json(data));
    lean_calls::init::system::io::write_file(&p, &LString::new(&text)).map(|_| ())
}

/// `Lake.writeFetchTrace path inputHash outputs`.
pub fn write_fetch_trace(p: FilePath, input_hash: u64, outputs: Json) -> Result<(), IoError> {
    write_metadata(p, of_fetch(input_hash, outputs))
}

// ----- `OutputStatus`.

/// `Lake.OutputStatus.ofHashCheck`.
pub fn of_hash_check(up_to_date: bool) -> u8 {
    if up_to_date { 2 } else { 0 }
}

/// `Lake.OutputStatus.ofMTimeCheck`.
pub fn of_m_time_check(up_to_date: bool) -> u8 {
    if up_to_date { 1 } else { 0 }
}

/// `Lake.OutputStatus.isUpToDate`.
pub fn is_up_to_date(status: u8) -> bool {
    status != 0
}

/// `Lake.OutputStatus.isCacheable`.
pub fn is_cacheable(status: u8) -> bool {
    status != 1
}

// ----- File hashes.

fn hash_file(file: &FilePath) -> FilePath {
    path(&format!("{}.hash", path_string(file)))
}

/// `Lake.writeFileHash file hash`: `file.hash` holds the hash.
pub fn write_file_hash(file: FilePath, hash: u64) -> Result<(), IoError> {
    let hf = hash_file(&file);
    create_parent_dirs(hf.clone())?;
    lean_calls::init::system::io::write_file(&hf, &trace::to_string_port(hash)).map(|_| ())
}

/// `Lake.cacheFileHash file text`.
pub fn cache_file_hash(file: FilePath, text: bool) -> Result<(), IoError> {
    let hash = trace::compute_file_hash(&file, text)?;
    write_file_hash(file, hash)
}

/// `Lake.cacheFileHashIfExists file text`: nothing for a missing file.
pub fn cache_file_hash_if_exists(file: FilePath, text: bool) -> Result<(), IoError> {
    match trace::compute_file_hash(&file, text) {
        Ok(hash) => write_file_hash(file, hash),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(()),
        Err(e) => Err(e),
    }
}

/// `Lake.clearFileHash file`.
pub fn clear_file_hash(file: FilePath) -> Result<(), IoError> {
    remove_file_if_exists(&hash_file(&file))
}

fn fetch_hash_in(m: &mut JobM<'_>, file: &FilePath, text: bool) -> Result<u64, Failed> {
    let hf = hash_file(file);
    if m.trust_hash() {
        if let Some(h) = trace::load_q(&hf).get() {
            return Ok(h.get());
        }
    }
    let hash = m.log.io(trace::compute_file_hash(file, text))?;
    m.log.io(create_parent_dirs(hf.clone()))?;
    m.log.io(lean_calls::init::system::io::write_file(
        &hf,
        &trace::to_string_port(hash),
    ))?;
    Ok(hash)
}

/// `Lake.fetchFileHash file text`: the trusted `.hash` file's hash, else the computed one
/// (written to it).
#[allow(clippy::too_many_arguments)]
pub fn fetch_file_hash(
    file: FilePath,
    text: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = fetch_hash_in(&mut m, &file, text).map(|h| Boxed::new(h).into_obj());
    m.finish(r)
}

/// `Lake.fetchFileTrace file text`: the file's hash and modification time, captioned by it.
#[allow(clippy::too_many_arguments)]
pub fn fetch_file_trace(
    file: FilePath,
    text: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = (|| {
        let hash = fetch_hash_in(&mut m, &file, text)?;
        let mtime = m.log.io(trace::get_file_m_time(&file))?;
        Ok(trace::trace(
            file.to_string().clone(),
            empty_array(),
            hash,
            mtime.into_obj(),
        ))
    })();
    m.finish(r)
}

// ----- Artifacts.

/// `IO.setAccessRights file ⟨r, r, r⟩` with `r` readable, not writable, executable if `exe`.
fn set_read_only(file: &FilePath, exe: bool) -> Result<(), IoError> {
    let f: u32 = 0o4 | exe as u32;
    chmod(file, (f << 6) | (f << 3) | f).map(|_| ())
}

fn artifact(descr: Obj, p: FilePath, name: LString, mtime: Obj) -> Obj {
    Obj::new_ctor(0, [descr, p.into_obj(), name.into_obj(), mtime], 0).finish()
}

fn save_artifact_in(
    cache: Obj,
    file: &FilePath,
    ext: LString,
    text: bool,
    exe: bool,
    use_local: bool,
) -> Result<Obj, IoError> {
    let (hash, contents) = if text {
        let contents = lean_calls::init::system::io::read_file(file)?;
        let normalized = trace::crlf_to_lf(contents.as_str()).into_owned();
        let normalized = LString::new(&normalized);
        (trace::of_string(&normalized), Ok(normalized))
    } else {
        let contents = lean_calls::init::system::io::read_bin_file(file)?;
        let bytes = lean_obj::LByteArray::cast_ref(contents.as_obj());
        let hash = trace::mix(trace::NIL, slean_rt_std::array::byte_array_hash(bytes));
        (hash, Err(contents))
    };
    let descr = crate::config::artifact::artifact_with_ext(hash, ext);
    let rel = crate::config::artifact::rel_path(&descr);
    let dir = crate::config::cache::artifact_dir(cache);
    let cache_file = path(&crate::config::module::join(
        &path_string(&dir),
        &path_string(&rel),
    ));
    set_read_only(file, !text && exe)?;
    if !lean_calls::init::system::io::path_exists(&cache_file) {
        create_parent_dirs(cache_file.clone())?;
        match &contents {
            Ok(normalized) => write_file_if_new(&cache_file, normalized)?,
            Err(bytes) => {
                if let Err(e) = lean_calls::init::system::io::hard_link(file, &cache_file) {
                    if !matches!(e.view(), IoErrorView::AlreadyExists { .. }) {
                        write_bin_file_if_new(&cache_file, bytes)?;
                    }
                }
            }
        }
    }
    set_read_only(&cache_file, !text && exe)?;
    write_file_hash(file.clone(), hash)?;
    let mtime = trace::get_file_m_time(&cache_file)?;
    let p = if use_local { file.clone() } else { cache_file };
    Ok(artifact(
        descr,
        p,
        file.to_string().clone(),
        mtime.into_obj(),
    ))
}

/// `Lake.Cache.saveArtifact cache file ext text exe useLocalFile`: the file's content in the
/// cache's artifact directory (text normalized to LF, binaries hard-linked when possible), both
/// marked read-only, its hash written beside it.
pub fn save_artifact(
    cache: Obj,
    file: FilePath,
    ext: LString,
    text: bool,
    exe: bool,
    use_local: bool,
) -> Result<Obj, IoError> {
    save_artifact_in(cache, &file, ext, text, exe, use_local).map_err(|e| {
        let msg = lean_calls::init::system::io_error::to_string(e);
        IoError::user_error(LString::new(&format!(
            "failed to cache artifact: {}",
            msg.as_str()
        )))
    })
}

/// `Lake.computeArtifact path ext text`: the file's artifact by its (fetched) hash.
#[allow(clippy::too_many_arguments)]
pub fn compute_artifact(
    p: FilePath,
    ext: LString,
    text: bool,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let r = fetch_hash_in(&mut m, &p, text).map(|hash| {
        let mtime =
            trace::get_file_m_time(&p).map_or_else(|_| trace::mtime_zero(), Value::into_obj);
        let descr = crate::config::artifact::artifact_with_ext(hash, ext);
        artifact(descr, p.clone(), p.to_string().clone(), mtime)
    });
    m.finish(r)
}

/// `Lake.restoreArtifact file art exe`: hard-link (else copy) the cached artifact to `file` when
/// it is missing, then use the local file.
pub fn restore_artifact(file: FilePath, art: Obj, exe: bool, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = (|| {
        let art_path = FilePath::cast_ref(field(&art, 1)).clone();
        if !lean_calls::init::system::io::path_exists(&file) {
            log.push(
                TRACE,
                &format!("found artifact in cache: {}", path_string(&art_path)),
            );
            log.io(create_parent_dirs(file.clone()))?;
            match lean_calls::init::system::io::hard_link(&art_path, &file) {
                Err(e) => {
                    let msg = lean_calls::init::system::io_error::to_string(e);
                    log.push(
                        TRACE,
                        &format!(
                            "could not hard link artifact, copying from cache instead; error: {}",
                            msg.as_str()
                        ),
                    );
                    log.io(copy_file(&art_path, &file))?;
                    log.io(set_read_only(&file, exe))?;
                }
                Ok(_) => {
                    if exe {
                        log.io(set_read_only(&file, exe))?;
                    }
                }
            }
            log.push(
                TRACE,
                &format!("restored artifact from cache to: {}", path_string(&file)),
            );
            let hash = field(&art, 0).ctor().expect("an ArtifactDescr").u64(0);
            log.io(write_file_hash(file.clone(), hash))?;
        }
        Ok(crate::config::artifact::use_local_file(
            file.clone(),
            art.clone(),
        ))
    })();
    log.finish(r)
}

/// `Lake.SavedTrace.replayCachedIfUpToDate inputHash self`: whether the saved trace matches the
/// input hash, replaying its log (a synthetic trace with no log is a reuse).
#[allow(clippy::too_many_arguments)]
pub fn replay_cached_if_up_to_date(
    input_hash: u64,
    saved: &Obj,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    if let Some(c) = saved.ctor().filter(|c| c.tag() == 2) {
        let data = c.field(0).ctor().expect("a BuildMetadata");
        if data.u64(0) == input_hash {
            let entries = LArray::<Obj>::cast_ref(data.field(2));
            if data.u8(8) != 0 && entries.is_empty() {
                m.update_action(REUSE);
            } else {
                m.update_action(REPLAY);
                for e in entries.iter() {
                    m.log.push_entry(e.clone());
                }
            }
            return m.finish(Ok(Obj::boxed(1)));
        }
    }
    m.update_action(REUSE);
    m.finish(Ok(Obj::boxed(0)))
}

#[allow(dead_code)]
fn _unused(m: &mut JobM<'_>, t: Obj) {
    m.set_trace(t);
}

// ----- Up-to-date checks and build actions, generic in the target info: a `CheckExists` instance
// is its `checkExists : ι → BaseIO Bool`, a `GetMTime` its `getMTime : ι → IO MTime`, a
// `ToOutputJson` its `toOutputJson : α → Json`. `OutputStatus`: `outOfDate` 0, `mtimeUpToDate` 1,
// `hashUpToDate` 2.

/// `MTime.checkUpToDate info self`: whether the info's modification time is newer (false when
/// it cannot be read).
fn m_time_check_up_to_date(
    get_m_time: &Obj,
    info: &Obj,
    old: &lean_types::init::system::io::SystemTime,
) -> bool {
    use lean_types::init::system::io::{SystemTime, SystemTimeApi};
    let r = lean_obj::closure::Closure::cast_ref(get_m_time).apply2(info.clone(), Obj::boxed(0));
    match lean_obj::closure::decode_est_out(r) {
        Ok(mt) => {
            let mt = SystemTime::cast_ref(&mt);
            (old.sec(), old.nsec()) < (mt.sec(), mt.nsec())
        }
        Err(_) => false,
    }
}

fn check_exists(inst: &Obj, info: &Obj) -> bool {
    lean_obj::closure::Closure::cast_ref(inst)
        .apply2(info.clone(), Obj::boxed(0))
        .unbox()
        == Some(1)
}

/// `checkHashUpToDate' info depTrace depHash oldTrace` within a running `JobM` port.
fn check_hash_in(
    m: &JobM<'_>,
    ce: &Obj,
    gm: &Obj,
    info: &Obj,
    dep_trace: &Obj,
    dep_hash: Option<u64>,
    old: &lean_types::init::system::io::SystemTime,
) -> u8 {
    let hash = crate::build::trace::fields(dep_trace).3;
    if dep_hash == Some(hash) {
        of_hash_check(check_exists(ce, info))
    } else if m.old_mode() {
        of_m_time_check(m_time_check_up_to_date(gm, info, old))
    } else {
        0
    }
}

fn opt_hash(h: &LOption<lean_types::Boxed<u64>>) -> Option<u64> {
    use lean_types::containers::BoxedApi;
    h.get().map(|b| b.get())
}

/// `_private.Lake.Build.Common.0.Lake.checkHashUpToDate' info depTrace depHash oldTrace`: up to
/// date by hash (if the output exists), else by modification time in old mode.
#[allow(clippy::too_many_arguments)]
pub fn check_hash_up_to_date_prime(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    dep_hash: LOption<lean_types::Boxed<u64>>,
    old: &lean_types::init::system::io::SystemTime,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let s = check_hash_in(&m, &ce, &gm, &info, dep_trace, opt_hash(&dep_hash), old);
    m.finish(Ok(Obj::boxed(s as usize)))
}

/// `Lake.checkHashUpToDate info depTrace depHash oldTrace` (deprecated): whether it is up to date.
#[allow(clippy::too_many_arguments)]
pub fn check_hash_up_to_date(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    dep_hash: LOption<lean_types::Boxed<u64>>,
    old: &lean_types::init::system::io::SystemTime,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let s = check_hash_in(&m, &ce, &gm, &info, dep_trace, opt_hash(&dep_hash), old);
    m.finish(Ok(Obj::boxed(usize::from(is_up_to_date(s)))))
}

/// `SavedTrace.replayIfUpToDate' info depTrace savedTrace oldTrace` within a running port: with a
/// saved trace, its hash check (replaying its log when up to date); without, the old-mode
/// modification time check.
#[allow(clippy::too_many_arguments)]
fn replay_if_in(
    m: &mut JobM<'_>,
    ce: &Obj,
    gm: &Obj,
    info: &Obj,
    dep_trace: &Obj,
    saved: &Obj,
    old: &lean_types::init::system::io::SystemTime,
) -> u8 {
    if let Some(c) = saved.ctor().filter(|c| c.tag() == 2) {
        let data = c.field(0).ctor().expect("a BuildMetadata");
        let s = check_hash_in(m, ce, gm, info, dep_trace, Some(data.u64(0)), old);
        if is_up_to_date(s) {
            m.update_action(REPLAY);
            for e in LArray::<Obj>::cast_ref(data.field(2)).iter() {
                m.log.push_entry(e.clone());
            }
        }
        s
    } else if m.old_mode() {
        of_m_time_check(m_time_check_up_to_date(gm, info, old))
    } else {
        0
    }
}

/// `Lake.SavedTrace.replayIfUpToDate' info depTrace savedTrace oldTrace`.
#[allow(clippy::too_many_arguments)]
pub fn replay_if_up_to_date_prime(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    saved: Obj,
    old: &lean_types::init::system::io::SystemTime,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let s = replay_if_in(&mut m, &ce, &gm, &info, dep_trace, &saved, old);
    m.finish(Ok(Obj::boxed(s as usize)))
}

/// `Lake.SavedTrace.replayIfUpToDate info depTrace savedTrace oldTrace`.
#[allow(clippy::too_many_arguments)]
pub fn replay_if_up_to_date(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    saved: Obj,
    old: &lean_types::init::system::io::SystemTime,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let s = replay_if_in(&mut m, &ce, &gm, &info, dep_trace, &saved, old);
    m.finish(Ok(Obj::boxed(usize::from(is_up_to_date(s)))))
}

/// `buildAction depTrace traceFile build action` within a running `JobM` port (`to_json` the
/// output's `toOutputJson`).
fn build_action_in(
    m: &mut JobM<'_>,
    to_json: &dyn Fn(&Obj) -> Json,
    dep_trace: &Obj,
    trace_file: &FilePath,
    build: &Obj,
    action: u8,
) -> Result<Obj, Failed> {
    m.update_action(action);
    let no_build_file = path(&crate::config::module::add_extension(
        &path_string(trace_file),
        "nobuild",
    ));
    if m.no_build() {
        m.set_wants_rebuild();
        let exists = lean_calls::init::system::io::path_exists(trace_file);
        if exists {
            let null = Json::from_obj(Obj::boxed(0));
            let data = of_build_core(dep_trace, null, LArray::<Obj>::new().into_obj());
            m.log.io(write_metadata(no_build_file, data))?;
        }
        return Err(m.log.error("target is out-of-date and needs to be rebuilt"));
    }
    let start = lean_calls::init::system::io::mono_ms_now();
    let r = (|| {
        let ini = m.log.pos();
        let a = m.run(build)?;
        let log = crate::util::log::log_take_from(
            &m.log.snapshot(),
            Nat::from_u64(ini as u64).into_obj(),
        );
        let data = of_build_core(dep_trace, to_json(&a), log);
        m.log.io(write_metadata(trace_file.clone(), data))?;
        m.log
            .io(crate::util::io::remove_file_if_exists(&no_build_file))?;
        Ok(a)
    })();
    let end = lean_calls::init::system::io::mono_ms_now();
    let elapsed = end.sub(&start).to_u64().unwrap_or(0);
    m.add_build_time(elapsed);
    r
}

/// `Lake.buildAction depTrace traceFile build action`: `build` run as the action, its trace (the
/// input trace, the output's JSON and the log it added) saved to `traceFile`; with `--no-build`,
/// the error that the target needs a rebuild instead (and a `.nobuild` trace, if one existed).
#[allow(clippy::too_many_arguments)]
pub fn build_action(
    to_output_json: Obj,
    dep_trace: &Obj,
    trace_file: FilePath,
    build: Obj,
    action: u8,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let f = lean_obj::closure::Closure::cast_ref(&to_output_json).clone();
    let to_json = move |a: &Obj| Json::from_obj(f.apply1(a.clone()));
    let r = build_action_in(&mut m, &to_json, dep_trace, &trace_file, &build, action);
    m.finish(r)
}

/// `buildUnlessUpToDate? info depTrace traceFile build action oldTrace` within a running port.
#[allow(clippy::too_many_arguments)]
fn build_unless_in(
    m: &mut JobM<'_>,
    ce: &Obj,
    gm: &Obj,
    info: &Obj,
    dep_trace: &Obj,
    trace_file: &FilePath,
    build: &Obj,
    action: u8,
    old: &lean_types::init::system::io::SystemTime,
) -> Result<bool, Failed> {
    let saved = {
        let r = read_trace_file(trace_file.clone(), m.log.take());
        let c = r.ctor().expect("an EResult");
        m.log = Log::of(c.field(1).clone());
        if c.tag() != 0 {
            let pos = Nat::cast_ref(c.field(0)).to_u64().unwrap_or(0) as usize;
            return Err(Failed(pos));
        }
        c.field(0).clone()
    };
    if is_up_to_date(replay_if_in(m, ce, gm, info, dep_trace, &saved, old)) {
        return Ok(true);
    }
    let null = |_: &Obj| Json::from_obj(Obj::boxed(0));
    build_action_in(m, &null, dep_trace, trace_file, build, action)?;
    Ok(false)
}

/// `Lake.buildUnlessUpToDate? info depTrace traceFile build action oldTrace`: whether the info
/// was already up to date (its saved trace replayed); else `build` is run as a build action.
#[allow(clippy::too_many_arguments)]
pub fn build_unless_up_to_date_q(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    trace_file: FilePath,
    build: Obj,
    action: u8,
    old: &lean_types::init::system::io::SystemTime,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = build_unless_in(
        &mut m,
        &ce,
        &gm,
        &info,
        dep_trace,
        &trace_file,
        &build,
        action,
        old,
    )
    .map(|b| Obj::boxed(usize::from(b)));
    m.finish(r)
}

/// `Lake.buildUnlessUpToDate info depTrace traceFile build action oldTrace`.
#[allow(clippy::too_many_arguments)]
pub fn build_unless_up_to_date(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: &Obj,
    trace_file: FilePath,
    build: Obj,
    action: u8,
    old: &lean_types::init::system::io::SystemTime,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = build_unless_in(
        &mut m,
        &ce,
        &gm,
        &info,
        dep_trace,
        &trace_file,
        &build,
        action,
        old,
    )
    .map(|_| Obj::boxed(0));
    m.finish(r)
}

/// `Lake.buildFileUnlessUpToDate' file build text`: `build` (then the file's cached hash cleared)
/// unless the file is up to date with the job's trace (`<file>.trace`); then the file's trace as
/// the job's. A file's `CheckExists` is `pathExists`, its `GetMTime` `getFileMTime`.
#[allow(clippy::too_many_arguments)]
pub fn build_file_unless_up_to_date_prime(
    file: FilePath,
    build: Obj,
    text: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    use lean_types::init::system::io::SystemTime;
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let trace_file = path(&format!("{}.trace", path_string(&file)));
    let ce = lean_obj::closure::Closure::from_fn(2, |args| {
        let p = FilePath::cast_ref(&args[0]);
        Obj::boxed(usize::from(lean_calls::init::system::io::path_exists(p)))
    })
    .into_obj();
    let gm = lean_obj::closure::Closure::from_fn(2, |args| {
        let p = FilePath::cast_ref(&args[0]);
        lean_obj::closure::est_out(
            trace::get_file_m_time(p)
                .map(|t| t.into_obj())
                .map_err(|e| e.into_obj()),
        )
    })
    .into_obj();
    let file_s = lean_obj::Shared::new(file.clone());
    let build_s = lean_obj::Shared::new(build);
    // `do build; clearFileHash file`.
    let body = lean_obj::closure::Closure::from_fn(7, move |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = Store::cast_ref(&args[3]);
        let mut m = JobM::of(&args[0], pkg, &args[2], store, &args[4], args[5].clone());
        let r = m.run(build_s.get()).and_then(|_| {
            m.log.io(clear_file_hash(file_s.get().clone()))?;
            Ok(Obj::boxed(0))
        });
        m.finish(r)
    })
    .into_obj();
    let r = (|| {
        let dep_trace = m.trace().clone();
        let old = SystemTime::cast_ref(crate::build::trace::fields(&dep_trace).2).clone();
        build_unless_in(
            &mut m,
            &ce,
            &gm,
            &file.clone().into_obj(),
            &dep_trace,
            &trace_file,
            &body,
            BUILD,
            &old,
        )?;
        let hash = fetch_hash_in(&mut m, &file, text)?;
        let mtime = m.log.io(trace::get_file_m_time(&file))?;
        m.set_trace(trace::trace(
            file.to_string().clone(),
            empty_array(),
            hash,
            mtime.into_obj(),
        ));
        Ok(Obj::boxed(0))
    })();
    m.finish(r)
}
