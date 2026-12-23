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
    copy_file, create_parent_dirs, remove_file_if_exists, write_bin_file_atomic_if_new,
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
use slean_lean::data::data::json_parse::Reader;
use std::env::consts::{DLL_EXTENSION, EXE_EXTENSION};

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

pub(crate) fn pretty(j: &Json) -> String {
    slean_lean::data::data::json::pretty(j.clone(), &Nat::from_u64(80))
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
#[lean_obj::lean_export("Lake.platformTrace", module = "Lake.Build.Common")]
pub fn platform_trace() -> Obj {
    let t = PLATFORM_TARGET.get().clone();
    trace::of_hash(trace::of_string(&t), t)
}

/// spec 017 FR64: the build of slean that makes a native file, in the trace of every one it makes (an
/// object, a static or shared library, a program). One that stock Lake made, or another build of
/// slean, is made again; and stock Lake, whose traces have no such part, makes slean's again.
pub(crate) fn maker_trace() -> Obj {
    let id = LString::new(&format!("slean: {}", slean_ir::jit::aot::build_id()));
    trace::of_hash(slean_rt::string::hash(&id), id)
}

/// `Lake.addPlatformTrace`.
#[lean_obj::lean_export("Lake.addPlatformTrace", world, boxed)]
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
#[lean_obj::lean_export("Lake.addLeanTrace", world, boxed)]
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
#[lean_obj::lean_export(
    "_private.Lake.Build.Common.0.Lake.BuildMetadata.schemaVersion",
    module = "Lake.Build.Common"
)]
pub fn schema_version() -> LString {
    LString::new(SCHEMA_VERSION)
}

/// `Lake.BuildMetadata.toJson`: the schema version, `depHash`, `inputs`, `outputs`, `log` and
/// `synthetic`.
#[lean_obj::lean_export("Lake.BuildMetadata.toJson")]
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
#[lean_obj::lean_export("Lake.BuildMetadata.ofStub", boxed)]
pub fn of_stub(hash: u64) -> Obj {
    metadata(empty_array(), LOption::none(), empty_array(), hash, false)
}

/// `Lake.BuildMetadata.ofFetch inputHash outputs`: a synthetic trace.
#[lean_obj::lean_export("Lake.BuildMetadata.ofFetch", boxed)]
pub fn of_fetch(input_hash: u64, outputs: Json) -> Obj {
    metadata(
        empty_array(),
        LOption::some(outputs),
        empty_array(),
        input_hash,
        true,
    )
}

fn serialize(inputs: &lean_types::List<Obj>) -> LArray<Prod<LString, Json>> {
    use lean_types::containers::ListApi;
    // `inputs.foldr (init := #[]) fun trace r => r.push …`: the list is stored in reverse mix order
    // (v4.37), so pushing from its last element restores mix order.
    let traces: Vec<&Obj> = inputs.iter().collect();
    let v = traces
        .into_iter()
        .rev()
        .map(|t| {
            let (caption, sub, _, hash) = trace::fields(t);
            let sub = lean_types::List::<Obj>::cast_ref(sub);
            let val = if sub.is_nil() {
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

/// `Lake.serializeInputs inputs` (v4.37): each input's caption with its hash, or its own inputs,
/// in mix order (`foldr` over the inputs, which are stored reversed).
#[lean_obj::lean_export("_private.Lake.Build.Common.0.Lake.serializeInputs")]
pub fn serialize_inputs(inputs: lean_types::List<Obj>) -> LArray<Prod<LString, Json>> {
    serialize(&inputs)
}

/// `Lake.BuildMetadata.ofBuildCore depTrace outputs log`.
#[lean_obj::lean_export("_private.Lake.Build.Common.0.Lake.BuildMetadata.ofBuildCore")]
pub fn of_build_core(dep_trace: Obj, outputs: Json, log: Obj) -> Obj {
    let (_, inputs, _, hash) = trace::fields(&dep_trace);
    let inputs = serialize(lean_types::List::cast_ref(inputs)).into_obj();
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
#[lean_obj::lean_export("Lake.BuildMetadata.fromJsonObject?", boxed)]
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
#[lean_obj::lean_export("Lake.BuildMetadata.fromJson?", boxed)]
pub fn from_json_q(j: &Json) -> Except<LString, Obj> {
    except(from_json(j.obj()))
}

fn parse_metadata(contents: LString) -> Decoded<Obj> {
    if let Some(m) = parse_metadata_fast(contents.as_str()) {
        return Ok(m);
    }
    match slean_lean::data::data::json_parse::parse(contents).view() {
        ExceptView::Ok { a0 } => from_json(a0.obj()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
    }
}

// ----- spec 031 FR85 step 2.1: a trace as Lake writes it, decoded without its JSON tree, on
// Lean's JSON parser read step by step (slean-lean's `json_parse::Reader`).

/// A trace input's value: strings and arrays of them, nested (`depth` levels left).
fn input_value(r: &mut Reader<'_>, depth: usize) -> Option<Json> {
    match r.peek()? {
        b'"' => Some(jstr(&r.string()?)),
        b'[' if depth > 0 => {
            r.eat(b'[')?;
            let mut v = Vec::new();
            if r.eat(b']').is_some() {
                return Some(jarr(v));
            }
            loop {
                v.push(input_value(r, depth - 1)?);
                match r.peek()? {
                    b',' => r.eat(b',')?,
                    b']' => {
                        r.eat(b']')?;
                        return Some(jarr(v));
                    }
                    _ => return None,
                }
            }
        }
        _ => None,
    }
}

/// `log`: entries `{"message": …, "level": …}` (in either order), as `LogEntry`'s derived
/// `FromJson` makes them (`LogLevel`'s: its constructors' names).
fn log_entries(r: &mut Reader<'_>) -> Option<Obj> {
    r.eat(b'[')?;
    let mut out = Vec::new();
    if r.eat(b']').is_some() {
        return Some(LArray::from_vec(out).into_obj());
    }
    loop {
        r.eat(b'{')?;
        let (mut message, mut level) = (None, None);
        loop {
            let k = r.string()?;
            r.eat(b':')?;
            match k.as_ref() {
                "message" if message.is_none() => message = Some(r.string()?),
                "level" if level.is_none() => {
                    level = Some(match r.string()?.as_ref() {
                        "trace" => 0u8,
                        "info" => 1,
                        "warning" => 2,
                        "error" => 3,
                        _ => return None,
                    })
                }
                _ => return None,
            }
            match r.peek()? {
                b',' => r.eat(b',')?,
                b'}' => {
                    r.eat(b'}')?;
                    break;
                }
                _ => return None,
            }
        }
        out.push(
            Obj::new_ctor(0, [LString::new(&message?).into_obj()], 1)
                .u8(0, level?)
                .finish(),
        );
        match r.peek()? {
            b',' => r.eat(b',')?,
            b']' => {
                r.eat(b']')?;
                return Some(LArray::from_vec(out).into_obj());
            }
            _ => return None,
        }
    }
}

/// `inputs`: `[caption, value]` pairs, as `decode_inputs` makes them.
fn input_pairs(r: &mut Reader<'_>) -> Option<Obj> {
    r.eat(b'[')?;
    let mut out = Vec::new();
    if r.eat(b']').is_some() {
        return Some(LArray::from_vec(out).into_obj());
    }
    loop {
        r.eat(b'[')?;
        let k = r.string()?;
        r.eat(b',')?;
        let v = input_value(r, 64)?;
        r.eat(b']')?;
        out.push(Prod::new(LString::new(&k), v));
        match r.peek()? {
            b',' => r.eat(b',')?,
            b']' => {
                r.eat(b']')?;
                return Some(LArray::from_vec(out).into_obj());
            }
            _ => return None,
        }
    }
}

/// `BuildMetadata.parse` of a trace of this schema version as Lake writes it: its properties
/// (`synthetic`, `schemaVersion`, `outputs`, `log`, `inputs`, `depHash`, each at most once, in any
/// order) decoded as `fromJsonObject?` decodes them, without the JSON tree of the whole trace:
/// `inputs` (most of a trace) straight into its pairs, `log` into its entries and `outputs` as
/// Lean's parser reads a value, all on Lean's parser read step by step. Anything else (another
/// property or schema version, a number where a string goes, a malformed trace) is `None`, and the
/// whole trace goes through Lean's parser and the full decoder, with their errors.
fn parse_metadata_fast(text: &str) -> Option<Obj> {
    let mut r = Reader::new(text);
    r.eat(b'{')?;
    let (mut synthetic, mut schema, mut outputs, mut log, mut inputs, mut dep) =
        (None, None, None, None, None, None);
    loop {
        let k = r.string()?;
        r.eat(b':')?;
        match k.as_ref() {
            // (who wrote it, [`slean_base::made`]: stock Lake passes over it)
            "slean" => drop(r.string()?),
            "synthetic" if synthetic.is_none() => synthetic = Some(r.boolean()?),
            "schemaVersion" if schema.is_none() => schema = Some(r.string()?),
            "outputs" if outputs.is_none() => outputs = Some(r.value()?),
            "log" if log.is_none() => log = Some(log_entries(&mut r)?),
            "inputs" if inputs.is_none() => inputs = Some(input_pairs(&mut r)?),
            "depHash" if dep.is_none() => dep = Some(r.string()?),
            _ => return None,
        }
        match r.peek()? {
            b',' => r.eat(b',')?,
            b'}' => {
                r.eat(b'}')?;
                break;
            }
            _ => return None,
        }
    }
    if !r.at_end() || schema? != SCHEMA_VERSION {
        return None;
    }
    let dep_hash = trace::of_hex_opt(dep?.as_bytes())?;
    let outputs = match outputs {
        Some(j) if j.obj().unbox() != Some(0) => LOption::some(j),
        _ => LOption::none(),
    };
    Some(metadata(
        inputs.unwrap_or_else(empty_array),
        outputs,
        log.unwrap_or_else(empty_array),
        dep_hash,
        synthetic.unwrap_or(false),
    ))
}

/// `Lake.BuildMetadata.parse contents`.
#[lean_obj::lean_export("Lake.BuildMetadata.parse")]
pub fn parse(contents: LString) -> Except<LString, Obj> {
    except(parse_metadata(contents))
}

/// `Lake.readTraceFile path`: the saved trace, `missing` without a file, `invalid` (with a
/// warning) when it does not decode.
#[lean_obj::lean_export("Lake.readTraceFile", world, boxed)]
pub fn read_trace_file(p: FilePath, log: Obj) -> Obj {
    read_trace(p, log, false).0
}

/// [`read_trace_file`], and who wrote the module when it is a module's trace (`module`): one that a slean with
/// another number wrote has none (spec 017 FR73).
pub(crate) fn read_trace(p: FilePath, log: Obj, module: bool) -> (Obj, slean_base::made::By) {
    use slean_base::made::{By, by, numbered};
    let mut log = Log::of(log);
    if slean_pack::lake_traces::another_s(std::path::Path::new(p.to_string().as_str())) {
        return (log.finish(Ok(Obj::boxed(0))), By::Another);
    }
    // spec 031 FR117: a module whose pack holds its records (spec 017 FR60) reads them there.
    let kept = slean_pack::lake_traces::get(std::path::Path::new(p.to_string().as_str()))
        .map(|r| String::from_utf8_lossy(&r.data).into_owned());
    let held = kept.is_some();
    let read = match kept {
        Some(text) => Ok(LString::new(&text)),
        None => crate::util::io::read_file(&p),
    };
    let made = match &read {
        // (a pack that is read has this slean's number)
        _ if held => By::Us,
        Ok(text) if module && crate::build::native_slean::own_lean() => by(text.as_str()),
        // (another target may run a slean's `lean` too, and its trace has no number; nor has one of another
        // `lean`'s module)
        Ok(text) => numbered(text.as_str()),
        Err(_) => By::Stock,
    };
    let r = match read {
        Ok(_) if made == By::Another => Ok(Obj::boxed(0)),
        Ok(contents) => match parse_metadata(contents) {
            Ok(data) => Ok(Obj::new_ctor(2, [data], 0).finish()),
            Err(e) => {
                log.push(2, &format!("{}: {e}", path_string(&p)));
                Ok(Obj::boxed(1))
            }
        },
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(Obj::boxed(0)),
        Err(e) => {
            let msg = slean_init::system::init::system::io_error::to_string(e);
            Err(log.error(&format!(
                "{}: read failed: {}",
                path_string(&p),
                msg.as_str()
            )))
        }
    };
    (log.finish(r), made)
}

/// The text of Lake's record at `p`, a trace or a hash: from its module's pack, if that holds it (spec 017 FR60), or from
/// the file.
pub(crate) fn record_text(p: &std::path::Path) -> std::io::Result<String> {
    let held = slean_pack::lake_traces::get(p).map(|r| r.data);
    let bytes = held.map_or_else(|| crate::plan::obs::read(p), Ok)?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// The outputs that the trace of a module in the file `p` records, as [`read_trace`] reads it; `None` where there's
/// no trace, or one that records none.
pub(crate) fn recorded_outputs(p: &std::path::Path) -> Option<serde_json::Value> {
    let file = FilePath::mk(LString::new(&p.to_string_lossy()));
    let (read, _) = read_trace(file, empty_array(), true);
    let read = read.ctor().filter(|c| c.tag() == 0)?;
    let saved = read.field(0).ctor().filter(|c| c.tag() == 2)?;
    let data = saved.field(0).ctor().expect("a BuildMetadata");
    json_value(LOption::<Json>::cast_ref(data.field(1)).get()?)
}

/// The trace `text` with the outputs that `change` makes of those it records; `text` as it is, if it's no trace or
/// records none.
pub(crate) fn with_outputs(
    text: &str,
    change: impl FnOnce(&mut serde_json::Map<String, serde_json::Value>),
) -> String {
    let changed = || {
        let data = parse_metadata(LString::new(text)).ok()?;
        let c = data.ctor().expect("a BuildMetadata");
        let mut outputs = json_value(LOption::<Json>::cast_ref(c.field(1)).get()?)?;
        change(outputs.as_object_mut()?);
        let outputs = LString::new(&outputs.to_string());
        let outputs = match slean_lean::data::data::json_parse::parse(outputs).view() {
            ExceptView::Ok { a0 } => LOption::some(a0.clone()),
            ExceptView::Error { .. } => return None,
        };
        let (inputs, log) = (c.field(0).clone(), c.field(2).clone());
        let data = metadata(inputs, outputs, log, c.u64(0), c.u8(8) != 0);
        Some(pretty(&metadata_to_json(data)))
    };
    changed().map_or_else(|| text.to_string(), |t| t.as_str().to_string())
}

/// `j`, an object, as serde's.
pub(crate) fn json_value(j: &Json) -> Option<serde_json::Value> {
    let text = slean_lean::data::data::json::compress(j.clone());
    serde_json::from_str::<serde_json::Value>(text.as_str())
        .ok()
        .filter(serde_json::Value::is_object)
}

/// `Lake.BuildMetadata.writeFile path data`: the metadata's JSON, pretty-printed.
#[lean_obj::lean_export("Lake.BuildMetadata.writeFile", io, boxed)]
pub fn write_metadata(p: FilePath, data: Obj) -> Result<(), IoError> {
    write_metadata_by(p, data, false)
}

/// [`write_metadata`]; for a module that slean's `lean` wrote as `.olean` files (`made`), with this slean's
/// number (spec 017 FR73: a pack holds its own).
fn write_metadata_by(p: FilePath, data: Obj, made: bool) -> Result<(), IoError> {
    let text = pretty(&metadata_to_json(data));
    // spec 031 FR117: a module whose own pack holds its records (spec 017 FR60) writes them there.
    if slean_pack::lake_traces::put(
        std::path::Path::new(p.to_string().as_str()),
        text.as_bytes(),
    ) {
        return Ok(());
    }
    create_parent_dirs(p.clone())?;
    let text = match made {
        true => slean_base::made::signed(&text),
        false => text,
    };
    slean_init::system::init::system::io::write_file(&p, &LString::new(&text)).map(|_| ())
}

/// `Lake.writeFetchTrace path inputHash outputs`.
#[lean_obj::lean_export("Lake.writeFetchTrace", io, boxed)]
pub fn write_fetch_trace(p: FilePath, input_hash: u64, outputs: Json) -> Result<(), IoError> {
    write_fetch_trace_by(p, input_hash, outputs, false)
}

/// [`write_fetch_trace`] for a module slean's `lean` wrote (`made`: [`write_metadata_by`]).
pub(crate) fn write_fetch_trace_by(
    p: FilePath,
    input_hash: u64,
    outputs: Json,
    made: bool,
) -> Result<(), IoError> {
    write_metadata_by(p, of_fetch(input_hash, outputs), made)
}

// ----- `OutputStatus`.

/// `Lake.OutputStatus.ofHashCheck`.
#[lean_obj::lean_export("Lake.OutputStatus.ofHashCheck", boxed)]
pub fn of_hash_check(up_to_date: bool) -> u8 {
    if up_to_date { 2 } else { 0 }
}

/// `Lake.OutputStatus.ofMTimeCheck`.
#[lean_obj::lean_export("Lake.OutputStatus.ofMTimeCheck", boxed)]
pub fn of_m_time_check(up_to_date: bool) -> u8 {
    if up_to_date { 1 } else { 0 }
}

/// `Lake.OutputStatus.isUpToDate`.
#[lean_obj::lean_export("Lake.OutputStatus.isUpToDate", boxed)]
pub fn is_up_to_date(status: u8) -> bool {
    status != 0
}

/// `Lake.OutputStatus.isCacheable`.
#[lean_obj::lean_export("Lake.OutputStatus.isCacheable", boxed)]
pub fn is_cacheable(status: u8) -> bool {
    status != 1
}

// ----- File hashes.

fn hash_file(file: &FilePath) -> FilePath {
    path(&format!("{}.hash", path_string(file)))
}

/// `Hash.load? hashFile` (`ofHex? <$> IO.FS.readFile hashFile`, `none` on any error), read into a
/// buffer: one `open`, one `read` and one `close` for the 16 bytes of a hash (spec 031 FR85 step
/// 2.1; Lean's `readFile` asks the file's status three times and reads twice). A file of any other
/// length holds no hash (`ofHex?` takes 16 hex digits only); a short first read is read on.
pub(crate) fn load_hash_file(hash_file: &str) -> std::option::Option<u64> {
    use std::io::Read;
    // spec 031 FR117: a module whose pack holds its records (spec 017 FR60) reads them there.
    if let Some(r) = slean_pack::lake_traces::get(std::path::Path::new(hash_file)) {
        return (r.data.len() == 16)
            .then(|| trace::of_hex_opt(&r.data))
            .flatten();
    }
    let mut f = crate::plan::obs::open(hash_file).ok()?;
    let mut buf = [0u8; 17];
    let mut n = 0;
    loop {
        match f.read(&mut buf[n..]) {
            Ok(0) => break,
            Ok(k) => {
                n += k;
                // A full hash read whole (a regular file reads short only at its end), or more.
                if n >= 16 {
                    break;
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(_) => return None,
        }
    }
    if n != 16 {
        return None;
    }
    trace::of_hex_opt(&buf[..16])
}

/// `Lake.writeFileHash file hash`: `file.hash` holds the hash.
#[lean_obj::lean_export("Lake.writeFileHash", io, boxed)]
pub fn write_file_hash(file: FilePath, hash: u64) -> Result<(), IoError> {
    let hf = hash_file(&file);
    let text = trace::to_string_port(hash);
    // spec 031 FR117: a module whose own pack holds its records (spec 017 FR60) writes them there.
    if slean_pack::lake_traces::put(
        std::path::Path::new(hf.to_string().as_str()),
        text.as_str().as_bytes(),
    ) {
        return Ok(());
    }
    create_parent_dirs(hf.clone())?;
    slean_init::system::init::system::io::write_file(&hf, &text).map(|_| ())
}

/// `Lake.cacheFileHash file text`.
#[lean_obj::lean_export("Lake.cacheFileHash", io, boxed)]
pub fn cache_file_hash(file: FilePath, text: bool) -> Result<(), IoError> {
    let hash = trace::compute_file_hash(&file, text)?;
    write_file_hash(file, hash)
}

/// `Lake.cacheFileHashIfExists file text`: nothing for a missing file.
#[lean_obj::lean_export("Lake.cacheFileHashIfExists", io, boxed)]
pub fn cache_file_hash_if_exists(file: FilePath, text: bool) -> Result<(), IoError> {
    match trace::compute_file_hash(&file, text) {
        Ok(hash) => write_file_hash(file, hash),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(()),
        Err(e) => Err(e),
    }
}

/// `Lake.clearFileHash file`. A package's pack, read only, keeps its record of the file there was
/// before (spec 017 FR60), which would be read again: a file there now has its own written over it.
#[lean_obj::lean_export("Lake.clearFileHash", io, boxed)]
pub fn clear_file_hash(file: FilePath) -> Result<(), IoError> {
    let hf = hash_file(&file);
    // spec 031 FR117: a module whose pack holds its records (spec 017 FR60) clears them there.
    let record = hf.to_string();
    let record = std::path::Path::new(record.as_str());
    if slean_pack::lake_traces::clear(record) {
        if slean_pack::lake_traces::get(record).is_some() {
            return cache_file_hash_if_exists(file, false);
        }
        return Ok(());
    }
    remove_file_if_exists(&hf)
}

fn fetch_hash_in(m: &mut JobM<'_>, file: &FilePath, text: bool) -> Result<u64, Failed> {
    if m.trust_hash()
        && let Some(h) = load_hash_file(&format!("{}.hash", file.to_string().as_str()))
    {
        return Ok(h);
    }
    let hash = m.log.io(trace::compute_file_hash(file, text))?;
    m.log.io(write_file_hash(file.clone(), hash))?;
    Ok(hash)
}

/// `Lake.fetchFileHash file text`: the trusted `.hash` file's hash, else the computed one
/// (written to it).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.fetchFileHash", world, boxed, red_arg(x0, x1, x6 borrowed, x7, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lake.fetchFileTrace", world, boxed, red_arg(x0, x1, x6 borrowed, x7, void), red_arg_boxed)]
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
            trace::no_inputs(),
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

/// spec 031 FR126: the file whose being there says that `file` is: of a program (`exe`), the library
/// of slean's that it needs to start and does not find, if there is one; else `file` itself.
fn needed_file(file: &FilePath, exe: bool) -> FilePath {
    if !exe {
        return file.clone();
    }
    match slean_ir::exe_link::lacks(std::path::Path::new(&path_string(file))) {
        Some(library) => path(&library.to_string_lossy()),
        None => file.clone(),
    }
}

/// spec 031 FR126: puts the shims of the program `from`, which are beside it, beside its copy `to`.
fn copy_shims(from: &FilePath, to: &FilePath) -> Result<(), IoError> {
    let (from, to) = (path_string(from), path_string(to));
    let dir = std::path::Path::new(&to).parent().unwrap_or("".as_ref());
    slean_ir::exe_link::copy_shims(std::path::Path::new(&from), dir)
        .map_err(|e| IoError::user_error(LString::new(&e)))
}

pub(crate) fn artifact(descr: Obj, p: FilePath, name: LString, mtime: Obj) -> Obj {
    Obj::new_ctor(0, [descr, p.into_obj(), name.into_obj(), mtime], 0).finish()
}

/// `cache.saveArtifact file ext text exe useLocalFile` (`Lake.Cache.saveArtifact`): its `try` body
/// ([`save_artifact_core`]) under its `catch e => error s!"failed to cache artifact: {e}"`, so every
/// caller (`cacheArtifact`, the module outputs, the ltar, `buildArtifactUnlessUpToDate`) reports a
/// failure as Lake does.
pub(crate) fn save_artifact_in(
    cache: Obj,
    file: &FilePath,
    ext: LString,
    text: bool,
    exe: bool,
    use_local: bool,
) -> Result<Obj, IoError> {
    save_artifact_core(cache, file, ext, text, exe, use_local).map_err(|e| {
        let msg = slean_init::system::init::system::io_error::to_string(e);
        IoError::user_error(LString::new(&format!(
            "failed to cache artifact: {}",
            msg.as_str()
        )))
    })
}

/// `Lake.Cache.saveArtifact`'s `try` body: the file's artifact in the cache.
fn save_artifact_core(
    cache: Obj,
    file: &FilePath,
    ext: LString,
    text: bool,
    exe: bool,
    use_local: bool,
) -> Result<Obj, IoError> {
    let (hash, contents) = if text {
        let contents = crate::util::io::read_file(file)?;
        let normalized = trace::crlf_to_lf(contents.as_str()).into_owned();
        let normalized = LString::new(&normalized);
        (trace::of_string(&normalized), Ok(normalized))
    } else {
        let contents = crate::util::io::read_bin_file(file)?;
        let bytes = lean_obj::LByteArray::cast_ref(contents.as_obj());
        let hash = trace::mix(trace::NIL, slean_rt::array::byte_array_hash(bytes));
        (hash, Err(contents))
    };
    // spec 031 FR118: a module's `.ilean` its pack holds has no file of its own to mark.
    let held = !slean_init::system::init::system::io::path_exists(file)
        && slean_pack::ilean::held(std::path::Path::new(file.to_string().as_str()));
    let descr = crate::config::artifact::artifact_with_ext(hash, ext);
    let rel = crate::config::artifact::rel_path(&descr);
    let dir = crate::config::cache::artifact_dir(cache);
    let cache_file = path(&crate::config::module::join(
        &path_string(&dir),
        &path_string(&rel),
    ));
    if !held {
        set_read_only(file, !text && exe)?;
    }
    if !crate::util::io::on_disk(&cache_file) {
        create_parent_dirs(cache_file.clone())?;
        // v4.37 writes the cache file atomically (`writeBinFileAtomicIfNew`, the cache cluster's port
        // in `util::io`), the text's as its UTF-8 bytes.
        // not a Lean exception: the file's text (`Ok`) or its bytes
        match &contents {
            Ok(normalized) => {
                let bytes =
                    lean_types::externs::init::prelude::string_to_byte_array(normalized.clone());
                write_bin_file_atomic_if_new(cache_file.clone(), &bytes)?
            }
            Err(bytes) => {
                if let Err(e) = lean_types::externs::init::system::io::hard_link(file, &cache_file)
                {
                    // other functions can race to create the file
                    if !matches!(e.view(), IoErrorView::AlreadyExists { .. }) {
                        write_bin_file_atomic_if_new(cache_file.clone(), bytes)?;
                    }
                }
            }
        }
    }
    set_read_only(&cache_file, !text && exe)?;
    if exe {
        copy_shims(file, &cache_file)?;
    }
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
/// marked read-only, its hash written beside it. A program's shims are saved with it (spec 031
/// FR126).
#[lean_obj::lean_export("Lake.Cache.saveArtifact", io, boxed)]
pub fn save_artifact(
    cache: Obj,
    file: FilePath,
    ext: LString,
    text: bool,
    exe: bool,
    use_local: bool,
) -> Result<Obj, IoError> {
    save_artifact_in(cache, &file, ext, text, exe, use_local)
}

/// `Lake.computeArtifact path ext text`: the file's artifact by its (fetched) hash.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.computeArtifact", world, boxed, red_arg(x0, x1, x2, x7 borrowed, x8, void), red_arg_boxed)]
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
/// it is missing, then use the local file. A program is restored with its shims, and in the place of
/// one that lacks a library (spec 031 FR126).
#[lean_obj::lean_export("Lake.restoreArtifact", world, boxed)]
pub fn restore_artifact(file: FilePath, art: Obj, exe: bool, log: Obj) -> Obj {
    let mut log = Log::of(log);
    let r = (|| {
        let art_path = FilePath::cast_ref(field(&art, 1)).clone();
        if !crate::util::io::on_disk(&needed_file(&file, exe)) {
            log.push(
                TRACE,
                &format!("found artifact in cache: {}", path_string(&art_path)),
            );
            log.io(create_parent_dirs(file.clone()))?;
            if exe {
                log.io(copy_shims(&art_path, &file))?;
                log.io(crate::util::io::remove_file_if_exists(&file))?;
            }
            match lean_types::externs::init::system::io::hard_link(&art_path, &file) {
                Err(e) => {
                    let msg = slean_init::system::init::system::io_error::to_string(e);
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
#[lean_obj::lean_export("Lake.SavedTrace.replayCachedIfUpToDate", world, boxed, red_arg(x0, x1 borrowed, x7, void), red_arg_boxed)]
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
    // not a Lean exception: `getMTime`'s `IO` error.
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
#[lean_obj::lean_export("_private.Lake.Build.Common.0.Lake.checkHashUpToDate'", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5, x6 borrowed, x11 borrowed, x12, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lake.checkHashUpToDate", erased = [0], world, boxed)]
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
pub(crate) fn replay_if_in(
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
#[lean_obj::lean_export("Lake.SavedTrace.replayIfUpToDate'", erased = [0], world, boxed, red_arg(x1, x2, x3, x4 borrowed, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lake.SavedTrace.replayIfUpToDate", erased = [0], world, boxed)]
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
pub(crate) fn build_action_in(
    m: &mut JobM<'_>,
    to_json: &dyn Fn(&Obj) -> Json,
    dep_trace: &Obj,
    trace_file: &FilePath,
    build: &Obj,
    action: u8,
    made: bool,
) -> Result<Obj, Failed> {
    m.update_action(action);
    let no_build_file = path(&crate::config::module::add_extension(
        &path_string(trace_file),
        "nobuild",
    ));
    if m.no_build() {
        m.set_wants_rebuild();
        let exists = slean_init::system::init::system::io::path_exists(trace_file);
        if exists {
            let null = Json::from_obj(Obj::boxed(0));
            let data = of_build_core(dep_trace.clone(), null, LArray::<Obj>::new().into_obj());
            m.log.io(write_metadata(no_build_file, data))?;
        }
        return Err(m.log.error("target is out-of-date and needs to be rebuilt"));
    }
    // v4.37: the trace is deleted before the build, so that a failed build's new outputs are never
    // associated with the old trace (and its inputs reverted).
    m.log
        .io(crate::util::io::remove_file_if_exists(trace_file))?;
    let start = slean_rt::io::mono_ms();
    let r = (|| {
        let ini = m.log.pos();
        let a = m.run(build)?;
        let log = crate::util::log::log_take_from(
            &m.log.snapshot(),
            Nat::from_u64(ini as u64).into_obj(),
        );
        let data = of_build_core(dep_trace.clone(), to_json(&a), log);
        m.log
            .io(write_metadata_by(trace_file.clone(), data, made))?;
        m.log
            .io(crate::util::io::remove_file_if_exists(&no_build_file))?;
        Ok(a)
    })();
    m.add_build_time(slean_rt::io::mono_ms().saturating_sub(start));
    r
}

/// `Lake.buildAction depTrace traceFile build action`: `build` run as the action, its trace (the
/// input trace, the output's JSON and the log it added) saved to `traceFile`, which v4.37 deletes
/// before the build; with `--no-build`, the error that the target needs a rebuild instead (and a
/// `.nobuild` trace, if one existed).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildAction", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11, void), red_arg_boxed)]
pub fn build_action(
    to_output_json: Obj,
    dep_trace: Obj,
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
    let r = build_action_in(
        &mut m,
        &to_json,
        &dep_trace,
        &trace_file,
        &build,
        action,
        false,
    );
    m.finish(r)
}

/// `buildUnlessUpToDate? info depTrace traceFile build action oldTrace` within a running port.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_unless_in(
    m: &mut JobM<'_>,
    ce: &Obj,
    gm: &Obj,
    info: &Obj,
    dep_trace: &Obj,
    trace_file: &FilePath,
    build: &Obj,
    action: u8,
    old: &lean_types::init::system::io::SystemTime,
    made: bool,
) -> Result<bool, Failed> {
    let (r, by) = read_trace(trace_file.clone(), m.log.take(), made);
    let saved = m.log.adopt(r)?;
    // (what a slean with another number wrote is out of date: spec 017 FR73)
    if by != slean_base::made::By::Another
        && is_up_to_date(replay_if_in(m, ce, gm, info, dep_trace, &saved, old))
    {
        return Ok(true);
    }
    let null = |_: &Obj| Json::from_obj(Obj::boxed(0));
    build_action_in(m, &null, dep_trace, trace_file, build, action, made)?;
    Ok(false)
}

/// `Lake.buildUnlessUpToDate? info depTrace traceFile build action oldTrace`: whether the info
/// was already up to date (its saved trace replayed); else `build` is run as a build action.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildUnlessUpToDate?", erased = [0], world, boxed)]
pub fn build_unless_up_to_date_q(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: Obj,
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
        &dep_trace,
        &trace_file,
        &build,
        action,
        old,
        false,
    )
    .map(|b| Obj::boxed(usize::from(b)));
    m.finish(r)
}

/// `Lake.buildUnlessUpToDate info depTrace traceFile build action oldTrace`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildUnlessUpToDate", erased = [0], world, boxed)]
pub fn build_unless_up_to_date(
    ce: Obj,
    gm: Obj,
    info: Obj,
    dep_trace: Obj,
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
        &dep_trace,
        &trace_file,
        &build,
        action,
        old,
        false,
    )
    .map(|_| Obj::boxed(0));
    m.finish(r)
}

/// `Lake.buildFileUnlessUpToDate' file build text`: `build` (then the file's cached hash cleared)
/// unless the file is up to date with the job's trace (`<file>.trace`); then the file's trace as
/// the job's. A file's `CheckExists` is `pathExists`, its `GetMTime` `getFileMTime`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildFileUnlessUpToDate'", world, boxed)]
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
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = build_file_prime_in(&mut m, file, build, text);
    m.finish(r)
}

/// `buildFileUnlessUpToDate' file build text` within a running port.
pub(crate) fn build_file_prime_in(
    m: &mut JobM<'_>,
    file: FilePath,
    build: Obj,
    text: bool,
) -> Result<Obj, Failed> {
    use lean_types::init::system::io::SystemTime;
    let trace_file = path(&format!("{}.trace", path_string(&file)));
    let ce = lean_obj::closure::Closure::from_fn(2, |args| {
        let p = FilePath::cast_ref(&args[0]);
        Obj::boxed(usize::from(
            slean_init::system::init::system::io::path_exists(p),
        ))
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
    (|| {
        let dep_trace = m.trace().clone();
        let old = SystemTime::cast_ref(crate::build::trace::fields(&dep_trace).2).clone();
        build_unless_in(
            m,
            &ce,
            &gm,
            &file.clone().into_obj(),
            &dep_trace,
            &trace_file,
            &body,
            BUILD,
            &old,
            false,
        )?;
        let hash = fetch_hash_in(m, &file, text)?;
        let mtime = m.log.io(trace::get_file_m_time(&file))?;
        m.set_trace(trace::trace(
            file.to_string().clone(),
            trace::no_inputs(),
            hash,
            mtime.into_obj(),
        ));
        Ok(Obj::boxed(0))
    })()
}

// ----- Resolving artifacts in the Lake cache (downloading them from their cache service).

/// `resolveArtifact descr service? scope? exe` within a running `JobM` port. An `Artifact` holds
/// its `descr`, `path`, `name` (the path's string by default) and `mtime`. A program that lacks a
/// library of slean's is not found (spec 031 FR126).
pub(crate) fn resolve_artifact_in(
    m: &mut JobM<'_>,
    descr: Obj,
    service_q: &LOption<Obj>,
    scope_q: &LOption<Obj>,
    exe: bool,
) -> Result<Obj, Failed> {
    let art = resolve_file_in(m, descr, service_q, scope_q, exe)?;
    let needed = needed_file(FilePath::cast_ref(field(&art, 1)), exe);
    if !crate::util::io::on_disk(&needed) {
        return Err(m.log.error(&format!(
            "artifact not found in cache:\n  {}",
            path_string(&needed)
        )));
    }
    Ok(art)
}

/// [`resolve_artifact_in`]'s file, found in the cache or downloaded.
fn resolve_file_in(
    m: &mut JobM<'_>,
    descr: Obj,
    service_q: &LOption<Obj>,
    scope_q: &LOption<Obj>,
    exe: bool,
) -> Result<Obj, Failed> {
    let ws = m.ctx.ctor().expect("a BuildContext").field(1).clone();
    let cache = ws.ctor().expect("a Workspace").field(2).clone();
    let rel = crate::config::artifact::rel_path(&descr);
    let p = path(&crate::config::module::join(
        &path_string(&crate::config::cache::artifact_dir(cache)),
        &path_string(&rel),
    ));
    let art = |mtime: Obj| {
        let name = p.to_string().clone();
        Obj::new_ctor(
            0,
            [descr.clone(), p.clone().into_obj(), name.into_obj(), mtime],
            0,
        )
        .finish()
    };
    match crate::config::cache::cached_m_time(&p) {
        Ok(mtime) => Ok(art(mtime.into_obj())),
        Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => {
            let ini = m.log.pos();
            let r = (|| {
                let Some(service) = service_q.get() else {
                    return Err(m.log.error(&format!(
                        "artifact not found in cache:\n  {}",
                        path_string(&p)
                    )));
                };
                m.update_action(crate::build::job_m::FETCH);
                let name = crate::config::cache::cache_service_name_to_string(service);
                let Some(svc) =
                    crate::config::config_target::find_cache_service_q(&ws, name.clone())
                        .get()
                        .cloned()
                else {
                    return Err(m.log.error(&format!(
                        "artifact cache service is not configured: {}",
                        name.as_str()
                    )));
                };
                let Some(scope) = scope_q.get() else {
                    return Err(m
                        .log
                        .error("artifact with associated cache service but no scope"));
                };
                let hash = descr.ctor().expect("an ArtifactDescr").u64(0);
                let url = crate::config::cache::artifact_url(hash, svc, scope.clone());
                m.log.push(
                    TRACE,
                    &format!(
                        "downloaded artifact {}\n  local path: {}\n  remote URL: {}",
                        trace::to_string_port(hash).as_str(),
                        path_string(&p),
                        url.as_str()
                    ),
                );
                let r = crate::config::cache::download_artifact_core(
                    hash,
                    url,
                    p.clone(),
                    m.log.take(),
                );
                m.log.adopt(r)?;
                if let Err(e) = set_read_only(&p, exe) {
                    let e = slean_init::system::init::system::io_error::to_string(e);
                    m.log.push(
                        2, // warning
                        &format!(
                            "could not mark downloaded artifact read-only: {}",
                            e.as_str()
                        ),
                    );
                }
                match trace::get_file_m_time(&p) {
                    Ok(mtime) => Ok(art(mtime.into_obj())),
                    Err(e) => {
                        let e = slean_init::system::init::system::io_error::to_string(e);
                        Err(m.log.error(&format!(
                            "download succeeded, but artifact failed to resolve: {}",
                            e.as_str()
                        )))
                    }
                }
            })();
            // `withLogErrorPos`: a failure fails at the position before the block.
            r.map_err(|_| Failed(ini))
        }
        Err(e) => {
            let e = slean_init::system::init::system::io_error::to_string(e);
            Err(m.log.error(&format!(
                "failed to retrieve artifact from cache: {}",
                e.as_str()
            )))
        }
    }
}

/// `Lake.resolveArtifact descr service? scope? exe`: the artifact's file in the Lake cache; when
/// it is missing and has a cache service, it is downloaded (the action becomes `fetch`) and
/// marked read-only.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.resolveArtifact", world, boxed)]
pub fn resolve_artifact(
    descr: Obj,
    service_q: LOption<Obj>,
    scope_q: LOption<Obj>,
    exe: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = resolve_artifact_in(&mut m, descr, &service_q, &scope_q, exe);
    m.finish(r)
}

/// `Lake.resolveArtifactOutput out exe`: the output's artifact description (its JSON data),
/// resolved with its service and scope. A `CacheOutput` holds its `data`, `service?` and
/// `scope?`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.resolveArtifactOutput", world, boxed)]
pub fn resolve_artifact_output(
    out: Obj,
    exe: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let c = out.ctor().expect("a CacheOutput");
    let data = Json::cast_ref(c.field(0)).clone();
    let r = match crate::config::artifact::artifact_descr_from_json_q(data.clone()).view() {
        ExceptView::Ok { a0 } => {
            let service = LOption::<Obj>::cast_ref(c.field(1)).clone();
            let scope = LOption::<Obj>::cast_ref(c.field(2)).clone();
            resolve_artifact_in(&mut m, a0.clone(), &service, &scope, exe)
        }
        ExceptView::Error { a0 } => {
            let fmt = slean_lean::data::data::json::render(data);
            let text = slean_init::core_data::init::data::format::basic::pretty(
                fmt,
                &Nat::from_u64(80),
                Nat::from_u64(2),
                Nat::from_u64(0),
            );
            Err(m.log.error(&format!(
                "ill-formed artifact output:\n{}\n{}",
                text.as_str(),
                a0.as_str()
            )))
        }
    };
    m.finish(r)
}

/// `pkg.isArtifactCacheWritable`/`isArtifactCacheReadable` (`dflt`): the package's
/// `enableArtifactCache?`, else the workspace's, else `dflt`.
fn artifact_cache_enabled(m: &JobM<'_>, pkg: &Obj, dflt: bool) -> bool {
    use lean_types::containers::BoxedApi;
    let ws = m.ctx.ctor().expect("a BuildContext").field(1).clone();
    let p = crate::config::package::enable_artifact_cache_q(pkg);
    let w = crate::config::workspace::enable_artifact_cache_q(&ws);
    p.get().or(w.get()).map_or(dflt, |b| b.get())
}

/// `ResolveOutputs.resolveOutputs out` (the instance's function) run in the port, its failure
/// position given back.
fn resolve_outputs_in(m: &mut JobM<'_>, inst: &Obj, out: Obj) -> Result<Obj, Failed> {
    let act = lean_obj::closure::Closure::cast_ref(inst).apply1(out);
    m.run(&act)
}

/// `getArtifactsUsingTrace? inputHash savedTrace pkg` within a running port.
pub(crate) fn get_artifacts_using_trace_in(
    m: &mut JobM<'_>,
    inst: &Obj,
    input_hash: u64,
    saved: &Obj,
    pkg: &Obj,
) -> Result<Option<Obj>, Failed> {
    let Some(c) = saved.ctor().filter(|c| c.tag() == 2) else {
        return Ok(None);
    };
    let data = c.field(0).ctor().expect("a BuildMetadata");
    if data.u64(0) != input_hash {
        return Ok(None);
    }
    let Some(out) = LOption::<Json>::cast_ref(data.field(1)).get().cloned() else {
        return Ok(None);
    };
    let output =
        Obj::new_ctor(0, [out.clone().into_obj(), Obj::boxed(0), Obj::boxed(0)], 0).finish();
    match resolve_outputs_in(m, inst, output) {
        Ok(arts) => {
            if artifact_cache_enabled(m, pkg, false) {
                let cache = m.lake_cache();
                let scope = crate::config::package::cache_scope(pkg.clone());
                if let Err(e) = crate::config::cache::write_outputs_core(
                    cache,
                    scope,
                    input_hash,
                    out,
                    LOption::none(),
                    LOption::none(),
                    false,
                ) {
                    let e = slean_init::system::init::system::io_error::to_string(e);
                    m.log.push(
                        2,
                        &format!("could not write outputs to cache: {}", e.as_str()),
                    );
                }
            }
            Ok(Some(arts))
        }
        Err(Failed(e)) => {
            // `dropLogFrom e`.
            let log = m.log.take();
            m.log = Log::of(crate::util::log::log_drop_from(
                log,
                &Nat::from_u64(e as u64).into_obj(),
            ));
            Ok(None)
        }
    }
}

/// `Lake.getArtifactsUsingTrace? inputHash savedTrace pkg`: the outputs the saved trace (of the
/// same input hash) records, resolved; written to the package's cache mapping when the cache is
/// writable. A failure to resolve them drops its log and gives nothing.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.getArtifactsUsingTrace?", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10, void), red_arg_boxed)]
pub fn get_artifacts_using_trace_q(
    inst: Obj,
    input_hash: u64,
    saved: Obj,
    pkg: Obj,
    fetch: Obj,
    pkg_q: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg_q, stack, store, ctx, state);
    let r = get_artifacts_using_trace_in(&mut m, &inst, input_hash, &saved, &pkg)
        .map(|a| LOption::from_option(a).into_obj());
    m.finish(r)
}

/// `getArtifactsUsingCache? inputHash pkg` within a running port: the package's cached outputs
/// of the input hash, resolved; on a failure, its log (as one verbose entry listing the issues)
/// and nothing.
pub(crate) fn get_artifacts_using_cache_in(
    m: &mut JobM<'_>,
    inst: &Obj,
    input_hash: u64,
    pkg: &Obj,
) -> Result<Option<Obj>, Failed> {
    let ini_failure = |m: &mut JobM<'_>, e: usize| {
        // `takeLogFrom e`.
        let log = m.log.take();
        let pos = Nat::from_u64(e as u64).into_obj();
        let taken = crate::util::log::log_take_from(&log, pos.clone());
        m.log = Log::of(crate::util::log::log_drop_from(log, &pos));
        let hash = trace::to_string_port(input_hash);
        let short: String = hash.as_str().chars().take(7).collect();
        let mut msg = format!(
            "input '{short}' found in package artifact cache, but some output(s) have issues:"
        );
        for entry in LArray::<Obj>::cast_ref(&taken).iter() {
            let message = LString::cast_ref(entry.ctor().expect("a LogEntry").field(0));
            msg.push_str(&format!("\n- {}", message.as_str()));
        }
        m.log.push(TRACE, &msg);
    };
    let cache = m.lake_cache();
    let scope = crate::config::package::cache_scope(pkg.clone());
    let r = crate::config::cache::read_outputs_q(cache, scope, input_hash, m.log.take());
    let read = match m.log.adopt(r) {
        Ok(read) => read,
        Err(Failed(e)) => {
            ini_failure(m, e);
            return Ok(None);
        }
    };
    let Some(out) = LOption::<Obj>::cast_ref(&read).get().cloned() else {
        return Ok(None);
    };
    match resolve_outputs_in(m, inst, out) {
        Ok(a) => Ok(Some(a)),
        Err(Failed(e)) => {
            ini_failure(m, e);
            Ok(None)
        }
    }
}

/// `_private.Lake.Build.Common.0.Lake.getArtifactsUsingCache? inputHash pkg`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("_private.Lake.Build.Common.0.Lake.getArtifactsUsingCache?", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9, void), red_arg_boxed)]
pub fn get_artifacts_using_cache_q(
    inst: Obj,
    input_hash: u64,
    pkg: Obj,
    fetch: Obj,
    pkg_q: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg_q, stack, store, ctx, state);
    let r = get_artifacts_using_cache_in(&mut m, &inst, input_hash, &pkg)
        .map(|a| LOption::from_option(a).into_obj());
    m.finish(r)
}

/// `Lake.getArtifacts? inputHash savedTrace pkg`: from the saved trace, else from the cache.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.getArtifacts?", erased = [0], world, boxed)]
pub fn get_artifacts_q(
    inst: Obj,
    input_hash: u64,
    saved: Obj,
    pkg: Obj,
    fetch: Obj,
    pkg_q: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg_q, stack, store, ctx, state);
    let r = (|| {
        if let Some(a) = get_artifacts_using_trace_in(&mut m, &inst, input_hash, &saved, &pkg)? {
            return Ok(Some(a));
        }
        get_artifacts_using_cache_in(&mut m, &inst, input_hash, &pkg)
    })()
    .map(|a| LOption::from_option(a).into_obj());
    m.finish(r)
}

// ----- `buildArtifactUnlessUpToDate`.

/// `computeArtifact path ext text` within a running port.
pub(crate) fn compute_artifact_in(
    m: &mut JobM<'_>,
    p: &FilePath,
    ext: &LString,
    text: bool,
) -> Result<Obj, Failed> {
    let hash = fetch_hash_in(m, p, text)?;
    let mtime = trace::get_file_m_time(p).map_or_else(|_| trace::mtime_zero(), Value::into_obj);
    let descr = crate::config::artifact::artifact_with_ext(hash, ext.clone());
    Ok(artifact(descr, p.clone(), p.to_string().clone(), mtime))
}

/// The file `file` as an artifact, built by `build` unless its trace `trace_file` says it is up to
/// date with `dep_trace` (under `--old`, unless it is newer than `old`). One that stands there is removed
/// first, as `buildArtifactUnlessUpToDate` does: stock Lake may have restored it as a link to a file of
/// its cache, which nobody but root may write, and root writes every project's. A file built has its hash
/// taken anew, before that trace is written: the one recorded beside it is of the file it replaces,
/// whoever built that one (stock Lake's object of the module, from its C: with its `.hash` still
/// believed, the program of a project stock Lake had built was never linked again, Dec 21).
pub(crate) fn build_file_artifact_in(
    m: &mut JobM<'_>,
    file: &FilePath,
    ext: &str,
    dep_trace: &Obj,
    trace_file: &FilePath,
    build: Obj,
    old: &lean_types::init::system::io::SystemTime,
) -> Result<Obj, Failed> {
    let (ce, gm) = file_instances(false);
    let (built, build) = (
        lean_obj::Shared::new(file.clone()),
        lean_obj::Shared::new(build),
    );
    let body = Closure::from_fn(7, move |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = Store::cast_ref(&args[3]);
        let mut m = JobM::of(&args[0], pkg, &args[2], store, &args[4], args[5].clone());
        let r = (|| {
            m.log.io(remove_file_if_exists(built.get()))?;
            m.run(build.get())?;
            m.log.io(cache_file_hash(built.get().clone(), false))?;
            Ok(Obj::boxed(0))
        })();
        m.finish(r)
    })
    .into_obj();
    let info = file.clone().into_obj();
    build_unless_in(
        m, &ce, &gm, &info, dep_trace, trace_file, &body, BUILD, old, false,
    )?;
    compute_artifact_in(m, file, &LString::new(ext), false)
}

/// `savedTrace.replayCachedIfUpToDate inputHash` within a running port.
pub(crate) fn replay_cached_in(m: &mut JobM<'_>, input_hash: u64, saved: &Obj) -> bool {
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
            return true;
        }
    }
    m.update_action(REUSE);
    false
}

/// A file's `CheckExists` (`pathExists`) and `GetMTime` (`getFileMTime`) instances, a program's
/// (`exe`) those of the file [`needed_file`] gives.
fn file_instances(exe: bool) -> (Obj, Obj) {
    let ce = Closure::from_fn(2, move |args| {
        let p = needed_file(FilePath::cast_ref(&args[0]), exe);
        Obj::boxed(usize::from(
            slean_init::system::init::system::io::path_exists(&p),
        ))
    })
    .into_obj();
    let gm = Closure::from_fn(2, move |args| {
        let p = needed_file(FilePath::cast_ref(&args[0]), exe);
        lean_obj::closure::est_out(
            trace::get_file_m_time(&p)
                .map(|t| t.into_obj())
                .map_err(|e| e.into_obj()),
        )
    })
    .into_obj();
    (ce, gm)
}

/// `Lake.buildArtifactUnlessUpToDate file build text ext restore exe platformIndependent`: the
/// file's artifact, from Lake's artifact cache when the job's input hash has one (restored to
/// `file` when asked), else built by `build` (unless up to date with its trace file) and saved
/// to the cache when it is writable. The artifact's trace becomes the job's.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildArtifactUnlessUpToDate", world, boxed)]
pub fn build_artifact_unless_up_to_date(
    file: FilePath,
    build: Obj,
    text: bool,
    ext: LString,
    restore: bool,
    exe: bool,
    platform_independent: bool,
    fetch: Obj,
    pkg_q: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    use lean_types::init::system::io::SystemTime;
    let mut m = JobM::of(&fetch, pkg_q, stack, store, ctx, state);
    let r = build_artifact_in(
        &mut m,
        &file,
        &build,
        text,
        &ext,
        restore,
        exe,
        platform_independent,
        pkg_q,
    );
    let _ = SystemTime::cast_ref;
    m.finish(r)
}

#[allow(clippy::too_many_arguments)]
fn build_artifact_in(
    m: &mut JobM<'_>,
    file: &FilePath,
    build: &Obj,
    text: bool,
    ext: &LString,
    restore: bool,
    exe: bool,
    platform_independent: bool,
    pkg_q: &LOption<Obj>,
) -> Result<Obj, Failed> {
    use lean_types::init::system::io::SystemTime;
    let dep_trace = m.trace().clone();
    let trace_file = path(&format!("{}.trace", path_string(file)));
    let saved = {
        let r = read_trace_file(trace_file.clone(), m.log.take());
        m.log.adopt(r)?
    };
    let old = SystemTime::cast_ref(trace::fields(&dep_trace).2).clone();
    let (ce, gm) = file_instances(exe);
    let file_obj = file.clone().into_obj();
    // `doBuild`: the build action that removes the file, builds it and clears its cached hash, then
    // computes its artifact (v4.37: the trace file is removed by `buildAction` itself, before the
    // build).
    let do_build = |m: &mut JobM<'_>| -> Result<Obj, Failed> {
        let f = lean_obj::Shared::new(file.clone());
        let b = lean_obj::Shared::new(build.clone());
        let e = lean_obj::Shared::new(ext.clone());
        let body = Closure::from_fn(7, move |args| {
            let pkg = LOption::<Obj>::cast_ref(&args[1]);
            let store = Store::cast_ref(&args[3]);
            let mut m = JobM::of(&args[0], pkg, &args[2], store, &args[4], args[5].clone());
            let r = (|| {
                m.log.io(crate::util::io::remove_file_if_exists(f.get()))?;
                m.run(b.get())?;
                m.log.io(clear_file_hash(f.get().clone()))?;
                compute_artifact_in(&mut m, f.get(), e.get(), text)
            })();
            m.finish(r)
        })
        .into_obj();
        let descr_json =
            |a: &Obj| crate::config::artifact::artifact_descr_to_json(field(a, 0).clone());
        build_action_in(m, &descr_json, &dep_trace, &trace_file, &body, BUILD, false)
    };
    // `setMTime art traceFile`: the trace file's modification time, if it exists.
    let set_m_time = |m: &mut JobM<'_>, art: Obj| -> Result<Obj, Failed> {
        match trace::get_file_m_time(&trace_file) {
            Ok(mtime) => {
                let mut a = art;
                a.make_mut().expect("an Artifact").set(3, mtime.into_obj());
                Ok(a)
            }
            Err(e) if matches!(e.view(), IoErrorView::NoFileOrDirectory { .. }) => Ok(art),
            Err(e) => {
                let e = slean_init::system::init::system::io_error::to_string(e);
                Err(m.log.error(&format!(
                    "failed to retrieve artifact modification time: {}",
                    e.as_str()
                )))
            }
        }
    };
    let Some(pkg) = pkg_q.get().cloned() else {
        let s = replay_if_in(m, &ce, &gm, &file_obj, &dep_trace, &saved, &old);
        let art = if is_up_to_date(s) {
            compute_artifact_in(m, file, ext, text)?
        } else {
            do_build(m)?
        };
        m.set_trace(crate::config::artifact::artifact_trace(&art));
        return set_m_time(m, art);
    };
    let input_hash = trace::fields(&dep_trace).3;
    // `fetchArt? restore`: the cached artifact of the input hash (`XArtifact exe` resolves
    // outputs with `resolveArtifactOutput`), its trace written when not already up to date.
    let fetch_art = |m: &mut JobM<'_>, restore: bool| -> Result<Option<Obj>, Failed> {
        let inst = Closure::from_fn(8, move |args| {
            let pkg = LOption::<Obj>::cast_ref(&args[2]);
            let store = Store::cast_ref(&args[4]);
            resolve_artifact_output(
                args[0].clone(),
                exe,
                args[1].clone(),
                pkg,
                &args[3],
                store,
                &args[5],
                args[6].clone(),
            )
        })
        .into_obj();
        let art = match get_artifacts_using_trace_in(m, &inst, input_hash, &saved, &pkg)? {
            Some(a) => Some(a),
            None => get_artifacts_using_cache_in(m, &inst, input_hash, &pkg)?,
        };
        let Some(art) = art else {
            return Ok(None);
        };
        if !replay_cached_in(m, input_hash, &saved) {
            m.log.io(crate::util::io::remove_file_if_exists(file))?;
            let descr = crate::config::artifact::artifact_descr_to_json(field(&art, 0).clone());
            m.log
                .io(write_fetch_trace(trace_file.clone(), input_hash, descr))?;
        }
        if restore {
            let r = restore_artifact(file.clone(), art, exe, m.log.take());
            Ok(Some(m.log.adopt(r)?))
        } else {
            Ok(Some(art))
        }
    };
    let art = if artifact_cache_enabled(m, &pkg, false) {
        use lean_types::containers::BoxedApi;
        let ws = m.ctx.ctor().expect("a BuildContext").field(1).clone();
        let restore_all = crate::config::package::restore_all_artifacts_q(&pkg)
            .get()
            .or(crate::config::workspace::restore_all_artifacts_q(&ws).get())
            .is_some_and(|b| b.get());
        if let Some(art) = fetch_art(m, restore || restore_all)? {
            art
        } else {
            let s = replay_if_in(m, &ce, &gm, &file_obj, &dep_trace, &saved, &old);
            if !is_up_to_date(s) {
                do_build(m)?;
            }
            if is_cacheable(s) {
                let cache = m.lake_cache();
                let art = m.log.io(save_artifact_in(
                    cache.clone(),
                    file,
                    ext.clone(),
                    text,
                    exe,
                    restore || restore_all,
                ))?;
                let scope = crate::config::package::cache_scope(pkg.clone());
                let descr = crate::config::artifact::artifact_descr_to_json(field(&art, 0).clone());
                m.log.io(crate::config::cache::write_outputs_core(
                    cache,
                    scope,
                    input_hash,
                    descr,
                    LOption::none(),
                    LOption::none(),
                    true,
                ))?;
                art
            } else {
                compute_artifact_in(m, file, ext, text)?
            }
        }
    } else if is_up_to_date(replay_if_in(
        m, &ce, &gm, &file_obj, &dep_trace, &saved, &old,
    )) {
        compute_artifact_in(m, file, ext, text)?
    } else {
        let fetched = if artifact_cache_enabled(m, &pkg, true) {
            fetch_art(m, true)?
        } else {
            None
        };
        match fetched {
            Some(art) => art,
            None => do_build(m)?,
        }
    };
    // `Internal.getOutputsRef? pkg`: the tracked outputs (`BuildContext.outputsRef?`, field 5)
    // when the package is the tracked one (`BuildConfig.outputsIdx`, field 2).
    let ctx = m.ctx.ctor().expect("a BuildContext");
    let outputs_idx = Nat::cast_ref(field(ctx.field(0), 2)).clone();
    let ws_idx = Nat::cast_ref(field(&pkg, 0)).clone();
    if ws_idx == outputs_idx {
        if let Some(r) = LOption::<Obj>::cast_ref(ctx.field(5)).get() {
            // `ref.insert inputHash art.descr platformIndependent`.
            let descr = crate::config::artifact::artifact_descr_to_json(field(&art, 0).clone());
            let map = st_ref_take_c(r);
            let map = crate::config::cache::cache_map_insert_core(
                input_hash,
                descr,
                lean_types::lean_std::data::hash_map::basic::HashMap::from_obj(map),
                platform_independent,
            );
            let _ = st_ref_put_c(r, map.into_obj());
        }
    }
    m.set_trace(crate::config::artifact::artifact_trace(&art));
    set_m_time(m, art)
}

lean_obj::import! {
    /// `ST.Prim.Ref.take`.
    fn st_ref_take_c(r: &Obj) -> Obj = "lean_st_ref_take";
    /// `ST.Prim.Ref.set` (the runtime's `lean_st_ref_put`).
    fn st_ref_put_c(r: &Obj, a: Obj) -> Obj = "lean_st_ref_put";
}

lean_obj::global! {
    pub static DATA_KIND_FILE_PATH_C: Obj = "l_Lake_instDataKindFilePath";
}

/// `Lake.buildFileAfterDep file dep build extraDepTrace text`: once `dep` has finished, the
/// extra trace added to the job's, then the file's artifact built from the dependency's value
/// (`buildArtifactUnlessUpToDate`), giving its path.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildFileAfterDep", erased = [0], world, boxed)]
pub fn build_file_after_dep(
    file: FilePath,
    dep: Obj,
    build: Obj,
    extra_dep_trace: Obj,
    text: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let file_s = lean_obj::Shared::new(file);
    let build_s = lean_obj::Shared::new(build);
    let extra = lean_obj::Shared::new(extra_dep_trace);
    let f = Closure::from_fn(8, move |args| {
        let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
        let store = Store::cast_ref(&args[4]);
        let mut m = JobM::of(&args[1], &pkg_q, &args[3], store, &args[5], args[6].clone());
        let r = (|| {
            let t = m.run(extra.get())?;
            m.add_trace(t);
            let build = Closure::cast_ref(build_s.get()).apply1(args[0].clone());
            let art = build_artifact_in(
                &mut m,
                file_s.get(),
                &build,
                text,
                &LString::new("art"),
                false,
                false,
                false,
                &pkg_q,
            )?;
            Ok(field(&art, 1).clone())
        })();
        m.finish(r)
    })
    .into_obj();
    crate::build::job_monad::map_m(
        DATA_KIND_FILE_PATH_C.get().clone(),
        dep,
        f,
        Nat::from_u64(0),
        false,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

// ----- Pure traces and object file builds.

/// `Lake.addPureTrace a caption`: the value's pure hash (its `ComputeHash α Id` instance) and
/// `<caption>: <toString a>` mixed into the job's trace.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.addPureTrace", erased = [0], world, boxed)]
pub fn add_pure_trace(
    to_string: lean_types::init::data::to_string::basic::ToString<Obj>,
    compute_hash: Obj,
    a: Obj,
    caption: LString,
    fetch: &Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(fetch, pkg, stack, store, ctx, state);
    let h = Closure::from_obj(compute_hash).into_apply1(a.clone());
    let hash = Boxed::<u64>::cast_ref(&h).get();
    let s = Closure::cast_ref(to_string.as_obj()).apply1(a);
    let s = LString::cast_ref(&s);
    let caption = LString::new(&format!("{}: {}", caption.as_str(), s.as_str()));
    m.add_trace(trace::of_hash(hash, caption));
    m.finish(Ok(Obj::boxed(0)))
}

/// `addPureTrace args caption` of an array of strings within a running port. The pure hash is
/// `computeArrayHash`: `Hash.nil` mixed left to right with each string's `Hash.ofHashable`
/// (`Hash.nil` mixed with `String.hash`). That instance wins over `Hashable (Array α)`'s. The
/// caption is the `#[a, b]` form.
pub(crate) fn add_pure_strings_trace(m: &mut JobM<'_>, args: &[String], caption: &str) {
    let hash = args.iter().fold(trace::NIL, |acc, s| {
        let h = trace::hash_mix(trace::NIL, slean_rt::string::hash(&LString::new(s)));
        trace::hash_mix(acc, h)
    });
    let caption = format!("{caption}: #[{}]", args.join(", "));
    m.add_trace(trace::of_hash(hash, LString::new(&caption)));
}

/// `compileO oFile srcFile args compiler` lifted into the port (its log only).
pub(crate) fn compile_o_in(
    m: &mut JobM<'_>,
    o_file: &FilePath,
    src: &FilePath,
    args: &[String],
    compiler: &FilePath,
) -> Result<Obj, Failed> {
    let args = LArray::from_vec(args.iter().map(|a| LString::new(a)).collect());
    let r = crate::build::actions::compile_o(
        o_file.clone(),
        src.clone(),
        &args,
        compiler.clone(),
        m.log.take(),
    );
    m.log.adopt(r)
}

/// The Lean installation of the build (`getLeanInstall`: the workspace's `lakeEnv.lean`).
/// A `LeanInstall` holds `sysroot`, `githash`, `srcDir`, `leanLibDir`, `includeDir` (4), ...,
/// `ar` (13), `cc` (14), `cFlags`, `linkStaticFlags`, `linkSharedFlags`, `ccFlags` (18), ...
pub(crate) fn lean_install(m: &JobM<'_>) -> Obj {
    let ws = m.ctx.ctor().expect("a BuildContext").field(1);
    let env = ws.ctor().expect("a Workspace").field(0);
    env.ctor().expect("an Env").field(1).clone()
}

pub(crate) fn strings(a: &LArray<LString>) -> Vec<String> {
    a.iter().map(|s| s.as_str().to_string()).collect()
}

/// A `JobM` action (closure of the context, state and world) from a Rust body.
pub(crate) fn job_action(
    body: impl Fn(&mut JobM<'_>) -> Result<Obj, Failed> + Send + Sync + 'static,
) -> Obj {
    Closure::from_fn(7, move |args| {
        let pkg = LOption::<Obj>::cast_ref(&args[1]);
        let store = Store::cast_ref(&args[3]);
        let mut m = JobM::of(&args[0], pkg, &args[2], store, &args[4], args[5].clone());
        let r = body(&mut m);
        m.finish(r)
    })
    .into_obj()
}

/// `srcJob.mapM f` with a Rust body for `f` (kind `FilePath`, default priority, not sync).
#[allow(clippy::too_many_arguments)]
pub(crate) fn map_file_job(
    job: Obj,
    body: impl Fn(&mut JobM<'_>, Obj, &LOption<Obj>) -> Result<Obj, Failed> + Send + Sync + 'static,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    map_job_kind(
        DATA_KIND_FILE_PATH_C.get().clone(),
        job,
        body,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `job.mapM f` with a Rust body for `f` (the result of `kind`, default priority, not sync).
#[allow(clippy::too_many_arguments)]
pub(crate) fn map_job_kind(
    kind: Obj,
    job: Obj,
    body: impl Fn(&mut JobM<'_>, Obj, &LOption<Obj>) -> Result<Obj, Failed> + Send + Sync + 'static,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    map_job_kind_sync(kind, job, body, false, fetch, pkg, stack, store, ctx, trace)
}

/// `job.mapM (sync) f` with a Rust body for `f` (the result of `kind`, default priority).
#[allow(clippy::too_many_arguments)]
pub(crate) fn map_job_kind_sync(
    kind: Obj,
    job: Obj,
    body: impl Fn(&mut JobM<'_>, Obj, &LOption<Obj>) -> Result<Obj, Failed> + Send + Sync + 'static,
    sync: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let f = Closure::from_fn(8, move |args| {
        let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
        let store = Store::cast_ref(&args[4]);
        let mut m = JobM::of(&args[1], &pkg_q, &args[3], store, &args[5], args[6].clone());
        let r = body(&mut m, args[0].clone(), &pkg_q);
        m.finish(r)
    })
    .into_obj();
    crate::build::job_monad::map_m(
        kind,
        job,
        f,
        Nat::from_u64(0),
        sync,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `job.bindM f` with a Rust body for `f`: the job that it makes of the job's value, once that is there.
#[allow(clippy::too_many_arguments)]
pub(crate) fn bind_job(
    job: Obj,
    body: impl Fn(&mut JobM<'_>, Obj) -> Result<Obj, Failed> + Send + Sync + 'static,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let f = Closure::from_fn(8, move |args| {
        let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
        let store = Store::cast_ref(&args[4]);
        let mut m = JobM::of(&args[1], &pkg_q, &args[3], store, &args[5], args[6].clone());
        let r = body(&mut m, args[0].clone());
        m.finish(r)
    })
    .into_obj();
    crate::build::job_monad::bind_m(
        Obj::boxed(0),
        job,
        f,
        Nat::from_u64(0),
        false,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `Lake.buildO oFile srcJob weakArgs traceArgs compiler extraDepTrace`: after the source job,
/// the platform, `traceArgs` and extra traces added, the object file built by `compiler -c -o
/// oFile srcFile weakArgs traceArgs` (an `o` artifact), giving its path.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildO", world, boxed)]
pub fn build_o(
    o_file: FilePath,
    src_job: Obj,
    weak_args: LArray<LString>,
    trace_args: LArray<LString>,
    compiler: FilePath,
    extra_dep_trace: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let o = lean_obj::Shared::new(o_file);
    let compiler = lean_obj::Shared::new(compiler);
    let extra = lean_obj::Shared::new(extra_dep_trace);
    let (weak, tr) = (strings(&weak_args), strings(&trace_args));
    let body = move |m: &mut JobM<'_>, src: Obj, pkg_q: &LOption<Obj>| -> Result<Obj, Failed> {
        m.add_trace(maker_trace());
        m.add_trace(platform_trace());
        add_pure_strings_trace(m, &tr, "traceArgs");
        let t = m.run(extra.get())?;
        m.add_trace(t);
        let src = lean_obj::Shared::new(FilePath::from_obj(src));
        let (o2, c2) = (o.clone(), compiler.clone());
        let mut args = weak.clone();
        args.extend(tr.iter().cloned());
        let build = job_action(move |m| compile_o_in(m, o2.get(), src.get(), &args, c2.get()));
        let art = build_artifact_in(
            m,
            o.get(),
            &build,
            false,
            &LString::new("o"),
            false,
            false,
            false,
            pkg_q,
        )?;
        Ok(field(&art, 1).clone())
    };
    map_file_job(src_job, body, fetch, pkg, stack, store, ctx, trace)
}

/// `Lake.Internal.buildLeanO oFile srcJob weakArgs traceArgs leanIncludeDir?`: after the source
/// job, Lean's trace (and the include directory override's), `traceArgs` and the platform added,
/// the object file compiled with the toolchain's C compiler (`-I <include>`, its flags, the
/// arguments).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Internal.buildLeanO", world, boxed)]
pub fn internal_build_lean_o(
    o_file: FilePath,
    src_job: Obj,
    weak_args: LArray<LString>,
    trace_args: LArray<LString>,
    lean_include_dir_q: LOption<lean_types::Prod<FilePath, Obj>>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    build_lean_o_with(
        o_file,
        src_job,
        weak_args,
        trace_args,
        lean_include_dir_q,
        false,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// spec 015 FR80: what the C compiler `cc` is told besides its other arguments when it compiles `c`, a module's C: to
/// make of the C library's functions what clang makes of them, stock Lean's compiler. gcc puts calls of others into a
/// file that names none (one `sincos` of a `sin` and a `cos`) and computes `floor` itself, while any module of the
/// program may export a function under such a name: it's to know none of them. But clang does compute four in place,
/// whatever a module exports: `fabs`, and `sqrt` of what isn't below 0, except where the file defines a `sqrt`. (More
/// where a newer CPU's instructions do: so the host's compiler is told of none, `slean_ir::leanc::told`.)
///
/// It isn't part of the trace: it's this slean's, whose number is (spec 017 FR73).
fn as_clang(cc: &FilePath, c: &FilePath) -> Vec<String> {
    static CLANG: slean_base::sync::Mutex<Vec<(String, bool)>> =
        slean_base::sync::Mutex::new(Vec::new());
    let cc = path_string(cc);
    let mut known = CLANG.lock().unwrap_or_else(|e| e.into_inner());
    let is_clang = match known.iter().find(|(k, _)| *k == cc) {
        Some((_, is)) => *is,
        None => {
            let said = std::process::Command::new(&cc).arg("--version").output();
            let is = said.is_ok_and(|o| String::from_utf8_lossy(&o.stdout).contains("clang"));
            known.push((cc, is));
            is
        }
    };
    drop(known);
    if is_clang {
        return Vec::new();
    }
    let text = std::fs::read_to_string(path_string(c)).unwrap_or_default();
    let defines = |f: &str| {
        let of = format!(" {f}(");
        text.lines()
            .any(|l| l.starts_with("LEAN_EXPORT ") && l.contains(&of))
    };
    let mut args = vec!["-fno-builtin".to_string()];
    for f in ["fabs", "fabsf", "sqrt", "sqrtf"] {
        if !f.starts_with("sqrt") || !defines(f) {
            args.push(format!("-D{f}=__builtin_{f}"));
        }
    }
    args
}

/// The C compiler of the Lean installation `lean` and its arguments for a C file that includes `lean.h`, from `include_dir`:
/// Lean's own (`ccFlags`), what the host's is told (`slean_ir::leanc::told`), then `own`, the caller's; and what
/// [`as_clang`] says where the file is `module_c`, a module's C.
pub(crate) fn lean_cc(
    lean: &Obj,
    include_dir: &FilePath,
    own: Vec<String>,
    module_c: Option<&FilePath>,
) -> (FilePath, Vec<String>) {
    let l = lean.ctor().expect("a LeanInstall");
    let cc = FilePath::cast_ref(l.field(14)).clone();
    let mut args = vec!["-I".to_string(), path_string(include_dir)];
    args.extend(strings(LArray::<LString>::cast_ref(l.field(18))));
    let get_env = &crate::config::install_path::get_env;
    let told = slean_ir::leanc::told(&path_string(&cc), &own, get_env);
    args.extend(told.iter().map(|t| t.to_string()));
    args.extend(own);
    args.extend(module_c.map(|c| as_clang(&cc, c)).unwrap_or_default());
    (cc, args)
}

/// [`internal_build_lean_o`], of a module's C if so ([`as_clang`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_lean_o_with(
    o_file: FilePath,
    src_job: Obj,
    weak_args: LArray<LString>,
    trace_args: LArray<LString>,
    lean_include_dir_q: LOption<lean_types::Prod<FilePath, Obj>>,
    of_a_module: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let o = lean_obj::Shared::new(o_file);
    let include = lean_obj::Shared::new(lean_include_dir_q.into_obj());
    let (weak, tr) = (strings(&weak_args), strings(&trace_args));
    let body = move |m: &mut JobM<'_>, src: Obj, pkg_q: &LOption<Obj>| -> Result<Obj, Failed> {
        let lt = m.lean_trace();
        m.add_trace(lt);
        let inc = include.get().ctor().map(|c| c.field(0).clone());
        if let Some(pair) = &inc {
            m.add_trace(field(pair, 1).clone());
        }
        add_pure_strings_trace(m, &tr, "traceArgs");
        m.add_trace(maker_trace());
        m.add_trace(platform_trace());
        let src = lean_obj::Shared::new(FilePath::from_obj(src));
        let (o2, include2) = (o.clone(), include.clone());
        let (weak, tr) = (weak.clone(), tr.clone());
        let build = job_action(move |m| {
            let lean = lean_install(m);
            let l = lean.ctor().expect("a LeanInstall");
            let include_dir = match include2.get().ctor() {
                Some(c) => FilePath::cast_ref(field(c.field(0), 0)).clone(),
                None => FilePath::cast_ref(l.field(4)).clone(),
            };
            let own = [&weak[..], &tr].concat();
            let (cc, args) = lean_cc(&lean, &include_dir, own, of_a_module.then_some(src.get()));
            compile_o_in(m, o2.get(), src.get(), &args, &cc)
        });
        let art = build_artifact_in(
            m,
            o.get(),
            &build,
            false,
            &LString::new("o"),
            false,
            false,
            false,
            pkg_q,
        )?;
        Ok(field(&art, 1).clone())
    };
    map_file_job(src_job, body, fetch, pkg, stack, store, ctx, trace)
}

/// `Lake.buildLeanO oFile srcJob weakArgs traceArgs`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildLeanO", world, boxed)]
pub fn build_lean_o(
    o_file: FilePath,
    src_job: Obj,
    weak_args: LArray<LString>,
    trace_args: LArray<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    internal_build_lean_o(
        o_file,
        src_job,
        weak_args,
        trace_args,
        LOption::none(),
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `Lake.buildStaticLib libFile oFileJobs thin`: once the object files (`collectArray` "objs")
/// are built, the static library archived by the toolchain's `ar` (an `a` artifact, restored).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildStaticLib", world, boxed)]
pub fn build_static_lib(
    lib_file: FilePath,
    o_file_jobs: &LArray<Obj>,
    thin: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let objs = crate::build::job_monad::collect_array(o_file_jobs, LString::new("objs"));
    let lib = lean_obj::Shared::new(lib_file);
    let body = move |m: &mut JobM<'_>, o_files: Obj, pkg_q: &LOption<Obj>| -> Result<Obj, Failed> {
        m.add_trace(maker_trace());
        let lib2 = lib.clone();
        let o_files = lean_obj::Shared::new(o_files);
        let build = job_action(move |m| {
            let lean = lean_install(m);
            let ar = FilePath::cast_ref(lean.ctor().expect("a LeanInstall").field(13)).clone();
            let files = LArray::<FilePath>::cast_ref(o_files.get());
            let r = crate::build::actions::compile_static_lib(
                lib2.get().clone(),
                files.clone(),
                ar,
                thin,
                m.log.take(),
            );
            m.log.adopt(r)
        });
        let art = build_artifact_in(
            m,
            lib.get(),
            &build,
            false,
            &LString::new("a"),
            true,
            false,
            false,
            pkg_q,
        )?;
        Ok(field(&art, 1).clone())
    };
    map_file_job(objs, body, fetch, pkg, stack, store, ctx, trace)
}

// ----- Shared libraries and executables.

/// `getMacOSXDeploymentTarget?`: the build configuration's (`BuildConfig` field 4).
fn macosx_deployment_target(m: &JobM<'_>) -> Option<String> {
    let cfg = m.ctx.ctor().expect("a BuildContext").field(0).clone();
    LOption::<LString>::cast_ref(field(&cfg, 4))
        .get()
        .map(|s| s.as_str().to_string())
}

/// `addPureTrace ver caption` of a string: `Hash.ofHashable` (`String.hash` mixed into nil).
fn add_pure_string_trace(m: &mut JobM<'_>, s: &str, caption: &str) {
    let hash = trace::hash_mix(1723, slean_rt::string::hash(&LString::new(s)));
    m.add_trace(trace::of_hash(
        hash,
        LString::new(&format!("{caption}: {s}")),
    ));
}

/// The macOS deployment target (the argument, else the build's), its trace added.
fn deployment_target_in(m: &mut JobM<'_>, ver: &LOption<LString>) -> LOption<LString> {
    let v = ver
        .get()
        .map(|s| s.as_str().to_string())
        .or_else(|| macosx_deployment_target(m));
    if let Some(v) = &v {
        add_pure_string_trace(m, v, "MACOSX_DEPLOYMENT_TARGET");
    }
    LOption::from_option(v.map(|v| LString::new(&v)))
}

/// A `Dynlib` `{name, path, deps, plugin}` (no runtime-only dependencies).
pub(crate) fn dynlib(name: LString, path: Obj, deps: Obj, plugin: bool) -> Obj {
    Obj::new_ctor(
        0,
        [path, name.into_obj(), deps, LArray::<Obj>::new().into_obj()],
        1,
    )
    .u8(0, u8::from(plugin))
    .finish()
}

pub(crate) fn la(v: Vec<String>) -> LArray<LString> {
    LArray::from_vec(v.iter().map(|s| LString::new(s)).collect())
}

/// `buildSharedLibSync` within a running port.
#[allow(clippy::too_many_arguments)]
fn build_shared_lib_sync_in(
    m: &mut JobM<'_>,
    lib_name: LString,
    lib_file: &FilePath,
    link_objs: LArray<FilePath>,
    link_libs: LArray<Obj>,
    args: Vec<String>,
    linker: FilePath,
    plugin: bool,
    link_deps: bool,
    ver: &LOption<LString>,
) -> Result<Obj, Failed> {
    m.add_trace(maker_trace());
    m.add_trace(platform_trace());
    let ver = deployment_target_in(m, ver);
    let (lf, objs, libs, v) = (
        lean_obj::Shared::new(lib_file.clone()),
        lean_obj::Shared::new(link_objs),
        lean_obj::Shared::new(link_libs.clone()),
        lean_obj::Shared::new(ver.clone()),
    );
    let linker = lean_obj::Shared::new(linker);
    let build = job_action(move |m| {
        let base = crate::build::job_monad::mk_link_args_in(m, objs.get(), libs.get(), link_deps)?;
        let mut all: Vec<String> = strings(&base);
        all.extend(args.iter().cloned());
        let r = crate::build::actions::compile_shared_lib(
            lf.get().clone(),
            &la(all),
            linker.get().clone(),
            v.get().clone(),
            m.log.take(),
        );
        m.log.adopt(r)
    });
    let pkg_q = m.pkg_q();
    let art = build_artifact_in(
        m,
        lib_file,
        &build,
        false,
        &LString::new(DLL_EXTENSION),
        true,
        false,
        false,
        &pkg_q,
    )?;
    Ok(dynlib(
        lib_name,
        field(&art, 1).clone(),
        link_libs.into_obj(),
        plugin,
    ))
}

/// `Lake.buildSharedLibSync libName libFile linkObjs linkLibs args linker plugin linkDeps
/// macosxDeploymentTarget?`: the platform (and deployment target) traces, then the shared
/// library linked by `linker` (a restored artifact), as a `Dynlib`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildSharedLibSync", world, boxed)]
pub fn build_shared_lib_sync(
    lib_name: LString,
    lib_file: FilePath,
    link_objs: LArray<FilePath>,
    link_libs: LArray<Obj>,
    args: LArray<LString>,
    linker: LString,
    plugin: bool,
    link_deps: bool,
    ver: LOption<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = build_shared_lib_sync_in(
        &mut m,
        lib_name,
        &lib_file,
        link_objs,
        link_libs,
        strings(&args),
        FilePath::mk(linker),
        plugin,
        link_deps,
        &ver,
    );
    m.finish(r)
}

/// `buildLeanSharedLibSync` within a running port.
#[allow(clippy::too_many_arguments)]
fn build_lean_shared_lib_sync_in(
    m: &mut JobM<'_>,
    lib_name: LString,
    lib_file: &FilePath,
    link_objs: LArray<FilePath>,
    link_libs: LArray<Obj>,
    args: Vec<String>,
    plugin: bool,
    link_deps: bool,
    ver: &LOption<LString>,
) -> Result<Obj, Failed> {
    let lt = m.lean_trace();
    m.add_trace(lt);
    m.add_trace(maker_trace());
    m.add_trace(platform_trace());
    let (lf, objs, libs, v) = (
        lean_obj::Shared::new(lib_file.clone()),
        lean_obj::Shared::new(link_objs),
        lean_obj::Shared::new(link_libs.clone()),
        lean_obj::Shared::new(ver.clone()),
    );
    let build = job_action(move |m| {
        let all = lean_link_args_in(m, objs.get(), libs.get(), &args, link_deps, true)?;
        let cc = FilePath::cast_ref(field(&lean_install(m), 14)).clone();
        let r = crate::build::actions::compile_shared_lib(
            lf.get().clone(),
            &la(all),
            cc,
            v.get().clone(),
            m.log.take(),
        );
        m.log.adopt(r)
    });
    let pkg_q = m.pkg_q();
    let art = build_artifact_in(
        m,
        lib_file,
        &build,
        false,
        &LString::new(DLL_EXTENSION),
        true,
        false,
        false,
        &pkg_q,
    )?;
    Ok(dynlib(
        lib_name,
        field(&art, 1).clone(),
        link_libs.into_obj(),
        plugin,
    ))
}

/// `mkLeanLinkArgs objs libs args linkDeps sharedLean` within a running port.
fn lean_link_args_in(
    m: &mut JobM<'_>,
    objs: &LArray<FilePath>,
    libs: &LArray<Obj>,
    args: &[String],
    link_deps: bool,
    shared_lean: bool,
) -> Result<Vec<String>, Failed> {
    let base = crate::build::job_monad::mk_link_args_in(m, objs, libs, link_deps)?;
    let lean = lean_install(m);
    let mut all: Vec<String> = strings(&base);
    all.extend(args.iter().cloned());
    all.push("-L".to_string());
    all.push(path_string(FilePath::cast_ref(field(&lean, 3))));
    all.extend(strings(
        &crate::config::install_path::lean_install_cc_link_flags(shared_lean, &lean),
    ));
    Ok(all)
}

/// `Lake.buildLeanSharedLibSync libName libFile linkObjs linkLibs args plugin linkDeps
/// macosxDeploymentTarget?`: Lean's and the platform's traces, then the shared library linked
/// by the toolchain's cc with Lean's link arguments.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildLeanSharedLibSync", world, boxed)]
pub fn build_lean_shared_lib_sync(
    lib_name: LString,
    lib_file: FilePath,
    link_objs: LArray<FilePath>,
    link_libs: LArray<Obj>,
    args: LArray<LString>,
    plugin: bool,
    link_deps: bool,
    ver: LOption<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = build_lean_shared_lib_sync_in(
        &mut m,
        lib_name,
        &lib_file,
        link_objs,
        link_libs,
        strings(&args),
        plugin,
        link_deps,
        &ver,
    );
    m.finish(r)
}

/// `buildLeanExeSync` within a running port.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_lean_exe_sync_in(
    m: &mut JobM<'_>,
    exe_file: &FilePath,
    link_objs: LArray<FilePath>,
    link_libs: LArray<Obj>,
    args: Vec<String>,
    shared_lean: bool,
    ver: &LOption<LString>,
) -> Result<Obj, Failed> {
    let lt = m.lean_trace();
    m.add_trace(lt);
    m.add_trace(maker_trace());
    m.add_trace(platform_trace());
    let ver = deployment_target_in(m, ver);
    let (ef, objs, libs, v) = (
        lean_obj::Shared::new(exe_file.clone()),
        lean_obj::Shared::new(link_objs),
        lean_obj::Shared::new(link_libs),
        lean_obj::Shared::new(ver),
    );
    let build = job_action(move |m| {
        let all = lean_link_args_in(m, objs.get(), libs.get(), &args, true, shared_lean)?;
        let cc = FilePath::cast_ref(field(&lean_install(m), 14)).clone();
        let r = crate::build::actions::compile_exe(
            ef.get().clone(),
            &la(all),
            cc,
            v.get().clone(),
            m.log.take(),
        );
        m.log.adopt(r)
    });
    let pkg_q = m.pkg_q();
    let art = build_artifact_in(
        m,
        exe_file,
        &build,
        false,
        &LString::new(EXE_EXTENSION),
        true,
        true,
        false,
        &pkg_q,
    )?;
    Ok(field(&art, 1).clone())
}

/// `Lake.buildLeanExeSync exeFile linkObjs linkLibs args sharedLean macosxDeploymentTarget?`:
/// Lean's, the platform's (and the deployment target's) traces, then the executable linked by the
/// toolchain's cc (an executable artifact, restored), giving its path.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildLeanExeSync", world, boxed)]
pub fn build_lean_exe_sync(
    exe_file: FilePath,
    link_objs: LArray<FilePath>,
    link_libs: LArray<Obj>,
    args: LArray<LString>,
    shared_lean: bool,
    ver: LOption<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut m = JobM::of(&fetch, pkg, stack, store, ctx, state);
    let r = build_lean_exe_sync_in(
        &mut m,
        &exe_file,
        link_objs,
        link_libs,
        strings(&args),
        shared_lean,
        &ver,
    );
    m.finish(r)
}

lean_obj::global! {
    pub static DATA_KIND_DYNLIB_C: Obj = "l_Lake_instDataKindDynlib";
}

/// `(collectArray linkObjs "linkObjs").bindM (sync := true) fun objs =>
/// (collectArray linkLibs "linkLibs").mapM fun libs => body objs libs` (both of `kind`).
#[allow(clippy::too_many_arguments)]
fn link_job(
    kind: Obj,
    link_objs: &LArray<Obj>,
    link_libs: &LArray<Obj>,
    body: impl Fn(&mut JobM<'_>, LArray<FilePath>, LArray<Obj>) -> Result<Obj, Failed>
    + Send
    + Sync
    + 'static,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    use crate::build::job_monad::{bind_m, collect_array, map_m};
    let objs_job = collect_array(link_objs, LString::new("linkObjs"));
    let libs_job = lean_obj::Shared::new(collect_array(link_libs, LString::new("linkLibs")));
    let kind_s = lean_obj::Shared::new(kind.clone());
    let body = std::sync::Arc::new(body);
    let f = Closure::from_fn(8, move |args| {
        // The JobM continuation of the objects: spawn the libraries' continuation (SpawnM
        // with the job's trace) and return its job.
        let state = args[6].clone();
        let trace = state.ctor().expect("a JobState").field(1).clone();
        let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
        let store = Store::cast_ref(&args[4]);
        let objs = lean_obj::Shared::new(args[0].clone());
        let body = body.clone();
        let g = Closure::from_fn(8, move |args| {
            let pkg_q = LOption::<Obj>::cast_ref(&args[2]).clone();
            let store = Store::cast_ref(&args[4]);
            let mut m = JobM::of(&args[1], &pkg_q, &args[3], store, &args[5], args[6].clone());
            let objs = LArray::<FilePath>::cast_ref(objs.get()).clone();
            let libs = LArray::<Obj>::cast_ref(&args[0]).clone();
            let r = body(&mut m, objs, libs);
            m.finish(r)
        })
        .into_obj();
        let job = map_m(
            kind_s.get().clone(),
            libs_job.get().clone(),
            g,
            Nat::from_u64(0),
            false,
            args[1].clone(),
            &pkg_q,
            &args[3],
            store,
            &args[5],
            &trace,
        );
        Obj::new_ctor(0, [job, state], 0).finish()
    })
    .into_obj();
    bind_m(
        kind,
        objs_job,
        f,
        Nat::from_u64(0),
        true,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `Lake.buildSharedLib libName libFile linkObjs linkLibs weakArgs traceArgs linker
/// extraDepTrace plugin linkDeps macosxDeploymentTarget?`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildSharedLib", world, boxed)]
pub fn build_shared_lib(
    lib_name: LString,
    lib_file: FilePath,
    link_objs: &LArray<Obj>,
    link_libs: LArray<Obj>,
    weak_args: LArray<LString>,
    trace_args: LArray<LString>,
    linker: LString,
    extra_dep_trace: Obj,
    plugin: bool,
    link_deps: bool,
    ver: LOption<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let (name, file, linker) = (
        lean_obj::Shared::new(lib_name),
        lean_obj::Shared::new(lib_file),
        lean_obj::Shared::new(linker),
    );
    let (extra, ver) = (
        lean_obj::Shared::new(extra_dep_trace),
        lean_obj::Shared::new(ver),
    );
    let (weak, tr) = (strings(&weak_args), strings(&trace_args));
    let body = move |m: &mut JobM<'_>, objs: LArray<FilePath>, libs: LArray<Obj>| {
        let t = m.run(extra.get())?;
        m.add_trace(t);
        add_pure_strings_trace(m, &tr, "traceArgs");
        let mut args = weak.clone();
        args.extend(tr.iter().cloned());
        build_shared_lib_sync_in(
            m,
            name.get().clone(),
            file.get(),
            objs,
            libs,
            args,
            FilePath::mk(linker.get().clone()),
            plugin,
            link_deps,
            ver.get(),
        )
    };
    link_job(
        DATA_KIND_DYNLIB_C.get().clone(),
        link_objs,
        &link_libs,
        body,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `Lake.buildLeanSharedLib libName libFile linkObjs linkLibs weakArgs traceArgs plugin linkDeps
/// macosxDeploymentTarget?`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildLeanSharedLib", world, boxed)]
pub fn build_lean_shared_lib(
    lib_name: LString,
    lib_file: FilePath,
    link_objs: &LArray<Obj>,
    link_libs: LArray<Obj>,
    weak_args: LArray<LString>,
    trace_args: LArray<LString>,
    plugin: bool,
    link_deps: bool,
    ver: LOption<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let (name, file, ver) = (
        lean_obj::Shared::new(lib_name),
        lean_obj::Shared::new(lib_file),
        lean_obj::Shared::new(ver),
    );
    let (weak, tr) = (strings(&weak_args), strings(&trace_args));
    let body = move |m: &mut JobM<'_>, objs: LArray<FilePath>, libs: LArray<Obj>| {
        add_pure_strings_trace(m, &tr, "traceArgs");
        let mut args = weak.clone();
        args.extend(tr.iter().cloned());
        build_lean_shared_lib_sync_in(
            m,
            name.get().clone(),
            file.get(),
            objs,
            libs,
            args,
            plugin,
            link_deps,
            ver.get(),
        )
    };
    link_job(
        DATA_KIND_DYNLIB_C.get().clone(),
        link_objs,
        &link_libs,
        body,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `Lake.buildLeanExe exeFile linkObjs linkLibs weakArgs traceArgs sharedLean
/// macosxDeploymentTarget?`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildLeanExe", world, boxed)]
pub fn build_lean_exe(
    exe_file: FilePath,
    link_objs: &LArray<Obj>,
    link_libs: LArray<Obj>,
    weak_args: LArray<LString>,
    trace_args: LArray<LString>,
    shared_lean: bool,
    ver: LOption<LString>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    trace: &Obj,
) -> Obj {
    let (file, ver) = (lean_obj::Shared::new(exe_file), lean_obj::Shared::new(ver));
    let (weak, tr) = (strings(&weak_args), strings(&trace_args));
    let body = move |m: &mut JobM<'_>, objs: LArray<FilePath>, libs: LArray<Obj>| {
        add_pure_strings_trace(m, &tr, "traceArgs");
        let mut args = weak.clone();
        args.extend(tr.iter().cloned());
        build_lean_exe_sync_in(m, file.get(), objs, libs, args, shared_lean, ver.get())
    };
    link_job(
        DATA_KIND_FILE_PATH_C.get().clone(),
        link_objs,
        &link_libs,
        body,
        fetch,
        pkg,
        stack,
        store,
        ctx,
        trace,
    )
}

/// `buildArtifactUnlessUpToDate file build (ext) (restore) (exe)` within a running port (not
/// text, not platform-independent).
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_artifact_in_pub(
    m: &mut JobM<'_>,
    file: &FilePath,
    build: &Obj,
    ext: &str,
    restore: bool,
    exe: bool,
    pkg_q: &LOption<Obj>,
) -> Result<Obj, Failed> {
    build_artifact_in(
        m,
        file,
        build,
        false,
        &LString::new(ext),
        restore,
        exe,
        false,
        pkg_q,
    )
}

/// `pkg.isArtifactCacheWritable` within a running port.
pub(crate) fn artifact_cache_writable(m: &JobM<'_>, pkg: &Obj) -> bool {
    artifact_cache_enabled(m, pkg, false)
}

/// `pkg.isArtifactCacheReadable` within a running port.
pub(crate) fn artifact_cache_readable(m: &JobM<'_>, pkg: &Obj) -> bool {
    artifact_cache_enabled(m, pkg, true)
}

/// `pkg.restoreAllArtifacts`: the package's `restoreAllArtifacts?`, else the workspace's, else
/// false.
pub(crate) fn restore_all_artifacts(m: &JobM<'_>, pkg: &Obj) -> bool {
    use lean_types::containers::BoxedApi;
    let ws = m.ctx.ctor().expect("a BuildContext").field(1).clone();
    crate::config::package::restore_all_artifacts_q(pkg)
        .get()
        .or(crate::config::workspace::restore_all_artifacts_q(&ws).get())
        .is_some_and(|b| b.get())
}

/// A file's `CheckExists` and `GetMTime` instances, for ports in other files.
pub(crate) fn file_instances_pub() -> (Obj, Obj) {
    file_instances(false)
}

/// `ST.Prim.Ref.take`.
pub(crate) fn st_ref_take_pub(r: &Obj) -> Obj {
    st_ref_take_c(r)
}

/// `ST.Prim.Ref.set`.
pub(crate) fn st_ref_put_pub(r: &Obj, a: Obj) -> Obj {
    st_ref_put_c(r, a)
}

// ----- Generic helpers (`[ToJson α]`, `[Functor m] [MonadBuild m]`) and deprecated aliases.

/// `Lake.BuildMetadata.ofBuild depTrace outputs log` (with the `ToJson` instance's function).
#[lean_obj::lean_export("Lake.BuildMetadata.ofBuild", erased = [0], types(x1 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn of_build(to_json: impl Value, dep_trace: Obj, outputs: Obj, log: Obj) -> Obj {
    let j = Json::from_obj(lean_obj::closure::Closure::cast_ref(to_json.as_obj()).apply1(outputs));
    of_build_core(dep_trace, j, log)
}

/// `Lake.writeBuildTrace path depTrace outputs log`: the metadata of the build written to the
/// trace file.
#[lean_obj::lean_export("Lake.writeBuildTrace", erased = [0], io, boxed, types(x1 = "lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Obj>"))]
pub fn write_build_trace(
    to_json: impl Value,
    path: FilePath,
    dep_trace: Obj,
    outputs: Obj,
    log: Obj,
) -> Result<(), IoError> {
    write_metadata(path, of_build(to_json, dep_trace, outputs, log))
}

/// `Lake.Internal.getOutputsRef? pkg`: the build context's outputs map when the package is the
/// tracked one, mapped over `readThe BuildContext` with the `Functor` instance.
#[lean_obj::lean_export("Lake.Internal.getOutputsRef?", erased = [0], types(x1 = "lean_types::init::prelude::Functor<lean_obj::Obj>"))]
pub fn get_outputs_ref_q(functor: impl Value, inst: Obj, pkg: Obj) -> Obj {
    let ps = lean_obj::Shared::new(pkg);
    let f = lean_obj::closure::Closure::from_fn(1, move |args| {
        let ctx = args[0].ctor().expect("a BuildContext");
        let idx = ctx.field(0).ctor().expect("a BuildConfig").field(2).clone();
        let ws_idx = ps.get().ctor().expect("a Package").field(0).clone();
        if Nat::cast_ref(&ws_idx) == Nat::cast_ref(&idx) {
            ctx.field(5).clone()
        } else {
            Obj::boxed(0)
        }
    })
    .into_obj();
    let map = functor.as_obj().ctor().expect("a Functor").field(0).clone();
    lean_obj::closure::Closure::from_obj(map).into_apply(vec![
        Obj::boxed(0),
        Obj::boxed(0),
        f,
        inst,
    ])
}

/// `Lake.SavedTrace.replayOrFetchIfUpToDate inputHash self` (deprecated): `replayCachedIfUpToDate`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.SavedTrace.replayOrFetchIfUpToDate", world, boxed)]
pub fn replay_or_fetch_if_up_to_date(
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
    let b = replay_cached_in(&mut m, input_hash, saved);
    m.finish(Ok(Obj::boxed(usize::from(b))))
}

// ----- `cacheArtifact`, monad-generic.

lean_obj::import! {
    /// `Cache.saveArtifact cache file ext text exe useLocalFile` (`IO`).
    pap fn save_artifact_pap(cache: Obj, file: Obj, ext: Obj, text: Obj, exe: Obj, local: Obj) -> lean_obj::closure::Closure = "l_Lake_Cache_saveArtifact___boxed" / 7;
}

/// `Lake.cacheArtifact file ext text exe useLocalFile` in a monad with a workspace and a lift of
/// `IO`: `(← getLakeCache).saveArtifact file ext text exe useLocalFile`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.cacheArtifact", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7, x8), red_arg_boxed, types(x1 = "lean_obj::Obj", x2 = "lean_types::init::prelude::MonadLiftT<lean_obj::Obj, lean_obj::Obj>", x3 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x4 = "lean_types::init::system::file_path::FilePath", x5 = "lean_obj::LString"))]
pub fn cache_artifact_m(
    ws: impl Value,
    lift: impl Value,
    monad: impl Value,
    file: impl Value,
    ext: impl Value,
    text: bool,
    exe: bool,
    local: bool,
) -> Obj {
    use lean_obj::closure::Closure;
    let m = monad.as_obj().ctor().expect("a Monad");
    let bind = m.field(1).clone();
    let map = m
        .field(0)
        .ctor()
        .expect("an Applicative")
        .field(0)
        .ctor()
        .expect("a Functor")
        .field(0)
        .clone();
    let lake_cache = Closure::from_fn(1, |args| {
        args[0].ctor().expect("a Workspace").field(2).clone()
    })
    .into_obj();
    let cache = Closure::from_obj(map).into_apply(vec![
        Obj::boxed(0),
        Obj::boxed(0),
        lake_cache,
        ws.into_obj(),
    ]);
    let s = lean_obj::Shared::new;
    let (fs, es, ls) = (s(file.into_obj()), s(ext.into_obj()), s(lift.into_obj()));
    let k = Closure::from_fn(1, move |args| {
        let b = |v: bool| Obj::boxed(usize::from(v));
        let save = save_artifact_pap(
            args[0].clone(),
            fs.get().clone(),
            es.get().clone(),
            b(text),
            b(exe),
            b(local),
        )
        .into_obj();
        Closure::cast_ref(ls.get()).apply2(Obj::boxed(0), save)
    })
    .into_obj();
    Closure::from_obj(bind).into_apply(vec![Obj::boxed(0), Obj::boxed(0), cache, k])
}

/// `SavedTrace.replayIfUpToDate'.replay log` (`log.replay` in `JobM`): each entry of the saved log
/// pushed onto the job's log.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Common.0.Lake.SavedTrace.replayIfUpToDate'.replay",
    world,
    boxed,
    types(
        x2 = "&lean_types::Option<lean_obj::Obj>",
        x4 = "&lean_types::lean_std::sync::mutex::Mutex<lean_types::lean_std::data::d_tree_map::basic::DTreeMap<lean_obj::Obj, lean_obj::Obj>>"
    )
)]
pub fn replay_if_up_to_date_replay(
    log: &Obj,
    _fetch: &Obj,
    _pkg: &impl Value,
    _stack: &Obj,
    _store: &impl Value,
    _ctx: &Obj,
    state: Obj,
) -> Obj {
    let mut state = state;
    let cur = LArray::<Obj>::cast_ref(state.ctor().expect("a JobState").field(0)).clone();
    let mut v: Vec<Obj> = cur.iter().cloned().collect();
    v.extend(LArray::<Obj>::cast_ref(log).iter().cloned());
    state
        .make_mut()
        .expect("a JobState")
        .set(0, LArray::from_vec(v).into_obj());
    Obj::new_ctor(0, [Obj::boxed(0), state], 0).finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The objects' shapes, scalars and contents, compared all the way down.
    fn same(a: &Obj, b: &Obj) -> bool {
        if a.is_scalar() || b.is_scalar() {
            return a.is_scalar() && b.is_scalar() && a.unbox() == b.unbox();
        }
        if a.is_string() || b.is_string() {
            return a.is_string()
                && b.is_string()
                && LString::cast_ref(a).as_str() == LString::cast_ref(b).as_str();
        }
        if a.is_array() || b.is_array() {
            let (x, y) = (LArray::<Obj>::cast_ref(a), LArray::<Obj>::cast_ref(b));
            return a.is_array()
                && b.is_array()
                && x.len() == y.len()
                && x.iter().zip(y.iter()).all(|(p, q)| same(p, q));
        }
        match (a.ctor(), b.ctor()) {
            (Some(c), Some(d)) => {
                c.tag() == d.tag()
                    && c.num_objs() == d.num_objs()
                    && c.scalar_size() == d.scalar_size()
                    && (0..c.scalar_size()).all(|i| c.u8(i) == d.u8(i))
                    && (0..c.num_objs()).all(|i| same(c.field(i), d.field(i)))
            }
            _ => false,
        }
    }

    /// A JSON value's text read by Lean's parser.
    fn parse_json(s: &str) -> Option<Json> {
        match slean_lean::data::data::json_parse::parse(LString::new(s)).view() {
            ExceptView::Ok { a0 } => Some(a0.clone()),
            ExceptView::Error { .. } => None,
        }
    }

    /// spec 031 FR85 step 2.1: a trace as Lake writes it decodes without its JSON tree into the
    /// metadata the full decoder makes of Lean's JSON (`inputs`' pairs, `log`'s entries, `outputs`,
    /// `depHash`, `synthetic`, in any order, whitespace anywhere JSON allows, strings with escapes
    /// decoded as Lean's parser decodes them); any other trace is left to the full decoder (a
    /// number where a string goes, another property, a property twice, another schema version, a
    /// malformed hash, trailing text).
    #[test]
    fn traces_decode_as_lakes_without_their_json_tree() {
        let lake = "{\"synthetic\": false,\n \"schemaVersion\": \"2025-09-10\",\n \"outputs\":\n {\"rs\": \"d045d66b8bedb3df.ir.sig\",\n  \"o\":\n  [\"dbb353787f332778.olean\",\n   \"c7bb3c5f3cd7bf19.olean.server\"],\n  \"m\": true,\n  \"c\": \"2c499d2d1a430079.c\"},\n \"inputs\":\n [[\"deps\",\n   [[\"batteries/Batteries:extraDep\",\n     [[\"@batteries:extraDep\", \"00000000000006bb\"]]],\n    [\"imports\", \"00000000000006bb\"]]],\n  [\"libs\", []],\n  [\"Lean 4.37.0, commit 8ace68f\", \"bd5dd4b1191d6a49\"]],\n \"depHash\": \"3143573bcda4e95d\"}";
        for t in [
            lake,
            "{\"depHash\":\"3143573bcda4e95d\",\"schemaVersion\":\"2025-09-10\"}",
            "{\"schemaVersion\": \"2025-09-10\", \"outputs\": null, \"synthetic\": true, \"inputs\": [], \"depHash\": \"0000000000000000\"}",
            "{\"schemaVersion\": \"2025-09-10\", \"inputs\": [[\"a\\\"b\", \"0000000000000001\"]], \"depHash\": \"0000000000000000\"}",
        ] {
            let fast = parse_metadata_fast(t).expect("a trace as Lake writes it");
            let full = from_json(parse_json(t).expect("JSON").obj()).expect("a trace");
            assert!(same(&fast, &full), "{t}");
        }
        for t in [
            "{\"schemaVersion\": \"2025-09-10\", \"inputs\": [[\"a\", 1]], \"depHash\": \"0000000000000000\"}",
            "{\"schemaVersion\": \"2025-09-10\", \"extra\": 1, \"depHash\": \"0000000000000000\"}",
            "{\"schemaVersion\": \"2025-09-10\", \"depHash\": \"0000000000000000\", \"depHash\": \"0000000000000001\"}",
            "{\"schemaVersion\": \"2025-01-01\", \"depHash\": \"0000000000000000\"}",
            "{\"depHash\": \"0000000000000000\"}",
            "{\"schemaVersion\": \"2025-09-10\", \"depHash\": \"123\"}",
            "{\"schemaVersion\": \"2025-09-10\", \"depHash\": \"0000000000000000\"} x",
            "1234",
        ] {
            assert!(parse_metadata_fast(t).is_none(), "{t}");
        }
        // A log's entries, as `LogEntry`'s derived `FromJson` makes them (compared with expected
        // values: the full decoder's `LogEntry` instance needs Lake's initializers, which this test
        // does not run), escapes decoded as Lean's parser decodes them; an entry of another level,
        // or a string with a control character, is the full decoder's.
        let log = parse_metadata_fast(
            "{\"schemaVersion\": \"2025-09-10\", \"log\": [{\"message\": \"m\", \"level\": \"warning\"}, {\"level\": \"trace\", \"message\": \"é\"}, {\"message\": \"a\\nb \\u00e9\", \"level\": \"info\"}], \"depHash\": \"0000000000000000\"}",
        )
        .expect("a trace with a log");
        let entries = LArray::<Obj>::cast_ref(log.ctor().unwrap().field(2)).clone();
        let entry = |i: usize| {
            entries
                .get(i)
                .unwrap()
                .ctor()
                .map(|c| (LString::cast_ref(c.field(0)).as_str().to_string(), c.u8(0)))
                .unwrap()
        };
        assert_eq!(entries.len(), 3);
        assert_eq!(entry(0), ("m".to_string(), 2));
        assert_eq!(entry(1), ("é".to_string(), 0));
        assert_eq!(entry(2), ("a\nb é".to_string(), 1));
        for t in [
            "{\"schemaVersion\": \"2025-09-10\", \"log\": [{\"message\": \"m\", \"level\": \"warn\"}], \"depHash\": \"0000000000000000\"}",
            "{\"schemaVersion\": \"2025-09-10\", \"log\": [{\"message\": \"a\nb\", \"level\": \"info\"}], \"depHash\": \"0000000000000000\"}",
        ] {
            assert!(parse_metadata_fast(t).is_none(), "{t}");
        }
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.buildO._lam_2._boxed_const_1", module = "Lake.Build.Common")] pub c_l_lake_buildo_lam_2_boxed_const_1 "Lake.buildO._lam_2._boxed_const_1" = { let x_1 = { 1723u64 }; lean_obj::ffi::IntoBoxed::into_boxed(x_1) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "common/derived.rs"]
pub mod derived;
