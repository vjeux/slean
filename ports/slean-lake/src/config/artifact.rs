//! Port of Lake's `Lake.Config.Artifact` (`src/lake/Lake/Config/Artifact.lean`): content-addressed
//! artifact descriptions and artifacts. `ArtifactDescr.fromJson?` and the derived instances are
//! the original's. Lake code is not under a heartbeat budget.
//!
//! An `ArtifactDescr` holds its extension and the scalar content hash; an `Artifact` holds its
//! `ArtifactDescr`, `path`, `name` and `mtime`.

#![forbid(unsafe_code)]

use crate::build::trace;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn path_string(hash: u64, ext: &str) -> String {
    let hex = trace::hex(hash);
    if ext.is_empty() {
        hex.as_str().to_string()
    } else {
        format!("{}.{ext}", hex.as_str())
    }
}

/// `Lake.artifactPath contentHash ext`: the hash's hex, then `.ext` unless `ext` is empty.
#[lean_obj::lean_export("Lake.artifactPath", boxed)]
pub fn artifact_path(hash: u64, ext: &LString) -> FilePath {
    FilePath::mk(LString::new(&path_string(hash, ext.as_str())))
}

fn descr(hash: u64, ext: LString) -> Obj {
    Obj::new_ctor(0, [ext.into_obj()], 8).u64(0, hash).finish()
}

fn descr_fields(d: &Obj) -> (u64, &LString) {
    let c = d.ctor().expect("an ArtifactDescr is a structure");
    (c.u64(0), LString::cast_ref(c.field(0)))
}

/// `Lake.artifactWithExt contentHash ext`.
#[lean_obj::lean_export("Lake.artifactWithExt", boxed)]
pub fn artifact_with_ext(hash: u64, ext: LString) -> Obj {
    descr(hash, ext)
}

/// `Lake.ArtifactDescr.relPath`.
#[lean_obj::lean_export("Lake.ArtifactDescr.relPath", boxed)]
pub fn rel_path(d: &Obj) -> FilePath {
    let (hash, ext) = descr_fields(d);
    FilePath::mk(LString::new(&path_string(hash, ext.as_str())))
}

/// `Lake.ArtifactDescr.ofFilePath?`: `hash` or `hash.ext`, the hash being 16 hex digits.
#[lean_obj::lean_export("Lake.ArtifactDescr.ofFilePath?", boxed)]
pub fn of_file_path_q(path: &FilePath) -> Except<LString, Obj> {
    let s = path.to_string().as_str();
    let (hash, ext) = match s.find('.') {
        None => (s, ""),
        Some(i) => (&s[..i], &s[i + 1..]),
    };
    match trace::of_hex_opt(hash.as_bytes()) {
        Some(h) => Except::ok(descr(h, LString::new(ext))),
        None => Except::error(LString::new(
            "expected artifact file name to be a content hash",
        )),
    }
}

/// An artifact's description, path, name and modification time.
fn artifact_fields(a: &Obj) -> [&Obj; 4] {
    let c = a.ctor().expect("an Artifact is a structure");
    [0, 1, 2, 3].map(|i| c.field(i))
}

fn artifact(fields: [Obj; 4]) -> Obj {
    Obj::new_ctor(0, fields, 0).finish()
}

/// `Lake.Artifact.withName name self`.
#[lean_obj::lean_export("Lake.Artifact.withName")]
pub fn with_name(name: LString, a: Obj) -> Obj {
    let [d, p, _, m] = artifact_fields(&a).map(Obj::clone);
    artifact([d, p, name.into_obj(), m])
}

/// `Lake.Artifact.useLocalFile path self`: the path, named by its string.
#[lean_obj::lean_export("Lake.Artifact.useLocalFile")]
pub fn use_local_file(path: FilePath, a: Obj) -> Obj {
    let [d, _, _, m] = artifact_fields(&a).map(Obj::clone);
    let name = path.to_string().clone();
    artifact([d, path.into_obj(), name.into_obj(), m])
}

/// `Lake.Artifact.trace`: the name as caption, no inputs (v4.37's `[]`), the content hash and
/// the modification time.
#[lean_obj::lean_export("Lake.Artifact.trace", boxed)]
pub fn artifact_trace(a: &Obj) -> Obj {
    let [d, _, name, mtime] = artifact_fields(a);
    let (hash, _) = descr_fields(d);
    trace::trace(
        LString::cast_ref(name).clone(),
        trace::no_inputs(),
        hash,
        mtime.clone(),
    )
}

/// `Lake.ArtifactDescr.fromJson?`: a string naming the artifact (`ofFilePath?`).
#[lean_obj::lean_export("Lake.ArtifactDescr.fromJson?")]
pub fn artifact_descr_from_json_q(
    j: lean_types::lean::data::json::basic::Json,
) -> Except<LString, Obj> {
    match j.obj().ctor() {
        Some(c) if c.tag() == 3 => of_file_path_q(FilePath::cast_ref(c.field(0))),
        _ => Except::error(LString::new(
            "artifact in unexpected JSON format: String expected",
        )),
    }
}

/// `ToJson ArtifactDescr`: its relative path, as a JSON string (`Json.str`, constructor 3).
pub fn artifact_descr_to_json(d: Obj) -> lean_types::lean::data::json::basic::Json {
    let p = rel_path(&d);
    lean_types::lean::data::json::basic::Json::from_obj(
        Obj::new_ctor(3, [p.to_string().clone().into_obj()], 0).finish(),
    )
}

/// An artifact description's content hash and extension, for ports in other files.
pub(crate) fn descr_fields_pub(d: &Obj) -> (u64, &LString) {
    descr_fields(d)
}

// ----- The module's instances, built in Rust (spec 002 FR16): each class instance of a method
// is the closure over the method's exported symbol (the shape compiled code builds).

lean_obj::import! {
    pap fn from_json_pap() -> lean_obj::closure::Closure = "l_Lake_ArtifactDescr_fromJson_x3f" / 1;
    pap fn to_json_pap() -> lean_obj::closure::Closure = "l_Lake_ArtifactDescr_instToJson___lam__0___boxed" / 1;
    pap fn to_string_pap() -> lean_obj::closure::Closure = "l_Lake_ArtifactDescr_instToString___lam__0___boxed" / 1;
    pap fn repr_artifact_pap() -> lean_obj::closure::Closure = "l_Lake_instReprArtifact_repr___boxed" / 2;
    pap fn repr_artifact_descr_pap() -> lean_obj::closure::Closure = "l_Lake_instReprArtifactDescr_repr___boxed" / 2;
}

/// `Lake.ArtifactDescr.instFromJson`: `⟨ArtifactDescr.fromJson?⟩`.
#[lean_obj::lean_export("Lake.ArtifactDescr.instFromJson", module = "Lake.Config.Artifact")]
pub fn artifact_descr_inst_from_json() -> Obj {
    from_json_pap().into_obj()
}

/// `Lake.ArtifactDescr.instToJson`: `⟨(toJson ·.relPath)⟩`.
#[lean_obj::lean_export("Lake.ArtifactDescr.instToJson", module = "Lake.Config.Artifact")]
pub fn artifact_descr_inst_to_json() -> Obj {
    to_json_pap().into_obj()
}

/// `Lake.ArtifactDescr.instToString`: `⟨(·.relPath.toString)⟩`.
#[lean_obj::lean_export("Lake.ArtifactDescr.instToString", module = "Lake.Config.Artifact")]
pub fn artifact_descr_inst_to_string() -> Obj {
    to_string_pap().into_obj()
}

/// `Lake.instReprArtifact` (derived).
pub fn inst_repr_artifact() -> Obj {
    repr_artifact_pap().into_obj()
}

/// `Lake.instReprArtifactDescr` (derived).
pub fn inst_repr_artifact_descr() -> Obj {
    repr_artifact_descr_pap().into_obj()
}

/// `Lake.instInhabitedArtifactDescr.default` and `Lake.instInhabitedArtifactDescr`: the
/// derived `⟨Hash.nil, "art"⟩` (the extension, then the hash's `UInt64`).
pub fn inst_inhabited_artifact_descr() -> Obj {
    Obj::new_ctor(0, [LString::new("art").into_obj()], 8)
        .u64(0, trace::NIL)
        .finish()
}

/// `Lake.instInhabitedArtifact.default` and `Lake.instInhabitedArtifact`: the derived
/// `⟨default, "", "", ⟨0, 0⟩⟩` (descriptor, path, name, modification time).
pub fn inst_inhabited_artifact() -> Obj {
    let mtime = Obj::new_ctor(0, [lean_obj::Nat::from_u64(0).into_obj()], 4)
        .u32(0, 0)
        .finish();
    Obj::new_ctor(
        0,
        [
            inst_inhabited_artifact_descr(),
            LString::new("").into_obj(),
            LString::new("").into_obj(),
            mtime,
        ],
        0,
    )
    .finish()
}

// ----- The instances' lambdas (the closures' code, exported for the instance paps).

/// `Lake.ArtifactDescr.instToJson._lam_0`: `toJson d.relPath` (the path's string).
#[lean_obj::lean_export("Lake.ArtifactDescr.instToJson._lam_0", boxed)]
pub fn artifact_descr_inst_to_json_lam_0(d: &Obj) -> Obj {
    Obj::new_ctor(3, [rel_path(d).to_string().clone().into_obj()], 0).finish()
}

/// `Lake.ArtifactDescr.instToString._lam_0`: `d.relPath.toString`.
#[lean_obj::lean_export("Lake.ArtifactDescr.instToString._lam_0", boxed)]
pub fn artifact_descr_inst_to_string_lam_0(d: &Obj) -> Obj {
    rel_path(d).to_string().clone().into_obj()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "artifact/derived.rs"]
pub mod derived;
