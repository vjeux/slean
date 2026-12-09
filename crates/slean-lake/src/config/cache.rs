//! Port of Lake's `Lake.Config.Cache` (`src/lake/Lake/Config/Cache.lean`): the cache's directory
//! layout and the platform and toolchain keys. The cache maps, outputs, services and transfers
//! (JSON, files, curl) are the original's. Lake code is not under a heartbeat budget.
//!
//! A `Cache` is its directory; a `CachePlatform` and a `CacheToolchain` are their raw strings
//! (one-field structures).

#![forbid(unsafe_code)]

use crate::config::module::join;
use lean_obj::{LString, Nat, Obj, Value};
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
